import Canon.Lemmas.DerivedGeometry.KoszulBar.Contractible
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# The bar construction computes the derived quotient by one element

For any element `f` of `B` multiplication by `t - f` and the evaluation at `f` present both models
of the derived quotient of `B` by `f` as quotients of those of `B[t]` by `t`, in short exact
sequences which the comparison maps respect. As the comparison is a quasi-isomorphism for `t`, it is
one for `f`: the simplicial algebra of the quasi-ideal `f : B → B` is a model of the pushout of
`B` and `k` over the polynomial algebra in one variable.

## Main results

* `KoszulBar.barSequence`, `KoszulBar.nerveSequence`: the short exact sequences.
* `KoszulBar.quasiIso_chainMap`: the comparison map is a quasi-isomorphism.
-/

universe u

open CategoryTheory Opposite MvPolynomial AlgebraicTopology

noncomputable section

namespace KoszulBar

variable (k : Type u) [CommRing k] {B : Type u} [CommRing B] [Algebra k B] (f : B)

/-- The element `t - f` of `B[t]`. -/
abbrev diff : Polynomial B := Polynomial.X - Polynomial.C f

/-- Multiplication by `t - f` on a level of the bar construction over `B[t]`. -/
def barMul : bar (Polynomial.X : Polynomial B) k ⋙ addGroup k ⟶
    bar (Polynomial.X : Polynomial B) k ⋙ addGroup k where
  app x := AddCommGrpCat.ofHom
    (AddMonoidHom.mulLeft (C (diff f) : MvPolynomial (Var x.unop.len) (Polynomial B)))
  naturality x y θ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
      (p : MvPolynomial (Var x.unop.len) (Polynomial B)) => by
    change C (diff f) * subst Polynomial.X θ.unop.toOrderHom p =
      subst Polynomial.X θ.unop.toOrderHom (C (diff f) * p)
    rw [map_mul, subst, aeval_C, algebraMap_eq]

/-- Evaluation at `f` sends the element of a monotone map to that over `B`. -/
theorem map_var {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    MvPolynomial.map (Polynomial.evalRingHom f) (var (Polynomial.X : Polynomial B) φ) =
      var f φ := by
  rcases var_cases φ with h | h | ⟨v, rfl⟩
  · rw [var_eq_zero _ h, map_zero, var_eq_zero _ h]
  · simp [var_eq_C _ h]
  · simp [var_coe]

/-- Evaluation at `f` from the bar construction over `B[t]` to that over `B`. -/
def barEval : bar (Polynomial.X : Polynomial B) k ⋙ addGroup k ⟶ bar f k ⋙ addGroup k where
  app x := AddCommGrpCat.ofHom
    (MvPolynomial.map (σ := Var x.unop.len) (Polynomial.evalRingHom f)).toAddMonoidHom
  naturality x y θ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p => DFunLike.congr_fun
    (ringHom_ext_var
      (F := (MvPolynomial.map (Polynomial.evalRingHom f)).comp
        (subst Polynomial.X θ.unop.toOrderHom).toRingHom)
      (G := (subst f θ.unop.toOrderHom).toRingHom.comp (MvPolynomial.map (Polynomial.evalRingHom f)))
      (fun b => by simp [subst]) fun φ => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subst_var,
          map_var]) p

/-- Multiplication by `t - f` on the simplicial algebra of the quasi-ideal `t`. -/
def nerveMul : (nerveAugmented k B).left ⟶ (nerveAugmented k B).left where
  app x := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (QuasiIdeal.Simplex.constHom
    (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) x.unop.len (diff f)))
  naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ => rfl

/-- Evaluation at `f` on a level of the simplicial algebra of the quasi-ideal `t`. -/
def evalSimplex (n : ℕ) :
    QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n →ₐ[k]
      QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft f) n :=
  QuasiIdeal.Simplex.map ((Polynomial.aeval f).restrictScalars k)
    (Polynomial.evalRingHom f).toAddMonoidHom (fun _ _ => by simp) fun _ => by simp

/-- Evaluation at `f` from the simplicial algebra of the quasi-ideal `t` to that of `f`. -/
def nerveEval : (nerveAugmented k B).left ⟶
    QuasiIdeal.nerve k (LinearMap.IsQuasiIdeal.mulLeft f) ⋙ addGroup k where
  app x := AddCommGrpCat.ofHom (evalSimplex k f x.unop.len).toRingHom.toAddMonoidHom
  naturality _ _ _ := rfl

/-- Evaluating `(t - f) * q` at `f` gives zero. -/
theorem eval_diff_mul (q : Polynomial B) : (diff f * q).eval f = 0 := by simp

/-- A polynomial vanishing at `f` is a multiple of `t - f`. -/
theorem diff_dvd_of_eval_eq_zero {q : Polynomial B} (h : q.eval f = 0) : diff f ∣ q :=
  Polynomial.dvd_iff_isRoot.mpr h

/-- Multiplication by `t - f` is injective. -/
theorem diff_mul_injective : Function.Injective fun q : Polynomial B => diff f * q :=
  (Polynomial.monic_X_sub_C f).isRegular.left

/-- The sequence `0 → bar t → bar t → bar f → 0`. -/
def barSequence : ShortComplex (SimplicialObject AddCommGrpCat.{u}) :=
  ShortComplex.mk (barMul k f) (barEval k f) <| NatTrans.ext <| funext fun x =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
        (p : MvPolynomial (Var x.unop.len) (Polynomial B)) => by
      change MvPolynomial.map (Polynomial.evalRingHom f) (C (diff f) * p) = 0
      simp

/-- The sequence `0 → nerve t → nerve t → nerve f → 0`. -/
def nerveSequence : ShortComplex (SimplicialObject AddCommGrpCat.{u}) :=
  ShortComplex.mk (nerveMul k f) (nerveEval k f) <| NatTrans.ext <| funext fun x =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (p : QuasiIdeal.Simplex
        (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) x.unop.len) => by
      change evalSimplex k f _ (QuasiIdeal.Simplex.constHom _ _ (diff f) * p) = 0
      ext <;>
        simp [evalSimplex, QuasiIdeal.Simplex.map, QuasiIdeal.Simplex.constHom]

/-- The chain complexes of the bar constructions form a short exact sequence. -/
theorem shortExact_barSequence :
    ((barSequence k f).map (alternatingFaceMapComplex AddCommGrpCat.{u})).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine
    { exact := (ShortComplex.ab_exact_iff _).mpr fun p hp => ?_
      mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun
        (p : MvPolynomial (Var n) (Polynomial B)) (q : MvPolynomial (Var n) (Polynomial B)) h => ?_
      epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr
        (MvPolynomial.map_surjective (σ := Var n) _ fun b => ⟨Polynomial.C b, by simp⟩) }
  · have hp' : MvPolynomial.map (Polynomial.evalRingHom f)
        (p : MvPolynomial (Var n) (Polynomial B)) = 0 := hp
    obtain ⟨q, hq⟩ : C (diff f) ∣ (p : MvPolynomial (Var n) (Polynomial B)) :=
      (C_dvd_iff_dvd_coeff _ _).mpr fun m => diff_dvd_of_eval_eq_zero f <|
        (coeff_map _ _ _).symm.trans congr(coeff m $hp')
    exact ⟨q, hq.symm⟩
  · have h' : C (diff f) * p = C (diff f) * q := h
    exact MvPolynomial.ext p q fun m => diff_mul_injective f <|
      ((coeff_C_mul m _ p).symm.trans congr(coeff m $h')).trans (coeff_C_mul m _ q)

/-- The chain complexes of the simplicial algebras of quasi-ideals form a short exact sequence. -/
theorem shortExact_nerveSequence :
    ((nerveSequence k f).map (alternatingFaceMapComplex AddCommGrpCat.{u})).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  let S := QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n
  refine
    { exact := (ShortComplex.ab_exact_iff _).mpr fun (p : S) hp => ?_
      mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun (p : S) (q : S) h => ?_
      epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun p => ?_ }
  · have hp' : evalSimplex k f n p = 0 := hp
    have ho : ∀ a, ∃ q, p.obj a = diff f * q := fun a => diff_dvd_of_eval_eq_zero f <| by
      simpa [evalSimplex, QuasiIdeal.Simplex.map] using congr(($hp').obj a)
    have ha : ∀ a b, ∃ q, p.arrow a b = diff f * q := fun a b => diff_dvd_of_eval_eq_zero f <| by
      simpa [evalSimplex, QuasiIdeal.Simplex.map] using congr(($hp').arrow a b)
    choose o ho using ho
    choose r hr using ha
    refine ⟨(⟨o, r, fun a b => diff_mul_injective f ?_, fun a b c => diff_mul_injective f ?_⟩ : S),
      QuasiIdeal.Simplex.ext (funext fun a => (ho a).symm) (funext₂ fun a b => ?_)⟩
    · have h := p.d_arrow a b
      simp only [LinearMap.mulLeft_apply, hr, ho] at h ⊢
      rw [mul_sub, ← h]
      ring
    · have h := p.arrow_add a b c
      simp only [hr] at h
      simpa [mul_add] using h
    · change _ • r a b + _ • (0 : Polynomial B) = _
      rw [smul_zero, add_zero, hr]
      rfl
  · refine simplex_ext_obj (funext fun a => diff_mul_injective f ?_)
    exact congrArg (fun s : S => s.obj a) h
  · let p' : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft f) n := p
    refine ⟨(⟨fun a => Polynomial.C (p'.obj 0) + Polynomial.X * Polynomial.C (p'.arrow 0 a),
      fun a b => Polynomial.C (p'.arrow a b), fun a b => ?_, fun a b c => ?_⟩ : S),
      QuasiIdeal.Simplex.ext (funext fun a => ?_) (funext₂ fun a b => ?_)⟩
    · simp only [LinearMap.mulLeft_apply, ← p'.arrow_add 0 a b, map_add]
      ring
    · rw [← map_add, p'.arrow_add]
    · change Polynomial.aeval f _ = p'.obj a
      have h := p'.d_arrow 0 a
      simp only [LinearMap.mulLeft_apply] at h
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
        RingHom.id_apply]
      linear_combination h
    · exact Polynomial.eval_C

/-- The comparison maps form a map of the two short exact sequences. -/
def sequenceComparison : barSequence k f ⟶ nerveSequence k f where
  τ₁ := Functor.whiskerRight (toDerivedQuotient Polynomial.X k) (addGroup k)
  τ₂ := Functor.whiskerRight (toDerivedQuotient Polynomial.X k) (addGroup k)
  τ₃ := Functor.whiskerRight (toDerivedQuotient f k) (addGroup k)
  comm₁₂ := NatTrans.ext <| funext fun x => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
      (p : MvPolynomial (Var x.unop.len) (Polynomial B)) => by
    change QuasiIdeal.Simplex.constHom _ _ (diff f) * toSimplex Polynomial.X _ p =
      toSimplex Polynomial.X _ (C (diff f) * p)
    rw [map_mul]
    simp [toSimplex]
  comm₂₃ := NatTrans.ext <| funext fun x => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    DFunLike.congr_fun (ringHom_ext_var
      (F := (evalSimplex k f x.unop.len).toRingHom.comp (toSimplex Polynomial.X _))
      (G := (toSimplex f _).comp (MvPolynomial.map (Polynomial.evalRingHom f)))
      (fun b => by
        ext <;>
          simp [toSimplex, evalSimplex, QuasiIdeal.Simplex.map, QuasiIdeal.Simplex.constHom])
      fun φ => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toSimplex_var,
          map_var]
        ext <;> simp [evalSimplex, QuasiIdeal.Simplex.map, pathSimplex]) p

/-- The comparison map from the bar construction to the simplicial algebra of the quasi-ideal is a
quasi-isomorphism. -/
theorem quasiIso_chainMap : QuasiIso (chainMap k f) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((alternatingFaceMapComplex AddCommGrpCat.{u}).mapShortComplex.map (sequenceComparison k f))
    (shortExact_barSequence k f) (shortExact_nerveSequence k f)
    (quasiIso_chainMap_X k) (quasiIso_chainMap_X k)

end KoszulBar
