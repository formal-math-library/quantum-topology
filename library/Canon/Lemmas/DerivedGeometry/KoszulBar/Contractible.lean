import Canon.Lemmas.DerivedGeometry.KoszulBar.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# The derived quotient by a variable

For the element `t` of `B[t]` both the bar construction and the simplicial algebra of the
quasi-ideal have an extra degeneracy over `B`: prefix a vertex labelled `0`. Hence both are
resolutions of `B` and the comparison map between them is a quasi-isomorphism.

## Main definitions

* `KoszulBar.addGroup`: the additive group of an algebra.
* `KoszulBar.barExtraDegeneracy`, `KoszulBar.nerveExtraDegeneracy`: the two extra degeneracies.

## Main results

* `KoszulBar.quasiIso_chainMap_X`: the comparison map is a quasi-isomorphism for the variable.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial AlgebraicTopology

noncomputable section

namespace KoszulBar

variable (k : Type u) [CommRing k]

/-- The additive group of an algebra. -/
def addGroup : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of A
  map f := AddCommGrpCat.ofHom f.hom.toRingHom.toAddMonoidHom

/-- A monotone map to `[1]` extended by `0` at a new first vertex. -/
def shift {n : ℕ} (φ : Fin (n + 1) →o Fin 2) : Fin (n + 2) →o Fin 2 where
  toFun := Fin.cons 0 φ
  monotone' a b h := by
    cases a using Fin.cases with
    | zero => simp
    | succ a =>
      cases b using Fin.cases with
      | zero => simp at h
      | succ b => simpa using φ.monotone (Fin.succ_le_succ_iff.mp h)

/-- A shifted map takes the value `0` at the new vertex. -/
@[simp]
theorem shift_zero {n : ℕ} (φ : Fin (n + 1) →o Fin 2) : shift φ 0 = 0 :=
  rfl

/-- A shifted map restricts to the given one on the old vertices. -/
@[simp]
theorem shift_succ {n : ℕ} (φ : Fin (n + 1) →o Fin 2) (a : Fin (n + 1)) : shift φ a.succ = φ a :=
  rfl

/-- Shifting commutes with maps of vertices fixing the new vertex. -/
theorem shift_comp {n m : ℕ} (φ : Fin (m + 1) →o Fin 2) (g : Fin (n + 1) →o Fin (m + 1))
    (g' : Fin (n + 2) →o Fin (m + 2)) (h₀ : g' 0 = 0) (hs : ∀ a, g' a.succ = (g a).succ) :
    (shift φ).comp g' = shift (φ.comp g) := by
  refine OrderHom.ext _ _ (funext fun a => ?_)
  cases a using Fin.cases with
  | zero => simp [h₀]
  | succ a => simp [hs]

/-- Face maps after the first fix the new vertex. -/
theorem δ_succ_fixes {n : ℕ} (i : Fin (n + 2)) :
    (SimplexCategory.δ i.succ).toOrderHom 0 = 0 ∧ ∀ a,
      (SimplexCategory.δ i.succ).toOrderHom a.succ = ((SimplexCategory.δ i).toOrderHom a).succ :=
  ⟨Fin.succ_succAbove_zero i, fun a => Fin.succ_succAbove_succ i a⟩

/-- Degeneracy maps after the first fix the new vertex. -/
theorem σ_succ_fixes {n : ℕ} (i : Fin (n + 1)) :
    (SimplexCategory.σ i.succ).toOrderHom 0 = 0 ∧ ∀ a,
      (SimplexCategory.σ i.succ).toOrderHom a.succ = ((SimplexCategory.σ i).toOrderHom a).succ :=
  ⟨Fin.predAbove_right_zero (i := i.succ), fun a => Fin.succ_predAbove_succ i a⟩

variable {B : Type u} [CommRing B]

/-- Ring maps out of a level of the bar construction over `B[t]` agree when they do on constants
and on the elements of all monotone maps. -/
theorem ringHom_ext_var {n : ℕ} {S : Type*} [CommSemiring S]
    {F G : MvPolynomial (Var n) (Polynomial B) →+* S}
    (hC : ∀ b, F (C (Polynomial.C b)) = G (C (Polynomial.C b)))
    (hv : ∀ φ, F (var Polynomial.X φ) = G (var Polynomial.X φ)) : F = G := by
  refine MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext hC ?_) fun φ => ?_
  · simpa [var_eq_C (Polynomial.X : Polynomial B) (φ := ⟨fun _ => 1, monotone_const⟩) fun _ => rfl]
      using hv ⟨fun _ => 1, monotone_const⟩
  · simpa [var_coe] using hv φ.1

/-- The augmentation of the bar construction over `B[t]` by the value at zero. -/
def barAug (n : ℕ) : MvPolynomial (Var n) (Polynomial B) →+* B :=
  eval₂Hom (Polynomial.evalRingHom 0) fun _ => 0

/-- The augmentation kills the element of every monotone map. -/
theorem barAug_var {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    barAug n (var (Polynomial.X : Polynomial B) φ) = 0 := by
  rcases var_cases φ with h | h | ⟨v, rfl⟩
  · rw [var_eq_zero _ h, map_zero]
  · simp [var_eq_C _ h, barAug]
  · simp [var_coe, barAug]

/-- The extra degeneracy of the bar construction over `B[t]` on one level. -/
def barShift (n : ℕ) :
    MvPolynomial (Var n) (Polynomial B) →+* MvPolynomial (Var (n + 1)) (Polynomial B) :=
  eval₂Hom (Polynomial.eval₂RingHom (C.comp Polynomial.C)
      (var Polynomial.X (shift ⟨fun _ => 1, monotone_const⟩)))
    fun φ => var Polynomial.X (shift φ.1)

/-- The extra degeneracy shifts the element of a monotone map. -/
theorem barShift_var {n : ℕ} (φ : Fin (n + 1) →o Fin 2) :
    barShift n (var (Polynomial.X : Polynomial B) φ) = var Polynomial.X (shift φ) := by
  rcases var_cases φ with h | h | ⟨v, rfl⟩
  · rw [var_eq_zero _ h, map_zero, var_eq_zero]
    intro a
    cases a using Fin.cases <;> simp [h]
  · obtain rfl : φ = ⟨fun _ => 1, monotone_const⟩ := OrderHom.ext _ _ (funext h)
    simp [var_eq_C _ h, barShift]
  · simp [var_coe, barShift]

variable [Algebra k B]

variable (B) in
/-- The bar construction over `B[t]` augmented to `B`. -/
def barAugmented : SimplicialObject.Augmented AddCommGrpCat.{u} where
  left := bar (Polynomial.X : Polynomial B) k ⋙ addGroup k
  right := AddCommGrpCat.of B
  hom :=
    { app := fun x => AddCommGrpCat.ofHom (barAug x.unop.len).toAddMonoidHom
      naturality := fun x y θ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p =>
        DFunLike.congr_fun (ringHom_ext_var (F := (barAug _).comp
            (subst Polynomial.X θ.unop.toOrderHom).toRingHom) (G := barAug _)
          (fun b => by simp [subst, barAug]) fun φ => by
            simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, subst_var, barAug_var]) p) }

/-- The extra degeneracy of the bar construction over `B[t]`. -/
def barExtraDegeneracy : (barAugmented k B).ExtraDegeneracy where
  s' := AddCommGrpCat.ofHom (C.comp Polynomial.C : B →+* MvPolynomial (Var 0) _).toAddMonoidHom
  s n := AddCommGrpCat.ofHom (barShift n).toAddMonoidHom
  s'_comp_ε := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (b : B) => by
    change barAug 0 (C (Polynomial.C b)) = b
    simp [barAug])
  s₀_comp_δ₁ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => DFunLike.congr_fun
    (ringHom_ext_var (F := (subst Polynomial.X (SimplexCategory.δ (n := 0) 1).toOrderHom).toRingHom.comp
          (barShift 0))
      (G := ((C.comp Polynomial.C : B →+* MvPolynomial (Var 0) _)).comp (barAug 0))
      (fun b => by simp [subst, barShift, barAug]) fun φ => by
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, barShift_var, subst_var, barAug_var,
          map_zero]
        refine var_eq_zero _ fun a => ?_
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl) p)
  s_comp_δ₀ n := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => DFunLike.congr_fun
    (ringHom_ext_var (F := (subst Polynomial.X (SimplexCategory.δ (n := n) 0).toOrderHom).toRingHom.comp
          (barShift n))
      (G := RingHom.id _)
      (fun b => by simp [subst, barShift]) fun φ => by
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, barShift_var, subst_var, RingHom.id_apply]
        congr 1) p)
  s_comp_δ n i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => DFunLike.congr_fun
    (ringHom_ext_var (F := (subst Polynomial.X (SimplexCategory.δ i.succ).toOrderHom).toRingHom.comp
          (barShift (n + 1)))
      (G := (barShift n).comp (subst Polynomial.X (SimplexCategory.δ i).toOrderHom).toRingHom)
      (fun b => by simp [subst, barShift]) fun φ => by
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, barShift_var, subst_var]
        exact congrArg _ (shift_comp φ _ _ (δ_succ_fixes i).1 (δ_succ_fixes i).2)) p)
  s_comp_σ n i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => DFunLike.congr_fun
    (ringHom_ext_var (F := (subst Polynomial.X (SimplexCategory.σ i.succ).toOrderHom).toRingHom.comp
          (barShift n))
      (G := (barShift (n + 1)).comp (subst Polynomial.X (SimplexCategory.σ i).toOrderHom).toRingHom)
      (fun b => by simp [subst, barShift]) fun φ => by
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, barShift_var, subst_var]
        exact congrArg _ (shift_comp φ _ _ (σ_succ_fixes i).1 (σ_succ_fixes i).2)) p)

/-- A simplex of the quasi-ideal `t` on `B[t]` is determined by its objects. -/
theorem simplex_ext_obj {n : ℕ}
    {p q : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n}
    (h : p.obj = q.obj) : p = q :=
  QuasiIdeal.Simplex.ext h <| funext₂ fun a b => Polynomial.monic_X.isRegular.left <| by
    exact (p.d_arrow a b).trans (h ▸ (q.d_arrow a b).symm)

/-- All objects of a simplex of the quasi-ideal `t` on `B[t]` have the same value at zero. -/
theorem eval_obj_eq {n : ℕ}
    (p : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n)
    (a b : Fin (n + 1)) : (p.obj a).eval 0 = (p.obj b).eval 0 := by
  have h : Polynomial.X * p.arrow b a = p.obj a - p.obj b := p.d_arrow b a
  simpa [sub_eq_zero] using congr(Polynomial.eval 0 $h).symm

/-- A simplex of the quasi-ideal `t` on `B[t]` prefixed by the constant with the same value at
zero. -/
def nerveShift {n : ℕ}
    (p : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n) :
    QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) (n + 1) :=
  let o : Fin (n + 2) → Polynomial B := Fin.cons (Polynomial.C ((p.obj 0).eval 0)) p.obj
  have ho : ∀ a, (o a).eval 0 = (p.obj 0).eval 0 := fun a => by
    cases a using Fin.cases with
    | zero => simp [o]
    | succ a => simpa [o] using eval_obj_eq p a 0
  have hd : ∀ a b, Polynomial.X * (o b - o a).divX = o b - o a := fun a b => by
    have h := (o b - o a).X_mul_divX_add
    rwa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, ho, ho, sub_self, map_zero,
      add_zero] at h
  ⟨o, fun a b => (o b - o a).divX, hd, fun a b c => by
    simp only [← Polynomial.divX_add]
    congr 1
    ring⟩

/-- The objects of a prefixed simplex. -/
theorem nerveShift_obj {n : ℕ}
    (p : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n) :
    (nerveShift p).obj = Fin.cons (Polynomial.C ((p.obj 0).eval 0)) p.obj :=
  rfl

/-- Prefixing is additive. -/
def nerveShiftHom (n : ℕ) :
    QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) n →+
      QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) (n + 1) where
  toFun := nerveShift
  map_zero' := simplex_ext_obj <| funext fun a => by
    cases a using Fin.cases <;> simp [nerveShift_obj]
  map_add' p q := simplex_ext_obj <| funext fun a => by
    cases a using Fin.cases <;> simp [nerveShift_obj]

/-- Prefixing commutes with maps of vertices fixing the new vertex. -/
theorem precomp_nerveShift {n m : ℕ}
    (p : QuasiIdeal.Simplex (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) m)
    (g : Fin (n + 1) → Fin (m + 1)) (g' : Fin (n + 2) → Fin (m + 2)) (h₀ : g' 0 = 0)
    (hs : ∀ a, g' a.succ = (g a).succ) :
    QuasiIdeal.Simplex.precomp k g' (nerveShift p) =
      nerveShift (QuasiIdeal.Simplex.precomp k g p) := by
  refine simplex_ext_obj (funext fun a => ?_)
  change (nerveShift p).obj (g' a) = (nerveShift (QuasiIdeal.Simplex.precomp k g p)).obj a
  rw [nerveShift_obj, nerveShift_obj]
  cases a using Fin.cases with
  | zero =>
    rw [h₀, Fin.cons_zero, Fin.cons_zero]
    exact congrArg Polynomial.C (eval_obj_eq p _ _)
  | succ a =>
    rw [hs, Fin.cons_succ, Fin.cons_succ]
    rfl

variable (B) in
/-- The simplicial algebra of the quasi-ideal `t` on `B[t]` augmented to `B`. -/
def nerveAugmented : SimplicialObject.Augmented AddCommGrpCat.{u} where
  left := QuasiIdeal.nerve k (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) ⋙
    addGroup k
  right := AddCommGrpCat.of B
  hom :=
    { app := fun x => AddCommGrpCat.ofHom
        { toFun := fun p : QuasiIdeal.Simplex _ x.unop.len => (p.obj 0).eval 0
          map_zero' := Polynomial.eval_zero
          map_add' := fun _ _ => Polynomial.eval_add }
      naturality := fun _ _ θ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p =>
        eval_obj_eq p (θ.unop.toOrderHom 0) 0) }

/-- The extra degeneracy of the simplicial algebra of the quasi-ideal `t` on `B[t]`. -/
def nerveExtraDegeneracy : (nerveAugmented k B).ExtraDegeneracy where
  s' := AddCommGrpCat.ofHom ((QuasiIdeal.Simplex.constHom
    (LinearMap.IsQuasiIdeal.mulLeft (Polynomial.X : Polynomial B)) 0).comp
      Polynomial.C).toAddMonoidHom
  s n := AddCommGrpCat.ofHom (nerveShiftHom n)
  s'_comp_ε := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (b : B) => by
    change Polynomial.eval 0 (Polynomial.C b) = b
    simp)
  s₀_comp_δ₁ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => simplex_ext_obj <| funext fun a =>
    by
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)
  s_comp_δ₀ n := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => simplex_ext_obj rfl)
  s_comp_δ n i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p =>
    precomp_nerveShift k p _ _ (δ_succ_fixes i).1 (δ_succ_fixes i).2)
  s_comp_σ n i := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p =>
    precomp_nerveShift k p _ _ (σ_succ_fixes i).1 (σ_succ_fixes i).2)

/-- The object at a vertex of a simplex of a quasi-ideal, as a ring map. -/
def objHom {I : Type u} [AddCommGroup I] [Module B I] {d : I →ₗ[B] B} {hd : d.IsQuasiIdeal}
    {n : ℕ} (a : Fin (n + 1)) : QuasiIdeal.Simplex hd n →+* B where
  toFun s := s.obj a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of the object map at a simplex. -/
@[simp]
theorem objHom_apply {I : Type u} [AddCommGroup I] [Module B I] {d : I →ₗ[B] B}
    {hd : d.IsQuasiIdeal} {n : ℕ} (a : Fin (n + 1)) (s : QuasiIdeal.Simplex hd n) :
    objHom a s = s.obj a :=
  rfl

/-- The comparison map as a map of augmented simplicial groups over `B`. -/
def augmentedComparison : barAugmented k B ⟶ nerveAugmented k B where
  left := Functor.whiskerRight (toDerivedQuotient Polynomial.X k) (addGroup k)
  right := 𝟙 _
  w := by
    refine NatTrans.ext (funext fun x => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => ?_))
    let F : MvPolynomial (Var x.unop.len) (Polynomial B) →+* B :=
      ((Polynomial.evalRingHom 0).comp (objHom 0)).comp (toSimplex Polynomial.X _)
    have h : F = barAug x.unop.len := ringHom_ext_var
      (fun b => by simp [F, toSimplex, barAug, QuasiIdeal.Simplex.constHom]) fun φ => by
        simp [F, toSimplex_var, barAug_var, pathSimplex]
    exact DFunLike.congr_fun h p

/-- The map of chain complexes induced by the comparison map for an element. -/
abbrev chainMap (f : B) :=
  (alternatingFaceMapComplex AddCommGrpCat.{u}).map
    (Functor.whiskerRight (toDerivedQuotient f k) (addGroup k))

/-- The comparison map for the variable of `B[t]` is a quasi-isomorphism. -/
theorem quasiIso_chainMap_X : QuasiIso (chainMap k (Polynomial.X : Polynomial B)) := by
  have h := AlternatingFaceMapComplex.ε.naturality (augmentedComparison k (B := B))
  have h₁ : QuasiIso (AlternatingFaceMapComplex.ε.app (barAugmented k B)) :=
    (barExtraDegeneracy k).homotopyEquiv.quasiIso_hom
  have h₂ : QuasiIso (AlternatingFaceMapComplex.ε.app (nerveAugmented k B)) :=
    (nerveExtraDegeneracy k).homotopyEquiv.quasiIso_hom
  have h₃ : IsIso ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ _).map
      (augmentedComparison k (B := B))) := by
    change IsIso ((ChainComplex.single₀ AddCommGrpCat.{u}).map (𝟙 (AddCommGrpCat.of B)))
    infer_instance
  refine quasiIso_of_comp_right (hφ := h₂) (hφφ' := ?_) _ _
  have h₄ := quasiIso_comp (hφ := h₁) (hφ' := inferInstance) (AlternatingFaceMapComplex.ε.app (barAugmented k B))
    ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ _).map
      (augmentedComparison k (B := B)))
  rw [← h] at h₄
  exact h₄

end KoszulBar
