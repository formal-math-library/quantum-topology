import Canon.DerivedGeometry.DG.Connection
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.SemifreeOperators.Sanity
import Canon.Lemmas.DerivedGeometry.DGExamples.TwoTermModule
import Canon.Lemmas.FurtherTheory.DGExamples.KoszulAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for connections along derivations

* Derivations: over an algebra in degree zero they are those of the algebra; one of `P` extends to
  the Koszul algebra of `f`, where `d ε = f`, when it multiplies `f` by a function, so `x d/dx`
  extends to that of `x` and `d/dx` does not.
* Connections: multiplication by `f`, as a complex, has one along `δ` exactly when `f` divides
  `δ f`; on the functions of the line `d/dx` is one and the zero operator is none.
* Maps of tuples: out of the empty tuple they are the horizontal cycles of degree zero;
  multiplication by `x` is not horizontal, while the product of two functions is, by the Leibniz
  rule; forgetting the connections is faithful and not full.
* Quasi-isomorphisms satisfy two out of three, and the map of a module to zero is one exactly when
  the module has no cohomology.  The complex of an identity maps to zero by one that is no
  isomorphism; the zero map that forgets a position and the zero endomorphism of the functions are
  none.
-/

namespace DerivedGeometry.ConnectionSanity

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

/-! ### Derivations -/

section Derivations

open FurtherTheory FurtherTheory.KoszulAlgebra TrivSqZeroExt

/-- A derivation kills the scalars. -/
theorem derivation_algebraMap {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (δ : DGDerivation R) (c : k) : δ.toLinearMap (algebraMap k R.obj.carrier c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]

variable {k : Type u} [CommRing k] {P : Type u} [CommRing P] [Algebra k P]

/-- The derivations of an algebra in degree zero are those of the algebra. -/
theorem exists_equiv_derivation :
    ∃ e : DGDerivation (CommDGAlgCat.ofAlgebra k P) ≃ Derivation k P P,
      ∀ δ a, e δ a = δ.toLinearMap a :=
  ⟨{  toFun := fun δ => Derivation.mk' δ.toLinearMap fun a b => by
        refine (δ.map_mul a b).trans ?_
        rw [add_comm, smul_eq_mul, smul_eq_mul, mul_comm (δ.toLinearMap a)]
      invFun := fun D =>
        { toLinearMap := D.toLinearMap
          map_mem := fun {n a} ha => by
            rcases eq_or_ne n 0 with rfl | hn
            · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
            · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha, map_zero]
              exact zero_mem _
          map_mul := fun a b => by
            refine (D.leibniz a b).trans ?_
            rw [add_comm, smul_eq_mul, smul_eq_mul, mul_comm b]
            rfl
          map_d := fun _ => map_zero _ }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- The map `a + b ε ↦ D a + (D b + b g) ε` of the dual numbers. -/
def koszulExtension (D : Derivation k P P) (g : P) : DualNumber P →ₗ[k] DualNumber P where
  toFun x := inl (D x.fst) + inr (D x.snd + x.snd * g)
  map_add' x y := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, map_add, add_mul]
      ring
  map_smul' c x := by ext <;> simp

variable (D : Derivation k P P) (f g : P)

@[simp] theorem fst_koszulExtension (x : DualNumber P) :
    (koszulExtension D g x).fst = D x.fst := by simp [koszulExtension]

@[simp] theorem snd_koszulExtension (x : DualNumber P) :
    (koszulExtension D g x).snd = D x.snd + x.snd * g := by simp [koszulExtension]

theorem koszulExtension_mul (x y : DualNumber P) :
    koszulExtension D g (x * y) = koszulExtension D g x * y + x * koszulExtension D g y := by
  ext
  · simp
    ring
  · simp
    ring

theorem koszulExtension_differential (h : D f = g * f) (x : DualNumber P) :
    koszulExtension D g (differential k f x) = differential k f (koszulExtension D g x) := by
  ext
  · simp [h]
    ring
  · simp

/-- A derivation `D` of `P` extends to the Koszul algebra of `f`, where `d ε = f`, by `ε ↦ g ε`
exactly when `D f = g f`. -/
theorem exists_koszulDerivation_iff :
    (∃ δ : DGDerivation (koszulAlgebra k f), (∀ p : P, δ.toLinearMap (inl p : DualNumber P) =
        (inl (D p) : DualNumber P)) ∧ δ.toLinearMap (eps k f) = (inr g : DualNumber P)) ↔
      D f = g * f := by
  constructor
  · rintro ⟨δ, h0, h1⟩
    have h := δ.map_d (eps k f)
    rw [d_eps, h0, h1] at h
    exact congrArg fst (h : (inl (D f) : DualNumber P) = differential k f (inr g))
  · intro h
    refine ⟨⟨koszulExtension D g, fun {n x} hx => ?_, koszulExtension_mul D g,
      koszulExtension_differential D f g h⟩, fun p => ?_, ?_⟩
    · rcases cases_of_mem k hx with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | rfl
      · exact (mem_grading_zero k).2 ((snd_koszulExtension D g _).trans (by rw [h']; simp))
      · exact (mem_grading_one k).2 ((fst_koszulExtension D g _).trans (by rw [h']; simp))
      · exact (map_zero (koszulExtension D g)).symm ▸ zero_mem _
    · exact TrivSqZeroExt.ext ((fst_koszulExtension D g _).trans (by simp))
        ((snd_koszulExtension D g _).trans (by simp))
    · exact TrivSqZeroExt.ext ((fst_koszulExtension D g DualNumber.eps).trans (by simp))
        ((snd_koszulExtension D g DualNumber.eps).trans (by simp))

/-- No derivation of the Koszul algebra of the coordinate `x`, where `d ε = x`, takes the value `1`
on `x`. -/
theorem not_exists_koszulDerivation [Nontrivial k] :
    ¬ ∃ δ : DGDerivation (koszulAlgebra k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)),
      δ.toLinearMap (inl (MvPolynomial.X 0) : DualNumber (MvPolynomial (Fin 1) k)) = 1 := by
  rintro ⟨δ, h1⟩
  have h := δ.map_d (eps k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))
  rw [d_eps, h1] at h
  have h' : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 1) k) =
      MvPolynomial.constantCoeff (_ * MvPolynomial.X (R := k) (0 : Fin 1)) :=
    congrArg (fun z : DualNumber (MvPolynomial (Fin 1) k) => MvPolynomial.constantCoeff z.fst) h
  rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_one] at h'
  exact one_ne_zero h'

end Derivations

/-! ### Connections on a complex with a differential -/

section Modules

open DGExamples

variable {k : Type u} [CommRing k] {P : Type u} [CommRing P] [Algebra k P]

/-- The complex `P → P` given by multiplication with `f` has a connection along `δ` exactly when
`f` divides `δ f`. -/
theorem exists_connection_multiplication_iff (δ : DGDerivation (CommDGAlgCat.ofAlgebra k P))
    (f : P) :
    (∃ M : ConnectionModule δ, M.toSemifree = multiplication k f) ↔ f ∣ δ.toLinearMap f := by
  constructor
  · rintro ⟨⟨N, del, hmem, hsmul, hd⟩, rfl : N = _⟩
    let e : Fin 2 → ULift.{u} (Fin 2) →₀ P := fun i => Finsupp.single ⟨i⟩ 1
    have h1 : (multiplication k f).toDGModule.d (e 1) = (f • e 0 : ULift.{u} (Fin 2) →₀ P) := by
      refine Finsupp.ext fun ⟨i⟩ => ?_
      fin_cases i
      · exact (multiplication_d_zero f (e 1)).trans (by simp [e])
      · exact (multiplication_d_one f (e 1)).trans (by simp [e])
    have h2 : (multiplication k f).toDGModule.d (del (e 1)) =
        δ.toLinearMap f • e 0 + f • (show ULift.{u} (Fin 2) →₀ P from del (e 0)) :=
      (hd (e 1)).symm.trans ((congrArg del h1).trans (hsmul f (e 0)))
    have h3 := (multiplication_d_zero f (del (e 1))).symm.trans
      (congrArg (fun v : ULift.{u} (Fin 2) →₀ P => v ⟨0⟩) h2)
    refine ⟨(show ULift.{u} (Fin 2) →₀ P from del (e 1)) ⟨1⟩ -
      (show ULift.{u} (Fin 2) →₀ P from del (e 0)) ⟨0⟩, ?_⟩
    have h4 : (show ULift.{u} (Fin 2) →₀ P from del (e 1)) ⟨1⟩ * f = δ.toLinearMap f * 1 +
        f * (show ULift.{u} (Fin 2) →₀ P from del (e 0)) ⟨0⟩ :=
      h3.trans (congrArg (fun z : P => δ.toLinearMap f * z + f * _) Finsupp.single_eq_same)
    linear_combination -h4
  · rintro ⟨g, hg⟩
    let T : (ULift.{u} (Fin 2) →₀ P) →+ (ULift.{u} (Fin 2) →₀ P) :=
      Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom +
        (Finsupp.singleAddHom ⟨1⟩).comp ((AddMonoidHom.mulRight g).comp (Finsupp.applyAddHom ⟨1⟩))
    have T0 : ∀ u : ULift.{u} (Fin 2) →₀ P, T u ⟨0⟩ = δ.toLinearMap (u ⟨0⟩) := fun u => by
      simp [T]
    have T1 : ∀ u : ULift.{u} (Fin 2) →₀ P, T u ⟨1⟩ = δ.toLinearMap (u ⟨1⟩) + u ⟨1⟩ * g :=
      fun u => by simp [T]
    refine ⟨⟨multiplication k f, T, ?_, fun r (u : ULift.{u} (Fin 2) →₀ P) => ?_,
      fun (u : ULift.{u} (Fin 2) →₀ P) => ?_⟩, rfl⟩
    · rintro n u hu ⟨i⟩
      fin_cases i
      · exact (T0 u).symm ▸ δ.map_mem (hu ⟨0⟩)
      · refine (T1 u).symm ▸ add_mem (δ.map_mem (hu ⟨1⟩)) ?_
        have h := SetLike.mul_mem_graded (A := (CommDGAlgCat.ofAlgebra k P).obj.deg) (hu ⟨1⟩)
          (CommDGAlgCat.mem_degreeZeroDeg_zero g)
        rwa [add_zero] at h
    · refine Finsupp.ext fun ⟨i⟩ => ?_
      fin_cases i
      · refine (T0 _).trans ((δ.map_mul r _).trans ?_)
        exact congrArg (fun z : P => δ.toLinearMap r * _ + r * z) (T0 u).symm
      · refine (T1 _).trans ?_
        refine Eq.trans ?_ (congrArg (fun z : P => δ.toLinearMap r * _ + r * z) (T1 u).symm)
        refine (congrArg (fun z : P => z + r * u ⟨1⟩ * g) (δ.map_mul r (u ⟨1⟩))).trans ?_
        show (δ.toLinearMap r * u ⟨1⟩ + r * δ.toLinearMap (u ⟨1⟩) + r * u ⟨1⟩ * g : P) =
          δ.toLinearMap r * u ⟨1⟩ + r * (δ.toLinearMap (u ⟨1⟩) + u ⟨1⟩ * g)
        ring
    · refine Finsupp.ext fun ⟨i⟩ => ?_
      fin_cases i
      · refine (T0 _).trans ((congrArg δ.toLinearMap (multiplication_d_zero f u)).trans
          ((δ.map_mul _ _).trans (Eq.trans ?_ (multiplication_d_zero f (T u)).symm)))
        refine Eq.trans ?_ (congrArg (fun z : P => z * f) (T1 u).symm)
        refine (congrArg (fun z : P => δ.toLinearMap (u ⟨1⟩) * f + u ⟨1⟩ * z) hg).trans ?_
        ring
      · refine (T1 _).trans (Eq.trans ?_ (multiplication_d_one f (T u)).symm)
        refine (congrArg (fun z : P => δ.toLinearMap z + z * g) (multiplication_d_one f u)).trans ?_
        rw [map_zero, zero_mul, add_zero]

end Modules

/-! ### The functions on the line -/

section Line

variable (k : Type u) [CommRing k]

/-- `k[x]` in degree zero. -/
noncomputable abbrev line : CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin 1) k)

/-- `d/dx`. -/
noncomputable def ddx : DGDerivation (line k) where
  toLinearMap := (MvPolynomial.pderiv (R := k) (0 : Fin 1)).toLinearMap
  map_mem {n a} ha := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ha, map_zero]
      exact zero_mem _
  map_mul a b := MvPolynomial.pderiv_mul
  map_d _ := map_zero _

/-- The variable. -/
noncomputable abbrev x : (line k).obj.carrier := (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)

/-- The derivative of the variable is `1`: the derivation is not zero. -/
theorem ddx_x : (ddx k).toLinearMap (x k) = 1 := MvPolynomial.pderiv_X_self _

/-- A derivation kills `1`. -/
theorem ddx_one : (ddx k).toLinearMap 1 = 0 := (ddx k).map_one

/-- The algebra with its own connection differentiates the coefficient of the generator. -/
theorem unit_del {R : CommDGAlgCat.{u} k} (δ : DGDerivation R) (c : R.obj.carrier) :
    (ConnectionModule.unit δ).del (Finsupp.single PUnit.unit c) =
      Finsupp.single PUnit.unit (δ.toLinearMap c) :=
  Finsupp.mapRange_single (hf := δ.toLinearMap.map_zero)

/-- The connection of the line is not linear over the functions. -/
theorem unit_del_not_linear [Nontrivial k] :
    ¬ ∀ (c : (line k).obj.carrier), (ConnectionModule.unit (ddx k)).del
        (Finsupp.single PUnit.unit c) =
      Finsupp.mapRange (fun e => c * e) (mul_zero c)
        ((ConnectionModule.unit (ddx k)).del (Finsupp.single PUnit.unit 1)) := by
  intro h
  have h1 := unit_del k (ddx k) (x k)
  have h2 := unit_del k (ddx k) 1
  have h' : (Finsupp.single PUnit.unit ((ddx k).toLinearMap (x k)) :
      PUnit.{u + 1} →₀ (line k).obj.carrier) = Finsupp.mapRange (fun e => x k * e) (mul_zero _)
        (Finsupp.single PUnit.unit ((ddx k).toLinearMap 1)) :=
    h1.symm.trans ((h (x k)).trans (congrArg (Finsupp.mapRange _ (mul_zero _)) h2))
  have h'' := congrArg (fun v : PUnit.{u + 1} →₀ (line k).obj.carrier => v PUnit.unit) h'
  simp only [Finsupp.mapRange_single, Finsupp.single_eq_same] at h''
  exact one_ne_zero (α := MvPolynomial (Fin 1) k)
    ((ddx_x k).symm.trans (h''.trans ((congrArg (x k * ·) (ddx_one k)).trans (mul_zero _))))

/-- The zero operator is not a connection along a derivation that takes the value `1`. -/
theorem del_ne_zero_of_eq_one {R : CommDGAlgCat.{u} k} [Nontrivial R.obj.carrier]
    {δ : DGDerivation R} {a : R.obj.carrier} (ha : δ.toLinearMap a = 1) (M : ConnectionModule δ)
    (i : M.toSemifree.basis) : M.del ≠ 0 := by
  intro h
  let g : M.toSemifree.toDGModule.carrier :=
    (Finsupp.single i 1 : M.toSemifree.basis →₀ R.obj.carrier)
  have h0 : ∀ v, M.del v = 0 := fun v => by rw [h]; rfl
  have key : g = 0 := by
    refine Eq.trans ?_ ((M.del_smul a g).symm.trans (h0 _))
    rw [ha, one_smul, h0 g, smul_zero, add_zero]
  exact one_ne_zero (α := R.obj.carrier) (Finsupp.single_eq_zero.1 key)

/-- The zero operator is not a connection along `d/dx`. -/
theorem del_ne_zero [Nontrivial k] (M : ConnectionModule (ddx k)) (i : M.toSemifree.basis) :
    M.del ≠ 0 :=
  haveI : Nontrivial (line k).obj.carrier := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) k))
  del_ne_zero_of_eq_one k (ddx_x k) M i

/-- No module of a tuple of modules with connection along `d/dx` has the zero operator. -/
theorem tuple_del_ne_zero [Nontrivial k] (X : ConnectionTuples (ddx k)) (a : Fin X.index.card)
    (i : (X.obj a).toSemifree.basis) : (X.obj a).del ≠ 0 :=
  del_ne_zero k (X.obj a) i

/-- The origin of the line, resolved by multiplication with `x`, has no connection along `d/dx`. -/
theorem not_exists_connection_origin [Nontrivial k] :
    ¬ ∃ M : ConnectionModule (ddx k), M.toSemifree = DGExamples.multiplication k (x k) := by
  intro h
  have h1 := (exists_connection_multiplication_iff (ddx k) (x k)).1 h
  rw [ddx_x] at h1
  have h2 := map_dvd (MvPolynomial.constantCoeff (R := k) (σ := Fin 1)) h1
  rw [MvPolynomial.constantCoeff_X, map_one, zero_dvd_iff] at h2
  exact one_ne_zero h2

/-- It has one along `x d/dx`. -/
theorem exists_connection_origin : ∃ (δ : DGDerivation (line k)) (M : ConnectionModule δ),
    δ.toLinearMap (x k) = x k ∧ M.toSemifree = DGExamples.multiplication k (x k) := by
  obtain ⟨e, he⟩ := exists_equiv_derivation (k := k) (P := MvPolynomial (Fin 1) k)
  let δ := e.symm ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • MvPolynomial.pderiv 0)
  have h : δ.toLinearMap (x k) = x k := by
    rw [← he, Equiv.apply_symm_apply]
    simp
  obtain ⟨M, hM⟩ := (exists_connection_multiplication_iff δ (x k)).2 (dvd_of_eq h.symm)
  exact ⟨δ, M, h, hM⟩

/-- A map of one-element tuples commutes with the connections. -/
theorem horizontal_single {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
    (F : (⟨FinPtd.of 1, fun _ => ConnectionModule.unit δ⟩ : ConnectionTuples δ) ⟶
      ⟨FinPtd.of 1, fun _ => ConnectionModule.unit δ⟩)
    (hF : F.1.1.indexHom = 𝟙 _)
    (y : ∀ _ : Fin 1, ((SemifreeModule.unit R.obj).toDGModule).Homog) :
    (ConnectionModule.unit δ).del ((F.1.1.maps (0 : Fin 1)).toFun y) =
      (F.1.1.maps (0 : Fin 1)).toFun fun a => (ConnectionModule.unit δ).derive (y a) := by
  refine (F.2 (0 : Fin 1) y).trans ?_
  have hfib : fibre F.1.1.indexHom (0 : Fin 1) = {(0 : Fin 1)} :=
    (congrArg (fun α => fibre α (0 : Fin 1)) hF).trans
      (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) _)
  refine (Finset.sum_congr hfib fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)
  refine congrArg (F.1.1.maps (0 : Fin 1)).toFun (funext fun a => ?_)
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Function.update_self _ _ _

/-! ### Forgetting the connections -/

variable {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

/-- Forgetting the connections is faithful. -/
theorem forget_map_injective (X Y : ConnectionTuples δ) :
    Function.Injective ((ConnectionTuples.forget δ).map : (X ⟶ Y) → _) :=
  fun _ _ h => Subtype.ext h

/-- The image of a map commutes with the connections by the Leibniz rule. -/
theorem forget_map_horizontal {X Y : ConnectionTuples δ} (F : X ⟶ Y) :
    ConnectionTuples.IsHorizontal ((ConnectionTuples.forget δ).map F) :=
  F.2

/-- Multiplication of a module by a cycle of degree zero, as a map of one-element tuples. -/
noncomputable def scalarEnd (M : SemifreeModule R.obj) (c : R.obj.carrier) (hc : c ∈ R.obj.deg 0)
    (hd : R.obj.d c = 0) :
    (⟨FinPtd.of 1, fun _ => M⟩ : SemifreeOperators R) ⟶ ⟨FinPtd.of 1, fun _ => M⟩ :=
  ⟨⟨𝟙 _, 𝟙 _, fun a => MultilinearMap.ofSemilinear (𝟙 R.obj)
      (fun _ => M.toDGModule) a (ModuleTuple.fibre_id a) M.toDGModule
      (AddMonoidHom.mk' (fun u : M.toDGModule.carrier => c • u) (smul_add c))
      (fun {n u} hu => by
        have h := M.toDGModule.smul_mem hc hu
        rwa [zero_add] at h)
      (fun r u => by
        show c • r • u = r • c • u
        rw [smul_smul, smul_smul]
        refine congrArg (· • u) ?_
        induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => rw [mul_zero, zero_mul]
        | add p q hp hq => rw [mul_add, add_mul, hp, hq]
        | @homogeneous e r =>
          rw [R.property hc r.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul])
      (fun u => by
        show c • M.toDGModule.d u = M.toDGModule.d (c • u)
        rw [M.toDGModule.d_smul u hc, hd, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
          one_smul])⟩, rfl⟩

/-- Multiplication by the variable, on the underlying unit. -/
noncomputable def timesX : (⟨FinPtd.of 1, fun _ => SemifreeModule.unit (line k).obj⟩ :
      SemifreeOperators (line k)) ⟶
      ⟨FinPtd.of 1, fun _ => SemifreeModule.unit (line k).obj⟩ :=
  scalarEnd k (SemifreeModule.unit (line k).obj) (x k) (CommDGAlgCat.mem_degreeZeroDeg_zero (x k))
    rfl

/-- If multiplication by `c` comes from a map with connections then `δ c = 0`. -/
theorem eq_zero_of_forget_scalarEnd {c : R.obj.carrier} (hc : c ∈ R.obj.deg 0)
    (hd : R.obj.d c = 0)
    (F : (⟨FinPtd.of 1, fun _ => ConnectionModule.unit δ⟩ : ConnectionTuples δ) ⟶
      ⟨FinPtd.of 1, fun _ => ConnectionModule.unit δ⟩)
    (hF : (ConnectionTuples.forget δ).map F =
      scalarEnd k (SemifreeModule.unit R.obj) c hc hd) :
    δ.toLinearMap c = 0 := by
  have hF' : F.1 = scalarEnd k (SemifreeModule.unit R.obj) c hc hd := hF
  let g : (SemifreeModule.unit R.obj).toDGModule.carrier :=
    (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ R.obj.carrier)
  let e : Fin 1 → ((SemifreeModule.unit R.obj).toDGModule).Homog := fun _ =>
    ⟨0, g, (SemifreeModule.unit R.obj).single_mem (SetLike.one_mem_graded _) (add_zero _)⟩
  have h := horizontal_single k F (congrArg (fun G => G.1.indexHom) hF') e
  rw [hF'] at h
  replace h : (ConnectionModule.unit δ).del (c • g) = c • (ConnectionModule.unit δ).del g := h
  have h' : δ.toLinearMap c • g = 0 :=
    add_eq_right.1 (((ConnectionModule.unit δ).del_smul c g).symm.trans h)
  have h'' := congrArg (fun v : PUnit.{u + 1} →₀ R.obj.carrier => v PUnit.unit) h'
  exact (mul_one _).symm.trans ((congrArg (δ.toLinearMap c * ·)
    (Finsupp.single_eq_same (a := PUnit.unit) (b := (1 : R.obj.carrier))).symm).trans h'')

/-- Multiplication by the variable comes from no map with connections: forgetting is not full. -/
theorem forget_not_full [Nontrivial k] :
    ¬ ∃ F : (⟨FinPtd.of 1, fun _ => ConnectionModule.unit (ddx k)⟩ :
          ConnectionTuples (ddx k)) ⟶
        ⟨FinPtd.of 1, fun _ => ConnectionModule.unit (ddx k)⟩,
      (ConnectionTuples.forget (ddx k)).map F = timesX k := by
  rintro ⟨F, hF⟩
  exact one_ne_zero (α := MvPolynomial (Fin 1) k)
    ((ddx_x k).symm.trans (eq_zero_of_forget_scalarEnd k _ _ F hF))

/-- A tuple lies over the pointed set of its positions. -/
theorem toNFin_vertex (X : ConnectionTuples δ) :
    (ConnectionTuples.toNFin δ).app (Opposite.op (SimplexCategory.mk 0))
      (ComposableArrows.mk₀ X) =
      NFin.pt.{u + 1} X.index.card :=
  ComposableArrows.ext₀ rfl

/-- Identities are quasi-isomorphisms. -/
theorem id_mem_quasiIsos (X : ConnectionTuples δ) :
    ComposableArrows.mk₁ (𝟙 X) ∈ ConnectionTuples.quasiIsos δ :=
  SemifreeOperatorsSanity.id_mem_quasiIsos k X.toSemifree

/-- The zero map from two units to one that forgets the second. -/
noncomputable def forgetSecond (δ : DGDerivation R) :
    (⟨FinPtd.of 2, fun _ => ConnectionModule.unit δ⟩ : ConnectionTuples δ) ⟶
      ⟨FinPtd.of 1, fun _ => ConnectionModule.unit δ⟩ :=
  ⟨⟨{ algHom := 𝟙 _
      indexHom := fun a : Fin 2 => if a = 0 then some (0 : Fin 1) else none
      maps := fun _ =>
        { toFun := fun _ => 0
          mem' := fun _ => zero_mem _
          congr' := fun _ => rfl
          map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
          map_smul' := fun _ _ _ _ _ => by simp
          d_apply' := fun _ => by simp } }, rfl⟩, fun j y =>
    (map_zero _).trans (Finset.sum_eq_zero fun _ _ => rfl).symm⟩

/-- It lies over the map that forgets the second position. -/
theorem toNFin_forgetSecond :
    (ConnectionTuples.toNFin δ).app (Opposite.op (SimplexCategory.mk 1))
        (ComposableArrows.mk₁ (forgetSecond k δ)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u + 1} 2) (X₁ := FinPtd.of.{u + 1} 1)
        (fun a : Fin 2 => if a = 0 then some 0 else none) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It is no quasi-isomorphism. -/
theorem forgetSecond_not_mem_quasiIsos :
    ComposableArrows.mk₁ (forgetSecond k δ) ∉ ConnectionTuples.quasiIsos δ := by
  intro h'
  obtain ⟨g, hg, -⟩ := (show ModuleTuple.IsQuasiIso (forgetSecond k δ).1.1 from h').1
  have h := congrFun hg (1 : Fin 2)
  simp [CategoryStruct.comp, CategoryStruct.id, forgetSecond] at h

/-! ### Functions on the line -/

/-- A derivation of the functions may take the value `1`, and is then not of square zero. -/
theorem exists_derivation : ∃ δ : DGDerivation (line k),
    δ.toLinearMap (x k) = 1 ∧ δ.toLinearMap (x k * x k) = x k + x k :=
  ⟨ddx k, ddx_x k, by
    refine ((ddx k).map_mul _ _).trans ?_
    rw [ddx_x, one_mul, mul_one]⟩

/-- The tuple of `p` copies of the functions with `d/dx`. -/
noncomputable abbrev copies (p : ℕ) : ConnectionTuples (ddx k) :=
  ⟨FinPtd.of p, fun _ => ConnectionModule.unit (ddx k)⟩

/-- The functions as a semifree module. -/
noncomputable abbrev functions : SemifreeModule (line k).obj :=
  SemifreeModule.unit (line k).obj

/-- The coefficient of the generator. -/
noncomputable def coeff (y : (functions k).toDGModule.Homog) : (line k).obj.carrier :=
  (show PUnit.{u + 1} →₀ (line k).obj.carrier from y.val) PUnit.unit

/-- The functions have no part outside degree zero. -/
theorem coeff_eq_zero {y : (functions k).toDGModule.Homog} (h : y.degree ≠ 0) : coeff k y = 0 :=
  CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (show y.degree - 0 ≠ 0 by simpa using h)
    (y.mem PUnit.unit)

/-- The functions have no differential. -/
theorem functions_d (y : (functions k).toDGModule.carrier) :
    (functions k).toDGModule.d y = 0 := by
  show SemifreeModule.extendD _ _ (y : PUnit.{u + 1} →₀ (line k).obj.carrier) = 0
  induction (y : PUnit.{u + 1} →₀ (line k).obj.carrier) using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => exact (map_add _ y z).trans (by rw [hy, hz, add_zero])
  | single i c =>
    refine (SemifreeModule.extendD_single _ i c).trans ?_
    rw [show (line k).obj.d c = 0 from rfl]
    exact Finsupp.ext fun j => show (Finsupp.single i (0 : (line k).obj.carrier)) j +
      _ * (0 : (line k).obj.carrier) = 0 by simp

/-- `(f_a) ↦ c ∏ f_a`, the product over the inputs times a fixed function. -/
noncomputable def scaled (c : (line k).obj.carrier) {p : ℕ} (S : Finset (Fin p)) :
    MultilinearMap (InducedCategory.Hom.hom (𝟙 (line k) : line k ⟶ line k))
      (fun _ : Fin p => (functions k).toDGModule) S (functions k).toDGModule where
  toFun y := Finsupp.single PUnit.unit (c * ∏ a ∈ S, coeff k (y a))
  mem' y := by
    refine (functions k).single_mem (m := ∑ a ∈ S, (y a).degree) ?_ (add_zero _)
    by_cases h : ∀ a ∈ S, (y a).degree = 0
    · rw [Finset.sum_eq_zero h]
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · push Not at h
      obtain ⟨a, ha, h⟩ := h
      rw [Finset.prod_eq_zero ha (coeff_eq_zero k h), mul_zero]
      exact zero_mem _
  congr' h := congrArg (fun r => Finsupp.single PUnit.unit (c * r))
    (Finset.prod_congr rfl fun a ha => congrArg (coeff k) (h a ha))
  map_add' {a} ha y n u v hu hv := by
    classical
    refine Eq.trans (congrArg (Finsupp.single PUnit.unit) ?_) (Finsupp.single_add _ _ _)
    simp only [DGModule.slot, Function.apply_update (fun _ => coeff k),
      Finset.prod_update_of_mem ha]
    rw [show coeff k ⟨n, u + v, add_mem hu hv⟩ = coeff k ⟨n, u, hu⟩ + coeff k ⟨n, v, hv⟩ from
      Finsupp.add_apply _ _ _, add_mul, mul_add]
  map_smul' {a} ha y e r hr := by
    classical
    have hc : coeff k ((y a).smul r hr) = r * coeff k (y a) := rfl
    simp only [DGModule.slot, Function.apply_update (fun _ => coeff k),
      Finset.prod_update_of_mem ha, hc]
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      refine Eq.trans ?_ (Finsupp.smul_single (R := (line k).obj.carrier)
        (M := (line k).obj.carrier) r PUnit.unit _).symm
      refine congrArg (Finsupp.single PUnit.unit) ?_
      rw [smul_eq_mul, ← Finset.prod_erase_mul S _ ha, Finset.erase_eq]
      ring
    · obtain rfl : r = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he hr
      rw [zero_mul, zero_mul, mul_zero]
      refine (Finsupp.single_zero _).trans (Finsupp.ext fun i => ?_)
      show (0 : (line k).obj.carrier) =
        ((e * before S a fun b => (y b).degree).negOnePow : ℤ) • ((0 : (line k).obj.carrier) * _)
      rw [zero_mul, smul_zero]
  d_apply' y := by
    classical
    refine (functions_d k _).trans (Finset.sum_eq_zero fun a ha => ?_).symm
    have h0 : coeff k (DGModule.slot y a (y a).boundary a) = 0 := by
      simp only [DGModule.slot, Function.update_self]
      exact congrArg (fun v : PUnit.{u + 1} →₀ (line k).obj.carrier => v PUnit.unit)
        (functions_d k (y a).val)
    rw [Finset.prod_eq_zero ha h0, mul_zero]
    refine Finsupp.ext fun i => ?_
    show ((before S a fun b => (y b).degree).negOnePow : ℤ) •
      (Finsupp.single PUnit.unit (0 : (line k).obj.carrier)) i = (0 : (line k).obj.carrier)
    simp
    rfl
/-- The maps of tuples of semifree modules given by `scaled`. -/
noncomputable def scaledHom (c : (line k).obj.carrier) (p : ℕ) :
    (copies k p).toSemifree ⟶ (copies k 1).toSemifree :=
  ⟨⟨𝟙 (line k), fun _ : Fin p => some (0 : Fin 1), fun _ => scaled k c _⟩, rfl⟩

/-- The connection on the functions differentiates the coefficient. -/
theorem coeff_derive (y : (functions k).toDGModule.Homog) :
    coeff k ((ConnectionModule.unit (ddx k)).derive y) = (ddx k).toLinearMap (coeff k y) :=
  rfl

/-- The connection on the value of a product. -/
theorem del_single (c : (line k).obj.carrier) :
    (ConnectionModule.unit (ddx k)).del (Finsupp.single PUnit.unit c) =
      Finsupp.single PUnit.unit ((ddx k).toLinearMap c) :=
  unit_del k (ddx k) c

/-- Every position of the source lies over the one position of the target. -/
theorem fibre_scaledHom (c : (line k).obj.carrier) (p : ℕ) :
    fibre (scaledHom k c p).1.indexHom (0 : Fin 1) = (Finset.univ : Finset (Fin p)) :=
  Finset.eq_univ_iff_forall.2 fun _ => mem_fibre.2 rfl

/-- The value of `scaledHom` is the product of all the inputs times the function. -/
theorem scaledHom_apply (c : (line k).obj.carrier) (p : ℕ) (j : Fin 1)
    (y : Fin p → (functions k).toDGModule.Homog) :
    ((scaledHom k c p).1.maps j).toFun y = Finsupp.single PUnit.unit (c * ∏ a, coeff k (y a)) := by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (fun S : Finset (Fin p) => Finsupp.single PUnit.unit (c * ∏ a ∈ S, coeff k (y a)))
    (fibre_scaledHom k c p)

/-- The zero endomorphism of the functions is horizontal. -/
theorem zero_horizontal : ConnectionTuples.IsHorizontal (scaledHom k 0 1) := by
  have h0 : ∀ j z, ((scaledHom k 0 1).1.maps j).toFun z = 0 := fun j z =>
    (scaledHom_apply k 0 1 j z).trans
      ((congrArg (Finsupp.single PUnit.unit) (zero_mul _)).trans (Finsupp.single_zero _))
  intro j y
  exact ((congrArg _ (h0 j y)).trans (map_zero _)).trans
    (Finset.sum_eq_zero fun a _ => h0 j _).symm

/-- The product of two functions is horizontal, by the Leibniz rule. -/
theorem product_horizontal : ConnectionTuples.IsHorizontal (scaledHom k 1 2) := by
  intro j y
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ((congrArg _ (scaledHom_apply k 1 2 0 y)).trans (del_single k _)).trans ?_
  refine Eq.trans ?_ (Finset.sum_congr (fibre_scaledHom k 1 2) fun _ _ => rfl).symm
  refine Eq.trans ?_ (Fin.sum_univ_two _).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) (scaledHom_apply k 1 2 0 _)
    (scaledHom_apply k 1 2 0 _)).symm
  refine Eq.trans (congrArg (Finsupp.single PUnit.unit) ?_) (Finsupp.single_add _ _ _)
  show (ddx k).toLinearMap (1 * ∏ a : Fin 2, coeff k (y a)) =
    1 * ∏ a : Fin 2, coeff k (Function.update y (0 : Fin 2)
        ((ConnectionModule.unit (ddx k)).derive (y (0 : Fin 2))) a) +
      1 * ∏ a : Fin 2, coeff k (Function.update y (1 : Fin 2)
        ((ConnectionModule.unit (ddx k)).derive (y (1 : Fin 2))) a)
  simp only [Fin.prod_univ_two, one_mul]
  simp [coeff]
  exact (ddx k).map_mul _ _

/-- The product of functions is a map from the pair of the functions to the functions. -/
theorem exists_product : ∃ F : copies k 2 ⟶ copies k 1, ∀ y, (F.1.1.maps (0 : Fin 1)).toFun y =
    Finsupp.single PUnit.unit (coeff k (y (0 : Fin 2)) * coeff k (y (1 : Fin 2))) :=
  ⟨⟨scaledHom k 1 2, product_horizontal k⟩, fun y => (scaledHom_apply k 1 2 0 y).trans
    (congrArg (Finsupp.single PUnit.unit) ((one_mul _).trans (Fin.prod_univ_two _)))⟩

/-- The zero endomorphism, as a map of modules with connection. -/
noncomputable def zeroMap : copies k 1 ⟶ copies k 1 :=
  (⟨scaledHom k 0 1, zero_horizontal k⟩ :
    {F : (copies k 1).toSemifree ⟶ (copies k 1).toSemifree // ConnectionTuples.IsHorizontal F})

/-- The zero endomorphism of the functions, an isomorphism on positions, is no
quasi-isomorphism. -/
theorem zero_not_mem_quasiIsos [Nontrivial k] :
    ComposableArrows.mk₁ (zeroMap k) ∉ ConnectionTuples.quasiIsos (ddx k) := by
  intro h'
  have h := (show ModuleTuple.IsQuasiIso (scaledHom k 0 1).1 from h').2
  have hy : (Finsupp.single PUnit.unit (1 : (line k).obj.carrier) :
      (functions k).toDGModule.carrier) ∈ (functions k).toDGModule.cycles 0 :=
    ⟨(functions k).single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) (add_zero _),
      functions_d k _⟩
  obtain ⟨v, hv, z, -, e⟩ := (h (0 : Fin 1) (0 : Fin 1) rfl 0).1 _ hy
  have e' : (0 : PUnit.{u + 1} →₀ (line k).obj.carrier) =
      Finsupp.single PUnit.unit (0 * _) - Finsupp.single PUnit.unit 1 :=
    (functions_d k z).symm.trans e
  rw [zero_mul, Finsupp.single_zero, zero_sub, eq_comm, neg_eq_zero,
    Finsupp.single_eq_zero] at e'
  exact one_ne_zero (α := MvPolynomial (Fin 1) k) e'

end Line

/-! ### Tuples -/

section Tuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

/-- Every finite list of modules with connections is the list of a tuple. -/
theorem exists_tuple_of_list (δ : DGDerivation R) (n : ℕ) (M : Fin n → ConnectionModule δ) :
    ∃ (X : ConnectionTuples δ) (e : X.index.card = n), ∀ a, X.obj a = M (Fin.cast e a) :=
  ⟨⟨FinPtd.of n, M⟩, rfl, fun _ => rfl⟩

/-- The empty tuple. -/
noncomputable abbrev emptyTuple (δ : DGDerivation R) : ConnectionTuples δ :=
  ⟨FinPtd.of 0, fun a => a.elim0⟩

/-- The maps from the empty tuple to a module are the horizontal cycles of degree zero. -/
theorem exists_hom_of_empty_iff (M : ConnectionModule δ) (v : M.toSemifree.toDGModule.carrier) :
    (∃ F : emptyTuple δ ⟶ ⟨FinPtd.of 1, fun _ => M⟩,
        ∀ y, (F.1.1.maps (0 : Fin 1)).toFun y = v) ↔
      v ∈ M.toSemifree.toDGModule.deg 0 ∧ M.toSemifree.toDGModule.d v = 0 ∧ M.del v = 0 := by
  have hsum : ∀ (S : Finset (Fin 0)) {G : Type u} [AddCommGroup G] (g : Fin 0 → G),
      ∑ a ∈ S, g a = 0 := fun S G _ g => Finset.sum_eq_zero fun a _ => a.elim0
  have hdeg : ∀ (S : Finset (Fin 0)) (g : Fin 0 → ℤ), (v ∈ M.toSemifree.toDGModule.deg
      (∑ a ∈ S, g a)) = (v ∈ M.toSemifree.toDGModule.deg 0) := fun S g =>
    congrArg (fun n => v ∈ M.toSemifree.toDGModule.deg n) (Finset.sum_eq_zero fun a _ => a.elim0)
  constructor
  · rintro ⟨F, hF⟩
    let y : ∀ a, ((emptyTuple δ).toSemifree.toModuleTuple.obj a).Homog := fun a => Fin.elim0 a
    refine ⟨?_, ?_, ?_⟩
    · have h := (F.1.1.maps (0 : Fin 1)).mem' y
      rw [hF] at h
      exact (hdeg _ _).mp h
    · have h := (F.1.1.maps (0 : Fin 1)).d_apply' y
      rw [hF] at h
      exact h.trans (hsum _ _)
    · exact ((congrArg M.del (hF y)).symm.trans (F.2 (0 : Fin 1) y)).trans (hsum _ _)
  · rintro ⟨hv, hd, hdel⟩
    exact ⟨⟨⟨{
      algHom := 𝟙 _
      indexHom := fun a : Fin 0 => a.elim0
      maps := fun _ =>
        { toFun := fun _ => v
          mem' := fun _ => (hdeg _ _).mpr hv
          congr' := fun _ => rfl
          map_add' := fun {a} => Fin.elim0 a
          map_smul' := fun {a} => Fin.elim0 a
          d_apply' := fun _ => hd.trans (hsum _ _).symm } }, rfl⟩,
      fun _ _ => hdel.trans (hsum _ _).symm⟩, fun _ => rfl⟩

end Tuples

/-! ### Quasi-isomorphisms -/

section QuasiIsos

open DGExamples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The differential of `1` vanishes. -/
theorem d_one (A : DGAlgCat.{u} k) : A.d 1 = 0 := by
  simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)

/-- The complex of the identity of `R`, with its constant connection. -/
noncomputable abbrev identityCone (δ : DGDerivation R) : ConnectionModule δ :=
  ConnectionModule.ofConstant δ (twoTerm R.obj (SetLike.one_mem_graded _) (d_one R.obj))
    fun i j => by
      by_cases hi : i.down = 1
      · by_cases hj : j = ⟨0⟩
        · subst hj
          simp [hi]
        · simp [hi, Finsupp.single_eq_of_ne hj]
      · simp [hi]

/-- The zero module. -/
noncomputable abbrev zeroModule (δ : DGDerivation R) : ConnectionModule δ :=
  ConnectionModule.ofConstant δ (SemifreeModule.free R.obj fun i : PEmpty.{u + 1} => i.elim)
    fun i => i.elim

/-- The map from a module to the zero module. -/
noncomputable def toZero {δ : DGDerivation R} (M : ConnectionModule δ) :
    (⟨FinPtd.of 1, fun _ => M⟩ : ConnectionTuples δ) ⟶ ⟨FinPtd.of 1, fun _ => zeroModule δ⟩ :=
  ⟨⟨{ algHom := 𝟙 _
      indexHom := 𝟙 _
      maps := fun _ =>
        { toFun := fun _ => 0
          mem' := fun _ => zero_mem _
          congr' := fun _ => rfl
          map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
          map_smul' := fun _ _ _ _ _ => by simp
          d_apply' := fun _ => by simp } }, rfl⟩, fun _ _ =>
    (map_zero _).trans (Finset.sum_eq_zero fun _ _ => rfl).symm⟩

theorem twist_twist (A : DGAlgCat.{u} k) (a : A.carrier) :
    Twist.twist A (Twist.twist A a) = a := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous m a =>
    rw [Twist.twist_apply a.2, map_zsmul, Twist.twist_apply a.2, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- The complex of the identity has no homology. -/
theorem identityCone_cycles_le (δ : DGDerivation R) (n : ℤ) :
    (identityCone δ).toSemifree.toDGModule.cycles n ≤
      (identityCone δ).toSemifree.toDGModule.boundaries n := by
  rintro (v : ULift.{u} (Fin 2) →₀ R.obj.carrier) ⟨hv, hd⟩
  have h0 := (twoTerm_d_zero R.obj (SetLike.one_mem_graded _) (d_one R.obj) v).symm.trans
    (congrArg (fun z : ULift.{u} (Fin 2) →₀ R.obj.carrier => z ⟨0⟩) hd)
  replace h0 : R.obj.d (v ⟨0⟩) + Twist.twist R.obj (v ⟨1⟩) * 1 = 0 := h0
  rw [mul_one] at h0
  refine ⟨(Finsupp.single ⟨1⟩ (Twist.twist R.obj (v ⟨0⟩)) : ULift.{u} (Fin 2) →₀ R.obj.carrier),
    (identityCone δ).toSemifree.single_mem (Twist.twist_mem (hv ⟨0⟩)) ?_,
    Finsupp.ext fun ⟨i⟩ => ?_⟩
  · show n - ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = n + 1
    simp
  · fin_cases i
    · refine (twoTerm_d_zero R.obj (SetLike.one_mem_graded _) (d_one R.obj) _).trans ?_
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp), map_zero, zero_add, mul_one]
      exact twist_twist R.obj _
    · refine (twoTerm_d_one R.obj (SetLike.one_mem_graded _) (d_one R.obj) _).trans ?_
      rw [Finsupp.single_eq_same, Twist.d_twist, eq_neg_of_add_eq_zero_left h0, map_neg, neg_neg]
      exact twist_twist R.obj _

/-- There are quasi-isomorphisms that are no isomorphisms: the complex of the identity of a
nonzero algebra is not zero, but has no homology. -/
theorem exists_quasiIso_not_isIso (δ : DGDerivation R) [Nontrivial R.obj.carrier] :
    ∃ (X Y : ConnectionTuples δ) (F : X ⟶ Y),
      ComposableArrows.mk₁ F ∈ ConnectionTuples.quasiIsos δ ∧ ¬ IsIso F := by
  refine ⟨_, _, toZero (identityCone δ), ⟨(inferInstance : IsIso (𝟙 (FinPtd.of.{u} 1))),
    fun a j _ n => ⟨fun y _ => ⟨0, zero_mem _, ?_⟩, fun v hv _ =>
      identityCone_cycles_le δ n hv⟩⟩, fun h => ?_⟩
  · have hy : y = 0 := Finsupp.ext fun i : PEmpty.{u + 1} => i.elim
    rw [hy, sub_zero]
    exact zero_mem _
  · let e : ∀ _ : Fin 1, ((identityCone δ).toSemifree.toDGModule).Homog := fun _ =>
      (identityCone δ).toSemifree.gen ⟨0⟩
    let z : ∀ _ : Fin 1, ((identityCone δ).toSemifree.toDGModule).Homog := fun _ =>
      ⟨(identityCone δ).toSemifree.degree ⟨0⟩, 0, zero_mem _⟩
    have h1 := IsIso.hom_inv_id (toZero (identityCone δ))
    have h2 : ∀ y : ∀ _ : Fin 1, ((identityCone δ).toSemifree.toDGModule).Homog,
        ((toZero (identityCone δ) ≫ inv (toZero (identityCone δ))).1.1.maps (0 : Fin 1)).toFun y =
          (y 0).val := fun y => by rw [h1]; rfl
    have h3 : (Finsupp.single ⟨0⟩ 1 : ULift.{u} (Fin 2) →₀ R.obj.carrier) = 0 :=
      (h2 e).symm.trans (h2 z)
    exact one_ne_zero (Finsupp.single_eq_zero.1 h3)

/-- The map to the zero module is a quasi-isomorphism exactly when the module has no cohomology. -/
theorem toZero_mem_quasiIsos_iff {δ : DGDerivation R} (M : ConnectionModule δ) :
    ComposableArrows.mk₁ (toZero M) ∈ ConnectionTuples.quasiIsos δ ↔
      ∀ n, M.toSemifree.toDGModule.cycles n ≤ M.toSemifree.toDGModule.boundaries n := by
  refine ⟨fun h n v hv => (h.2 (0 : Fin 1) (0 : Fin 1) rfl n).2 v hv (zero_mem _), fun h =>
    ⟨(inferInstance : IsIso (𝟙 (FinPtd.of.{u} 1))), fun a j _ n =>
      ⟨fun y _ => ⟨0, zero_mem _, ?_⟩, fun v hv _ => h n hv⟩⟩⟩
  have hy : y = 0 := Finsupp.ext fun i : PEmpty.{u + 1} => i.elim
  rw [hy, sub_zero]
  exact zero_mem _

/-- Quasi-isomorphisms satisfy two out of three. -/
theorem quasiIsos_twoOutOfThree {δ : DGDerivation R} {X Y Z : ConnectionTuples δ} (F : X ⟶ Y)
    (G : Y ⟶ Z) :
    (ComposableArrows.mk₁ F ∈ ConnectionTuples.quasiIsos δ →
      ComposableArrows.mk₁ G ∈ ConnectionTuples.quasiIsos δ →
        ComposableArrows.mk₁ (F ≫ G) ∈ ConnectionTuples.quasiIsos δ) ∧
    (ComposableArrows.mk₁ F ∈ ConnectionTuples.quasiIsos δ →
      ComposableArrows.mk₁ (F ≫ G) ∈ ConnectionTuples.quasiIsos δ →
        ComposableArrows.mk₁ G ∈ ConnectionTuples.quasiIsos δ) ∧
    (ComposableArrows.mk₁ G ∈ ConnectionTuples.quasiIsos δ →
      ComposableArrows.mk₁ (F ≫ G) ∈ ConnectionTuples.quasiIsos δ →
        ComposableArrows.mk₁ F ∈ ConnectionTuples.quasiIsos δ) :=
  SemifreeOperatorsSanity.quasiIsos_twoOutOfThree ((ConnectionTuples.forget δ).map F)
    ((ConnectionTuples.forget δ).map G)

end QuasiIsos

end DerivedGeometry.ConnectionSanity
