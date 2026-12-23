import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsBiForms
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Cycles on a product of two simplices with prescribed restrictions

Let `S` be a commutative dg algebra over a `ℚ`-algebra. Cycles of degree zero in
`(S ⊗ Ω(Δᵐ⁺¹)) ⊗ Ω(Δⁿ⁺¹)` can be prescribed on a horn in one simplex and on the boundary of the
other, as the forms on a horn in one variable have acyclic kernel.

* `DerivedGeometry.exists_cycle_horn_boundary`: a horn in the first simplex.
* `DerivedGeometry.exists_cycle_boundary_horn`: a horn in the second simplex.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

omit S in
/-- A tensor is killed by a finite family of maps when it is by each member. -/
theorem rTensor_pi_eq_zero {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] {ι : Type} [Finite ι] (g : ι → M →ₗ[k] N)
    (z : M ⊗[k] P) (h : ∀ i, LinearMap.rTensor P (g i) z = 0) :
    LinearMap.rTensor P (LinearMap.pi g) z = 0 := by
  classical
  cases nonempty_fintype ι
  have e : LinearMap.pi g = ∑ i, LinearMap.single k (fun _ => N) i ∘ₗ g i := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  rw [e, ← LinearMap.coe_rTensorHom, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.coe_rTensorHom, LinearMap.rTensor_comp_apply, h i, map_zero]

/-- Restriction of the coefficients to the faces of a horn. -/
def hornRestriction {m : ℕ} (v : Fin (m + 2)) :
    ((tensorForms S).obj (op ⦋m + 1⦌)).obj.carrier →ₗ[k]
      ({j // j ≠ v} → ((tensorForms S).obj (op ⦋m⦌)).obj.carrier) :=
  LinearMap.pi fun j => ((tensorForms S).map (SimplexCategory.δ j.1).op).hom.toAlgHom.toLinearMap

variable {S} {m n : ℕ} {v : Fin (m + 2)}

/-- A form on `Δᵐ⁺¹ × Δⁿ` killed by the restriction to a horn restricts to zero on its faces. -/
theorem map_eq_zero_of_rTensor_hornRestriction {z : (biForms S (op ⦋m + 1⦌) (op ⦋n⦌)).obj.carrier}
    (h : LinearMap.rTensor (PolynomialForm k n) (hornRestriction S v)
      (formsCoefficients ((tensorForms S).obj (op ⦋m + 1⦌)) n z) = 0) (j : Fin (m + 2))
    (hj : j ≠ v) :
    ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
      (op ⦋n⦌)).hom.toAlgHom z = 0 := by
  apply (formsCoefficients _ n).injective
  rw [formsCoefficients_tensorFormsHom, map_zero]
  have e := congrArg (LinearMap.rTensor (PolynomialForm k n)
    (LinearMap.proj (R := k) (φ := fun _ : {j // j ≠ v} =>
      ((tensorForms S).obj (op ⦋m⦌)).obj.carrier) ⟨j, hj⟩)) h
  rwa [← LinearMap.rTensor_comp_apply, hornRestriction, LinearMap.proj_pi, map_zero] at e

/-- A form on `Δᵐ⁺¹ × Δⁿ` that restricts to zero on the faces of a horn is killed by the
restriction to it. -/
theorem rTensor_hornRestriction_eq_zero {z : (biForms S (op ⦋m + 1⦌) (op ⦋n⦌)).obj.carrier}
    (h : ∀ j, j ≠ v → ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
      (op ⦋n⦌)).hom.toAlgHom z = 0) :
    LinearMap.rTensor (PolynomialForm k n) (hornRestriction S v)
      (formsCoefficients ((tensorForms S).obj (op ⦋m + 1⦌)) n z) = 0 :=
  rTensor_pi_eq_zero _ _ fun j => by
    rw [← formsCoefficients_tensorFormsHom, h j.1 j.2, map_zero]

variable [Algebra ℚ k]

/-- The forms that vanish on a horn in the first simplex and on the boundary of the second form
an acyclic complex. -/
theorem exists_horn_boundary_primitive {N : ℤ}
    {b : (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.carrier}
    (hb : b ∈ (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.deg (N - 1))
    (hvb : ∀ j, j ≠ v → ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
      (op ⦋n + 1⦌)).hom.toAlgHom b = 0)
    (hlb : ∀ l, ((tensorForms ((tensorForms S).obj (op ⦋m + 1⦌))).map
      (SimplexCategory.δ l).op).hom.toAlgHom b = 0)
    (hdb : (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.d b = 0) :
    ∃ c ∈ (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.deg N,
      (∀ j, j ≠ v → ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
        (op ⦋n + 1⦌)).hom.toAlgHom c = 0) ∧
      (∀ l, ((tensorForms ((tensorForms S).obj (op ⦋m + 1⦌))).map
        (SimplexCategory.δ l).op).hom.toAlgHom c = 0) ∧
        (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.d c = b := by
  let T := (tensorForms S).obj (op ⦋m⦌)
  let T' := (tensorForms S).obj (op ⦋m + 1⦌)
  obtain ⟨y, hfy, hy, e⟩ := PolynomialForm.exists_kernel_boundary_primitive
    (f := hornRestriction S v) (p := CommDGAlgCat.degreeSign T') (dS := T'.obj.d)
    (pT := LinearMap.pi fun j => CommDGAlgCat.degreeSign T ∘ₗ LinearMap.proj j)
    (dT := LinearMap.pi fun j => T.obj.d ∘ₗ LinearMap.proj j)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d T'.obj.d_d
    (fun a => funext fun j => ((tensorForms S).map (SimplexCategory.δ j.1).op).hom.map_d a)
    (fun a => funext fun j =>
      CommDGAlgCat.map_degreeSign ((tensorForms S).map (SimplexCategory.δ j.1).op) a)
    (fun a ha hda => by
      obtain ⟨y, hy, e⟩ := PolynomialForm.exists_horn_kernel_primitive
        (p := CommDGAlgCat.degreeSign S) (dS := S.obj.d)
        CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d v
        (x := formsCoefficients S (m + 1) a)
        (fun j hj => by
          rw [← formsCoefficients_δ]
          exact (congrArg (formsCoefficients S m) (congrFun ha ⟨j, hj⟩)).trans (map_zero _))
        (by rw [← formsCoefficients_d, hda, map_zero])
      obtain ⟨y, rfl⟩ := (formsCoefficients S (m + 1)).surjective y
      refine ⟨y, funext fun j => (formsCoefficients S m).injective ?_, ?_⟩
      · exact (formsCoefficients_δ S j.1 y).trans ((hy j.1 j.2).trans (map_zero _).symm)
      · exact (formsCoefficients S (m + 1)).injective ((formsCoefficients_d S y).trans e.symm))
    (x := formsCoefficients T' (n + 1) b) (rTensor_hornRestriction_eq_zero hvb)
    (fun l => (formsCoefficients_δ T' l b).symm.trans
      ((congrArg (formsCoefficients T' n) (hlb l)).trans (map_zero _)))
    (by rw [← formsCoefficients_d, hdb, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients T' (n + 1)).surjective y
  rw [← formsCoefficients_d] at e
  refine ⟨(decompose (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.deg y N).1,
    (decompose (biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)).obj.deg y N).2, fun j hj => ?_, fun l => ?_,
    ?_⟩
  · rw [CommDGAlgCat.map_decompose, map_eq_zero_of_rTensor_hornRestriction hfy j hj,
      decompose_zero]
    rfl
  · have h : ((tensorForms T').map (SimplexCategory.δ l).op).hom.toAlgHom y = 0 :=
      (formsCoefficients T' n).injective
        ((formsCoefficients_δ T' l y).trans ((hy l).trans (map_zero _).symm))
    rw [CommDGAlgCat.map_decompose, h, decompose_zero]
    rfl
  · rw [CommDGAlgCat.d_decompose, (formsCoefficients T' (n + 1)).injective e,
      decompose_of_mem_same _ hb]

/-- A sphere of cycles in the second simplex that vanish on a horn in the first bounds such a
cycle. -/
theorem exists_cycle_of_vanishing {x : Fin (n + 2) → biCycles S (op ⦋m + 1⦌) (op ⦋n⦌)}
    (hx : IsSphere (A := sndCyclesGroup S (op ⦋m + 1⦌)) x)
    (hvx : ∀ j, j ≠ v → ∀ l, restrictFst (SimplexCategory.δ j).op (op ⦋n⦌) (x l) = 0) :
    ∃ z : biCycles S (op ⦋m + 1⦌) (op ⦋n + 1⦌),
      (∀ j, j ≠ v → restrictFst (SimplexCategory.δ j).op (op ⦋n + 1⦌) z = 0) ∧
        ∀ l, restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ l).op z = x l := by
  let T' := (tensorForms S).obj (op ⦋m + 1⦌)
  obtain ⟨y, hfy, hy⟩ := PolynomialForm.exists_kernel_faces_eq (hornRestriction S v)
    (x := fun l => formsCoefficients T' n (x l).1) (by
      cases n with
      | zero => trivial
      | succ r =>
        intro a b hab
        exact (formsCoefficients_δ T' a _).symm.trans
          ((congrArg (fun z : biCycles S (op ⦋m + 1⦌) (op ⦋r⦌) => formsCoefficients T' r z.1)
            (hx a b hab)).trans (formsCoefficients_δ T' b _)))
    (fun l => rTensor_hornRestriction_eq_zero fun j hj => congrArg Subtype.val (hvx j hj l))
  obtain ⟨w, rfl⟩ := (formsCoefficients T' (n + 1)).surjective y
  let B := biForms S (op ⦋m + 1⦌) (op ⦋n + 1⦌)
  let u := (decompose B.obj.deg w 0).1
  have hu : u ∈ B.obj.deg 0 := (decompose B.obj.deg w 0).2
  have hur : ∀ j, j ≠ v → ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
      (op ⦋n + 1⦌)).hom.toAlgHom u = 0 := fun j hj => by
    rw [CommDGAlgCat.map_decompose, map_eq_zero_of_rTensor_hornRestriction hfy j hj,
      decompose_zero]
    rfl
  have hul : ∀ l, ((tensorForms T').map (SimplexCategory.δ l).op).hom.toAlgHom u = (x l).1 :=
    fun l => by
      have h : ((tensorForms T').map (SimplexCategory.δ l).op).hom.toAlgHom w = (x l).1 :=
        (formsCoefficients T' n).injective ((formsCoefficients_δ T' l w).trans (hy l))
      rw [CommDGAlgCat.map_decompose, h, decompose_of_mem_same _ (x l).2.1]
  obtain ⟨c, hc, hcr, hcl, hdc⟩ := exists_horn_boundary_primitive (v := v) (N := 0)
    (B.obj.d_mem hu)
    (fun j hj => ((_ : B ⟶ _).hom.map_d u).trans
      ((congrArg _ (hur j hj)).trans (map_zero _)))
    (fun l => (((tensorForms T').map (SimplexCategory.δ l).op).hom.map_d u).trans
      ((congrArg _ (hul l)).trans (x l).2.2))
    (B.obj.d_d u)
  refine ⟨⟨u - c, sub_mem hu hc, by rw [map_sub, hdc, sub_self]⟩, fun j hj => Subtype.ext ?_,
    fun l => Subtype.ext ?_⟩
  · show ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
      (op ⦋n + 1⦌)).hom.toAlgHom (u - c) = 0
    rw [map_sub, hur j hj, hcr j hj, sub_zero]
  · show ((tensorForms T').map (SimplexCategory.δ l).op).hom.toAlgHom (u - c) = (x l).1
    rw [map_sub, hul l, hcl l, sub_zero]

/-- Cycles of degree zero can be prescribed on a horn in the first simplex and on the boundary of
the second. -/
theorem exists_cycle_horn_boundary (v : Fin (m + 2))
    {y : Fin (m + 2) → biCycles S (op ⦋m⦌) (op ⦋n + 1⦌)}
    (hy : IsHorn (A := fstCyclesGroup S (op ⦋n + 1⦌)) v y)
    {x : Fin (n + 2) → biCycles S (op ⦋m + 1⦌) (op ⦋n⦌)}
    (hx : IsSphere (A := sndCyclesGroup S (op ⦋m + 1⦌)) x)
    (hxy : ∀ j, j ≠ v → ∀ l, restrictFst (SimplexCategory.δ j).op (op ⦋n⦌) (x l) =
      restrictSnd (op ⦋m⦌) (SimplexCategory.δ l).op (y j)) :
    ∃ z : biCycles S (op ⦋m + 1⦌) (op ⦋n + 1⦌),
      (∀ j, j ≠ v → restrictFst (SimplexCategory.δ j).op (op ⦋n + 1⦌) z = y j) ∧
        ∀ l, restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ l).op z = x l := by
  obtain ⟨z₀, hz₀⟩ := exists_horn_eq hy
  let z₀' : biCycles S (op ⦋m + 1⦌) (op ⦋n + 1⦌) := z₀
  have hr : ∀ j, j ≠ v → restrictFst (SimplexCategory.δ j).op (op ⦋n + 1⦌) z₀' = y j := hz₀
  obtain ⟨z, hzr, hzl⟩ := exists_cycle_of_vanishing (v := v)
    (x := fun l => x l - restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ l).op z₀') (by
      cases n with
      | zero => trivial
      | succ r =>
        intro a b hab
        exact (map_sub (restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ a).op) _ _).trans
          ((congrArg₂ (fun p q : biCycles S (op ⦋m + 1⦌) (op ⦋r⦌) => p - q) (hx a b hab)
            (isSphere_faces (A := sndCyclesGroup S (op ⦋m + 1⦌)) z₀' a b hab)).trans
              (map_sub (restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ b).op) _ _).symm))
    (fun j hj l => by
      refine (map_sub (restrictFst (SimplexCategory.δ j).op (op ⦋n⦌)) (x l) _).trans ?_
      rw [hxy j hj l, ← hr j hj]
      exact sub_eq_zero.2 (restrictFst_restrictSnd _ _ z₀').symm)
  refine ⟨z₀' + z, fun j hj => ?_, fun l => ?_⟩
  · rw [map_add, hzr j hj, add_zero, hr j hj]
  · rw [map_add, hzl l]
    exact add_sub_cancel _ _

/-- Cycles of degree zero can be prescribed on the boundary of the first simplex and on a horn in
the second. -/
theorem exists_cycle_boundary_horn (v : Fin (n + 2))
    {y : Fin (m + 2) → biCycles S (op ⦋m⦌) (op ⦋n + 1⦌)}
    (hy : IsSphere (A := fstCyclesGroup S (op ⦋n + 1⦌)) y)
    {x : Fin (n + 2) → biCycles S (op ⦋m + 1⦌) (op ⦋n⦌)}
    (hx : IsHorn (A := sndCyclesGroup S (op ⦋m + 1⦌)) v x)
    (hxy : ∀ j l, l ≠ v → restrictFst (SimplexCategory.δ j).op (op ⦋n⦌) (x l) =
      restrictSnd (op ⦋m⦌) (SimplexCategory.δ l).op (y j)) :
    ∃ z : biCycles S (op ⦋m + 1⦌) (op ⦋n + 1⦌),
      (∀ j, restrictFst (SimplexCategory.δ j).op (op ⦋n + 1⦌) z = y j) ∧
        ∀ l, l ≠ v → restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ l).op z = x l := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_cycle_horn_boundary (S := S) v
    (y := fun l => biCyclesSwap S (op ⦋m + 1⦌) (op ⦋n⦌) (x l))
    (x := fun j => biCyclesSwap S (op ⦋m⦌) (op ⦋n + 1⦌) (y j)) (by
      cases n with
      | zero => trivial
      | succ r =>
        intro a b hab hb ha
        exact (biCyclesSwap_restrictSnd _ _).symm.trans
          ((congrArg (biCyclesSwap S _ _) (hx a b hab hb ha)).trans
            (biCyclesSwap_restrictSnd _ _))) (by
      cases m with
      | zero => trivial
      | succ r =>
        intro a b hab
        exact (biCyclesSwap_restrictFst _ _ _).symm.trans
          ((congrArg (biCyclesSwap S _ _) (hy a b hab)).trans (biCyclesSwap_restrictFst _ _ _)))
    (fun l hl j => (biCyclesSwap_restrictSnd _ _).symm.trans
      ((congrArg (biCyclesSwap S _ _) (hxy j l hl).symm).trans (biCyclesSwap_restrictFst _ _ _)))
  refine ⟨biCyclesSwap S (op ⦋n + 1⦌) (op ⦋m + 1⦌) z, fun j => ?_, fun l hl => ?_⟩
  · rw [← biCyclesSwap_restrictSnd, hz₂ j, biCyclesSwap_biCyclesSwap]
  · rw [← biCyclesSwap_restrictFst, hz₁ l hl, biCyclesSwap_biCyclesSwap]

end DerivedGeometry
