/-
Invariance and additivity of the homology of morphisms of type D structures.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurvePairing.MorphismComplex
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# The pairing is an invariant

The dimension of the homology of the morphisms between two type D structures only depends on their
homotopy types, and is additive over block diagonal structures.

## Main statements

* `BorderedFloer.CurvePairing.finrank_morphismHomology_eq`: homotopy invariance in both structures.
* `BorderedFloer.CurvePairing.finrank_morphismHomology_blocks`: additivity over blocks.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification LinearMap

section homology

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {d : V →ₗ[K] V} {d' : W →ₗ[K] W}

/-- A map of complexes on homology. -/
def homologyMap (F : V →ₗ[K] W) (hF : ∀ v, F (d v) = d' (F v)) : homology d →ₗ[K] homology d' :=
  Submodule.mapQ _ _
    (F.restrict fun v hv => by rw [mem_ker, ← hF, mem_ker.1 hv, map_zero])
    (by
      rintro ⟨v, hv⟩ ⟨u, hu⟩
      exact ⟨F u, by rw [← hF, hu]; rfl⟩)

/-- A map of complexes on the class of a cycle. -/
theorem homologyMap_mk (F : V →ₗ[K] W) (hF : ∀ v, F (d v) = d' (F v)) (v : ker d) :
    homologyMap F hF (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨F v.1, by rw [mem_ker, ← hF, mem_ker.1 v.2, map_zero]⟩ :=
  rfl

/-- Complexes with maps that are inverse up to homotopy have homology of one dimension. -/
theorem finrank_homology_eq_of_homotopy (F : V →ₗ[K] W) (G : W →ₗ[K] V)
    (hF : ∀ v, F (d v) = d' (F v)) (hG : ∀ w, G (d' w) = d (G w)) (s : V →ₗ[K] V)
    (hGF : ∀ v, G (F v) = v + (d (s v) + s (d v))) (t : W →ₗ[K] W)
    (hFG : ∀ w, F (G w) = w + (d' (t w) + t (d' w))) :
    Module.finrank K (homology d) = Module.finrank K (homology d') := by
  refine (LinearEquiv.ofLinearMap (homologyMap F hF) (homologyMap G hG) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    refine (Submodule.Quotient.eq _).2 ⟨t w.1, ?_⟩
    show d' (t w.1) = F (G w.1) - w.1
    rw [hFG, mem_ker.1 w.2, map_zero, add_zero, add_sub_cancel_left]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    refine (Submodule.Quotient.eq _).2 ⟨s v.1, ?_⟩
    show d (s v.1) = G (F v.1) - v.1
    rw [hGF, mem_ker.1 v.2, map_zero, add_zero, add_sub_cancel_left]

/-- The homology of a product of complexes is the product of the homologies. -/
theorem finrank_homology_pi {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] (e : V ≃ₗ[K] ∀ i, U i)
    (D : ∀ i, U i →ₗ[K] U i) (h : ∀ v i, e (d v) i = D i (e v i)) :
    Module.finrank K (homology d) = ∑ i, Module.finrank K (homology (D i)) := by
  classical
  let dP : (∀ i, U i) →ₗ[K] ∀ i, U i := LinearMap.pi fun i => (D i).comp (LinearMap.proj i)
  rw [finrank_homology_congr e d dP fun v => funext fun i => h v i,
    ← Module.finrank_pi_fintype K (M := fun i => homology (D i))]
  let f : ker dP →ₗ[K] ∀ i, homology (D i) := LinearMap.pi fun i =>
    (Submodule.mkQ _).comp ((LinearMap.proj i).comp (ker dP).subtype |>.codRestrict (ker (D i))
      fun v => mem_ker.2 (congrFun (mem_ker.1 v.2) i))
  have hsurj : Function.Surjective f := fun u => by
    choose v hv using fun i => Submodule.Quotient.mk_surjective _ (u i)
    exact ⟨⟨fun i => (v i).1, mem_ker.2 (funext fun i => mem_ker.1 (v i).2)⟩, funext hv⟩
  refine LinearEquiv.finrank_eq ((Submodule.quotEquivOfEq _ _ ?_).trans
    (f.quotKerEquivOfSurjective hsurj))
  ext v
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨u, hu⟩
    exact mem_ker.2 (funext fun i => (Submodule.Quotient.mk_eq_zero _).2 ⟨u i, congrFun hu i⟩)
  · choose u hu using fun i =>
      (Submodule.Quotient.mk_eq_zero ((range (D i)).submoduleOf (ker (D i)))).1
        (congrFun (mem_ker.1 hv) i)
    exact ⟨u, funext hu⟩

end homology

section invariance

variable {G G₂ G' : Type*} [Fintype G] [DecidableEq G] [Fintype G₂] [DecidableEq G₂]
  [Fintype G'] [DecidableEq G'] {N : TypeD G} {N₂ : TypeD G₂}

/-- Composition with a morphism in front. -/
def precomp (N' : TypeD G') {g : Matrix G₂ G TorusAlgebra} (hg : N₂.IsCompatible N g) :
    morphisms N N' →ₗ[ZMod 2] morphisms N₂ N' where
  toFun f := ⟨g * f.1, isCompatible_mul hg f.2⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

/-- Composition with a morphism behind. -/
def postcomp (N' : TypeD G') {g : Matrix G G₂ TorusAlgebra} (hg : N.IsCompatible N₂ g) :
    morphisms N' N →ₗ[ZMod 2] morphisms N' N₂ where
  toFun f := ⟨f.1 * g, isCompatible_mul f.2 hg⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

/-- Composition in front with a chain map is a map of complexes. -/
theorem precomp_morphismDiff (N' : TypeD G') {g : Matrix G₂ G TorusAlgebra}
    (hg : N₂.IsCompatible N g) (hd : N₂.δ * g + g * N.δ = 0) (f : morphisms N N') :
    precomp N' hg (morphismDiff N N' f) = morphismDiff N₂ N' (precomp N' hg f) := by
  refine Subtype.ext ?_
  show g * (N.δ * f.1 + f.1 * N'.δ) = N₂.δ * (g * f.1) + g * f.1 * N'.δ
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← CurveExistence.eq_of_add_eq_zero hd,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Composition behind with a chain map is a map of complexes. -/
theorem postcomp_morphismDiff (N' : TypeD G') {g : Matrix G G₂ TorusAlgebra}
    (hg : N.IsCompatible N₂ g) (hd : N.δ * g + g * N₂.δ = 0) (f : morphisms N' N) :
    postcomp N' hg (morphismDiff N' N f) = morphismDiff N' N₂ (postcomp N' hg f) := by
  refine Subtype.ext ?_
  show (N'.δ * f.1 + f.1 * N.δ) * g = N'.δ * (f.1 * g) + f.1 * g * N₂.δ
  rw [Matrix.add_mul, Matrix.mul_assoc f.1 N.δ, CurveExistence.eq_of_add_eq_zero hd,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- The homology of morphisms does not see a homotopy equivalence of the first structure. -/
theorem finrank_morphismHomology_congr_left (h : N.IsHomotopyEquivalent N₂) (N' : TypeD G') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      Module.finrank (ZMod 2) (homology (morphismDiff N₂ N')) := by
  obtain ⟨f, g, s, t, hf, hg, hs, ht, hdf, hdg, hfg, hgf⟩ := h
  refine finrank_homology_eq_of_homotopy (precomp N' hg) (precomp N' hf)
    (precomp_morphismDiff N' hg hdg) (precomp_morphismDiff N' hf hdf) (precomp N' hs) ?_
    (precomp N' ht) ?_
  · intro u
    refine Subtype.ext ?_
    show f * (g * u.1) = u.1 + (N.δ * (s * u.1) + s * u.1 * N'.δ +
      s * (N.δ * u.1 + u.1 * N'.δ))
    rw [← Matrix.mul_assoc, hfg, Matrix.add_mul, Matrix.add_mul,
      CurveExistence.idMatrix_mul u.2, Matrix.mul_add, Matrix.mul_assoc N.δ, Matrix.mul_assoc s,
      Matrix.mul_assoc s]
    have h2 := CurveExistence.add_self (s * (u.1 * N'.δ))
    linear_combination (norm := abel) -h2
  · intro u
    refine Subtype.ext ?_
    show g * (f * u.1) = u.1 + (N₂.δ * (t * u.1) + t * u.1 * N'.δ +
      t * (N₂.δ * u.1 + u.1 * N'.δ))
    rw [← Matrix.mul_assoc, hgf, Matrix.add_mul, Matrix.add_mul,
      CurveExistence.idMatrix_mul u.2, Matrix.mul_add, Matrix.mul_assoc N₂.δ, Matrix.mul_assoc t,
      Matrix.mul_assoc t]
    have h2 := CurveExistence.add_self (t * (u.1 * N'.δ))
    linear_combination (norm := abel) -h2

/-- The homology of morphisms does not see a homotopy equivalence of the second structure. -/
theorem finrank_morphismHomology_congr_right (h : N.IsHomotopyEquivalent N₂) (N' : TypeD G') :
    Module.finrank (ZMod 2) (homology (morphismDiff N' N)) =
      Module.finrank (ZMod 2) (homology (morphismDiff N' N₂)) := by
  obtain ⟨f, g, s, t, hf, hg, hs, ht, hdf, hdg, hfg, hgf⟩ := h
  refine finrank_homology_eq_of_homotopy (postcomp N' hf) (postcomp N' hg)
    (postcomp_morphismDiff N' hf hdf) (postcomp_morphismDiff N' hg hdg) (postcomp N' hs) ?_
    (postcomp N' ht) ?_
  · intro u
    refine Subtype.ext ?_
    show u.1 * f * g = u.1 + (N'.δ * (u.1 * s) + u.1 * s * N.δ +
      (N'.δ * u.1 + u.1 * N.δ) * s)
    rw [Matrix.mul_assoc u.1, hfg, Matrix.mul_add, Matrix.mul_add,
      CurveExistence.mul_idMatrix u.2, Matrix.add_mul, Matrix.mul_assoc N'.δ,
      Matrix.mul_assoc u.1, Matrix.mul_assoc u.1]
    have h2 := CurveExistence.add_self (N'.δ * (u.1 * s))
    linear_combination (norm := abel) -h2
  · intro u
    refine Subtype.ext ?_
    show u.1 * g * f = u.1 + (N'.δ * (u.1 * t) + u.1 * t * N₂.δ +
      (N'.δ * u.1 + u.1 * N₂.δ) * t)
    rw [Matrix.mul_assoc u.1, hgf, Matrix.mul_add, Matrix.mul_add,
      CurveExistence.mul_idMatrix u.2, Matrix.add_mul, Matrix.mul_assoc N'.δ,
      Matrix.mul_assoc u.1, Matrix.mul_assoc u.1]
    have h2 := CurveExistence.add_self (N'.δ * (u.1 * t))
    linear_combination (norm := abel) -h2

/-- The dimension of the homology of morphisms depends only on the homotopy types. -/
theorem finrank_morphismHomology_eq {G₂' : Type*} [Fintype G₂'] [DecidableEq G₂'] {N' : TypeD G'}
    {N₂' : TypeD G₂'} (h : N.IsHomotopyEquivalent N₂) (h' : N'.IsHomotopyEquivalent N₂') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      Module.finrank (ZMod 2) (homology (morphismDiff N₂ N₂')) :=
  (finrank_morphismHomology_congr_left h N').trans (finrank_morphismHomology_congr_right h' N₂)

end invariance

section blocks

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {Γ : ι → Type*} [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)]
  {Γ' : ι' → Type*} [∀ j, Fintype (Γ' j)] [∀ j, DecidableEq (Γ' j)]
  (N : TypeD ((i : ι) × Γ i)) (M : ∀ i, TypeD (Γ i))
  (N' : TypeD ((j : ι') × Γ' j)) (M' : ∀ j, TypeD (Γ' j))
  (hidem : ∀ x, N.idem x = (M x.1).idem x.2) (hidem' : ∀ x, N'.idem x = (M' x.1).idem x.2)

/-- A morphism of block diagonal structures as the morphisms of the pairs of blocks. -/
def blockMorphisms : morphisms N N' ≃ₗ[ZMod 2] ∀ p : ι × ι', morphisms (M p.1) (M' p.2) where
  toFun f p := ⟨fun x y => f.1 ⟨p.1, x⟩ ⟨p.2, y⟩, fun x y => by
    rw [← hidem ⟨p.1, x⟩, ← hidem' ⟨p.2, y⟩]
    exact f.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun x y => (u (x.1, y.1)).1 x.2 y.2, fun x y => by
    rw [hidem, hidem']
    exact (u (x.1, y.1)).2 _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homology of morphisms of block diagonal structures is that of the pairs of blocks. -/
theorem finrank_morphismHomology_blocks
    (hidem : ∀ x, N.idem x = (M x.1).idem x.2) (hidem' : ∀ x, N'.idem x = (M' x.1).idem x.2)
    (hδ : N.δ = Matrix.blockDiagonal' fun i => (M i).δ)
    (hδ' : N'.δ = Matrix.blockDiagonal' fun j => (M' j).δ) :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      ∑ p : ι × ι', Module.finrank (ZMod 2) (homology (morphismDiff (M p.1) (M' p.2))) := by
  refine finrank_homology_pi (blockMorphisms N M N' M' hidem hidem') _ fun f p => ?_
  refine Subtype.ext (Matrix.ext fun x y => ?_)
  show (N.δ * f.1 + f.1 * N'.δ) ⟨p.1, x⟩ ⟨p.2, y⟩ =
    ∑ a, (M p.1).δ x a * f.1 ⟨p.1, a⟩ ⟨p.2, y⟩ + ∑ b, f.1 ⟨p.1, x⟩ ⟨p.2, b⟩ * (M' p.2).δ b y
  simp only [Matrix.add_apply, Matrix.mul_apply, hδ, hδ', Fintype.sum_sigma]
  congr 1
  · rw [Finset.sum_eq_single p.1 (fun i _ hi => by
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi.symm]) (by simp)]
    simp [Matrix.blockDiagonal'_apply_eq]
  · rw [Finset.sum_eq_single p.2 (fun j _ hj => by
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]) (by simp)]
    simp [Matrix.blockDiagonal'_apply_eq]

end blocks

end BorderedFloer.CurvePairing
