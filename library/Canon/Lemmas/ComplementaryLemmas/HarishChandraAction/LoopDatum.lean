import Canon.Lemmas.ComplementaryLemmas.LoopDatum.Congruence
import Canon.Lemmas.ComplementaryLemmas.LoopDatum.LeviPart
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.HarishChandraAction

/-!
# The group of arcs in an affine Lie algebra

For a semisimple Lie algebra `g` with a splitting Cartan subalgebra this file describes the group
`G[[t]]`, `G` simply connected, inside the affine Lie algebra `ĝ_κ` of any level: the reductive part
consists of the constant loops, the pro-unipotent radical is `t g[[t]]` with the ideals
`t ^ (n + 1) g[[t]]`, and the weights are the weight lattice.
-/

universe u v

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology Module

noncomputable section

namespace ComplementaryLemmas.LoopDatum

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g] (H : LieSubalgebra k g) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k H g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

variable {κ hκ hκs} in
omit [IsKilling k g] [FiniteDimensional k g] in
/-- Constant loops have no pole. -/
theorem constantLoop_mem_arcs (x : g) : constantLoop κ hκ hκs x ∈ arcs κ hκ hκs 0 :=
  ofLoop_mem_arcs.2 (Sugawara.tmul_mem_congruence _ _ fun m hm =>
    HahnSeries.coeff_single_of_ne (by omega))

variable {κ hκ hκs} in
omit [IsKilling k g] [FiniteDimensional k g] in
/-- The constant loops normalise `t ^ n g[[t]]`. -/
theorem lie_mem_arcs_of_mem_range {n : ℕ} {x y : FormalAffineKacMoody k g κ hκ hκs}
    (hx : x ∈ (constantLoop κ hκ hκs).range) (hy : y ∈ arcs κ hκ hκs n) :
    ⁅x, y⁆ ∈ arcs κ hκ hκs n := by
  obtain ⟨a, ha⟩ := ((constantLoop κ hκ hκs).mem_range x).1 hx
  have := lie_mem_arcs κ hκ hκs (constantLoop_mem_arcs a) hy
  rw [zero_add] at this
  exact ha ▸ this

variable {κ hκ hκs} in
omit [IsKilling k g] [FiniteDimensional k g] in
/-- A constant loop that vanishes at `t = 0` is zero. -/
theorem eq_zero_of_constantLoop_mem_arcs {x : g} (hx : constantLoop κ hκ hκs x ∈ arcs κ hκ hκs 1) :
    x = 0 := by
  have h := KacMoodyModules.evalZero_eq_zero (ofLoop_mem_arcs.1 hx)
  simpa [FormalLoopAlgebra.evalZero] using h

/-- The affine algebra is spanned by the centre and eigenvectors of the Cartan subalgebra whose
weights lie in the weight lattice. -/
theorem ofLoop_mem_iSup_eigenspace (u : formalLoopAlgebra k g) : ofLoop κ hκ hκs u ∈
    ⨆ μ ∈ imageWeights (constantLoop_injective κ hκ hκs) H,
      ⨅ x : H.map (constantLoop κ hκ hκs),
        (ad k (FormalAffineKacMoody k g κ hκ hκs) x).eigenspace (μ x) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | tmul f x =>
    exact range_le_iSup_eigenspace (constantLoop_injective κ hκ hκs) H
      (ofLoop κ hκ hκs ∘ₗ TensorProduct.mk k (LaurentSeries k) g f)
      (fun h _ y => lie_constantLoop κ hκ hκs h y f) ⟨x, rfl⟩

/-- The datum of `G[[t]]`, `G` simply connected, inside the affine Lie algebra. -/
def arcDatum : ProAlgebraicDatum k (FormalAffineKacMoody k g κ hκ hκs) where
  charZero := inferInstance
  nil := arcs κ hκ hκs 1
  levi := (constantLoop κ hκ hκs).range
  disjoint_nil_levi := disjoint_iff_inf_le.2 <| by
    rintro _ ⟨hx, x, rfl⟩
    rw [eq_zero_of_constantLoop_mem_arcs hx]
    exact map_zero (constantLoop κ hκ hκs)
  levi_normalizes _ hx _ hy := lie_mem_arcs_of_mem_range hx hy
  finiteDimensional_levi := Module.Finite.range (constantLoop κ hκ hκs).toLinearMap
  radical_levi_le := radical_range_le (constantLoop_injective κ hκ hκs)
  torus := H.map (constantLoop κ hκ hκs)
  torus_le := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  isLieAbelian_torus := isLieAbelian_map H
  isCartanSubalgebra_torus := isCartanSubalgebra_ofLe (constantLoop_injective κ hκ hκs) H _
  weights := imageWeights (constantLoop_injective κ hκ hκs) H
  exists_basis_weights := exists_basis_imageWeights _ H
  coroot_integral hh t he hf he' hf' := exists_int_of_mem_imageWeights _ H hh t he hf he' hf'
  congruence := arcProfinite κ hκ hκs
  lie_mem_congruence n _ hx _ hy := lie_mem_arcs_of_mem_range hx (mem_arcIdeal.1 hy)
  nilpotent n := ⟨n, lowerCentralSeries_le_arcIdeal κ hκ hκs n⟩
  levi_le := by
    rintro _ ⟨x, rfl⟩
    exact ofLoop_mem_iSup_eigenspace H κ hκ hκs _
  nil_le n := by
    rintro _ ⟨u, -, rfl⟩
    exact Submodule.mem_sup_left (ofLoop_mem_iSup_eigenspace H κ hκ hκs u)

theorem coe_levi_arcDatum : ((arcDatum H κ hκ hκs).levi : Set _) =
    Set.range fun x : g => ofProd (kacMoodyCocycle k g κ hκ hκs) (1 ⊗ₜ x, 0) := rfl

theorem coe_nil_arcDatum : ((arcDatum H κ hκ hκs).nil : Set _) =
    (fun u => ofProd (kacMoodyCocycle k g κ hκ hκs) (u, 0)) '' FormalLoopAlgebra.congruence k g 1 :=
  rfl

theorem coe_torus_arcDatum : ((arcDatum H κ hκ hκs).torus : Set _) =
    (fun x : g => ofProd (kacMoodyCocycle k g κ hκ hκs) (1 ⊗ₜ x, 0)) '' H := rfl

theorem image_ideal_arcDatum (n : ℕ) :
    Subtype.val '' ((arcDatum H κ hκ hκs).congruence.ideal n : Set (arcDatum H κ hκ hκs).nil) =
      (fun u => ofProd (kacMoodyCocycle k g κ hκ hκs) (u, 0)) ''
        FormalLoopAlgebra.congruence k g (n + 1) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_arcIdeal.1 hz
  · rintro z hz
    have hz' : z ∈ arcs κ hκ hκs (n + 1) := hz
    exact ⟨⟨z, arcs_antitone κ hκ hκs (Nat.le_add_left 1 n) hz'⟩, mem_arcIdeal.2 hz', rfl⟩

theorem mem_weights_arcDatum {l : Dual k (arcDatum H κ hκ hκs).torus} :
    l ∈ (arcDatum H κ hκ hκs).weights ↔
      ∀ (α : LieModule.Weight k H g) (h : (arcDatum H κ hκ hκs).torus),
        (h : FormalAffineKacMoody k g κ hκ hκs) = ofProd _ (1 ⊗ₜ (IsKilling.coroot α : g), 0) →
          ∃ n : ℤ, l h = n := by
  refine ⟨fun hl α h hh => ?_, fun hl α => hl α (imageEquiv _ H (IsKilling.coroot α)) rfl⟩
  obtain rfl : h = imageEquiv (constantLoop_injective κ hκ hκs) H (IsKilling.coroot α) :=
    Subtype.ext hh
  exact hl α

end ComplementaryLemmas.LoopDatum
