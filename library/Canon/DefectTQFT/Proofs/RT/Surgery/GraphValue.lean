/-
The surgery invariant of a graph and the renormalised invariant.
-/
import Canon.DGGPR.Proofs.Local.PresentedExpression
import Canon.DefectTQFT.Proofs.RT.Surgery.Data
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# The surgery invariant of a graph and the renormalised invariant

For a modular category every graph in a closed connected manifold has a surgery invariant.  At a
colour of a strand it is the renormalised invariant of the Kirby integral and the categorical
trace, so for graphs with a strand it is unique and invariant under diffeomorphisms of pairs.

## Main results

* `DefectTQFT.RT.exists_isGraphInvariant`: the invariant exists.
* `DefectTQFT.RT.SurgeryData.isRenormalizedValueAt_of_isGraphInvariant`: it is the renormalised
  invariant.
* `DefectTQFT.RT.eq_of_isPairDiffeomorphism_of_mem_strands`: uniqueness with a strand.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Every graph in a closed connected oriented manifold has a surgery invariant. -/
theorem exists_isGraphInvariant (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (T : InManifold C o) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z := by
  classical
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨m, L, Tb, φ, Λ, κ, h⟩ := CGP.exists_isSurgeryPresentation T
  choose Λ' hΛ' using fun col : Fin m → TensorCat.SimpleClass C =>
    Λ.exists_isRecolouring_of_annular κ h.2.1 (fun j => (h.2.2.1 j).1) fun j => (col j).out
  choose G hG using fun col => (Λ' col).exists_isPresentedBy_expression
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  exact ⟨_, ⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD,
    inferInstance, m, L, Tb, φ, Λ, κ,
    fun col => TensorCat.endScalar k (RibbonDiagramB.eval θ (G col)), h,
    fun col => ⟨Λ' col, G col, hΛ' col, hG col, (TensorCat.endScalar_smul_id_eq hu _).symm⟩, rfl⟩

variable (d : SurgeryData k θ) {D : k}

include d in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The square root of the dimension is not zero. -/
theorem SurgeryData.ne_zero (hD : D ^ 2 = TensorCat.premodularDim k θ) : D ≠ 0 := by
  rintro rfl
  exact d.hd0 (by rw [← hD, zero_pow two_ne_zero])

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **At the colour of a strand the surgery invariant is the renormalised invariant.** -/
theorem SurgeryData.isRenormalizedValueAt_of_isGraphInvariant {T : InManifold C o} {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z)
    {e : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (he : e ∈ T.strands) :
    Lyubashenko.IsRenormalizedValueAt k θ d.hF d.Λ d.t D
      (D / TensorCat.gaussSum k θ (-1)) T e.2.2.2 z := by
  obtain ⟨-, hD, -⟩ := id hz
  obtain ⟨_, m, L, Tb, φ, Λ, κ, F, h, hF, rfl⟩ := SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  obtain ⟨r, hr, hcol⟩ := Lyubashenko.exists_ribbon_of_mem_strands h he
  obtain ⟨x, hx⟩ := Lyubashenko.Bichrome.exists_isCutValueAt k d.hθ d.hF d.Λ d.t h.2.1
    (fun a => (h.2.2.1 a).1) hr (d.projective _) ⟨d.hΛ, d.m, d.ε, d.hm, d.hε, d.hΛi⟩ d.ht
  rw [hcol] at hx
  have := Lyubashenko.isTensor d.hC d.h1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have h0 := d.ne_zero hD
  have hm : TensorCat.gaussSum k θ (-1) ≠ 0 := right_ne_zero_of_mul (d.hd ▸ d.hd0)
  have hp : TensorCat.gaussSum k θ 1 ≠ 0 := left_ne_zero_of_mul (d.hd ▸ d.hd0)
  refine ⟨⟨_, _, ⟨d.ε, d.θF, d.hε, d.hθF, d.hdp, d.hdm, hp, hm⟩, hD.trans d.hd.symm, rfl⟩,
    m, L, Tb, φ, Λ, κ, x, h, hx, ?_⟩
  choose Λ' G hrec hpres hev using hF
  rw [d.kirby] at hx
  rw [cutValue_eq_kirbySum d.hθ hu (S := fun a : TensorCat.SimpleClass C => a.out)
    (d := fun a => TensorCat.ribbonScalarDim k θ a.out) d.ht_eq hx
    (fun col => ⟨Λ' col, hrec col, hpres col⟩) hev]
  congr 1
  rw [ReshetikhinTuraev.surgeryFactor, zpow_neg (D / _), ← inv_zpow, inv_div, div_zpow]
  simp only [sub_eq_add_neg, zpow_add₀ h0, zpow_neg]
  field_simp

include d in
/-- **Uniqueness with a strand**, invariant under diffeomorphisms of pairs. -/
theorem eq_of_isPairDiffeomorphism_of_mem_strands {T : InManifold C o}
    (hT : T.strands.Nonempty) {M' : Type u} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    [CompactSpace M'] [ConnectedSpace M'] {o' : Manifold.Orientation (𝓡 3) M'}
    {T' : InManifold C o'} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
    (hf : Lyubashenko.IsPairDiffeomorphism f T T') {z z' : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z)
    (hz' : ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z') : z = z' := by
  obtain ⟨e, he⟩ := hT
  obtain ⟨e', he'⟩ : T'.strands.Nonempty :=
    ⟨_, hf.2.1 ▸ Set.mem_image_of_mem _ he⟩
  exact ((Lyubashenko.renormalized_invariant_proved d.hC d.h1 d.hθ d.hu).2 d.hF d.hm d.hε d.hθF
    d.hΛ d.hΛi d.hdp d.hdm (d.hd ▸ d.hd0) (hz.2.1.trans d.hd.symm) d.ht T
    ⟨e, he, d.projective _⟩).2 M' o' T' f hf _ _ z z'
      (d.isRenormalizedValueAt_of_isGraphInvariant hz he)
      (d.isRenormalizedValueAt_of_isGraphInvariant hz' he')

end DefectTQFT.RT
