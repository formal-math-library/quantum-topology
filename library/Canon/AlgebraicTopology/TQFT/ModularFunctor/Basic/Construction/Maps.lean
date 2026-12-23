import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.RingTheory.PicardGroup

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Maps

/-- two circles of a surface through a common point have the same index -/
lemma idx_eq_of_pt {Y : ExtendedSurface} {j j' : Y.boundaryIndex} {t t' : stdPLCircle}
    (h : Y.param j t = Y.param j' t') : j = j' := by
  by_contra hne
  exact Set.disjoint_left.1 (Y.param_disjoint hne) (mem_range_self t) (h ▸ mem_range_self t')

/-- two circles of a surface with the same parametrisation have the same index -/
lemma idx_eq_of_param {Y : ExtendedSurface} {j j' : Y.boundaryIndex}
    (h : ∀ t, Y.param j t = Y.param j' t) : j = j' :=
  idx_eq_of_pt (h (vtx 0))

omit [NeZero n] in
/-- MapsLabels for h, with every circle of Y₂ hit, gives MapsLabels for h.symm -/
lemma mapsLabels_symm {Y₁ Y₂ : LES n}
    {h : Y₁.toExtendedSurface.carrier ≃ₜ Y₂.toExtendedSurface.carrier}
    (hl : MapsLabels n Y₁ Y₂ h) (hs : MapsParam Y₂.toExtendedSurface Y₁.toExtendedSurface h.symm) :
    MapsLabels n Y₂ Y₁ h.symm := by
  intro j
  obtain ⟨i, hi⟩ := hs j
  obtain ⟨j', hj', hlab⟩ := hl i
  refine ⟨i, hi, ?_⟩
  have : j' = j := idx_eq_of_param fun t => by
    rw [← hj', ← hi, Homeomorph.apply_symm_apply]
  rw [← hlab, this]

omit [NeZero n] in
lemma mapsParam_of_mapsLabels {Y₁ Y₂ : LES n}
    {h : Y₁.toExtendedSurface.carrier ≃ₜ Y₂.toExtendedSurface.carrier}
    (hl : MapsLabels n Y₁ Y₂ h) : MapsParam Y₁.toExtendedSurface Y₂.toExtendedSurface h :=
  fun i => (hl i).imp fun _ hj => hj.1

/-- the forward direction of MapMem, when every circle of Y₂ is hit -/
lemma res_mem {Y₁ Y₂ : LES n} (h1 : SurfTop)
    (h : Y₁.toExtendedSurface.carrier ≃ₜ Y₂.toExtendedSurface.carrier)
    (hl : MapsLabels n Y₁ Y₂ h) (hs : MapsParam Y₂.toExtendedSurface Y₁.toExtendedSurface h.symm) :
    ∀ φ ∈ Vsp n Y₁, res (homC h) φ ∈ Vsp n Y₂ := by
  set σ : Y₁.toExtendedSurface.boundaryIndex → Y₂.toExtendedSurface.boundaryIndex :=
    fun i => Classical.choose (hl i) with hσ
  have hσp : ∀ i t, h (Y₁.toExtendedSurface.param i t) = Y₂.toExtendedSurface.param (σ i) t :=
    fun i => (Classical.choose_spec (hl i)).1
  have hσl : ∀ i, Y₂.label (σ i) = Y₁.label i := fun i => (Classical.choose_spec (hl i)).2
  have hinj : Function.Injective σ := by
    intro i i' hii
    have h0 := hσp i (vtx 0)
    rw [hii, ← hσp i' (vtx 0)] at h0
    exact idx_eq_of_pt (h.injective h0)
  have hsurj : Function.Surjective σ := by
    intro j
    obtain ⟨i, hi⟩ := hs j
    refine ⟨i, idx_eq_of_param fun t => ?_⟩
    rw [← hσp, ← hi, Homeomorph.apply_symm_apply]
  have hwt : ∀ g : Y₂.toExtendedSurface.carrier → ZMod n, wt n Y₁ (g ∘ homC h) = wt n Y₂ g := by
    intro g
    refine finprod_eq_of_bijective σ ⟨hinj, hsurj⟩ fun i => ?_
    show chi n (Y₁.label i).2 (g (h (bp Y₁.toExtendedSurface i))) = _
    rw [bp, hσp, ← hσl]; rfl
  have hhol : ∀ i (ρ : Coc (ZMod n) Y₂.toExtendedSurface.carrier),
      hol Y₁.toExtendedSurface i (pull (homC h) ρ) =
      hol Y₂.toExtendedSurface (σ i) ρ := by
    intro i ρ
    have : (homC h).comp (paramC Y₁.toExtendedSurface i) = paramC Y₂.toExtendedSurface (σ i) :=
      ContinuousMap.ext fun t => by
        rw [ContinuousMap.comp_apply, paramC_apply h1, paramC_apply h1]; exact hσp i t
    rw [hol, hol, ← pull_comp, this]
  intro φ hφ
  refine ⟨fun ρ g => ?_, fun ρ j hj => ?_⟩
  · rw [res_apply, res_apply, map_add, pull_cob, hφ.equiv, hwt]
  · obtain ⟨i, rfl⟩ := hsurj j
    rw [res_apply]
    refine hφ.supp _ i ?_
    rw [hhol, ← hσl]; exact hj

end Maps

namespace Maps
theorem mapMem (h1 : SurfTop) (h2 : HomeoBdry) : MapMem n := by
  intro Y₁ Y₂ h hl
  have hs := h2 _ _ h (mapsParam_of_mapsLabels n hl)
  exact ⟨res_mem n h1 h hl hs, res_mem n h1 h.symm (mapsLabels_symm n hl hs)
    (mapsParam_of_mapsLabels n hl)⟩
end Maps

namespace Maps
theorem vspFinite (h3 : BunFinite (ZMod n)) : VspFinite n := by
  intro Y
  have : Finite (Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface)) :=
    (h3 Y.toExtendedSurface).1
  let L : Vsp n Y →ₗ[ℂ]
      (Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface) → ℂ) :=
    (LinearMap.funLeft ℂ ℂ fun x => Quotient.out x).comp (Vsp n Y).subtype
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun φ hφ => ?_)
  apply Subtype.ext
  funext ρ
  set x : Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface) :=
    QuotientAddGroup.mk ρ
  have hx : (QuotientAddGroup.mk (Quotient.out x) : Bun (ZMod n) _ _) = QuotientAddGroup.mk ρ :=
    QuotientAddGroup.out_eq' x
  obtain ⟨g, -, hg⟩ := AddSubgroup.mem_map.1 (QuotientAddGroup.eq.1 hx)
  have hρ : ρ = Quotient.out x + cob g := by rw [hg]; abel
  have h0 : φ.1 (Quotient.out x) = 0 := congrFun hφ x
  rw [hρ, φ.2.equiv, h0, mul_zero]; rfl

end Maps

end DijkgraafWitten
