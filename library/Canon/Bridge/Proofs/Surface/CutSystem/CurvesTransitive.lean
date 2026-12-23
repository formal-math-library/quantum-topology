/-
Any two systems of cut curves of closed orientable surfaces of one genus correspond.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothingDisjoint
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Surface.CutSystem.Action.Proofs.Transitive

/-!
# Transitivity on systems of cut curves

On closed orientable surfaces of one genus, any `n` disjoint simple closed curves with connected
complement are carried, curve by curve, onto any other `n` such curves by a homeomorphism.  The
curves are first made smooth by isotopies on the smooth model, where twists exchange them.

## Main results

* `Surface.exists_homeomorph_image_eq_of_isConnected_compl`: on a smooth closed oriented surface.
* `Surface.IsOfType.exists_homeomorph_image_eq_of_cutCurves`: on topological surfaces.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- On a smooth compact oriented surface two numbered families of disjoint simple closed curves
with connected complements are carried onto one another, curve by curve, by a homeomorphism. -/
theorem exists_homeomorph_image_eq_of_isConnected_compl {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) {n : ℕ} {a b : Fin n → Set S}
    (ha : ∀ i, IsSimpleClosedCurve (a i)) (had : Pairwise (Disjoint on a))
    (hac : IsConnected (⋃ i, a i)ᶜ) (hb : ∀ i, IsSimpleClosedCurve (b i))
    (hbd : Pairwise (Disjoint on b)) (hbc : IsConnected (⋃ i, b i)ᶜ) :
    ∃ h : S ≃ₜ S, ∀ i, h '' a i = b i := by
  obtain ⟨F, x, -, hx⟩ := exists_homeomorph_forall_image_eq_range ha had
  obtain ⟨G, y, -, hy⟩ := exists_homeomorph_forall_image_eq_range hb hbd
  have hcut : ∀ (c : Fin n → Set S) (E : S ≃ₜ S) (z : Fin n → Canon.SimpleClosedCurve (𝓡 2) S),
      (∀ i, E '' c i = (z i).range) → Pairwise (Disjoint on c) → IsConnected (⋃ i, c i)ᶜ →
        Canon.IsCutSystem z := fun c E z hz hd hc => by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (z i).range (z j).range
      rw [← hz i, ← hz j]
      exact (disjoint_image_iff E.injective).2 (hd hij)
    · rw [← iUnion_congr hz, ← image_iUnion, ← E.image_compl]
      exact hc.image _ E.continuous.continuousOn
  obtain ⟨T, hT, hTx⟩ := Canon.exists_isTwistGenerated_image_eq o.toOther
    (hcut b G y hy hbd hbc) (hcut a F x hx had hac)
  obtain ⟨f, rfl, -⟩ := CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  refine ⟨(F.trans f.toHomeomorph).trans G.symm, fun i => ?_⟩
  rw [show ⇑((F.trans f.toHomeomorph).trans G.symm) = ⇑G.symm ∘ ⇑f ∘ ⇑F from rfl,
    image_comp, image_comp, hx i, hTx i, ← hy i, ← image_comp, Homeomorph.symm_comp_self,
    image_id]

/-- On closed orientable surfaces of one genus, `n` disjoint simple closed curves with connected
complement are carried, curve by curve, onto any other `n` such curves by a homeomorphism. -/
theorem IsOfType.exists_homeomorph_image_eq_of_cutCurves {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g n : ℕ} (hX : IsOfType X g 0 0) (hY : IsOfType Y g 0 0)
    {a : Fin n → Set X} {b : Fin n → Set Y} (ha : ∀ i, IsSimpleClosedCurve (a i))
    (had : Pairwise (Disjoint on a)) (hac : IsConnected (⋃ i, a i)ᶜ)
    (hb : ∀ i, IsSimpleClosedCurve (b i)) (hbd : Pairwise (Disjoint on b))
    (hbc : IsConnected (⋃ i, b i)ᶜ) :
    ∃ h : X ≃ₜ Y, ∀ i, h '' a i = b i := by
  obtain ⟨d⟩ := hX.nonempty_homeomorph_standardCollar
  obtain ⟨e⟩ := hY.nonempty_homeomorph_standardCollar
  let M := Canon.StandardCollar.surface g
  have hca : IsConnected (⋃ i, d.symm '' a i)ᶜ := by
    rw [← image_iUnion, ← d.symm.image_compl]
    exact hac.image _ d.symm.continuous.continuousOn
  have hcb : IsConnected (⋃ i, e.symm '' b i)ᶜ := by
    rw [← image_iUnion, ← e.symm.image_compl]
    exact hbc.image _ e.symm.continuous.continuousOn
  obtain ⟨h, hh⟩ := exists_homeomorph_image_eq_of_isConnected_compl
    (Manifold.Orientation.ofOther M.orientation)
    (fun i => (ha i).image d.symm.isEmbedding)
    (fun i j hij => (disjoint_image_iff d.symm.injective).2 (had hij)) hca
    (fun i => (hb i).image e.symm.isEmbedding)
    (fun i j hij => (disjoint_image_iff e.symm.injective).2 (hbd hij)) hcb
  refine ⟨(d.symm.trans h).trans e, fun i => ?_⟩
  rw [show ⇑((d.symm.trans h).trans e) = ⇑e ∘ ⇑h ∘ ⇑d.symm from rfl, image_comp, image_comp,
    hh i, ← image_comp, Homeomorph.self_comp_symm, image_id]

end Surface
