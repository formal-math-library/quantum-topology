/-
A cut ball with a surface of the right genus is a handlebody.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Recognition
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallCollar
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingTransport
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs

/-!
# Cut balls are handlebodies

The standard handlebody has a cutting map along `g` curves with connected complement.  Cut systems
of surfaces of one genus correspond, so a cut ball over a surface of genus `g`, with `g` curves that
leave it connected, is the standard handlebody, surface to frontier.

## Main results

* `BorderedFloer.Gluing.exists_standardCut`: the cut of the standard handlebody.
* `BorderedFloer.Gluing.exists_bijOn_curves`: surfaces of one genus, curves to curves.
* `BorderedFloer.Gluing.IsBallCut.exists_homeomorph_handlebody`: cut balls are handlebodies.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard handlebody has a cutting map along curves that leave its frontier connected. -/
theorem exists_standardCut (g : ℕ) : ∃ c : Fin g → Set (ℂ × ℝ),
    Nonempty (Canon.CuttingMap (Manifold3.handlebody g) (frontier (Manifold3.handlebody g)) c) ∧
      (∀ i, Surface.IsSimpleClosedCurve
        (Subtype.val ⁻¹' c i : Set (frontier (Manifold3.handlebody g)))) ∧
      (Pairwise fun i j => Disjoint (c i) (c j)) ∧
      IsConnected (frontier (Manifold3.handlebody g) \ ⋃ i, c i) := by
  classical
  obtain ⟨e, he, hball, hconn⟩ := Canon.HandlebodyModel.exists_slabsInBody g
  have hne : (Canon.standardHandlebody g).Nonempty :=
    hconn.nonempty.mono (sdiff_subset.trans he.subset)
  obtain ⟨P⟩ := he.nonempty_cuttingMap hne hball hconn.isPreconnected (fun _ => rfl)
    (c := fun i => e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0})
  obtain ⟨R, hR⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  set Q : ℂ × ℝ ≃ₜ ℂ × ℝ := (R.prodCongr (Homeomorph.refl ℝ)).symm with hQdef
  have hQ : Q '' Canon.standardHandlebody g = Manifold3.handlebody g := by
    rw [hQdef, Homeomorph.image_symm]
    ext p
    simp [Manifold3.handlebody, Canon.standardHandlebody, hR]
  have hQf : Q '' frontier (Canon.standardHandlebody g) = frontier (Manifold3.handlebody g) := by
    rw [Q.image_frontier, hQ]
  refine ⟨fun i => Q '' (e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}), ?_, fun i => ?_,
    fun i j hij => disjoint_image_of_injective Q.injective
      ((he.disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)), ?_⟩
  · rw [← hQf, ← hQ]
    exact ⟨P.transport Q.continuous.continuousOn Q.injective.injOn⟩
  · obtain ⟨γ, hγ, hγr⟩ := he.isSimpleClosedCurve_middleRim.1 i
    refine ⟨fun u => ⟨Q (γ u), hQf ▸ mem_image_of_mem Q (γ u).2⟩, ?_, ?_⟩
    · exact (IsEmbedding.subtypeVal.of_comp_iff).1
        (Q.isEmbedding.comp (IsEmbedding.subtypeVal.comp hγ))
    · ext ⟨x, hx⟩
      simp only [mem_range, mem_preimage, Subtype.ext_iff]
      constructor
      · rintro ⟨u, rfl⟩
        exact mem_image_of_mem Q (hγr.le (mem_range_self u))
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨u, hu⟩ := hγr.ge (show (⟨y, he.middleRim_subset i hy⟩ :
          frontier (Canon.standardHandlebody g)) ∈ _ from hy)
        exact ⟨u, by rw [hu]⟩
  · rw [← image_iUnion, ← hQf, ← image_sdiff Q.injective]
    exact hconn.image Q Q.continuous.continuousOn

/-- A connected surface off the curves is connected in the surface's own topology. -/
theorem isConnected_compl_preimage {X : Type*} [TopologicalSpace X] {F : Set X} {ι : Sort*}
    {c : ι → Set X} (h : IsConnected (F \ ⋃ i, c i)) :
    IsConnected (⋃ i, (Subtype.val ⁻¹' c i : Set F))ᶜ := by
  have himage : Subtype.val '' (⋃ i, (Subtype.val ⁻¹' c i : Set F))ᶜ = F \ ⋃ i, c i := by
    rw [← preimage_iUnion, ← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
  refine ⟨?_, IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
    (himage ▸ h.isPreconnected)⟩
  exact (image_nonempty (f := Subtype.val)).1 (himage ▸ h.nonempty)

/-- Between surfaces of one genus some homeomorphism carries cut curves to cut curves. -/
theorem exists_bijOn_curves {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    {g : ℕ} {F' : Set Y} {F : Set X} (hY : Surface.IsOfType F' g 0 0)
    (hX : Surface.IsOfType F g 0 0) {c' : Fin g → Set Y} {c : Fin g → Set X}
    (hc' : ∀ i, c' i ⊆ F') (hc : ∀ i, c i ⊆ F)
    (hs' : ∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c' i : Set F'))
    (hs : ∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c i : Set F))
    (hd' : Pairwise fun i j => Disjoint (c' i) (c' j))
    (hd : Pairwise fun i j => Disjoint (c i) (c j))
    (hk' : IsConnected (F' \ ⋃ i, c' i)) (hk : IsConnected (F \ ⋃ i, c i)) :
    ∃ f : Y → X, ContinuousOn f F' ∧ BijOn f F' F ∧ ∀ i, f '' c' i = c i := by
  classical
  obtain ⟨φ, hφ⟩ := hY.exists_homeomorph_image_eq_of_cutCurves hX hs'
    (fun i j hij => (hd' hij).preimage _) (isConnected_compl_preimage hk') hs
    (fun i j hij => (hd hij).preimage _) (isConnected_compl_preimage hk)
  let f : Y → X := fun y => if hy : y ∈ F' then (φ ⟨y, hy⟩ : X) else Classical.arbitrary X
  have hf : ∀ y (hy : y ∈ F'), f y = φ ⟨y, hy⟩ := fun y hy => dif_pos hy
  refine ⟨f, ?_, ⟨fun y hy => hf y hy ▸ (φ _).2, fun y hy y' hy' e => ?_, fun x hx => ?_⟩,
    fun i => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun y => (hf y y.2).symm
  · rw [hf y hy, hf y' hy'] at e
    exact congrArg Subtype.val (φ.injective (Subtype.ext e))
  · exact ⟨φ.symm ⟨x, hx⟩, (φ.symm ⟨x, hx⟩).2, by rw [hf _ (φ.symm ⟨x, hx⟩).2]; simp⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hf y (hc' i hy)]
      exact (hφ i).le (mem_image_of_mem _ hy)
    · intro hx
      obtain ⟨⟨y, hy⟩, hyr, hyx⟩ := (hφ i).ge (show (⟨x, hc i hx⟩ : F) ∈ _ from hx)
      exact ⟨y, hyr, by rw [hf y hy, hyx]⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **A cut ball is a handlebody.** -/
theorem IsBallCut.exists_homeomorph_handlebody {ι : Type*} {g : ℕ} {U F : Set X} {c : ι → Set X}
    {G : E3 → X} {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) (σ : Fin g ≃ ι)
    (hFc : IsClosed F) (hF : Surface.IsOfType F g 0 0)
    (hs : ∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c i : Set F))
    (hd : Pairwise fun i j => Disjoint (c i) (c j)) (hk : IsConnected (F \ ⋃ i, c i)) :
    ∃ Φ : U ≃ₜ Manifold3.handlebody g,
      ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  obtain ⟨c', ⟨P'⟩, hs', hd', hk'⟩ := exists_standardCut g
  have hk₁ : IsConnected (F \ ⋃ i, (c ∘ σ) i) := by
    rwa [show (⋃ i, (c ∘ σ) i) = ⋃ i, c i from σ.surjective.iUnion_comp c]
  have : Nonempty X := ⟨hk.nonempty.choose⟩
  obtain ⟨f, hf, hbij, himage⟩ := exists_bijOn_curves (Manifold3.isOfType_frontier_handlebody g)
    hF P'.curve_subset (fun i => h.curve_subset _) hs' (fun i => hs (σ i)) hd'
    (fun i j hij => hd (σ.injective.ne hij)) hk' hk₁
  obtain ⟨P⟩ := (h.reindex σ).nonempty_cuttingMap P' isClosed_frontier hf hbij himage
  obtain ⟨Ψ, hΨc, hΨb, hΨf⟩ := P.exists_extend P' hFc isClosed_frontier hf hbij himage
  have : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  let Ψ' : Manifold3.handlebody g ≃ₜ U := Continuous.homeoOfEquivCompactToT2 (f := hΨb.equiv)
    ((hΨc.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _)
  refine ⟨Ψ'.symm, fun x => ?_⟩
  have hx : Ψ (Ψ'.symm x : ℂ × ℝ) = x := congrArg Subtype.val (Ψ'.apply_symm_apply x)
  rw [← hx]
  refine ⟨fun hxF => ?_, fun hy => hΨf hy ▸ hbij.mapsTo hy⟩
  obtain ⟨y, hy, hyx⟩ := hbij.surjOn hxF
  rw [← hΨf hy] at hyx
  exact hΨb.injOn (P'.subset hy) (Ψ'.symm x).2 hyx ▸ hy

end BorderedFloer.Gluing
