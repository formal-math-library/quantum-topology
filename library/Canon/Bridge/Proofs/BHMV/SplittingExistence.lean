/-
Every closed oriented surface has a Heegaard splitting of the three-sphere along each component.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.SplittingSurface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Splittings of the three-sphere along every closed oriented surface

The middle surface of a standard gradient-like flow of genus `g` on the three-sphere is a smooth
Heegaard surface with a two-sided collar.  By the classification of surfaces it carries every
closed connected oriented surface of genus `g`.  A closed surface has finitely many components,
all open, so each of them has such a splitting.

## Main results

* `WRT.HeegaardSplitting.nonempty_of_diffeomorph_standardSurface`: a surface diffeomorphic to
  the standard one has a splitting of its genus.
* `WRT.HeegaardSplitting.exists_genus_nonempty`: a closed connected oriented surface has a
  splitting.
* `WRT.HeegaardSplitting.exists_components_nonempty`: every closed oriented surface has a
  splitting along each component.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

open Canon

/-- A surface carried onto the standard surface of genus `g` by an orientation preserving
diffeomorphism is the Heegaard surface of a Heegaard splitting of the three-sphere of genus `g`. -/
theorem nonempty_of_diffeomorph_standardSurface {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    [CompactSpace F] (oF : Manifold.Orientation (𝓡 2) F) {g : ℕ}
    (e₀ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier)
    (he₀ : IsOrientationPreserving oF.toOther (StandardCollar.surface g).orientation e₀) :
    Nonempty (HeegaardSplitting oF g) := by
  obtain ⟨T⟩ := exists_standardSetting g
  set m := T.middle
  have := m.connectedSpace
  have hcard : (T.flow.zeros 1).card = g := by
    have := Fintype.card_congr T.lowIndex
    simpa using this.symm
  have h := m.isHeegaardSplitting 0
  rw [HeegaardFlow.MiddleSurface.reverse_sideBelow, hcard] at h
  have hl : closure m.lowSide = m.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, m.closure_lowSide.1]
    simp only [HeegaardFlow.MiddleSurface.lowSide, HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : m.lowSideᶜ = T.flow.highGraph ∪ m.collar '' (univ ×ˢ Ici 0) := by
    rw [m.compl_lowSide, HeegaardFlow.MiddleSurface.highSide, union_left_comm,
      ← image_union, ← prod_union, singleton_union, Ioi_insert]
  rw [← hl, ← hh] at h
  -- the middle surface is the standard surface of genus `g`
  have hχ : HasEulerChar m.surface.carrier (2 - 2 * (g : ℤ)) := by
    obtain ⟨e⟩ := h.nonempty_homeomorph_surface
    have hzero : closure m.lowSide ∩ m.lowSideᶜ = range fun p => m.collar (p, 0) := by
      rw [← Set.sdiff_eq, ← m.isOpen_lowSide.frontier_eq, m.closure_lowSide.1]
      ext x
      simp
    have he : IsEmbedding fun p : m.surface.carrier => m.collar (p, 0) :=
      ((m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).isClosedEmbedding
          fun a b hab => congrArg Prod.fst (m.injective hab)).isEmbedding
    exact (StandardSurface.hasEulerChar_surface g).of_homeomorph
      ((he.toHomeomorph.trans (Homeomorph.setCongr hzero.symm)).trans e).symm
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (RegularFunction.ZeroSet _))
  obtain ⟨e₁, he₁⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := StandardCollar.surface g) (S' := m.surface) (StandardSurface.hasEulerChar_surface g) hχ
  let f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier := e₀.trans e₁
  have hf : IsOrientationPreserving oF.toOther m.surface.orientation f :=
    he₁.comp he₀ (e₁.mdifferentiable (by simp)) (e₀.mdifferentiable (by simp))
  have hside := m.isSideCollar_comp f
  set b : F × ℝ → SphereThree := m.collar ∘ f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  let oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.Orientation.ofOther orientedSphereThree.orientation
  have hb : (Skein.thickenedOrientation oF).Preserves oN b := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Skein.thickenedOrientation, Manifold.Orientation.toOther_prod,
      Skein.OtherBridge.toOther_realLine]
    exact m.isOrientationPreserving_comp hf
  let L : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨m.lowSide, m.isOpen_lowSide⟩
  let U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨(closure m.lowSide)ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨HeegaardSplitting.ofIsHeegaardSplitting oN L U b ?_ hside.isLocalDiffeomorph
    hside.injective hb ?_ (fun p t ht => (hside.mem_iff p t).2 ht) ?_⟩
  · show Manifold3.IsHeegaardSplitting g ((closure m.lowSide)ᶜ)ᶜ m.lowSideᶜ
    rw [compl_compl]
    exact Bridge.isHeegaardSplitting_ofOther h
  · show b '' (univ ×ˢ {0}) = (m.lowSide ∪ (closure m.lowSide)ᶜ)ᶜ
    rw [compl_union, compl_compl, inter_comm, ← Set.sdiff_eq, ← m.isOpen_lowSide.frontier_eq,
      hside.frontier_eq]
    rfl
  · intro p t ht hmem
    rcases (closure_eq_self_union_frontier m.lowSide).subset hmem with h' | h'
    · exact not_lt.2 ht.le ((hside.mem_iff p t).1 h')
    · rw [hside.frontier_eq] at h'
      obtain ⟨⟨q, u⟩, ⟨-, rfl : u = 0⟩, hq⟩ := h'
      exact ht.ne (congrArg Prod.snd (hside.injective hq) :)

/-- A closed connected oriented surface is the Heegaard surface of a Heegaard splitting of the
three-sphere, of some genus. -/
theorem exists_genus_nonempty {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] (oF : Manifold.Orientation (𝓡 2) F) :
    ∃ g, Nonempty (HeegaardSplitting oF g) := by
  let S : ClosedOrientedManifold 2 := { carrier := F, orientation := oF.toOther }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace F›
  obtain ⟨g, e₀, he₀⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  exact ⟨g, nonempty_of_diffeomorph_standardSurface oF e₀ he₀⟩

/-- Every closed oriented surface is the disjoint union of finitely many open pieces, each the
Heegaard surface of a Heegaard splitting of the three-sphere. -/
theorem exists_components_nonempty {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    [CompactSpace F] (oF : Manifold.Orientation (𝓡 2) F) :
    ∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens F)
      (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ),
      (∀ p : F, ∃! i, p ∈ U i) ∧ (∀ i, (oU i).Preserves oF Subtype.val) ∧
      ∀ i, Nonempty (HeegaardSplitting (oU i) (g i)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : Fintype (ConnectedComponents F) := Fintype.ofFinite _
  let e := (Fintype.equivFin (ConnectedComponents F)).symm
  let U : Fin (Fintype.card (ConnectedComponents F)) → TopologicalSpace.Opens F := fun i =>
    ⟨ConnectedComponents.mk ⁻¹' {e i},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hconn : ∀ i, ConnectedSpace (U i) := fun i => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e i)
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected (ConnectedComponents.mk ⁻¹' {e i})
    rw [← hx, connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have hcomp : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 (show IsCompact (ConnectedComponents.mk ⁻¹' {e i}) from
      ((isClosed_discrete _).preimage ConnectedComponents.continuous_coe).isCompact)
  choose g hg using fun i => @exists_genus_nonempty (U i) _ _ _ _ (hcomp i) (hconn i)
    (oF.restrictOpens (U i))
  exact ⟨_, U, fun i => oF.restrictOpens (U i), g,
    fun p => ⟨e.symm (ConnectedComponents.mk p), (e.apply_symm_apply _).symm, fun j hj => by
      rw [show ConnectedComponents.mk p = e j from hj, e.symm_apply_apply]⟩,
    fun i => oF.restrictOpens_preserves (U i), hg⟩

end WRT.HeegaardSplitting
