/-
The Heegaard splitting of the three-sphere of a setting of layered links.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SettingExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs

/-!
# The splitting of the sphere of a layered setting

The surface of a layered setting, moved to the sphere, bounds two handlebodies: the diffeomorphisms
of the surface onto the middle surface of a standard flow which carry the two systems to cores
extend over the two closed sides.  With the collar of the setting this is a
`WRT.HeegaardSplitting`, whose skein modules carry the operators of the layers of a word.

## Main definitions

* `ConjectureProofs.Semiclassical.sphereSide`: the lower side in the sphere.
* `ConjectureProofs.Semiclassical.settingSplitting`: the Heegaard splitting.

## Main results

* `ConjectureProofs.Semiclassical.isHeegaardSplitting_sphereSide`: both sides are handlebodies.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon

/-- Embeddings of neighbourhoods of two pieces which carry them onto the pieces of a splitting,
with the common part onto the common part, make them a splitting. -/
theorem isHeegaardSplitting_of_openPartialHomeomorph {M N : Type*} [TopologicalSpace M]
    [T2Space M] [TopologicalSpace N] [T2Space N] {g : ℕ} {H₁ H₂ : Set M} {A B : Set N}
    (h : Manifold3.IsHeegaardSplitting g A B) (hu : H₁ ∪ H₂ = univ)
    (e₁ e₂ : OpenPartialHomeomorph M N)
    (hs₁ : H₁ ⊆ e₁.source) (hi₁ : e₁ '' H₁ = A) (hf₁ : ∀ x ∈ H₁, x ∈ H₂ ↔ e₁ x ∈ B)
    (hs₂ : H₂ ⊆ e₂.source) (hi₂ : e₂ '' H₂ = B) (hf₂ : ∀ x ∈ H₂, x ∈ H₁ ↔ e₂ x ∈ A) :
    Manifold3.IsHeegaardSplitting g H₁ H₂ := by
  obtain ⟨f₁, hf₁'⟩ := h.exists_homeomorph_fst
  obtain ⟨f₂, hf₂'⟩ := h.exists_homeomorph_snd
  exact ⟨hu,
    ⟨((e₁.homeomorphOfImageSubsetSource hs₁ hi₁)).trans f₁,
      fun x => (hf₁ x x.2).trans (hf₁' (e₁.homeomorphOfImageSubsetSource hs₁ hi₁ x))⟩,
    ⟨((e₂.homeomorphOfImageSubsetSource hs₂ hi₂)).trans f₂,
      fun x => (hf₂ x x.2).trans (hf₂' (e₂.homeomorphOfImageSubsetSource hs₂ hi₂ x))⟩⟩

variable {g : ℕ} (s : LayeredSetting g)

/-- The side of the collar in the sphere containing the lower side. -/
def sphereSide : Set SphereThree :=
  Classical.choose (s.collar.exists_sphereSide s.isSideCollar)

/-- The collar in the sphere is a collar of the side in the sphere. -/
theorem isSideCollar_sphereSide :
    IsSideCollar (X := orientedSphereThree.carrier) (toSphereThree ∘ s.collar.toFun)
      (sphereSide s) :=
  (Classical.choose_spec (s.collar.exists_sphereSide s.isSideCollar)).1

/-- The lower side goes into the side in the sphere. -/
theorem image_lowSide_subset : toSphereThree '' s.lowSide ⊆ (sphereSide s) :=
  (Classical.choose_spec (s.collar.exists_sphereSide s.isSideCollar)).2.1

/-- The outside of the lower side goes outside the side in the sphere. -/
theorem image_compl_closure_lowSide_subset :
    toSphereThree '' (closure s.lowSide)ᶜ ⊆ (closure (sphereSide s))ᶜ :=
  (Classical.choose_spec (s.collar.exists_sphereSide s.isSideCollar)).2.2

/-- The two closed sides in the sphere are handlebodies of the genus of the setting. -/
theorem isHeegaardSplitting_sphereSide :
    Manifold3.IsHeegaardSplitting g (closure (sphereSide s)) (sphereSide s)ᶜ := by
  have := s.connectedSpace
  have hV := (isSideCollar_sphereSide s)
  set V := (sphereSide s)
  obtain ⟨T⟩ := exists_standardSetting g
  set m := T.middle
  have := m.connectedSpace
  have : ConnectedSpace m.reverse.surface.carrier := m.reverse.connectedSpace
  have hcard : (T.flow.zeros 1).card = g := by
    have := Fintype.card_congr T.lowIndex
    simpa using this.symm
  -- the splitting of the standard flow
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
  -- extensions over the two closed sides
  obtain ⟨α, -, hαx⟩ := CutVertex.exists_diffeomorph_image_eq s.low T.lowVertex
  obtain ⟨β, -, hβx⟩ :=
    CutVertex.exists_diffeomorph_image_eq (S' := m.reverse.surface) s.high T.highVertex
  have hd : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))}
      {W : Set SphereThree}, BoundsSmoothDiscIn U S → toSphereThree '' U ⊆ W →
      BoundsSmoothDiscIn W (toSphereThree '' S) := fun h hUW =>
    LayeredSetting.boundsSmoothDiscIn_toSphereThree h hUW
  have hmap : ∀ {S₁ S₂ : ClosedOrientedManifold 2} {C' : S₂.carrier × ℝ → SphereThree}
      {V' : Set SphereThree} (_ : IsSideCollar C' V') (e : S₁.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S₂.carrier)
      (γ : SimpleClosedCurve (𝓡 2) S₁.carrier) {T' : Set SphereThree}
      (δ : SimpleClosedCurve (𝓡 2) S₂.carrier),
      BoundsSmoothDiscIn T' ((fun p => C' (p, 0)) '' δ.range) → T' ⊆ V' → e '' γ.range = δ.range →
      ∃ D : ℂ → SphereThree, ContinuousOn D (Metric.closedBall 0 1) ∧
        (∀ z ∈ Metric.closedBall 0 1, D z ∈ closure V') ∧
        ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C' (e (γ t), 0) := by
    intro S₁ S₂ C' V' h' e γ T' δ hd hT he
    obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := hd
    exact h'.exists_coreDisc S₂.orientation (γ.mapDiffeomorph e) ⟨d, hd1, hd2, hd3,
      by rw [hd4, SimpleClosedCurve.range_mapDiffeomorph, he], hd5.trans hT⟩
  obtain ⟨Ψa, δa, hδa, hsa, hia, hga⟩ :=
    hV.exists_extension_sphere (S' := m.surface) m.isSideCollar α s.low
      (fun i => IsSideCollar.exists_coreDisc hV s.surface.orientation _ (by
        have h := hd (s.boundsDiscIn_low i) (image_lowSide_subset s)
        rwa [← image_comp] at h))
      (fun i => hmap m.isSideCollar α _ _
        (T.lowBands.boundsSmoothDiscIn_unstable (T.lowIndex i)) inter_subset_left (hαx i))
  obtain ⟨Ψb, δb, hδb, hsb, hib, hgb⟩ :=
    hV.turn.exists_extension_sphere (S' := m.reverse.surface) m.reverse.isSideCollar β s.high
      (fun i => IsSideCollar.exists_coreDisc hV.turn s.surface.orientation _ (by
        have h := hd (s.boundsDiscIn_high i) (image_compl_closure_lowSide_subset s)
        rw [← image_comp] at h
        refine (congrArg (BoundsSmoothDiscIn _) (image_congr fun p _ => ?_)).mpr h
        simp only [neg_zero]
        rfl))
      (fun i => hmap m.reverse.isSideCollar β _ _
        (T.highBands.boundsSmoothDiscIn_unstable (T.highIndex i)) inter_subset_left (hβx i))
  have hcc : closure (closure V)ᶜ = Vᶜ := hV.closure_compl_closure
  replace hsb := hcc.symm.subset.trans hsb
  replace hib : Ψb '' Vᶜ = m.lowSideᶜ := by
    refine ((congrArg (Ψb '' ·) hcc).symm.trans hib).trans ?_
    rw [m.lowSide_reverse]
    exact m.isSideCollar.closure_compl_closure
  -- the frontier goes to the frontier
  have hfa : ∀ p, Ψa (toSphereThree (s.collar.toFun (p, 0))) = m.collar (α p, 0) := fun p =>
    (hga p 0 (by simpa using hδa)).2
  have hfb : ∀ p, Ψb (toSphereThree (s.collar.toFun (p, 0))) = m.collar (β p, 0) := fun p => by
    have h := (hgb p 0 (by simpa using hδb)).2
    have e : m.reverse.collar (β p, (0 : ℝ)) = m.collar (β p, 0) :=
      (m.reverse_collar (β p) 0).trans (by rw [neg_zero])
    simp only [neg_zero] at h
    exact h.trans e
  have hfr : ∀ x, x ∈ closure V → x ∉ V → ∃ p, x = toSphereThree (s.collar.toFun (p, 0)) := by
    intro x hx hx'
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hV.frontier_eq.subset
      (⟨hx, fun h => hx' (interior_subset h)⟩ : x ∈ frontier V)
    exact ⟨p, rfl⟩
  have hfr' : ∀ y, y ∈ closure m.lowSide → y ∉ m.lowSide → ∃ p, y = m.collar (p, 0) := by
    intro y hy hy'
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := m.isSideCollar.frontier_eq.subset
      (⟨hy, fun h => hy' (interior_subset h)⟩ : y ∈ frontier m.lowSide)
    exact ⟨p, rfl⟩
  refine isHeegaardSplitting_of_openPartialHomeomorph (Bridge.isHeegaardSplitting_ofOther h)
    (eq_univ_of_forall fun x => (em (x ∈ V)).elim (fun hx => .inl (subset_closure hx)) .inr)
    Ψa.toOpenPartialHomeomorph Ψb.toOpenPartialHomeomorph hsa hia (fun x hx => ?_) hsb hib
    (fun x hx => ?_)
  · refine ⟨fun hx' => ?_, fun hy' => ?_⟩
    · obtain ⟨p, rfl⟩ := hfr x hx hx'
      show Ψa (toSphereThree (s.collar.toFun (p, 0))) ∈ m.lowSideᶜ
      rw [hfa]
      exact (m.isSideCollar.zero_mem_closure_diff (α p)).2
    · obtain ⟨q, hq⟩ := hfr' (Ψa x) (hia.subset (mem_image_of_mem _ hx)) hy'
      obtain ⟨p, rfl⟩ := α.surjective q
      replace hq := hq.trans (hfa p).symm
      have hp := hV.zero_mem_closure_diff p
      exact (Ψa.toPartialEquiv.injOn (hsa hx) (hsa hp.1) hq) ▸ hp.2
  · refine ⟨fun hx' => ?_, fun hy' => ?_⟩
    · obtain ⟨p, rfl⟩ := hfr x hx' hx
      show Ψb (toSphereThree (s.collar.toFun (p, 0))) ∈ closure m.lowSide
      rw [hfb]
      exact (m.isSideCollar.zero_mem_closure_diff (β p)).1
    · obtain ⟨q, hq⟩ := hfr' (Ψb x) hy' (hib.subset (mem_image_of_mem _ hx))
      obtain ⟨p, rfl⟩ := β.surjective q
      replace hq := hq.trans (hfb p).symm
      have hp := hV.zero_mem_closure_diff p
      exact (Ψb.toPartialEquiv.injOn (hsb hx) (hsb hp.2) hq) ▸ hp.1

/-- The setting's surface with its orientation cuts the sphere into two handlebodies, with the
collar of the setting as bicollar. -/
def settingSplitting :
    WRT.HeegaardSplitting (Manifold.Orientation.ofOther s.surface.orientation) g :=
  haveI : IsManifold (𝓡 3) 1 orientedSphereThree.carrier := .of_le (n := ∞) (by simp)
  WRT.HeegaardSplitting.ofIsHeegaardSplitting
    (Manifold.Orientation.ofOther orientedSphereThree.orientation)
    ⟨(sphereSide s), (isSideCollar_sphereSide s).isOpen⟩
    ⟨(closure (sphereSide s))ᶜ, isClosed_closure.isOpen_compl⟩
    (toSphereThree ∘ s.collar.toFun)
    (by
      show Manifold3.IsHeegaardSplitting g ((closure (sphereSide s))ᶜ)ᶜ (sphereSide s)ᶜ
      rw [compl_compl]
      exact (isHeegaardSplitting_sphereSide s))
    (isSideCollar_sphereSide s).isLocalDiffeomorph (isSideCollar_sphereSide s).injective
    (by
      refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
      rw [Skein.thickenedOrientation, Manifold.Orientation.toOther_prod,
        Skein.OtherBridge.toOther_realLine]
      exact fun z => PreservesOrientationAt.comp
        (g := toSphereThree) (o' := standardOrientation 3)
        (preservesOrientationAt_toSphereThree _) (s.preservesOrientation z)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (s.collar.isLocalDiffeomorph.mdifferentiable (by simp) z))
    (by
      show _ '' (univ ×ˢ {0}) = ((sphereSide s) ∪ (closure (sphereSide s))ᶜ)ᶜ
      rw [compl_union, compl_compl, inter_comm, ← Set.sdiff_eq]
      exact (isSideCollar_sphereSide s).frontier_eq.symm.trans
        (isSideCollar_sphereSide s).isOpen.frontier_eq)
    (fun p t ht => ((isSideCollar_sphereSide s).mem_iff p t).2 ht)
    (fun p t ht => ((isSideCollar_sphereSide s).mem_compl_closure_iff p t).2 ht)

end ConjectureProofs.Semiclassical
