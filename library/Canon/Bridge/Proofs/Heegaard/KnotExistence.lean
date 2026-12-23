/-
A nice Heegaard diagram compatible with a knot.
-/
import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Bridge.Proofs.Heegaard.KnotFlowAngle
import Canon.Bridge.Proofs.Heegaard.KnotFlowArc
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.Isotopy
import Canon.Manifold3.KnotDiagram

/-!
# A nice diagram of a knot

A flow which carries a knot gives a diagram compatible with the knot: the two arcs into which
the middle surface cuts the knot are swept out from arcs of the surface which avoid the circles
of their side.

## Main results

* `Bridge.exists_isKnotDiagram_isNiceDiagram`: every knot in a closed connected oriented
  three-manifold has a nice compatible diagram.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

/-- A homeomorphism carries a pushed arc to a pushed arc. -/
theorem IsPushedArc.image {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {H H' C : Set M} {a b : M} {k : Set M} (h : IsPushedArc H H' C a b k) (f : M ≃ₜ M') :
    IsPushedArc (f '' H) (f '' H') (f '' C) (f a) (f b) (f '' k) := by
  obtain ⟨F, hF, hinj, hH, hH', rfl, rfl, rfl, hC⟩ := h
  exact ⟨f ∘ F, f.continuous.comp_continuousOn hF, f.injective.comp_injOn hinj,
    image_comp f F _ ▸ image_mono hH, fun u hu => f.injective.mem_set_image.trans (hH' u hu),
    rfl, rfl, image_comp f F _, fun u hu h0 hmem => hC u hu h0 (f.injective.mem_set_image.1 hmem)⟩

end Manifold3

namespace Bridge

open Canon Canon.Floer.Heegaard Canon.HeegaardFlow

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A set is preconnected if each of its components holds the only point of a family. -/
private theorem isPreconnected_of_existsUnique {X ι : Type*} [TopologicalSpace X]
    [Subsingleton ι] {A : Set X} {b : ι → X}
    (hA : ∀ y ∈ A, ∃! i, b i ∈ connectedComponentIn A y) : IsPreconnected A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  have hsub : A ⊆ connectedComponentIn A x := fun y hy => by
    obtain ⟨i, hi, -⟩ := hA x hx
    obtain ⟨j, hj, -⟩ := hA y hy
    rw [Subsingleton.elim i j] at hi
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn hy
  rw [hsub.antisymm (connectedComponentIn_subset A x)]
  exact isPreconnected_connectedComponentIn

/-- An arc of the middle surface between two points off the cores of the saddles of index one,
pushed below along the flow. -/
theorem exists_isPushedArc_middleSurface {N : ClosedOrientedManifold 3} {H : HeegaardFlow N}
    (m : H.MiddleSurface) {W : Set m.surface.carrier} (hWo : IsOpen W) (hW : IsPreconnected W)
    (hcore : ∀ y ∈ W, ∀ q ∈ H.zeros 1, y ∉ m.comingFrom q) {a b : m.surface.carrier}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) {U : Set N.carrier}
    (hU : m.sideBelow 0 ∩ U = m.collar '' (univ ×ˢ {0})) :
    Manifold3.IsPushedArc (m.sideBelow 0) U ((fun y => m.collar (y, 0)) '' Wᶜ)
      (m.collar (a, 0)) (m.collar (b, 0))
      (insert H.source (m.collar '' ({a, b} ×ˢ Iic 0))) := by
  obtain ⟨c, hc, hci, hcW, rfl, rfl⟩ :=
    exists_arc_of_isPreconnected (n := 2) one_lt_two hWo hW ha hb hab
  refine MiddleSurface.isPushedArc_cone hc hci
    (fun x hx => m.mem_comingFrom_source (hcore _ (hcW hx))) hU fun x hx => ?_
  rintro ⟨y, hy, e⟩
  obtain rfl : y = c x := congrArg Prod.fst (m.injective e)
  exact hy (hcW hx)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A nice diagram read off from a flow which carries a knot gives a nice diagram compatible with
the knot on every space homeomorphic to the manifold of the flow. -/
theorem exists_isKnotDiagram_of_isReadFromKnotFlow {N : ClosedOrientedManifold 3}
    (Φ : N.carrier ≃ₜ M) (K : Knot.Link (𝓡 3) M 1) {K' : Circle → N.carrier}
    (hK : ∀ θ, K 0 θ = Φ (K' (Circle.exp θ))) (P : PointedHeegaardDiagram)
    (z : Fin P.numBasepoints → P.surface) (hk : P.numBasepoints = 1)
    (hz : ∀ i, z i ∈ P.curves.complement)
    (hr : ∀ i, IsReadFromKnotFlow P.orientation N K' P.curves.alpha P.curves.beta
      (P.curves.base i) (z i))
    (hn : (P.curves.addBases z).IsNice P.orientation) :
    ∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M),
      Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K ∧
        Manifold3.IsNiceDiagram (H₁ ∩ H₂) α β (range w ∪ range z) := by
  have hsub : Subsingleton (Fin P.numBasepoints) := hk ▸ inferInstance
  set i₀ : Fin P.numBasepoints := ⟨0, P.numBasepoints_pos⟩
  obtain ⟨H, m, φ, eα, eβ, hc, -, hα, hβ, hw, hz'⟩ :=
    PointedHeegaardDiagram.exists_middleSurface_of_isReadFromKnotFlow (hr i₀)
  -- the splitting and the surface
  set ι : P.surface → M := fun x => Φ (m.collar (φ x, 0))
  have hcol : IsEmbedding fun y : m.surface.carrier => Φ (m.collar (y, 0)) :=
    Φ.isEmbedding.comp ((m.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      m.injective).isEmbedding.comp (isEmbedding_prodMkLeft 0))
  have hι : IsEmbedding ι := hcol.comp φ.toHomeomorph.isEmbedding
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    simpa using m.sideBelow_inter_reverse 0
  have hφb : Bijective φ := φ.toEquiv.bijective
  have hrι : range ι = Φ '' m.sideBelow 0 ∩ Φ '' m.reverse.sideBelow 0 := by
    rw [← image_inter Φ.injective, hmid, range_comp' (fun y => Φ (m.collar (y, (0 : ℝ)))) φ,
      hφb.2.range_eq, prod_singleton, image_image, image_image]
  have hg : P.genus = (H.zeros 1).card :=
    ((P.isSurfaceOfGenus.of_homeomorph φ.toHomeomorph).unique m.isSurfaceOfType).1
  have hsplit : Manifold3.IsHeegaardSplitting P.genus (Φ '' m.sideBelow 0)
      (Φ '' m.reverse.sideBelow 0) := by
    refine Manifold3.IsHeegaardSplitting.image (isHeegaardSplitting_ofOther ?_) Φ
    have h := m.isHeegaardSplitting 0
    rw [neg_zero] at h
    exact hg ▸ h
  -- the circles
  let e : Fin P.genus ≃ Fin (P.genus + P.numBasepoints - 1) := finCongr (by omega)
  choose a hae har Fa hFae hFas hFav hFab using
    PointedHeegaardDiagram.exists_disc_of_boundsDiscSystem
      (m.boundsDiscSystem_sideBelow (e.trans eα))
  choose b hbe hbr Fb hFbe hFbs hFbv hFbb using
    PointedHeegaardDiagram.exists_disc_of_boundsDiscSystem (V := m.sideBelow 0)
      (inter_comm (m.sideBelow 0) (m.reverse.sideBelow 0) ▸
        m.boundsDiscSystem_sideBelow_reverse (e.trans eβ))
  set α : Fin (P.genus + 1 - 1) → Circle → M := fun i => Φ ∘ a i
  set β : Fin (P.genus + 1 - 1) → Circle → M := fun i => Φ ∘ b i
  have hαι : ∀ i, range (α i) = ι '' P.curves.alpha (e i) := fun i => by
    refine (range_comp Φ (a i)).trans ?_
    rw [har, image_image, Equiv.trans_apply, ← hα, image_image]
  have hβι : ∀ i, range (β i) = ι '' P.curves.beta (e i) := fun i => by
    rw [range_comp Φ (b i), hbr]
    exact (congrArg (fun S => Φ '' ((fun p => m.collar (p, 0)) '' S)) (hβ (e i))).symm.trans
      (by rw [image_image, image_image])
  have hA : Manifold3.circleSet α = ι '' P.curves.alphaUnion := by
    rw [CurveSystem.alphaUnion, image_iUnion, ← e.surjective.iUnion_comp]
    exact iUnion_congr hαι
  have hB : Manifold3.circleSet β = ι '' P.curves.betaUnion := by
    rw [CurveSystem.betaUnion, image_iUnion, ← e.surjective.iUnion_comp]
    exact iUnion_congr hβι
  have hconA := isPreconnected_of_existsUnique P.existsUnique_base_alpha
  have hconB := isPreconnected_of_existsUnique P.existsUnique_base_beta
  have hwA : P.curves.base i₀ ∉ P.curves.alphaUnion :=
    fun h => P.base_mem_complement i₀ (Or.inl h)
  have hwB : P.curves.base i₀ ∉ P.curves.betaUnion :=
    fun h => P.base_mem_complement i₀ (Or.inr h)
  have hd : Manifold3.IsHeegaardDiagram P.genus (Φ '' m.sideBelow 0)
      (Φ '' m.reverse.sideBelow 0) α β := by
    refine ⟨hsplit, fun i => Φ.isEmbedding.comp (hae i), fun i => Φ.isEmbedding.comp (hbe i),
      fun i => hαι i ▸ hrι ▸ image_subset_range _ _, fun i => hβι i ▸ hrι ▸ image_subset_range _ _,
      fun i j h => ?_, fun i j h => ?_, fun i => ⟨Φ ∘ Fa i, Φ.isEmbedding.comp (hFae i),
        range_comp Φ (Fa i) ▸ image_mono (hFas i),
        fun x => Φ.injective.mem_set_image.trans (hFav i x),
        fun x u h => congrArg Φ (hFab i x u h)⟩,
      fun i => ⟨Φ ∘ Fb i, Φ.isEmbedding.comp (hFbe i),
        range_comp Φ (Fb i) ▸ image_mono (hFbs i),
        fun x => Φ.injective.mem_set_image.trans (hFbv i x),
        fun x u h => congrArg Φ (hFbb i x u h)⟩, ?_, ?_⟩
    · show Disjoint (range (α i)) (range (α j))
      rw [hαι, hαι]
      exact disjoint_image_of_injective hι.injective (P.alpha_disjoint (e.injective.ne h))
    · show Disjoint (range (β i)) (range (β j))
      rw [hβι, hβι]
      exact disjoint_image_of_injective hι.injective (P.beta_disjoint (e.injective.ne h))
    · change IsConnected (_ \ Manifold3.circleSet α)
      rw [hA, ← hrι, ← image_compl_eq_range_sdiff_image hι.injective]
      exact IsConnected.image ⟨⟨_, hwA⟩, hconA⟩ _ hι.continuous.continuousOn
    · change IsConnected (_ \ Manifold3.circleSet β)
      rw [hB, ← hrι, ← image_compl_eq_range_sdiff_image hι.injective]
      exact IsConnected.image ⟨⟨_, hwB⟩, hconB⟩ _ hι.continuous.continuousOn
  have htr : ∀ p ∈ Manifold3.circleSet α ∩ Manifold3.circleSet β,
      ∃ c, Manifold3.IsCrossingChart (Φ '' m.sideBelow 0 ∩ Φ '' m.reverse.sideBelow 0)
        (Manifold3.circleSet α) (Manifold3.circleSet β) p c := by
    rw [hA, hB, ← image_inter hι.injective, ← hrι]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hc', -⟩ := (P.isTransverse p hp).some.exists_isCrossingChart hι
    exact ⟨c, hc'⟩
  have hbase : ∀ {x}, x ∈ P.curves.complement → ι x ∈
      (Φ '' m.sideBelow 0 ∩ Φ '' m.reverse.sideBelow 0) \
        (Manifold3.circleSet α ∪ Manifold3.circleSet β) := fun {x} hx => by
    rw [hA, hB, ← hrι, ← image_union]
    exact ⟨mem_range_self x, fun h => hx (hι.injective.mem_set_image.1 h)⟩
  -- the complements of the cores in the middle surface
  have hcompA : IsCompact P.curves.alphaUnion := isCompact_iUnion P.isCompact_alpha
  have hcompB : IsCompact P.curves.betaUnion := isCompact_iUnion P.isCompact_beta
  have hcoreA : ∀ y ∈ φ '' P.curves.alphaUnionᶜ, ∀ q ∈ H.zeros 1, y ∉ m.comingFrom q := by
    rintro _ ⟨x, hx, rfl⟩ q hq hy
    obtain ⟨i, hi⟩ := eα.surjective ⟨q, hq⟩
    rw [show q = (eα i).1 from (congrArg Subtype.val hi).symm, ← hα] at hy
    exact hx (mem_iUnion.2 ⟨i, φ.injective.mem_set_image.1 hy⟩)
  have hcoreB : ∀ y ∈ φ '' P.curves.betaUnionᶜ, ∀ q ∈ H.reverse.zeros 1,
      y ∉ m.reverse.comingFrom q := by
    rintro _ ⟨x, hx, rfl⟩ q hq hy
    obtain ⟨i, hi⟩ := eβ.surjective ⟨q, hq⟩
    rw [show q = (eβ i).1 from (congrArg Subtype.val hi).symm, ← hβ] at hy
    exact hx (mem_iUnion.2 ⟨i, φ.injective.mem_set_image.1 hy⟩)
  -- the two arcs of the knot
  obtain ⟨s, t, hs, ht, hKs, hKt, hlow, hupp⟩ := m.exists_angles_of_carriesKnot hc
  have hfeet : {y | m.collar (y, 0) ∈ range K'} = {m.lowerFoot K', m.upperFoot K'} := by
    ext y
    exact (m.collar_mem_range_iff hc y 0).trans or_comm
  have hne : m.lowerFoot K' ≠ m.upperFoot K' := (m.upperFoot_ne_lowerFoot hc).symm
  have hmapA : ι '' P.curves.alphaUnion =
      Φ '' ((fun y => m.collar (y, 0)) '' (φ '' P.curves.alphaUnionᶜ)ᶜ) := by
    rw [image_compl_eq hφb, compl_compl, image_image, image_image]
  have hmapB : ι '' P.curves.betaUnion =
      Φ '' ((fun y => m.reverse.collar (y, 0)) '' (φ '' P.curves.betaUnionᶜ)ᶜ) := by
    have hneg : ∀ y, m.collar (y, 0) = m.reverse.collar (y, 0) := fun y =>
      ((m.reverse_collar y 0).trans (by rw [neg_zero])).symm
    refine (image_image Φ (fun x => m.collar (φ x, 0)) _).symm.trans (congrArg (image Φ) ?_)
    refine (image_congr' fun x => hneg (φ x)).trans
      ((image_image (fun y => m.reverse.collar (y, 0)) φ _).symm.trans (congrArg _ ?_))
    exact (compl_compl (φ '' P.curves.betaUnion)).symm.trans
      (congrArg compl (image_compl_eq hφb).symm)
  have h₁ : Manifold3.IsPushedArc (Φ '' m.sideBelow 0) (Φ '' m.reverse.sideBelow 0)
      (Manifold3.circleSet α) (Φ (m.collar (m.lowerFoot K', 0)))
      (Φ (m.collar (m.upperFoot K', 0))) (K 0 '' Icc s t) := by
    have harc := (exists_isPushedArc_middleSurface m (W := φ '' P.curves.alphaUnionᶜ)
      (φ.toHomeomorph.isOpenMap _ hcompA.isClosed.isOpen_compl)
      (hconA.image _ φ.continuous.continuousOn) hcoreA
      ⟨z i₀, fun h => hz i₀ (Or.inl h), hz'⟩ ⟨_, hwA, hw⟩ hne hmid).image Φ
    rw [← hfeet, ← m.range_inter_sideBelow hc, ← hlow, ← hmapA, ← hA, image_image] at harc
    rwa [show K 0 '' Icc s t = (fun θ => Φ (K' (Circle.exp θ))) '' Icc s t from
      image_congr' hK]
  have h₂ : Manifold3.IsPushedArc (Φ '' m.reverse.sideBelow 0) (Φ '' m.sideBelow 0)
      (Manifold3.circleSet β) (Φ (m.collar (m.upperFoot K', 0)))
      (Φ (m.collar (m.lowerFoot K', 0))) (K 0 '' Icc t (s + 2 * π)) := by
    have hU : m.reverse.sideBelow 0 ∩ m.sideBelow 0 = m.reverse.collar '' (univ ×ˢ {0}) := by
      rw [inter_comm, hmid]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨y, _⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, (m.reverse_collar y 0).trans (by rw [neg_zero])⟩
      · rintro _ ⟨⟨y, _⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, ((m.reverse_collar y 0).trans (by rw [neg_zero])).symm⟩
    have e0 : ∀ y, m.reverse.collar (y, 0) = m.collar (y, 0) := fun y =>
      (m.reverse_collar y 0).trans (by rw [neg_zero])
    have hk : K 0 '' Icc t (s + 2 * π) = Φ '' insert H.reverse.source (m.reverse.collar ''
        (({m.upperFoot K', m.lowerFoot K'} : Set m.surface.carrier) ×ˢ Iic 0)) := by
      rw [image_congr' hK, ← image_image Φ, hupp]
      refine congrArg (image Φ) ?_
      rw [← neg_surjective.range_comp K']
      refine (m.reverse.range_inter_sideBelow hc.reverse).trans (congrArg (insert H.reverse.source)
        (congrArg (image m.reverse.collar) (congrArg (· ×ˢ Iic (0 : ℝ)) (Set.ext fun y => ?_))))
      refine (mem_ofPred_eq ▸ Iff.rfl : _ ↔ m.reverse.collar (y, 0) ∈
        range (fun u => K' (-u))).trans ?_
      rw [show range (fun u => K' (-u)) = range K' from neg_surjective.range_comp K']
      exact (iff_of_eq (congrArg (· ∈ range K') (e0 y))).trans (m.collar_mem_range_iff hc y 0)
    have harc := (exists_isPushedArc_middleSurface m.reverse
      (W := φ '' P.curves.betaUnionᶜ)
      (φ.toHomeomorph.isOpenMap _ hcompB.isClosed.isOpen_compl)
      (hconB.image _ φ.continuous.continuousOn) hcoreB (a := m.upperFoot K')
      (b := m.lowerFoot K') ⟨_, hwB, hw⟩ ⟨z i₀, fun h => hz i₀ (Or.inr h), hz'⟩ hne.symm
      hU).image Φ
    rw [hk, hB, hmapB, ← e0 (m.upperFoot K'), ← e0 (m.lowerFoot K')]
    exact harc
  have hιw : ι (P.curves.base i₀) = Φ (m.collar (m.upperFoot K', 0)) := by simp only [ι, hw]
  have hιz : ι (z i₀) = Φ (m.collar (m.lowerFoot K', 0)) := by simp only [ι, hz']
  refine ⟨P.genus, 1, _, _, α, β, ![ι (P.curves.base i₀)], ![ι (z i₀)],
    Manifold3.isKnotDiagram_one_of_isPushedArc hd htr (hbase (P.base_mem_complement i₀))
      (hbase (hz i₀)) ?_ (hs.2.trans ht.1) (by linarith [hs.1, ht.2]) ?_ ?_ (hιz ▸ hιw ▸ h₁)
      (hιz ▸ hιw ▸ h₂), ?_⟩
  · exact hι.injective.ne fun e =>
      hne (hz'.symm.trans ((congrArg φ e).symm.trans hw))
  · rw [hK, hKs, hιz]
  · rw [hK, hKt, hιw]
  · rw [← hrι]
    refine CurveSystem.isNiceDiagram_of_isNice hι (H := P.curves.addBases z) ?_
      P.finite_crossings hn hA hB ?_
    · exact fun p hp => ⟨{ (P.isTransverse p hp).some with }⟩
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      induction j using Fin.addCases with
      | left i => exact Or.inl ⟨0, by simp [CurveSystem.addBases, Subsingleton.elim i i₀]⟩
      | right i =>
        refine Or.inr ⟨0, ?_⟩
        exact congrArg ι ((congrArg z (Subsingleton.elim i₀ i)).trans
          (Fin.append_right P.curves.base z i).symm)

/-- Every knot in a closed connected oriented three-manifold has a nice compatible diagram. -/
theorem exists_isKnotDiagram_isNiceDiagram [CompactSpace M] [ConnectedSpace M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M),
      Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K ∧
        Manifold3.IsNiceDiagram (H₁ ∩ H₂) α β (range w ∪ range z) := by
  obtain ⟨N, ⟨Φ⟩⟩ := exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨P, z, hk, hz, hr, hn⟩ := PointedHeegaardDiagram.exists_isNice_isReadFromKnotFlow N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  refine exists_isKnotDiagram_of_isReadFromKnotFlow Φ.toHomeomorph K
    (fun θ => ?_) P z hk hz hr hn
  rw [Knot.Link.toCircle_exp, Knot.Link.mapDiffeo_apply]
  exact (Φ.apply_symm_apply _).symm

end Bridge

end
