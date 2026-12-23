import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.SubSystem
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.StarAssembly
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.UsedPicture

/-!
# The star picture of the used part of a row

Blocks pushed into an arch system picture a space in stars along chosen arches and components when
each block pictures its region in the exterior of the cones at its used fingers and of the tubes
of its used arcs, the regions meet in faces seen through one chart and its mirror image, and each
solid torus is seen along the arcs of its component with its meridional angle turned as the tube.

## Main definitions

* `Canon.CraneYetter.StarLayout`: blocks pushed into an arch system;
* `Canon.CraneYetter.IsUsedSpace`: a space in blocks with used fingers and arcs.

## Main results

* `Canon.CraneYetter.StarLayout.exists_starPicture`: its star picture.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A space in blocks of which the fingers `U` and the arcs `J` are used: regions with faces at
the used fingers and solid tori along the used arcs, whose meridional angle differs from that in
the picture by the turn along the arc. -/
structure IsUsedSpace {Y τ ν κ : Type} [TopologicalSpace Y] (B : ν → BlockArcs)
    (U : ν → Set (Fin 5)) (J : ν → Set (Fin 10)) (finger : ν → Fin 5 → κ × Bool)
    (picture : ν → Y → SphereThree) (turnAlong : ν → Fin 10 → ℝ → Circle) (region : ν → Set Y)
    (face : κ → Set Y) (rim : ν → Fin 10 → Set Y) (angle : ν → Fin 10 → Y → Circle)
    (torus : τ → Circle × ℂ → Y) (tri : ν → Fin 10 → τ) : Prop where
  isCompact_region : ∀ ξ, IsCompact (region ξ)
  face_subset : ∀ ξ, ∀ k ∈ U ξ, face (finger ξ k).1 ⊆ region ξ
  mem_face_of_mem_inter : ∀ ξ η, ξ ≠ η → ∀ y ∈ region ξ ∩ region η, ∃ c, y ∈ face c ∧
    (∃ k ∈ U ξ, (finger ξ k).1 = c) ∧ ∃ k ∈ U η, (finger η k).1 = c
  continuousOn_torus : ∀ Δ, ContinuousOn (torus Δ) {p | ‖p.2‖ ≤ 1}
  torus_eq_imp : ∀ Δ Δ', ∀ p ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1}, ∀ p' ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1},
    torus Δ p = torus Δ' p' → Δ = Δ' ∧ p = p'
  exists_region : ∀ Δ p, ‖(p : Circle × ℂ).2‖ = 1 → ∃ ξ, torus Δ p ∈ region ξ
  torus_region : ∀ ξ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ region ξ →
    ‖p.2‖ = 1 ∧ ∃ a ∈ J ξ, tri ξ a = Δ ∧ torus Δ p ∈ rim ξ a ∧ ∀ s : ℝ,
      picture ξ (torus Δ p) =
          toSphereThree (ribbonTube ((B ξ).arc a) (s, (angle ξ a (torus Δ p) : ℂ))) →
        angle ξ a (torus Δ p) = turnAlong ξ a s * p.1
  cover : ∀ y, (∃ ξ, y ∈ region ξ) ∨ ∃ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 ∧ torus Δ p = y

variable {L : SpatialFramedLink} {κ κ₁ ν : Type} {A : ArchSystem L.toLink κ}

/-- Blocks pushed into an arch system: the used fingers end in the cones of the chosen arches, one
in each, and the tubes of the chosen strands outside their middles are the pushed tubes of the used
arcs, turned by an angle that depends only on the place along the arc. -/
structure StarLayout (S : SubArches A κ₁) (hA : L.toLink.IsOpenTubeFamily A.tube)
    (B : ν → BlockArcs) (U : ν → Set (Fin 5)) (J : ν → Set (Fin 10)) where
  /-- The push of a block. -/
  push : ν → E ≃ₜ E
  disjoint_push : Pairwise fun ξ η => Disjoint (push ξ '' starOuter) (push η '' starOuter)
  /-- The arch and the side at a finger. -/
  finger : ν → Fin 5 → κ₁ × Bool
  bijOn_finger : BijOn (fun p : ν × Fin 5 => finger p.1 p.2) {p | p.2 ∈ U p.1} univ
  push_fingerPoint : ∀ ξ, ∀ k ∈ U ξ, ∀ x ∈ openConeModel false ∪ coneBoundaryModel false,
    push ξ (fingerPoint k x) = A.arch (S.arch (finger ξ k).1) (endMap (finger ξ k).2 x)
  /-- The component of an arc. -/
  strand : ν → Fin 10 → Fin S.numComponents
  strand_notMem : ∀ ξ, ∀ a ∈ J ξ, strand ξ a ∉ range S.ring
  /-- The turn of the tube along an arc. -/
  turnAlong : ν → Fin 10 → ℝ → Circle
  exists_pos : ∀ ξ, ∀ a ∈ J ξ, ∀ (s : ℝ) (e : ℂ), ‖e‖ ≤ 1 →
    ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 →
      (∃ b : Circle, S.turn (strand ξ a) b = turnAlong ξ a s ∧
        sphereTube A.tube (S.index (strand ξ a)) (b, e) =
          toSphereThree (push ξ (ribbonTube ((B ξ).arc a) (s, e)))) ∧
        toSphereThree (push ξ (ribbonTube ((B ξ).arc a) (s, e))) ∉ A.middle ∧
        ribbonTube ((B ξ).arc a) (s, e) ∈ starInner
  exists_ribbon : ∀ j ∉ range S.ring, ∀ (b : Circle) (e : ℂ), ‖e‖ ≤ 1 →
    sphereTube A.tube (S.index j) (b, e) ∉ (S.system hA).middle →
      ∃ ξ, ∃ a ∈ J ξ, ∃ s : ℝ, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
        toSphereThree (push ξ (ribbonTube ((B ξ).arc a) (s, e))) =
          sphereTube A.tube (S.index j) (b, e)

namespace StarLayout

variable {S : SubArches A κ₁} {hA : L.toLink.IsOpenTubeFamily A.tube} {B : ν → BlockArcs}
  {U : ν → Set (Fin 5)} {J : ν → Set (Fin 10)} (Λ : StarLayout S hA B U J)

variable {Y τ : Type} [TopologicalSpace Y] {region : ν → Set Y} {face : κ₁ → Set Y}
  {H : κ₁ → Y → ℂ × ℝ} {rim : ν → Fin 10 → Set Y} {angle : ν → Fin 10 → Y → Circle}
  {torus : τ → Circle × ℂ → Y} {tri : ν → Fin 10 → τ}

/-- **The star picture of the used part.** A space in blocks with pictures in the exteriors of the
used cones and tubes is pictured in stars along the chosen arches and turned tubes, each star
inside the pushed block and each picture the block's one, pushed. -/
theorem exists_starPicture
    (P : ∀ ξ, UsedPicture (B ξ) (U ξ) (J ξ) (region ξ) (fun k => face (Λ.finger ξ k).1)
      (fun k => faceChart H (Λ.finger ξ k)) (rim ξ) (angle ξ))
    (hS : IsUsedSpace B U J Λ.finger (fun ξ => (P ξ).picture) Λ.turnAlong region face rim angle
      torus tri)
    {strand : τ → Fin S.numComponents} (hinj : Injective strand)
    (hrange : range strand = (range S.ring)ᶜ)
    (htri : ∀ ξ, ∀ a ∈ J ξ, strand (tri ξ a) = Λ.strand ξ a) :
    ∃ Q : StarPicture (S.system hA) ν τ Y,
      Q.region = region ∧ Q.face = face ∧ Q.torus = torus ∧ Q.strand = strand ∧
      (∀ ξ, Q.star ξ '' closedBall 0 1 ⊆ toSphereThree '' (Λ.push ξ '' starOuter)) ∧
      ∀ ξ y z, (P ξ).picture y = toSphereThree z → Q.picture ξ y = toSphereThree (Λ.push ξ z) := by
  classical
  set G := Λ.push
  obtain ⟨σ₀, hin, hout⟩ := exists_starModel
  choose Ĝ hĜ using fun ξ => exists_sphereHomeomorph (G ξ)
  choose Ĥ hĤ using fun ξ => exists_sphereHomeomorph (σ₀.trans (G ξ))
  choose outer ho₁ ho₂ ho₃ ho₄ using fun ξ =>
    exists_outerChart (Ĥ ξ) (b := 5000 / 5001) (by norm_num) (by norm_num)
  choose side hside using fun (t : κ₁) (b : Bool) => Λ.bijOn_finger.surjOn (mem_univ (t, !b))
  have hsideU : ∀ t b, (side t b).2 ∈ U (side t b).1 := fun t b => (hside t b).1
  have hsideF : ∀ t b, Λ.finger (side t b).1 (side t b).2 = (t, !b) := fun t b => (hside t b).2
  have side_eq : ∀ ξ, ∀ k ∈ U ξ, side (Λ.finger ξ k).1 (!(Λ.finger ξ k).2) = (ξ, k) :=
    fun ξ k hk => Λ.bijOn_finger.injOn (hside _ _).1 (x₂ := (ξ, k)) hk
      (by simp [hsideF])
  let star : ν → E → SphereThree := fun ξ v => toSphereThree (G ξ (σ₀ v))
  have hstar : ∀ ξ, (fun v => Ĥ ξ (toSphereThree v)) = star ξ := fun ξ => funext fun v => by
    rw [hĤ]; rfl
  have inner : ∀ ξ x, x ∈ starInner →
      toSphereThree (G ξ x) ∈ star ξ '' closedBall 0 (5000 / 5001) := by
    intro ξ x hx
    obtain ⟨v, hv, rfl⟩ := hin hx
    exact ⟨v, hv, rfl⟩
  have inner' : ∀ ξ x, x ∈ starInner → toSphereThree (G ξ x) ∈ star ξ '' closedBall 0 1 :=
    fun ξ x hx => image_mono (closedBall_subset_closedBall (by norm_num)) (inner ξ x hx)
  have notOuter : ∀ ξ x, x ∈ starInner → toSphereThree (G ξ x) ∉ range (outer ξ) := fun ξ x hx =>
    disjoint_right.1 (ho₄ ξ) (hstar ξ ▸ inner ξ x hx)
  have key : ∀ ζ, star ζ '' closedBall 0 1 ⊆ toSphereThree '' (G ζ '' starOuter) := by
    rintro ζ _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ (hout (mem_image_of_mem _ hv)))
  have apart : Pairwise fun ξ η =>
      Disjoint (star ξ '' closedBall 0 1) (star η '' closedBall 0 1) := fun ξ η hne =>
    ((Λ.disjoint_push hne).image (injOn_univ.2 toSphereThree_injective)
      (subset_univ _) (subset_univ _)).mono (key ξ) (key η)
  have cone : ∀ ξ, ∀ k ∈ U ξ, ∀ x ∈ openConeModel false ∪ coneBoundaryModel false,
      Ĝ ξ (toSphereThree (fingerPoint k x)) =
        (S.system hA).archMap (Λ.finger ξ k).1 (endMap (Λ.finger ξ k).2 x) :=
    fun ξ k hk x hx => by
      rw [hĜ, Λ.push_fingerPoint ξ k hk x hx]
      rfl
  have openImage : ∀ ξ, ∀ k ∈ U ξ, Ĝ ξ '' (toSphereThree '' modelCone k) =
      (S.system hA).openCone (Λ.finger ξ k).1 (!(Λ.finger ξ k).2) := by
    intro ξ k hk
    rw [modelCone, image_image, image_image, ArchSystem.openCone]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, endMap_mem_openConeModel.2 hx, (cone ξ k hk x (.inl hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : endMap (Λ.finger ξ k).2 x ∈ openConeModel false :=
        endMap_mem_openConeModel.1 (by rwa [endMap_involutive])
      exact ⟨_, hx', by simp only; rw [cone ξ k hk _ (.inl hx'), endMap_involutive]⟩
  have boundaryImage : ∀ ξ, ∀ k ∈ U ξ, Ĝ ξ '' (toSphereThree '' modelConeBoundary k) =
      (S.system hA).coneBoundary (Λ.finger ξ k).1 (!(Λ.finger ξ k).2) := by
    intro ξ k hk
    rw [modelConeBoundary, image_image, image_image, ArchSystem.coneBoundary]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, endMap_mem_coneBoundaryModel.2 hx, (cone ξ k hk x (.inr hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : endMap (Λ.finger ξ k).2 x ∈ coneBoundaryModel false :=
        endMap_mem_coneBoundaryModel.1 (by rwa [endMap_involutive])
      exact ⟨_, hx', by simp only; rw [cone ξ k hk _ (.inr hx'), endMap_involutive]⟩
  have tubeImage : ∀ ξ, Ĝ ξ '' (toSphereThree '' (B ξ).usedTubes (J ξ)) =
      (S.system hA).cutTubes ∩ star ξ '' closedBall 0 1 := by
    intro ξ
    rw [S.cutTubes_system hA]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨hy, a, ha, ⟨s, e⟩, he, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨⟨b, -, hb⟩, hmid, hmem⟩ := Λ.exists_pos ξ a ha s e he.le hy
      rw [hĜ]
      exact ⟨⟨⟨_, Λ.strand_notMem ξ a ha, (_, e), he, hb⟩,
        fun h => hmid (S.middle_system_subset hA h)⟩, inner' ξ _ hmem⟩
    · rintro q ⟨⟨⟨j, hj, ⟨b, e⟩, he, rfl⟩, hmid⟩, hq⟩
      obtain ⟨η, a, ha, s, hy, hp⟩ := Λ.exists_ribbon j hj b e (show ‖e‖ ≤ 1 from he.le) hmid
      obtain rfl : ξ = η := by
        by_contra hne
        refine disjoint_left.1 (apart hne) hq ?_
        show sphereTube A.tube (S.index j) (b, e) ∈ _
        rw [← hp]
        exact inner' η _ (Λ.exists_pos η a ha s e he.le hy).2.2
      exact ⟨_, mem_image_of_mem _ ⟨hy, a, ha, (s, e), he, rfl⟩, by rw [hĜ, hp]⟩
  have conesOf : ∀ ξ,
      (⋃ k ∈ U ξ, (S.system hA).openCone (Λ.finger ξ k).1 (!(Λ.finger ξ k).2)) =
        ⋃ (t) (b) (_ : (side t b).1 = ξ), (S.system hA).openCone t b := by
    intro ξ
    refine Subset.antisymm (iUnion₂_subset fun k hk q hq => ?_)
      (iUnion_subset fun t => iUnion_subset fun b => iUnion_subset fun hb => ?_)
    · exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2
        ⟨congrArg Prod.fst (side_eq ξ k hk), hq⟩⟩⟩
    · subst hb
      refine Subset.trans (le_of_eq ?_) (subset_iUnion₂ (side t b).2 (hsideU t b))
      rw [hsideF]
      simp
  refine ⟨{
      region := region
      isCompact_region := hS.isCompact_region
      face := face
      side := fun t b => (side t b).1
      face_subset := fun t b => ?_
      mem_face_of_mem_inter := fun ξ η hne y hy => ?_
      picture := fun ξ y => Ĝ ξ ((P ξ).picture y)
      continuousOn_picture := fun ξ =>
        (Ĝ ξ).continuous.comp_continuousOn (P ξ).continuousOn_picture
      injOn_picture := fun ξ => (Ĝ ξ).injective.comp_injOn (P ξ).injOn_picture
      star := star
      isOpenEmbedding_star := fun ξ => isOpenEmbedding_toSphereThree.comp
        ((G ξ).isOpenEmbedding.comp σ₀.isOpenEmbedding)
      outer := outer
      isOpenEmbedding_outer := ho₁
      outer_eq_star := fun ξ v hv => (ho₂ ξ v hv).trans (congrFun (hstar ξ) v)
      image_outer := fun ξ => by rw [ho₃, hstar]
      disjoint_star := apart
      cutTubes_subset := ?_
      cone_subset := fun t b => ?_
      image_picture := fun ξ => ?_
      disjoint_outer_cone := fun t b => ?_
      disjoint_outer_cutTubes := fun ξ => ?_
      mem_face_iff := fun t b y hy => ?_
      face_match := fun t y hy => ?_
      strand := strand
      injective_strand := hinj
      range_strand := hrange
      torus := torus
      continuousOn_torus := hS.continuousOn_torus
      torus_eq_imp := hS.torus_eq_imp
      exists_region := hS.exists_region
      picture_torus := fun ξ Δ p hp hmem => ?_
      cover := hS.cover }, rfl, rfl, rfl, rfl, key, fun ξ y z e => ?_⟩
  · have := hS.face_subset (side t b).1 (side t b).2 (hsideU t b)
    rwa [hsideF] at this
  · obtain ⟨c, hc, ⟨k, hkU, hk⟩, l, hlU, hl⟩ := hS.mem_face_of_mem_inter ξ η hne y hy
    have : ∀ ζ m, m ∈ U ζ → (Λ.finger ζ m).1 = c → ζ ∈ range fun b => (side c b).1 :=
      fun ζ m hm e => ⟨!(Λ.finger ζ m).2, by subst e; simp [side_eq ζ m hm]⟩
    exact ⟨c, hc, pair_subset (this ξ k hkU hk) (this η l hlU hl)⟩
  · rw [S.cutTubes_system hA]
    rintro q ⟨⟨j, hj, ⟨b, e⟩, he, rfl⟩, hmid⟩
    obtain ⟨η, a, ha, s, hy, hp⟩ := Λ.exists_ribbon j hj b e (show ‖e‖ ≤ 1 from he.le) hmid
    refine mem_iUnion.2 ⟨η, ?_⟩
    show sphereTube A.tube (S.index j) (b, e) ∈ _
    rw [← hp]
    exact inner' η _ (Λ.exists_pos η a ha s e he.le hy).2.2
  · rintro q (hq | hq)
    · have := openImage (side t b).1 (side t b).2 (hsideU t b)
      rw [hsideF, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact inner' _ _ (fingerPoint_mem_starInner _ (.inl hx))
    · have := boundaryImage (side t b).1 (side t b).2 (hsideU t b)
      rw [hsideF, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact inner' _ _ (fingerPoint_mem_starInner _ (.inr hx))
  · rw [← image_image, (P ξ).image_picture, image_compl_eq (Ĝ ξ).bijective, image_union,
      image_union, tubeImage, image_iUnion₂, image_iUnion₂]
    have : (⋃ k ∈ U ξ, Ĝ ξ '' (toSphereThree '' modelCone k)) =
        ⋃ k ∈ U ξ, (S.system hA).openCone (Λ.finger ξ k).1 (!(Λ.finger ξ k).2) :=
      iUnion₂_congr fun k hk => openImage ξ k hk
    rw [this, conesOf]
  · rw [disjoint_right]
    rintro q (hq | hq)
    · have := openImage (side t b).1 (side t b).2 (hsideU t b)
      rw [hsideF, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact notOuter _ _ (fingerPoint_mem_starInner _ (.inl hx))
    · have := boundaryImage (side t b).1 (side t b).2 (hsideU t b)
      rw [hsideF, Bool.not_not] at this
      rw [← this] at hq
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hq
      rw [hĜ]
      exact notOuter _ _ (fingerPoint_mem_starInner _ (.inr hx))
  · rw [disjoint_right, ← tubeImage]
    rintro _ ⟨_, ⟨_, ⟨hy, a, ha, ⟨s, e⟩, he, rfl⟩, rfl⟩, rfl⟩
    rw [hĜ]
    exact notOuter ξ _ (Λ.exists_pos ξ a ha s e he.le hy).2.2
  · have h1 := (P (side t b).1).mem_face_iff (side t b).2 (hsideU t b) y hy
    have h2 := boundaryImage (side t b).1 (side t b).2 (hsideU t b)
    simp only [hsideF, Bool.not_not] at h1 h2
    rw [h1, ← h2, (Ĝ _).injective.mem_set_image]
  · have at_side : ∀ b, ∃ x ∈ coneBoundaryModel false,
        x = faceChart H (t, !b) y ∧
          Ĝ (side t b).1 ((P (side t b).1).picture y) =
            (S.system hA).archMap t (endMap (!b) x) := by
      intro b
      have hy' : y ∈ face (Λ.finger (side t b).1 (side t b).2).1 := by rw [hsideF]; exact hy
      have hreg := hS.face_subset _ _ (hsideU t b) hy'
      have hpf := (P (side t b).1).picture_face _ (hsideU t b) y ⟨hreg, hy'⟩
      have hmem := ((P (side t b).1).mem_face_iff _ (hsideU t b) y hreg).1 hy'
      rw [hpf, toSphereThree_injective.mem_set_image, modelConeBoundary,
        (fingerPoint_injective _).mem_set_image] at hmem
      refine ⟨_, hmem, by rw [hsideF], ?_⟩
      rw [hpf, cone _ _ (hsideU t b) _ (.inr hmem), hsideF]
    obtain ⟨x, hx, hxe, ht⟩ := at_side true
    obtain ⟨x', hx', hxe', hf⟩ := at_side false
    refine ⟨endMap false x, endMap_mem_coneBoundaryModel (up := false) |>.2 hx, ht, ?_⟩
    rw [hf, hxe, hxe']
    congr 1
    simp [faceChart, endMap, fingerMirror, archReflection]
  · obtain ⟨hnorm, a, ha, rfl, hrim, hang⟩ := hS.torus_region ξ Δ p hp hmem
    obtain ⟨⟨s', e⟩, he, hy, hpic⟩ := ((P ξ).mem_rim_iff a ha _ hmem).1 hrim
    obtain ⟨s, hs⟩ := (P ξ).picture_rim a ha _ ⟨hmem, hrim⟩
    obtain ⟨-, rfl, rfl⟩ : a = a ∧ s' = s ∧ e = (angle ξ a (torus (tri ξ a) p) : ℂ) := by
      obtain ⟨h1, h2⟩ := (B ξ).ribbonTube_inj a a (s', e) (s, _) (by linarith [he.le])
        (by rw [Circle.norm_coe]; norm_num) (toSphereThree_injective (hpic.symm.trans hs))
      exact ⟨h1, Prod.mk.inj h2⟩
    obtain ⟨⟨b, hturn, hb⟩, hmid, hin'⟩ := Λ.exists_pos ξ a ha s' _ he.le hy
    refine ⟨hnorm, ?_, ?_, b, ?_⟩
    · simp only [hpic, hĜ]
      exact notOuter ξ _ hin'
    · simp only [hpic, hĜ]
      exact fun h => hmid (S.middle_system_subset hA h)
    · simp only [hpic, hĜ]
      rw [htri ξ a ha, ← hb, hang s' hpic, ← hturn]
      show _ = sphereTube (L := S.link.toLink) S.tube _ _
      rw [S.sphereTube_tube, Circle.coe_mul]
  · show Ĝ ξ _ = _
    rw [e, hĜ]

end StarLayout

end Canon.CraneYetter

end
