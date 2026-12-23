/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.RelTop.Links
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.DegreeInvariance

/-!
# One value relative to a topological boundary

A quantity of triangulations with signs and degrees that is invariant under changes takes the same
value on two topological triangulations of a bordism with the same boundary, the same paths to the
base point there and the fundamental signs.  No class of differentiability is asked of either.

## Main results

* `FieldTheoryResults.RelTop.eq_of_boundaryMatch_degrees`: the equality.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open FieldTheoryResults.HQFTComparison FieldTheoryResults.Orbifold
open Canon.Stellar (baseFaces push)
open HQFT.StateSum (holonomy edgeDegree)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RelTop

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {S T : TriangulationB W.carrier}

/-- A point over the boundary in one triangulation is given in the other by the same common
coordinates. -/
theorem exists_match_point {B : Set W.carrier} (M : BoundaryMatch S T B)
    (y : S.complex.stdRealization)
    (hy : ∀ i, (y : Fin S.numVertices → ℝ) i ≠ 0 → i ∈ range M.left) :
    ∃ z : T.complex.stdRealization, T.toHomeomorph z = S.toHomeomorph y ∧
      (∀ u, (z : Fin T.numVertices → ℝ) (M.right u) = (y : Fin S.numVertices → ℝ) (M.left u)) ∧
      ∀ a, (z : Fin T.numVertices → ℝ) a ≠ 0 → a ∈ range M.right := by
  classical
  obtain ⟨s, hs, ⟨hpos, hone⟩, hsupp⟩ := mem_iUnion₂.1 y.2
  set w : Fin M.card → ℝ := fun u => y.1 (M.left u)
  set z : Fin T.numVertices → ℝ := extend M.right w 0
  have hz : ∀ u, z (M.right u) = w u := M.right.injective.extend_apply _ _
  have hz0 : ∀ a, a ∉ range M.right → z a = 0 := fun a ha => extend_apply' _ _ _ ha
  have hsum : ∑ u, w u = 1 := by
    rw [← hone]
    exact Fintype.sum_of_injective M.left M.left.injective _ _
      (fun i hi => by_contra fun h => hi (hy i h)) fun _ => rfl
  set F := Finset.univ.filter fun u => w u ≠ 0
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hF : F.image M.left ∈ S.faces := by
    refine S.down_closed s hs _ (fun i hi => ?_)
      ⟨M.left u₀, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩)⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
    exact by_contra fun h => (Finset.mem_filter.1 hu).2 (hsupp _ h)
  have hzmem : z ∈ closedFace (F.image M.right) := by
    refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
    · by_cases h : a ∈ range M.right
      · obtain ⟨u, rfl⟩ := h
        exact hz u ▸ hpos _
      · exact (hz0 a h).ge
    · rw [← hsum]
      exact (Fintype.sum_of_injective M.right M.right.injective _ _
        (fun a h => hz0 a h) fun u => (hz u).symm).symm
    · by_cases h : a ∈ range M.right
      · obtain ⟨u, rfl⟩ := h
        rw [hz]
        exact by_contra fun hne => ha
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))
      · exact hz0 a h
  refine ⟨⟨z, mem_iUnion₂.2 ⟨_, (M.mem_iff F).1 hF, hzmem⟩⟩, ?_, hz,
    fun a ha => by_contra fun h => ha (hz0 a h)⟩
  exact (M.apply_eq y _ hy (fun a ha => by_contra fun h => ha (hz0 a h))
    fun u => (hz u).symm).symm

variable (M : BoundaryMatch S T ((𝓡∂ (2 + 1)).boundary W.carrier))

open Classical in
/-- The common vertices of the first triangulation span its boundary. -/
theorem isBoundaryVertexSet_left : IsBoundaryVertexSet (m := 2) S (Finset.univ.image M.left) :=
  fun y => (M.mem_left y).trans (forall₂_congr fun i _ => by simp)

open Classical in
/-- A homeomorphism of the complexes over the identity of the boundary keeps the named carriers
there. -/
theorem support_agree_of_match {θ : Fin S.numVertices ↪ ℕ} {θ' : Fin T.numVertices ↪ ℕ}
    (hθ : ∀ u, θ' (M.right u) = θ (M.left u))
    (hθ' : ∀ a, θ' a ∈ (Finset.univ.image M.left).image θ → a ∈ range M.right)
    (g : Canon.PLHomeomorph S.complex T.complex)
    {cc : C(S.complex.stdRealization, T.complex.stdRealization)}
    (hcc : ∀ y, (cc y : Fin T.numVertices → ℝ) = g.toFun y.1)
    (hfix : ∀ y, S.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier →
      T.toHomeomorph (cc y) = S.toHomeomorph y)
    (x : Fin S.numVertices → ℝ) (hx : x ∈ Canon.geometricRealization S.complex)
    (hor : (Finset.univ.filter (x · ≠ 0)).image θ ⊆ (Finset.univ.image M.left).image θ ∨
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ (Finset.univ.image M.left).image θ) :
    (Finset.univ.filter (x · ≠ 0)).image θ =
      (Finset.univ.filter (g.toFun x · ≠ 0)).image θ' := by
  let z : S.complex.stdRealization := ⟨x, hx⟩
  have hz : ∀ i, x i ≠ 0 → i ∈ range M.left := by
    rcases hor with h | h
    · intro i hi
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1
        (h (Finset.mem_image_of_mem θ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
      exact ⟨u, θ.injective e⟩
    · obtain ⟨y, hy, -, hys⟩ := exists_match_point M.symm (cc z) fun a ha => hθ' a
        (h (Finset.mem_image_of_mem θ' (Finset.mem_filter.2 ⟨Finset.mem_univ a, hcc z ▸ ha⟩)))
      have e : cc y = cc z :=
        T.toHomeomorph.injective ((hfix y ((M.mem_left y).2 hys)).trans hy)
      obtain rfl : y = z := Subtype.ext (g.leftInvOn.injOn y.2 z.2
        (((hcc y).symm.trans (congrArg Subtype.val e)).trans (hcc z)))
      exact hys
  obtain ⟨z', hz', hzu, hzs⟩ := exists_match_point M z hz
  have hgx : g.toFun x = (z' : Fin T.numVertices → ℝ) :=
    (hcc z).symm.trans (congrArg Subtype.val
      (T.toHomeomorph.injective ((hfix z ((M.mem_left z).2 hz)).trans hz'.symm)))
  rw [hgx]
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨u, rfl⟩ := hz i hi
    exact ⟨M.right u, (hzu u).trans_ne hi, hθ u⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := hzs a ha
    exact ⟨M.left u, (hzu u).symm.trans_ne ha, (hθ u).symm⟩

/-- The triangulation in the sense of the lemmas on three-manifolds. -/
abbrev asCanon {N : Type} [TopologicalSpace N] (R : TriangulationB N) : Canon.Triangulation N :=
  ⟨R.numVertices, R.complex, R.toHomeomorph⟩

/-- The carrier of a bordism is a topological manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_carrier (W : BordismB X Y) :
    Canon.IsTopologicalManifoldWithBoundary 3 W.carrier := by
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  exact Canon.isTopologicalManifoldWithBoundary_of_chartedSpace

open Classical in
/-- A set of boundary vertices read in the topological boundary. -/
theorem mem_manifoldBoundary_iff {R : TriangulationB W.carrier} {B : Finset (Fin R.numVertices)}
    (hB : IsBoundaryVertexSet (m := 2) R B) (x : Canon.geometricRealization (asCanon R).complex) :
    (asCanon R).homeo x ∈ Canon.manifoldBoundary 3 W.carrier ↔ ∀ i, x.1 i ≠ 0 → i ∈ B := by
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  rw [Canon.manifoldBoundary_eq_boundary]
  exact hB x

open Classical in
/-- A face inside the boundary has at most three vertices. -/
theorem card_le_three {R : TriangulationB W.carrier} {B : Finset (Fin R.numVertices)}
    (hB : IsBoundaryVertexSet (m := 2) R B) {s : Finset (Fin R.numVertices)} (hs : s ∈ R.faces)
    (hsB : s ⊆ B) : s.card ≤ 3 := by
  have hM := isTopologicalManifoldWithBoundary_carrier W
  obtain ⟨x, hx, hpos⟩ := exists_point_supported (T := asCanon R) hs
  have hxb := ((asCanon R).mem_plBoundary_iff hM
    ⟨x.1, (asCanon R).mem_space_geometricComplex x⟩).2 ((mem_manifoldBoundary_iff hB x).2
      fun i hi => hsB (by_contra fun h => hi (hx.2 i h)))
  obtain ⟨F, hF, hsF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset
    ((asCanon R).isPLManifoldSet_geometricComplex hM) hs
    (Canon.mem_openFace_map_unitVertex hx hpos) hxb
  obtain ⟨_, -, -, hF3⟩ := (Canon.TetraComplex.mem_triangles _).1 hF.1
  exact hF3 ▸ Finset.card_le_card hsF

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {G : Type*} [Group G]
  (conc : FundamentalGroup.Concat Z z₀ ≃* G) {α : Sort*}
  {v : ∀ T : TriangulationB W.carrier, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

open Classical in
/-- **One value relative to a topological boundary.** -/
theorem eq_of_boundaryMatch_degrees (hv : IsChangeInvariant (d := 2) W.orientation v)
    [Nonempty W.carrier]
    (hlt : ∀ u w, {M.left u, M.left w} ∈ S.faces → M.left u < M.left w → M.right u < M.right w)
    {ε : S.Simplex 3 → ℤˣ} (hε : IsFundamentalCycle W.orientation (S.signedChain ε))
    {ε' : T.Simplex 3 → ℤˣ} (hε' : IsFundamentalCycle W.orientation (T.signedChain ε'))
    (h : C(W.carrier, Z)) (γ : ∀ a, Path (h (S.vertex a)) z₀)
    (γ' : ∀ a, Path (h (T.vertex a)) z₀)
    (hγ : ∀ u, ∃ e : S.vertex (M.left u) = T.vertex (M.right u),
      holonomy conc h (γ (M.left u)) (γ' (M.right u)) ((Path.refl _).cast rfl e.symm) = 1) :
    v T ε' (edgeDegree conc T h γ') = v S ε (edgeDegree conc S h γ) := by
  obtain ⟨g, cc, hcc, hfix, hH⟩ := exists_plHomeomorph_rel M
  obtain ⟨θ', hθ', hθ'lt⟩ := exists_names (N := S.numVertices) M.left.injective M.right.injective
  let θ : Fin S.numVertices ↪ ℕ := Fin.valEmbedding
  set P : Finset ℕ := (Finset.univ.image M.left).image θ with hPdef
  have hmemι : ∀ i, θ i ∈ P → ∃ u, M.left u = i := fun i hi => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hi
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨u, θ.injective e⟩
  have hmemκ : ∀ a, θ' a ∈ P → a ∈ range M.right := fun a ha => hθ'lt a (by
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 ha
    exact e ▸ j.isLt)
  have hPT : (Finset.univ.image M.right).image θ' = P := by
    rw [hPdef, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hθ' u
  have hagree := support_agree_of_match M (θ := θ) hθ' hmemκ g hcc hfix
  have hB := isBoundaryVertexSet_left M
  have hB' : IsBoundaryVertexSet (m := 2) T (Finset.univ.image M.right) :=
    isBoundaryVertexSet_left M.symm
  -- the links at the boundary
  have hM := isTopologicalManifoldWithBoundary_carrier W
  have hlink : ∀ u ∈ P, {u} ∈ Pachner.rename θ (baseFaces S.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ (baseFaces S.complex)) {u}) := fun u hu _ => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact isConeable_link (T := asCanon S) θ hM (mem_manifoldBoundary_iff hB) hi
  have hlink' : ∀ u ∈ P, {u} ∈ Pachner.rename θ' (baseFaces T.complex) →
      IsConeable P (Pachner.link (Pachner.rename θ' (baseFaces T.complex)) {u}) := fun u hu _ => by
    rw [← hPT] at hu ⊢
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact isConeable_link (T := asCanon T) θ' hM (mem_manifoldBoundary_iff hB') hi
  -- degrees on the names
  have hnames : ∀ {R : TriangulationB W.carrier} (η : Fin R.numVertices ↪ ℕ)
      (d : Fin R.numVertices → Fin R.numVertices → G),
      ∃ D : Option ℕ → Option ℕ → G, ∀ a b, D (some (η a)) (some (η b)) = d a b := fun {R} η d =>
    ⟨extend (some ∘ η) (fun a => extend (some ∘ η) (d a) 1) 1, fun a b => by
      have hη := (Option.some_injective ℕ).comp η.injective
      rw [show some (η a) = (some ∘ η) a from rfl, hη.extend_apply]
      exact hη.extend_apply _ _ b⟩
  obtain ⟨D, hD⟩ := hnames θ (edgeDegree conc S h γ)
  obtain ⟨D', hD'⟩ := hnames θ' (edgeDegree conc T h γ')
  have hflat := isFlatOff_of_eq_edgeDegree (P := P) conc θ γ fun a b _ => hD a b
  have hflat' := isFlatOff_of_eq_edgeDegree (P := P) conc θ' γ' fun a b _ => hD' a b
  have hgauge : GaugeAlong P θ θ' g D D' :=
    gaugeAlong_of_homotopicRel conc h θ θ' g hagree hcc hH (ρ := id) (r := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) (ρ' := id) (r' := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) γ γ'
      (fun a ha => by
        obtain ⟨u, rfl⟩ := hmemι a ha
        exact vertex_mem_boundary hB (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      (fun a b ha e => by
        obtain ⟨u, rfl⟩ := hmemι a ha
        obtain rfl : b = M.right u := θ'.injective (e.trans (hθ' u).symm)
        exact hγ u)
      (fun a b _ => hD a b) fun a b _ => hD' a b
  -- the chain of changes
  let p : NamedTriangulation W.carrier ℕ := ⟨S, θ⟩
  let p' : NamedTriangulation W.carrier ℕ := ⟨T, θ'⟩
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) :=
    sphereLinks_coned (T := asCanon S) θ hM (mem_manifoldBoundary_iff hB)
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain p.isFiniteComplex_faces
    (isRelativeCycle_push_signedTuples hB hε θ)
  have hne : ∀ R : TriangulationB W.carrier, Nonempty (Fin R.numVertices) := fun R => by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simpa using (realization_subset_stdSimplex R.complex
      (R.toHomeomorph.symm (Classical.arbitrary W.carrier)).2).2
  have := hne S
  have := hne T
  have hfaces : ∀ {r : Finset ℕ}, r ∈ boundaryPart P (Pachner.rename θ (baseFaces S.complex)) →
      ∃ s : Finset (Fin M.card), (s = ∅ ∨ s.image M.left ∈ S.faces) ∧
        r = (s.image M.left).image θ := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsP⟩
    have e : (Finset.univ.filter fun u => M.left u ∈ s).image M.left = s := Finset.ext fun i => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hi =>
        let ⟨u, e⟩ := hmemι i (hsP (Finset.mem_image_of_mem θ hi))
        ⟨u, e.symm ▸ hi, e⟩⟩
    refine ⟨_, ?_, by rw [e]⟩
    rcases hs with rfl | hs
    · exact Or.inl (Finset.image_eq_empty.1 e)
    · exact Or.inr (e.symm ▸ hs)
  obtain ⟨z, χ, χ', q, C', hcar, hzC, hzC', hC', hch⟩ :=
    exists_labelledChain_transport (P := P) (n := 2 + 1) (by omega) θ θ' g hagree hlink hlink'
      (fun b hb => by
        obtain ⟨s, hs, rfl⟩ := hfaces hb
        rw [Finset.card_image_of_injective _ θ.injective]
        rcases hs with rfl | hs
        · simp
        · exact card_le_three hB hs (Finset.image_subset_image (Finset.subset_univ s)))
      hlinks hflat hflat'
      (fun a b hab => by
        obtain ⟨s, hs, e⟩ := hfaces hab
        have hmem : ∀ c ∈ ({a, b} : Finset ℕ), ∃ u ∈ s, θ (M.left u) = c := fun c hc => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (e ▸ hc)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
          exact ⟨u, hu, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hmem a (by simp)
        obtain ⟨w, hw, rfl⟩ := hmem b (by simp)
        have hSuw : ({u, w} : Finset _).image M.left ∈ S.faces :=
          S.down_closed _ (hs.resolve_left (Finset.ne_empty_of_mem hu)) _
            (Finset.image_subset_image
              (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)))
            ((Finset.insert_nonempty _ _).image _)
        have hbdv : ∀ u, S.vertex (M.left u) ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun u =>
          vertex_mem_boundary hB (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        have hPu : ∀ u, θ (M.left u) ∈ P := fun u =>
          Finset.mem_image_of_mem θ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        rw [hD, show θ (M.left u) = θ' (M.right u) from (hθ' u).symm,
          show θ (M.left w) = θ' (M.right w) from (hθ' w).symm, hD']
        exact edgeDegree_eq_of_ends conc θ θ' g hagree hcc hH h γ γ' (hθ' u) (hθ' w) (hPu u)
          (hPu w) (hbdv u) (hbdv w) (by simpa using hSuw)
          (by simpa using (M.mem_iff {u, w}).1 hSuw) (hγ u) (hγ w))
      hgauge hC
  have hinj : Injective (push θ : ((Fin (2 + 1 + 1) → Fin S.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples S ε := hinj (hzC.trans hCb)
  have hface : ∀ {R : TriangulationB W.carrier} {η : Fin R.numVertices ↪ ℕ}
      {j : Fin M.card → Fin R.numVertices},
      IsBoundaryVertexSet (m := 2) R (Finset.univ.image j) → (∀ a, η a ∈ P → a ∈ range j) →
      ∀ {b : Finset (Fin R.numVertices)}, b.image η ⊆ P → ∀ y : R.complex.stdRealization,
      (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun {R η j} hR hη b hb y hy =>
    (hR y).2 fun a ha => by
      obtain ⟨u, rfl⟩ := hη a (hb (Finset.mem_image_of_mem η
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy ha)))
      exact Finset.mem_image_of_mem j (Finset.mem_univ u)
  have hχ' : push χ' z = signedTuples T ε' :=
    push_eq_signedTuples_of_homotopicRel hε hε' hcar.mapDomain_swap (q := g.toFun ∘ q)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb => ⟨hface hB hmemι hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb => ⟨hface hB' hmemκ hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hH hχ
  -- compare the ends
  have hbd := mem_boundary_iff_inFaces θ hB
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch (isFiniteComplex_coned p.isFiniteComplex_faces) hlinks hnone base_coned.symm
    base_coned.symm (isTopCycle_coe hC) hflat hbd ?_ ?_ hε ?_ hε' ?_) ?_)
  · exact congrArg (v T ε') (funext fun a => funext fun b => (hD' a b).symm)
  · -- the same points of the boundary
    intro y y' hy e
    obtain ⟨z', hz', hzu, hzs⟩ := exists_match_point M y ((M.mem_left y).1 ((hbd y).2 hy))
    refine hz'.symm.trans (congrArg T.toHomeomorph (Subtype.ext (funext fun a => ?_)))
    have hy' : ∀ a, (y' : Fin T.numVertices → ℝ) a = p.coord y (θ' a) := fun a =>
      (p'.coord_name y' a).symm.trans (congrFun e _).symm
    by_cases ha : a ∈ range M.right
    · obtain ⟨u, rfl⟩ := ha
      rw [hzu, hy', hθ' u]
      exact (p.coord_name y (M.left u)).symm
    · rw [show (z' : Fin T.numVertices → ℝ) a = 0 from by_contra fun h => ha (hzs a h), hy']
      by_contra hne
      obtain ⟨r, hr, -, hsupp, -⟩ := hy
      exact ha (hmemκ a ((mem_apexFaces_coned_iff.1 hr).2
        (by_contra fun hn => hne (hsupp _ hn).symm)))
  · -- the same order on the edges of the boundary
    intro i j i' j' hi hj hbe hij
    obtain ⟨hf, hsub⟩ := mem_apexFaces_coned_iff.1 hbe
    obtain ⟨u, rfl⟩ := hmemι i (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, rfl⟩ := hmemι j (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl : M.right u = i' := θ'.injective ((hθ' u).trans hi)
    obtain rfl : M.right w = j' := θ'.injective ((hθ' w).trans hj)
    refine hlt u w ?_ hij
    obtain ⟨r, hr, he⟩ := hf
    have he' : r.image θ = ({M.left u, M.left w} : Finset _).image θ :=
      (show r.image θ = _ from he).trans (by rw [Finset.image_insert, Finset.image_singleton])
    obtain rfl := Finset.image_injective θ.injective he'
    exact hr.resolve_left (Finset.insert_nonempty _ _).ne_empty
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun (hzC'.symm.trans
      (congrArg (push θ') hχ')) f)
  · exact congrArg (v S ε) (funext fun a => funext fun b => hD a b)

end FieldTheoryResults.RelTop

end
