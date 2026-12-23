/-
A drawn ribbon graph near the faces of the cube, read in the collars of its bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.CGP.GluingExists.EndGerm

/-!
# A drawn graph near a face

A graph coloured by a category has at each marked point of an end a germ of a diffeomorphism of
the plane with the surface and a monotone height, and a small part of the collar meets the graph
over the marked points only.

## Main definitions

* `DGGPR.Gluing.FaceGerm`: the germ of a product end.

## Main results

* `DGGPR.Gluing.exists_topGerms`, `DGGPR.Gluing.exists_bottomGerms`: the germs at the two ends.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory Set Filter Manifold
open CGP (nearLevel mem_nearLevel_iff convex_nearLevel isOpen_nearLevel exists_eq_height_near_face
  exists_height_of_product)

noncomputable section

universe v u

namespace DGGPR.Gluing

variable {C : Type u} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The germ at the point `a` of a face of an embedding that is a product with a collar there,
over the marked point `p`. -/
structure FaceGerm (c : EuclideanHalfSpace 1 × F.carrier → X) (N : Set (ℝ × ℝ × ℝ))
    (φ : ℝ × ℝ × ℝ → X) (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (p : MarkedPoint C F) where
  /-- A neighbourhood of the position in the square. -/
  dom : Set (ℝ × ℝ)
  /-- The germ. -/
  map : ℝ × ℝ → F.carrier
  /-- The width of the slab. -/
  width : ℝ
  /-- The collar parameter as a function of the height. -/
  height : ℝ → ℝ
  isOpen_dom : IsOpen dom
  mem_dom : a.1 ∈ dom
  dom_subset : dom ⊆ openSquare
  map_eq : map a.1 = p.pt
  mfderiv_map : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) map a.1 a.2.1 = p.vec
  contMDiffOn_map : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ map dom
  bijective_map : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) map a.1)
  contDiffOn_height : ContDiffOn ℝ ∞ height (nearLevel top width)
  height_pos : ∀ z ∈ nearLevel top width, 0 < height z
  height_deriv : ∀ z ∈ nearLevel top width, 0 < -(outward top * deriv height z)
  height_small : ∀ e > 0, ∃ z ∈ nearLevel top width, height z < e
  product : ∀ q ∈ dom, ∀ z ∈ nearLevel top width,
    (q.1, q.2, z) ∈ N ∧ φ (q.1, q.2, z) = c (halfLineMk (height z), map q)

namespace FaceGerm

variable {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
  {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
  (G : FaceGerm c N φ top a p)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
/-- The height takes every small positive value. -/
theorem exists_height_eq {z₁ : ℝ} (hz₁ : z₁ ∈ nearLevel top G.width) {u : ℝ} (hu : 0 < u)
    (hu₁ : u ≤ G.height z₁) : ∃ z ∈ nearLevel top G.width, G.height z = u := by
  obtain ⟨z₀, hz₀, h₀⟩ := G.height_small u hu
  exact (convex_nearLevel top G.width).isPreconnected.intermediate_value hz₀ hz₁
    G.contDiffOn_height.continuousOn ⟨h₀.le, hu₁⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
include G in
/-- Germs of one embedding over the same point are at the same position. -/
theorem position_eq (hφi : InjOn φ N) {b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {q : MarkedPoint C F} (H : FaceGerm c N φ top b q) (hpq : p.pt = q.pt) : a.1 = b.1 := by
  obtain ⟨z₁, hz₁, -⟩ := G.height_small 1 one_pos
  obtain ⟨z₂, hz₂, -⟩ := H.height_small 1 one_pos
  have hu : 0 < min (G.height z₁) (H.height z₂) := lt_min (G.height_pos _ hz₁) (H.height_pos _ hz₂)
  obtain ⟨z, hz, e⟩ := G.exists_height_eq hz₁ hu (min_le_left _ _)
  obtain ⟨z', hz', e'⟩ := H.exists_height_eq hz₂ hu (min_le_right _ _)
  obtain ⟨h1, h2⟩ := G.product a.1 G.mem_dom z hz
  obtain ⟨h3, h4⟩ := H.product b.1 H.mem_dom z' hz'
  have he := hφi h1 h3 (by rw [h2, h4, G.map_eq, H.map_eq, e, e', hpq])
  simp only [Prod.mk.injEq] at he
  exact Prod.ext he.1 he.2.1

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
include G in
/-- Germs of one embedding at the same position are over the same point. -/
theorem pt_eq (hinj : Function.Injective c) {b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {q : MarkedPoint C F} (H : FaceGerm c N φ top b q) (hab : a.1 = b.1) : p.pt = q.pt := by
  obtain ⟨u, hu, -⟩ := G.height_small 1 one_pos
  obtain ⟨v, hv, -⟩ := H.height_small 1 one_pos
  obtain ⟨h1, h2, h3⟩ := mem_nearLevel_iff.1 hu
  obtain ⟨h4, h5, h6⟩ := mem_nearLevel_iff.1 hv
  obtain ⟨w, hw, hw'⟩ : ∃ w, w ∈ nearLevel top G.width ∧ w ∈ nearLevel top H.width := by
    cases top
    · exact ⟨min u v, mem_nearLevel_iff.2 ⟨lt_min h1 h4, min_lt_of_left_lt h2,
        min_lt_of_left_lt h3⟩, mem_nearLevel_iff.2 ⟨lt_min h1 h4, min_lt_of_right_lt h5,
        min_lt_of_right_lt h6⟩⟩
    · exact ⟨max u v, mem_nearLevel_iff.2 ⟨lt_max_of_lt_left h1, max_lt h2 h5,
        lt_max_of_lt_left h3⟩, mem_nearLevel_iff.2 ⟨lt_max_of_lt_right h4, max_lt h2 h5,
        lt_max_of_lt_right h6⟩⟩
  have h := (G.product a.1 G.mem_dom w hw).2.symm.trans
    ((show ((a.1.1, a.1.2, w) : ℝ × ℝ × ℝ) = (b.1.1, b.1.2, w) by rw [hab]) ▸
      (H.product b.1 H.mem_dom w hw').2)
  rw [G.map_eq, H.map_eq] at h
  exact (Prod.mk.inj (hinj h)).2

end FaceGerm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {F' : ClosedOrientedManifold 2} {A B : Boundary C}

/-- **A drawing near a face.**  Germs at the points of the face, and a part of the collar into
which only the segments over these points go. -/
theorem exists_faceGerms [T2Space X] (D : Diagram A B) (top : Bool)
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F'.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) (hdisj : Disjoint (range c) (range c'))
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} (hN : IsOpen N)
    (hsub : D.support ∩ openCube ⊆ N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) (hne : ∀ z ∈ N, ∀ y, φ z ≠ c (halfLineMk 0, y))
    {P : Set (MarkedPoint C F)} (hP : P.Finite)
    (hpts : ∀ a ∈ (if top then B else A).pts, ∃ p ∈ P, IsProductEnd c N φ top a p)
    (hpts' : ∀ a ∈ (if !top then B else A).pts, ∃ q, IsProductEnd c' N φ (!top) a q) :
    ∃ ε > (0 : ℝ),
      (∀ a ∈ (if top then B else A).pts, ∀ p ∈ P, IsProductEnd c N φ top a p →
        ∃ G : FaceGerm c N φ top a p,
          (∃ z ∈ nearLevel top G.width, ε < G.height z) ∧
          (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ nearLevel top G.width,
            D.strand ρ s = (a.1.1, a.1.2, z) → D.IsVerticalAt top ρ s) ∧
          (∀ z ∈ nearLevel top G.width, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
            D.strand ρ s = (a.1.1, a.1.2, z)) ∧
          ∀ i, ∀ q ∈ unitSquare, ∀ z ∈ nearLevel top G.width,
            D.plaque i q ≠ (a.1.1, a.1.2, z)) ∧
      ∀ x ∈ D.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε → φ x = c q →
        ∃ a ∈ (if top then B else A).pts, ∃ p ∈ P, IsProductEnd c N φ top a p ∧ q.2 = p.pt := by
  classical
  obtain ⟨η₀, hη₀, hvert, hplq, hcov⟩ := D.exists_nearFace top
  obtain ⟨η₁, hη₁, hvert', hplq', -⟩ := D.exists_nearFace (!top)
  -- germs at the points
  have hg : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, ∀ p, IsProductEnd c N φ top a p →
      a ∈ (if top then B else A).pts → ∃ G : FaceGerm c N φ top a p, G.width ≤ η₀ := by
    intro a p h ha
    obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr₀⟩ := h
    obtain ⟨η, κ, -, hηη₀, hgs, hgb, -, hκ, hκ0, hκd, hκs, hpr⟩ :=
      exists_height_of_product hU haU hδ hk hk01 hlim hpr₀ hc hinj hN hφ hφd hφi hη₀.1
    exact ⟨{
      dom := U ∩ openSquare
      map := g
      width := η
      height := κ
      isOpen_dom := hU.inter (isOpen_Ioo.prod isOpen_Ioo)
      mem_dom := ⟨haU, (if top then B else A).mem_openSquare a ha⟩
      dom_subset := inter_subset_right
      map_eq := hga
      mfderiv_map := hgv
      contMDiffOn_map := hgs.mono inter_subset_left
      bijective_map := hgb
      contDiffOn_height := hκ
      height_pos := hκ0
      height_deriv := hκd
      height_small := hκs
      product := fun q hq => hpr q hq.1 }, hηη₀⟩
  choose G hG using hg
  have hbig : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ (if top then B else A).pts, ∀ p ∈ P,
      ∀ h : IsProductEnd c N φ top a p, ∀ ha : a ∈ (if top then B else A).pts,
      ∃ z ∈ nearLevel top (G a p h ha).width, ε < (G a p h ha).height z := by
    refine (eventually_all_finite (if top then B else A).finite).2 fun a ha =>
      (eventually_all_finite hP).2 fun p _ => ?_
    by_cases h : IsProductEnd c N φ top a p
    · obtain ⟨z, hz, -⟩ := (G a p h ha).height_small 1 one_pos
      filter_upwards [Ioo_mem_nhdsGT ((G a p h ha).height_pos z hz)] with ε hε h' ha'
      exact ⟨z, hz, hε.2⟩
    · exact Eventually.of_forall fun ε h' => absurd h' h
  -- one distance from the two faces
  choose π hπP hπend using hpts
  have hother : ∀ a ∈ (if !top then B else A).pts, ∃ η > (0 : ℝ), ∀ z ∈ nearLevel (!top) η,
      φ (a.1.1, a.1.2, z) ∈ range c' := by
    intro a ha
    obtain ⟨q, -, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, -, -, hq⟩ := hpts' a ha
    obtain ⟨η, hη, hk'⟩ := exists_eq_height_near_face hδ hk hk01 (!top) hlim
    refine ⟨η, hη.1, fun z hz => ?_⟩
    have hd : outward (!top) * (level (!top) - z) ∈ Ioo 0 η := by
      refine ⟨?_, hz.2⟩
      cases top <;> simp [outward, level] <;> linarith [hz.1.1, hz.1.2]
    obtain ⟨u, hu, e⟩ := hk' _ hd
    have e' : k u = z := e.trans (by cases top <;> simp [outward, level])
    rw [← e', (hq a.1 haU u hu).2]
    exact mem_range_self _
  choose! ζ hζ hζr using hother
  obtain ⟨η, hη, hηle⟩ : ∃ η > (0 : ℝ), η ≤ η₀ ∧ η ≤ η₁ ∧
      (∀ a ∈ (if !top then B else A).pts, η ≤ ζ a) ∧
      ∀ a, ∀ ha : a ∈ (if top then B else A).pts,
        η ≤ (G a (π a ha) (hπend a ha) ha).width := by
    have hle : ∀ x : ℝ, 0 < x → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ x := fun x hx =>
      nhdsWithin_le_nhds (Iic_mem_nhds hx)
    have hG' : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a ∈ (if top then B else A).pts,
        ∀ ha : a ∈ (if top then B else A).pts, η ≤ (G a (π a ha) (hπend a ha) ha).width := by
      refine (eventually_all_finite (if top then B else A).finite).2 fun a ha => ?_
      obtain ⟨z, hz, -⟩ := (G a (π a ha) (hπend a ha) ha).height_small 1 one_pos
      refine (hle _ (lt_trans ?_ hz.2)).mono fun η h _ => h
      cases top <;> simp [outward, level] <;> linarith [hz.1.1, hz.1.2]
    obtain ⟨η, ⟨h1, h2, h3, h4⟩, h5⟩ := (((hle _ hη₀.1).and ((hle _ hη₁.1).and
      (((eventually_all_finite (if !top then B else A).finite).2 fun a ha => hle _ (hζ a ha)).and
        hG'))).and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h1, h2, h3, fun a ha => h4 a ha ha⟩
  obtain ⟨hη0, hη1, hηζ, hηG⟩ := hηle
  -- away from the faces the drawing avoids a part of the collar
  set K := D.support ∩ {z | η ≤ depth top z ∧ η ≤ depth (!top) z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.inter_right ?_ ((isClosed_le continuous_const (continuous_depth top)).inter
      (isClosed_le continuous_const (continuous_depth (!top))))
    exact (isCompact_iUnion fun ρ => isCompact_Icc.image
      (D.strand_contDiff ρ).continuous).union (isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous)
  have hKcube : K ⊆ openCube := by
    rintro z ⟨hz | hz, h1, h2⟩
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz
      refine D.strand_mem_openCube ρ s hs fun e he hse => ?_
      obtain ⟨tp, a, -, -, -, hv, -, -⟩ := D.free_end (ρ, e) he
      subst hse
      have hd : depth tp (D.strand ρ (level e)) = 0 := by simp [hv, depth]
      rcases Bool.eq_or_eq_not tp top with rfl | rfl <;> linarith
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact D.plaque_mem_openCube c q hq
  have hKN : K ⊆ N := fun z hz => hsub ⟨hz.1, hKcube hz⟩
  have havoid : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Disjoint (φ '' K) (c '' {q | halfLineCoord q.1 ≤ ε}) := by
    have hQ : IsClosed (φ '' K) :=
      (hKc.image_of_continuousOn (hφ.continuousOn.mono hKN)).isClosed
    obtain ⟨V, U, hV, -, h0, hU, hUV⟩ := generalized_tube_lemma
      (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := F.carrier))
      (hQ.isOpen_compl.preimage hc.contMDiff.continuous)
      (by
        rintro ⟨u, y⟩ ⟨rfl, -⟩ ⟨z, hz, hzy⟩
        exact hne z (hKN hz) y hzy)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (hV.preimage continuous_halfLineMk) 0
      (h0 rfl)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨⟨u, y⟩, hu, rfl⟩ hmem
    have huV : u ∈ V := by
      rw [← halfLineMk_coord u]
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (halfLineCoord_nonneg u)]
      exact lt_of_le_of_lt hu hε.2
    exact hUV (show (u, y) ∈ V ×ˢ U from ⟨huV, hU (mem_univ y)⟩) hmem
  obtain ⟨ε, ⟨hεb, hεK⟩, hε⟩ := ((hbig.and havoid).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun a ha p hp h => ⟨G a p h ha, hεb a ha p hp h ha, ?_, ?_, ?_⟩, ?_⟩
  · intro ρ s hs z hz e
    have hcube : D.strand ρ s ∈ openCube :=
      e ▸ ⟨(if top then B else A).mem_openSquare a ha, hz.1⟩
    refine hvert ρ s hs hcube ?_
    rw [e]
    exact hz.2.trans_le (hG a p h ha)
  · intro z hz
    obtain ⟨ρ, s, hs, e⟩ := hcov a ha (outward top * (level top - z))
      ⟨by cases top <;> simp [outward, level] <;> linarith [hz.1.1, hz.1.2],
        hz.2.trans_le (hG a p h ha)⟩
    refine ⟨ρ, s, Ioo_subset_Icc_self hs, e.trans ?_⟩
    cases top <;> simp [outward, level]
  · intro i q hq z hz e
    have h1 := hplq i q hq
    rw [e] at h1
    exact not_lt.2 h1 (hz.2.trans_le (hG a p h ha))
  · rintro x ⟨hxs, hxc⟩ q hq e
    by_cases hxK : x ∈ K
    · exact absurd ⟨q, hq, e.symm⟩ (Set.disjoint_left.1 hεK ⟨x, hxK, rfl⟩)
    rcases hxs with hx | hx
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hx
      by_cases h1 : η ≤ depth top (D.strand ρ s)
      · have h2 : depth (!top) (D.strand ρ s) < η :=
          not_le.1 fun h2 => hxK ⟨Or.inl hx, h1, h2⟩
        obtain ⟨a, ha, ex, ey, -⟩ := hvert' ρ s hs hxc (h2.trans_le hη1)
        have hm := hζr a ha (D.strand ρ s).2.2 ⟨hxc.2, h2.trans_le (hηζ a ha)⟩
        rw [← ex, ← ey] at hm
        exact absurd hm (Set.disjoint_left.1 hdisj ⟨q, e.symm⟩)
      · obtain ⟨a, ha, ex, ey, -⟩ := hvert ρ s hs hxc ((not_le.1 h1).trans_le hη0)
        set H := G a (π a ha) (hπend a ha) ha
        have hm := (H.product a.1 H.mem_dom (D.strand ρ s).2.2
          ⟨hxc.2, (not_le.1 h1).trans_le (hηG a ha)⟩).2
        rw [H.map_eq, ← ex, ← ey] at hm
        exact ⟨a, ha, π a ha, hπP a ha, hπend a ha, congrArg Prod.snd (hinj (e.symm.trans hm))⟩
    · obtain ⟨c₀, w, hw, rfl⟩ := mem_iUnion.1 hx
      exact absurd ⟨Or.inr hx, hη0.trans (hplq c₀ w hw), hη1.trans (hplq' c₀ w hw)⟩ hxK

/-- What is known of the germ at a marked point. -/
def IsGoodGerm (D : Diagram A B) {c : EuclideanHalfSpace 1 × F.carrier → X}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (G : FaceGerm c N φ top a p) (ε : ℝ) : Prop :=
  (∃ z ∈ nearLevel top G.width, ε < G.height z) ∧
  (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ nearLevel top G.width,
    D.strand ρ s = (a.1.1, a.1.2, z) → D.IsVerticalAt top ρ s) ∧
  (∀ z ∈ nearLevel top G.width, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, D.strand ρ s = (a.1.1, a.1.2, z)) ∧
  ∀ i, ∀ q ∈ unitSquare, ∀ z ∈ nearLevel top G.width, D.plaque i q ≠ (a.1.1, a.1.2, z)

/-- **The germs at the marked points of a face.** -/
theorem exists_markedGerms [T2Space X] (D : Diagram A B) (top : Bool)
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F'.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) (hdisj : Disjoint (range c) (range c'))
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} (hN : IsOpen N)
    (hsub : D.support ∩ openCube ⊆ N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) (hne : ∀ z ∈ N, ∀ y, φ z ≠ c (halfLineMk 0, y))
    {P : Set (MarkedPoint C F)} (hP : P.Finite) (hPinj : InjOn MarkedPoint.pt P)
    (hpts : ∀ a ∈ (if top then B else A).pts, ∃ p ∈ P, IsProductEnd c N φ top a p)
    (hmarks : ∀ p ∈ P, ∃ a ∈ (if top then B else A).pts, IsProductEnd c N φ top a p)
    (hpts' : ∀ a ∈ (if !top then B else A).pts, ∃ q, IsProductEnd c' N φ (!top) a q) :
    ∃ ε > (0 : ℝ), ∃ a : ↥P → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      range a = (if top then B else A).pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ G : FaceGerm c N φ top (a i) i.1, IsGoodGerm D G ε) ∧
      ∀ x ∈ D.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε → φ x = c q →
        ∃ i : ↥P, q.2 = i.1.pt := by
  obtain ⟨ε, hε, hG, hnear⟩ :=
    exists_faceGerms D top hc hinj hdisj hN hsub hφ hφd hφi hne hP hpts hpts'
  choose a ha hend using fun i : ↥P => hmarks i.1 i.2
  have hgerm := fun i => hG (a i) (ha i) i.1 i.2 (hend i)
  refine ⟨ε, hε, a, ?_, fun i j e => ?_, fun i => ⟨(hend i).1, (hend i).2.1⟩,
    fun i => ?_, fun x hx q hq e => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 ha) fun b hb => ?_
    obtain ⟨p, hp, hbp⟩ := hpts b hb
    obtain ⟨G, -⟩ := hgerm ⟨p, hp⟩
    obtain ⟨H, -⟩ := hG b hb p hp hbp
    exact ⟨⟨p, hp⟩, (if top then B else A).position_injective _ (ha _) _ hb
      (G.position_eq hφi H rfl)⟩
  · obtain ⟨G, -⟩ := hgerm i
    obtain ⟨H, -⟩ := hgerm j
    exact Subtype.ext (hPinj i.2 j.2 (G.pt_eq hinj H (congrArg Prod.fst e)))
  · obtain ⟨G, hG⟩ := hgerm i
    exact ⟨G, hG⟩
  · obtain ⟨b, -, p, hp, -, e'⟩ := hnear x hx q hq e
    exact ⟨⟨p, hp⟩, e'⟩

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **The germs of a graph at its outgoing end.** -/
theorem exists_topGerms (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ ε > (0 : ℝ), ∃ a : ↥S'.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      range a = T.top.pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ (h : T.nhd.Nonempty) (G : FaceGerm W.outCollar T.nhd (T.chart h) true (a i) i.1),
        IsGoodGerm T.diagram G ε) ∧
      ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε →
        T.chart h x = W.outCollar q → ∃ i : ↥S'.marks, q.2 = i.1.pt := by
  by_cases h : T.nhd.Nonempty
  · obtain ⟨ε, hε, a, h1, h2, h3, h4, h5⟩ := exists_markedGerms (P := S'.marks)
      (c' := W.inCollar) T.diagram true W.isLocalDiffeomorph_outCollar W.injective_outCollar
      W.disjoint_range.symm T.isOpen_nhd T.support_subset_nhd (T.contMDiffOn_chart h)
      (fun z hz => (T.bijective_mfderiv_chart h hz).injective) (T.injOn_chart h)
      (fun z hz => T.chart_ne_outEnd h hz) S'.finite_marks S'.injOn_pt
      (fun b hb => by obtain ⟨p, hp, _, e⟩ := T.top_end b hb; exact ⟨p, hp, e⟩)
      (fun p hp => by obtain ⟨b, hb, _, e⟩ := T.marks_top p hp; exact ⟨b, hb, e⟩)
      (fun b hb => by obtain ⟨p, _, _, e⟩ := T.bottom_end b hb; exact ⟨p, e⟩)
    exact ⟨ε, hε, a, h1, h2, h3, fun i => ⟨h, h4 i⟩, fun _ => h5⟩
  · have hno : ∀ i : ↥S'.marks, False := fun i => by
      obtain ⟨_, _, h', -⟩ := T.marks_top i.1 i.2
      exact h h'
    refine ⟨1, one_pos, fun i => (hno i).elim, ?_, fun i => (hno i).elim,
      fun i => (hno i).elim, fun i => (hno i).elim, fun h' => absurd h' h⟩
    refine Subset.antisymm (range_subset_iff.2 fun i => (hno i).elim) fun b hb => ?_
    obtain ⟨_, _, h', -⟩ := T.top_end b hb
    exact absurd h' h

/-- **The germs of a graph at its incoming end.** -/
theorem exists_bottomGerms (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ ε > (0 : ℝ), ∃ a : ↥S.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
      range a = T.bottom.pts ∧ Function.Injective a ∧
      (∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) ∧
      (∀ i, ∃ (h : T.nhd.Nonempty) (G : FaceGerm W.inCollar T.nhd (T.chart h) false (a i) i.1),
        IsGoodGerm T.diagram G ε) ∧
      ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ ε →
        T.chart h x = W.inCollar q → ∃ i : ↥S.marks, q.2 = i.1.pt := by
  by_cases h : T.nhd.Nonempty
  · obtain ⟨ε, hε, a, h1, h2, h3, h4, h5⟩ := exists_markedGerms (P := S.marks)
      (c' := W.outCollar) T.diagram false W.isLocalDiffeomorph_inCollar W.injective_inCollar
      W.disjoint_range T.isOpen_nhd T.support_subset_nhd (T.contMDiffOn_chart h)
      (fun z hz => (T.bijective_mfderiv_chart h hz).injective) (T.injOn_chart h)
      (fun z hz => T.chart_ne_inEnd h hz) S.finite_marks S.injOn_pt
      (fun b hb => by obtain ⟨p, hp, _, e⟩ := T.bottom_end b hb; exact ⟨p, hp, e⟩)
      (fun p hp => by obtain ⟨b, hb, _, e⟩ := T.marks_bottom p hp; exact ⟨b, hb, e⟩)
      (fun b hb => by obtain ⟨p, _, _, e⟩ := T.top_end b hb; exact ⟨p, e⟩)
    exact ⟨ε, hε, a, h1, h2, h3, fun i => ⟨h, h4 i⟩, fun _ => h5⟩
  · have hno : ∀ i : ↥S.marks, False := fun i => by
      obtain ⟨_, _, h', -⟩ := T.marks_bottom i.1 i.2
      exact h h'
    refine ⟨1, one_pos, fun i => (hno i).elim, ?_, fun i => (hno i).elim,
      fun i => (hno i).elim, fun i => (hno i).elim, fun h' => absurd h' h⟩
    refine Subset.antisymm (range_subset_iff.2 fun i => (hno i).elim) fun b hb => ?_
    obtain ⟨_, _, h', -⟩ := T.bottom_end b hb
    exact absurd h' h

end DGGPR.Gluing

end
