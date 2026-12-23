/-
The triangulation of a covering of a triangulated space as a lifted complex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedRegion
import Canon.Lemmas.Combinatorics.FinePattern.Levels
import Canon.Lemmas.Covering.EdgeHolonomy
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Developing a lifted complex into a covering

Let a group act on a covering of a triangulated space, simply transitively on the fibres.  Faces
lift to sheets, and a choice of a point over each vertex turns them into the lift of the complex
along a cocycle with values in the group.  The vertices in one component are joined by lifted
edges, and when the components are simply connected so is the lifted complex: a labelling of its
edges gives a local cocycle on the covering, whose transport from a point of each component
undoes it.

## Main definitions and results

* `FinePattern.IsSheet`: a lift of a face.
* `FinePattern.IsTorsorCover`: the coverings considered.
* `FinePattern.IsTorsorCover.exists_development`: the lifted complex of the covering.
-/

open Set Filter Topology
open AbstractSimplicialComplex (closedFace closedFace_mono single_mem_closedFace
  mem_of_mem_closedFace_of_ne_zero convex_closedFace closedFace_subset_realization)

noncomputable section

namespace FinePattern

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {E : Type}
  [TopologicalSpace E] {π : E → K.stdRealization}

/-- A continuous lift of a face. -/
structure IsSheet (π : E → K.stdRealization) (s : Finset ι) (σ : closedFace s → E) : Prop where
  /-- It is continuous. -/
  continuous : Continuous σ
  /-- It lies over the face. -/
  proj : ∀ x, (π (σ x) : ι → ℝ) = x.1

/-- A vertex of a face as a point of it. -/
def corner {s : Finset ι} {i : ι} (hi : i ∈ s) : closedFace s :=
  ⟨Pi.single i 1, single_mem_closedFace hi⟩

/-- Closed faces are simply connected and locally path connected. -/
private theorem face_spaces {s : Finset ι} (hs : s.Nonempty) :
    ContractibleSpace (closedFace s) ∧ LocallyPathConnectedSpace (closedFace s) :=
  ⟨(convex_closedFace s).contractibleSpace ⟨_, single_mem_closedFace hs.choose_spec⟩,
    (convex_closedFace s).locallyPathConnectedSpace⟩

omit [DecidableEq ι] in
/-- The restriction of a sheet to a smaller face. -/
theorem IsSheet.restrict {s t : Finset ι} {σ : closedFace s → E} (hσ : IsSheet π s σ)
    (h : t ⊆ s) : IsSheet π t (σ ∘ Set.inclusion (closedFace_mono h)) :=
  ⟨hσ.continuous.comp (continuous_inclusion _), fun _ => hσ.proj _⟩

/-- A covering on which a group acts simply transitively on the fibres. -/
structure IsTorsorCover (π : E → K.stdRealization) (G : Type) [Group G] [MulAction G E] :
    Prop where
  /-- It is a covering. -/
  isCoveringMap : IsCoveringMap π
  /-- It is onto. -/
  surjective : Function.Surjective π
  /-- The group acts continuously. -/
  continuous_smul : ∀ g : G, Continuous fun z : E => (g • z : E)
  /-- It keeps the fibres. -/
  proj_smul : ∀ (g : G) (z : E), π (g • z) = π z
  /-- It acts freely. -/
  free : ∀ (g : G) (z : E), g • z = z → g = 1
  /-- It is transitive on the fibres. -/
  transitive : ∀ z z' : E, π z = π z' → ∃ g : G, g • z = z'

omit [DecidableEq ι] in
/-- Two sheets of one face that meet are equal. -/
theorem IsSheet.eq_of_apply_eq (hπ : IsCoveringMap π) {s : Finset ι} {σ τ : closedFace s → E}
    (hσ : IsSheet π s σ) (hτ : IsSheet π s τ) {x : closedFace s} (h : σ x = τ x) : σ = τ := by
  have := isPreconnected_iff_preconnectedSpace.1 (convex_closedFace (ι := ι) s).isPreconnected
  exact hπ.eq_of_comp_eq hσ.continuous hτ.continuous
    (funext fun y => Subtype.ext ((hσ.proj y).trans (hτ.proj y).symm)) x h

/-- A sheet runs through each point over a face. -/
theorem exists_isSheet (hπ : IsCoveringMap π) {s : Finset ι} (hs : s ∈ K.faces) (z : E)
    (hz : (π z : ι → ℝ) ∈ closedFace s) :
    ∃ σ : closedFace s → E, IsSheet π s σ ∧ σ ⟨(π z : ι → ℝ), hz⟩ = z := by
  obtain ⟨hc, hl⟩ := face_spaces (K.isRelLowerSet_faces hs).1
  let f : C(closedFace s, K.stdRealization) :=
    ⟨fun x => ⟨x.1, closedFace_subset_realization K hs x.2⟩, by fun_prop⟩
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ :=
    hπ.existsUnique_continuousMap_lifts f ⟨(π z : ι → ℝ), hz⟩ z rfl
  exact ⟨F, ⟨F.continuous, fun x => congrArg Subtype.val (congrFun hFf x)⟩, hF⟩

omit [DecidableEq ι] in
/-- Near a point, a sheet through a neighbour runs through the point. -/
theorem eventually_mem_sheet (hπ : IsCoveringMap π) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ (s : Finset ι) (hy : (π y : ι → ℝ) ∈ closedFace s)
      (σ : closedFace s → E), IsSheet π s σ → σ ⟨(π y : ι → ℝ), hy⟩ = y →
      ∃ hx : (π x : ι → ℝ) ∈ closedFace s, σ ⟨(π x : ι → ℝ), hx⟩ = x := by
  obtain ⟨φ, hxφ, hφ⟩ := hπ.isLocalHomeomorph x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hxφ))
  have hc : Continuous fun y => (π y : ι → ℝ) := continuous_subtype_val.comp hπ.continuous
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, (π x : ι → ℝ) i ≠ 0 → (π y : ι → ℝ) i ≠ 0 :=
    eventually_all.2 fun i => by
      by_cases h : (π x : ι → ℝ) i = 0
      · exact Eventually.of_forall fun y hi => absurd h hi
      · exact (((continuous_apply i).comp hc).continuousAt.eventually
          (isOpen_ne.mem_nhds h)).mono fun y hy _ => hy
  filter_upwards [hpos, φ.open_source.mem_nhds hxφ,
    hπ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (π x) hε)]
    with y hypos hysrc hyball s hy σ hσ hσy
  have hxs : (π x : ι → ℝ) ∈ closedFace s :=
    ⟨K.realization_subset_stdSimplex (π x).2, fun i hi => by
      by_contra hne
      exact hypos i hne (hy.2 i hi)⟩
  refine ⟨hxs, ?_⟩
  let T : Set (closedFace s) := {a | (a : ι → ℝ) ∈ Metric.ball (π x : ι → ℝ) ε}
  have hT : IsPreconnected T := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,
      show Subtype.val '' T = closedFace s ∩ Metric.ball (π x : ι → ℝ) ε by
        ext a; exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩, fun h => ⟨⟨a, h.1⟩, h.2, rfl⟩⟩]
    exact ((convex_closedFace s).inter (convex_ball _ _)).isPreconnected
  let ψ : closedFace s → E := fun a => φ.symm (π (σ a))
  have hmem : ∀ a ∈ T, π (σ a) ∈ φ.target := fun a ha => hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, hσ.proj]
    simpa [T, hφ, Metric.mem_ball] using ha)
  have hψ : ContinuousOn ψ T :=
    φ.continuousOn_symm.comp (hπ.continuous.comp hσ.continuous).continuousOn hmem
  have hyT : (⟨(π y : ι → ℝ), hy⟩ : closedFace s) ∈ T := hyball
  have key := hπ.eqOn_of_comp_eqOn hT hσ.continuous.continuousOn hψ
    (fun a ha => (by
      show π (σ a) = π (φ.symm (π (σ a)))
      rw [hφ, φ.right_inv (hφ ▸ hmem a ha)]))
    hyT (by
      show σ _ = φ.symm (π (σ _))
      rw [hσy, hφ, φ.left_inv hysrc])
  have hxT : (⟨(π x : ι → ℝ), hxs⟩ : closedFace s) ∈ T := Metric.mem_ball_self hε
  rw [key hxT]
  show φ.symm (π (σ _)) = x
  rw [show π (σ ⟨(π x : ι → ℝ), hxs⟩) = π x from Subtype.ext (hσ.proj _), hφ, φ.left_inv hxφ]

variable {G : Type} [Group G] [DecidableEq G] [MulAction G E] (hE : IsTorsorCover π G)

include hE

omit [DecidableEq G] [DecidableEq ι] in
/-- A translate of a sheet is a sheet. -/
theorem IsTorsorCover.isSheet_smul {s : Finset ι} {σ : closedFace s → E} (hσ : IsSheet π s σ)
    (g : G) : IsSheet π s fun x => g • σ x :=
  ⟨(hE.continuous_smul g).comp hσ.continuous, fun x => by rw [hE.proj_smul]; exact hσ.proj x⟩

omit [DecidableEq G] [DecidableEq ι] in
/-- The action is simply transitive. -/
theorem IsTorsorCover.smul_left_inj {g h : G} {z : E} (e : g • z = h • z) : g = h :=
  inv_mul_eq_one.1 (hE.free (g⁻¹ * h) z (by rw [mul_smul, ← e, inv_smul_smul]))

/-- **The lifted complex of a covering.**  There are points over the vertices and a cocycle such
that on each sheet the lifts of the vertices differ by the cocycle; the lift of the complex along
it has simply connected pieces if the covering has, and joins the vertices of each component. -/
theorem IsTorsorCover.exists_development
    (hsc : ∀ z : E, SimplyConnectedSpace (connectedComponent z)) :
    ∃ (b : ι → E) (ω : ι → ι → G), (∀ i, π (b i) = K.vertex i) ∧
      IsCocycle (smallFaces K) ω ∧
      (∀ s ∈ K.faces, ∀ σ : closedFace s → E, IsSheet π s σ → ∀ a (ha : a ∈ s) c (hc : c ∈ s)
        (g : G), σ (corner ha) = g • b a → σ (corner hc) = (g * ω a c) • b c) ∧
      IsSimplyConnectedComplex.{0, 0} (liftFaces (smallFaces K) ω) ∧
      ∀ a c : G × ι, connectedComponent (a.1 • b a.2) = connectedComponent (c.1 • b c.2) →
        Relation.ReflTransGen (EdgeRel (liftFaces (smallFaces K) ω)) a c := by
  classical
  have hπ := hE.isCoveringMap
  choose b hb using fun i => hE.surjective (K.vertex i)
  have hbv : ∀ i, (π (b i) : ι → ℝ) = Pi.single i 1 := fun i => by
    rw [hb, AbstractSimplicialComplex.coe_vertex]
  have hcode : ∀ (z : E) (i : ι), (π z : ι → ℝ) = Pi.single i 1 → ∃ g : G, g • b i = z :=
    fun z i h => hE.transitive _ _ (Subtype.ext ((hbv i).trans h.symm))
  have hpair : ∀ {s}, s ∈ K.faces → ∀ {a c}, a ∈ s → c ∈ s → ({a, c} : Finset ι) ∈ K.faces :=
    fun hs a c ha hc => (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc)) (Finset.insert_nonempty _ _)
  have hω : ∀ a c, ∃ g : G, ∀ h : ({a, c} : Finset ι) ∈ K.faces,
      ∀ σ, IsSheet π {a, c} σ → σ (corner (Finset.mem_insert_self a _)) = b a →
        σ (corner (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))) = g • b c := by
    intro a c
    by_cases h : ({a, c} : Finset ι) ∈ K.faces
    · obtain ⟨σ, hσ, hσa⟩ := exists_isSheet hπ h (b a)
        (by rw [hbv]; exact single_mem_closedFace (Finset.mem_insert_self a _))
      obtain ⟨g, hg⟩ := hcode (σ (corner (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
        c (hσ.proj _)
      refine ⟨g, fun _ τ hτ hτa => ?_⟩
      rw [hg]
      refine congrFun (hτ.eq_of_apply_eq hπ hσ (x := corner (Finset.mem_insert_self a _)) ?_) _
      rw [hτa]
      exact hσa.symm.trans (congrArg σ (Subtype.ext (hbv a)))
    · exact ⟨1, fun h' => absurd h' h⟩
  choose ω hω using hω
  have key : ∀ s ∈ K.faces, ∀ σ : closedFace s → E, IsSheet π s σ → ∀ a (ha : a ∈ s) c
      (hc : c ∈ s) (g : G), σ (corner ha) = g • b a → σ (corner hc) = (g * ω a c) • b c := by
    intro s hs σ hσ a ha c hc g hg
    have hsub : ({a, c} : Finset ι) ⊆ s :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc)
    have h := hω a c (hpair hs ha hc) _ (hE.isSheet_smul (hσ.restrict hsub) g⁻¹)
      (by
        show g⁻¹ • σ (corner ha) = b a
        rw [hg, inv_smul_smul])
    rw [inv_smul_eq_iff] at h
    exact h.trans (smul_smul _ _ _)
  have hcyc : IsCocycle (smallFaces K) ω := by
    refine ⟨fun a c _ h => ?_, fun a c d _ _ _ h => ?_⟩
    all_goals
      obtain ⟨σ, hσ, hσa⟩ := exists_isSheet hπ h.1 (b a)
        (by rw [hbv]; exact single_mem_closedFace (Finset.mem_insert_self a _))
      have hσa' : σ (corner (Finset.mem_insert_self a _)) = (1 : G) • b a := by
        rw [one_smul]
        exact (congrArg σ (Subtype.ext (hbv a).symm)).trans hσa
    · have h2 := key _ h.1 σ hσ c (by simp) a (by simp) _
        (key _ h.1 σ hσ a (by simp) c (by simp) 1 hσa')
      exact (one_mul (ω a c)) ▸ hE.smul_left_inj (h2.symm.trans hσa')
    · have h3 := key _ h.1 σ hσ d (by simp) a (by simp) _ (key _ h.1 σ hσ c (by simp) d (by simp) _
        (key _ h.1 σ hσ a (by simp) c (by simp) 1 hσa'))
      exact (one_mul (ω a c)) ▸ hE.smul_left_inj (h3.symm.trans hσa')
  -- the lifted vertex of a point
  have hface : ∀ z : E, ∃ (s : Finset ι) (hz : (π z : ι → ℝ) ∈ closedFace s)
      (σ : closedFace s → E), s ∈ K.faces ∧ IsSheet π s σ ∧ σ ⟨(π z : ι → ℝ), hz⟩ = z := fun z => by
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp (π z).2
    exact ⟨s, hz, (exists_isSheet hπ hs z hz).choose, hs, (exists_isSheet hπ hs z hz).choose_spec⟩
  let v : E → ι := fun z => NormalSurfaces.EdgeGroup.starVertex K (π z)
  have hv : ∀ (z : E) (s : Finset ι), (π z : ι → ℝ) ∈ closedFace s → v z ∈ s := fun z s hz =>
    mem_of_mem_closedFace_of_ne_zero hz
      (ne_of_gt (NormalSurfaces.EdgeGroup.mem_openStar_starVertex K (π z)))
  have hV : ∀ z : E, ∃ g : G, ∀ (s : Finset ι) (hz : (π z : ι → ℝ) ∈ closedFace s)
      (σ : closedFace s → E), IsSheet π s σ → σ ⟨(π z : ι → ℝ), hz⟩ = z →
      σ (corner (hv z s hz)) = g • b (v z) := by
    intro z
    obtain ⟨s₀, hz₀, σ₀, -, hσ₀, hσz₀⟩ := hface z
    obtain ⟨g, hg⟩ := hcode (σ₀ (corner (hv z s₀ hz₀))) (v z) (hσ₀.proj _)
    refine ⟨g, fun s hz σ hσ hσz => ?_⟩
    have hint : (π z : ι → ℝ) ∈ closedFace (s₀ ∩ s) := ⟨hz.1, fun i hi => by
      rcases not_and_or.1 (fun h => hi (Finset.mem_inter.2 h)) with h | h
      · exact hz₀.2 i h
      · exact hz.2 i h⟩
    have e := (hσ.restrict (Finset.inter_subset_right (s₁ := s₀))).eq_of_apply_eq hπ
      (hσ₀.restrict (Finset.inter_subset_left (s₂ := s))) (x := ⟨_, hint⟩)
      (hσz.trans hσz₀.symm)
    rw [hg]
    exact congrFun e (corner (hv z _ hint))
  choose V hV using hV
  let P : G × ι → E := fun u => u.1 • b u.2
  have hPπ : ∀ u, π (P u) = K.vertex u.2 := fun u => by rw [← hb u.2]; exact hE.proj_smul _ _
  have hPv : ∀ u, v (P u) = u.2 := fun u => by
    show NormalSurfaces.EdgeGroup.starVertex K (π (P u)) = u.2
    rw [hPπ, NormalSurfaces.EdgeGroup.starVertex_vertex]
  have hPV : ∀ u, (V (P u), v (P u)) = u := fun u => by
    obtain ⟨s, hz, σ, -, hσ, hσz⟩ := hface (P u)
    have h := hV (P u) s hz σ hσ hσz
    rw [show corner (hv (P u) s hz) = ⟨(π (P u) : ι → ℝ), hz⟩ from Subtype.ext (by
      show Pi.single (v (P u)) 1 = (π (P u) : ι → ℝ)
      rw [hPv, hPπ, AbstractSimplicialComplex.coe_vertex]), hσz, hPv] at h
    exact Prod.ext (hE.smul_left_inj (z := b u.2) h.symm) (hPv u)
  let W : E → G × ι := fun z => (V z, v z)
  -- nearby points see one lifted face
  have hsheet : ∀ {s : Finset ι}, s ∈ K.faces → ∀ {σ : closedFace s → E}, IsSheet π s σ →
      ∀ {y z : E}, (∃ hy : (π y : ι → ℝ) ∈ closedFace s, σ ⟨_, hy⟩ = y) →
      (∃ hz : (π z : ι → ℝ) ∈ closedFace s, σ ⟨_, hz⟩ = z) →
      (v y = v z → V y = V z) ∧ V z = V y * ω (v y) (v z) := by
    rintro s hs σ hσ y z ⟨hy, hσy⟩ ⟨hz, hσz⟩
    have h1 := hV y s hy σ hσ hσy
    have h2 := hV z s hz σ hσ hσz
    have h3 := key s hs σ hσ _ (hv y s hy) _ (hv z s hz) _ h1
    refine ⟨fun e => hE.smul_left_inj (z := b (v z)) ?_,
      hE.smul_left_inj (h2.symm.trans h3)⟩
    rw [← h2, show corner (hv z s hz) = corner (hv y s hy) from
      Subtype.ext (congrArg (fun i : ι => (Pi.single i 1 : ι → ℝ)) e.symm), h1, e]
  have hmem : ∀ {s : Finset ι}, s ∈ K.faces → ∀ {σ : closedFace s → E}, IsSheet π s σ →
      ∀ {A : Finset E}, (∀ y ∈ A, ∃ hy : (π y : ι → ℝ) ∈ closedFace s, σ ⟨_, hy⟩ = y) →
      ((A.image W).card = 2 ∨ (A.image W).card = 3) →
      A.image W ∈ liftFaces (smallFaces K) ω := by
    intro s hs σ hσ A hA hcard
    have hinj : Set.InjOn Prod.snd (A.image W : Set (G × ι)) := by
      intro a ha c hc e
      simp only [Finset.coe_image, mem_image] at ha hc
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hc
      exact Prod.ext ((hsheet hs hσ (hA y hy) (hA z hz)).1 e) e
    refine ⟨⟨(K.isRelLowerSet_faces hs).2 ?_ ?_, ?_⟩, hinj, ?_⟩
    · rw [Finset.image_image, Finset.image_subset_iff]
      exact fun y hy => hv y s (hA y hy).1
    · rw [Finset.image_nonempty, ← Finset.card_pos]
      omega
    · rwa [Finset.card_image_of_injOn hinj]
    · intro a ha c hc _
      simp only [Finset.mem_image] at ha hc
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hc
      exact (hsheet hs hσ (hA y hy) (hA z hz)).2
  refine ⟨b, ω, hb, hcyc, key, fun H _ Ω h₂ h₃ => ?_, fun a c hac => ?_⟩
  · let Ω' : G × ι → G × ι → H := fun u w => if u = w then 1 else Ω u w
    let φ : E → E → H := fun y z => Ω' (W y) (W z)
    have hφ3 : ∀ {s : Finset ι}, s ∈ K.faces → ∀ {σ : closedFace s → E}, IsSheet π s σ →
        ∀ {x y z : E}, (∃ hx : (π x : ι → ℝ) ∈ closedFace s, σ ⟨_, hx⟩ = x) →
        (∃ hy : (π y : ι → ℝ) ∈ closedFace s, σ ⟨_, hy⟩ = y) →
        (∃ hz : (π z : ι → ℝ) ∈ closedFace s, σ ⟨_, hz⟩ = z) → φ x z = φ x y * φ y z := by
      intro s hs σ hσ x y z hx hy hz
      have m2 : ∀ {p q : E}, (∃ hp : (π p : ι → ℝ) ∈ closedFace s, σ ⟨_, hp⟩ = p) →
          (∃ hq : (π q : ι → ℝ) ∈ closedFace s, σ ⟨_, hq⟩ = q) → W p ≠ W q →
          Ω' (W p) (W q) * Ω' (W q) (W p) = 1 := by
        intro p q hp hq hne
        simp only [Ω', if_neg hne, if_neg hne.symm]
        refine h₂ _ _ hne ?_
        have := hmem hs hσ (A := {p, q}) (by simp [hp, hq])
          (.inl (by simp [Finset.card_pair hne]))
        simpa using this
      show Ω' (W x) (W z) = Ω' (W x) (W y) * Ω' (W y) (W z)
      rcases eq_or_ne (W x) (W y) with e₁ | e₁
      · rw [e₁, show Ω' (W y) (W y) = 1 from if_pos rfl, one_mul]
      rcases eq_or_ne (W y) (W z) with e₂ | e₂
      · rw [← e₂, show Ω' (W y) (W y) = 1 from if_pos rfl, mul_one]
      rcases eq_or_ne (W x) (W z) with e₃ | e₃
      · rw [← e₃, show Ω' (W x) (W x) = 1 from if_pos rfl]
        exact (m2 hx hy e₁).symm
      have h := h₃ _ _ _ e₁ e₂ e₃ (by
        have := hmem hs hσ (A := {x, y, z}) (by simp [hx, hy, hz]) (.inr (by
          simp [Finset.card_insert_of_notMem, e₁, e₃, Finset.card_pair e₂]))
        simpa using this)
      have hs' := m2 hx hz e₃
      simp only [Ω', if_neg e₁, if_neg e₂, if_neg e₃, if_neg e₃.symm] at hs' ⊢
      rw [mul_eq_one_iff_eq_inv.1 h]
      exact (mul_eq_one_iff_eq_inv.1 hs')
    have hloc : IsLocalCocycle φ := by
      refine ⟨fun y => if_pos rfl, fun x => ?_⟩
      filter_upwards [eventually_eventually_nhds.2 (eventually_mem_sheet hπ x)] with y hy
      filter_upwards [hy, eventually_mem_sheet hπ y] with z hzx hzy
      obtain ⟨s, hz, σ, hs, hσ, hσz⟩ := hface z
      exact hφ3 hs hσ (hzx s hz σ hσ hσz) (hzy s hz σ hσ hσz) ⟨hz, hσz⟩
    let T : PathTransport E H :=
      { toFun := fun {y z} γ =>
          (hloc.isCoveringMap.monodromy (.mk γ) ⟨⟨y, 1⟩, rfl⟩).1.value
        map_trans := fun {y z w} γ γ' => by
          rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
          generalize hq : hloc.isCoveringMap.monodromy (.mk γ) ⟨⟨y, 1⟩, rfl⟩ = q
          obtain ⟨⟨q, g⟩, hqz⟩ := q
          obtain rfl : q = z := hqz
          exact hloc.monodromy_mul_left _ g
        map_homotopic := fun h => by rw [Path.Homotopic.Quotient.eq.mpr h] }
    -- a labelling from a point of each component
    let base : G × ι → E := fun u => (connectedComponent_nonempty (x := P u)).some
    have hbase : ∀ u, base u ∈ connectedComponent (P u) := fun u =>
      (connectedComponent_nonempty (x := P u)).some_mem
    have hpath : ∀ u, Nonempty (Path (⟨base u, hbase u⟩ : connectedComponent (P u))
        ⟨P u, mem_connectedComponent⟩) := fun u => by
      have := hsc (P u)
      exact ⟨PathConnectedSpace.somePath _ _⟩
    let f : G × ι → H := fun u => T.toFun ((hpath u).some.map continuous_subtype_val)
    have hf : ∀ u (A : Set E) (_ : connectedComponent (P u) = A) (r : E) (_ : base u = r)
        (hr : r ∈ A) (hu : P u ∈ A) (η : Path (⟨r, hr⟩ : A) ⟨P u, hu⟩),
        f u = T.toFun (η.map continuous_subtype_val) := by
      rintro u A rfl r rfl hr hu η
      have := hsc (P u)
      exact T.map_homotopic ((SimplyConnectedSpace.paths_homotopic (hpath u).some η).map
        ⟨Subtype.val, continuous_subtype_val⟩)
    refine ⟨f, fun u w hne huw => ?_⟩
    obtain ⟨σ, hσ, hσu⟩ := exists_isSheet hπ huw.1.1 (P u) (by
      rw [hPπ, AbstractSimplicialComplex.coe_vertex]
      exact single_mem_closedFace (by simp))
    have hm : ∀ {i}, i ∈ ({u, w} : Finset (G × ι)).image Prod.snd →
        (π (P (1, i)) : ι → ℝ) ∈ closedFace (({u, w} : Finset (G × ι)).image Prod.snd) :=
      fun hi => by
        rw [hPπ, AbstractSimplicialComplex.coe_vertex]
        exact single_mem_closedFace hi
    have hu2 : u.2 ∈ ({u, w} : Finset (G × ι)).image Prod.snd := by simp
    have hw2 : w.2 ∈ ({u, w} : Finset (G × ι)).image Prod.snd := by simp
    have hσu' : σ (corner hu2) = P u := by
      refine Eq.trans (congrArg σ (Subtype.ext ?_)) hσu
      show Pi.single u.2 1 = (π (P u) : ι → ℝ)
      rw [hPπ, AbstractSimplicialComplex.coe_vertex]
    have hσw : σ (corner hw2) = P w := by
      have h := key _ huw.1.1 σ hσ _ hu2 _ hw2 u.1 hσu'
      rw [← (fst_of_mem_liftFaces huw (by simp) (by simp) hne).2] at h
      exact h
    obtain ⟨hc, -⟩ := face_spaces (K.isRelLowerSet_faces huw.1.1).1
    let δ₀ := PathConnectedSpace.somePath (corner hu2) (corner hw2)
    let δ : Path (P u) (P w) := (δ₀.map hσ.continuous).cast hσu'.symm hσw.symm
    have hsame : connectedComponent (P w) = connectedComponent (P u) :=
      connectedComponent_eq_iff_mem.2 ((isPreconnected_range δ.continuous).subset_connectedComponent
        ⟨0, δ.source⟩ ⟨1, δ.target⟩)
    have hbw : base w = base u := by
      have : ∀ (A B : Set E) (ha : A.Nonempty) (hb : B.Nonempty), A = B → ha.some = hb.some :=
        fun A B ha hb e => by subst e; rfl
      exact this _ _ _ _ hsame
    have hδC : ∀ t, δ t ∈ connectedComponent (P u) := fun t =>
      (isPreconnected_range δ.continuous).subset_connectedComponent ⟨0, δ.source⟩ ⟨t, rfl⟩
    let δ' : Path (⟨P u, mem_connectedComponent⟩ : connectedComponent (P u))
        ⟨P w, δ.target ▸ hδC 1⟩ :=
      { toFun := fun t => ⟨δ t, hδC t⟩
        continuous_toFun := δ.continuous.subtype_mk _
        source' := Subtype.ext δ.source
        target' := Subtype.ext δ.target }
    have hfw := hf w _ hsame _ hbw (hbase u) (δ.target ▸ hδC 1) ((hpath u).some.trans δ')
    rw [Path.map_trans, T.map_trans, show δ'.map continuous_subtype_val = δ from rfl] at hfw
    have hval : T.toFun δ = φ (P u) (P w) := by
      have hon : ∀ t, ∃ ht : (π (δ t) : ι → ℝ) ∈ closedFace
          (({u, w} : Finset (G × ι)).image Prod.snd), σ ⟨_, ht⟩ = δ t := fun t => by
        have e : (π (σ (δ₀ t)) : ι → ℝ) = (δ₀ t).1 := hσ.proj _
        refine ⟨?_, ?_⟩
        · show (π (σ (δ₀ t)) : ι → ℝ) ∈ _
          rw [e]; exact (δ₀ t).2
        · show σ ⟨(π (σ (δ₀ t)) : ι → ℝ), _⟩ = σ (δ₀ t)
          exact congrArg σ (Subtype.ext e)
      have h := hloc.monodromy_mk δ (fun t => φ (P u) (δ t)) fun t =>
        Eventually.of_forall fun t' =>
          hφ3 huw.1.1 hσ (δ.source ▸ hon 0) (hon t) (hon t')
      simp only [δ.source, δ.target, show φ (P u) (P u) = 1 from if_pos rfl] at h
      exact congrArg IsLocalCocycle.Total.value h
    rw [hval, show φ (P u) (P w) = Ω u w by
      show Ω' (W (P u)) (W (P w)) = Ω u w
      simp only [W, hPV, Ω', if_neg hne]] at hfw
    rw [show f u = T.toFun ((hpath u).some.map continuous_subtype_val) from rfl, hfw,
      inv_mul_cancel_left]
  · have hR : IsLocallyConstant fun z : E =>
        Relation.ReflTransGen (EdgeRel (liftFaces (smallFaces K) ω)) a (W z) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      filter_upwards [eventually_mem_sheet hπ x] with y hy
      obtain ⟨s, hz, σ, hs, hσ, hσz⟩ := hface y
      rcases eq_or_ne (W x) (W y) with e | e
      · rw [e]
      have hedge := hmem hs hσ (A := {x, y}) (by simp [hy s hz σ hσ hσz, hz, hσz])
        (.inl (by simp [Finset.card_pair e]))
      simp only [Finset.image_insert, Finset.image_singleton] at hedge
      exact propext ⟨fun h => h.tail ⟨e.symm, by rwa [Finset.pair_comm]⟩,
        fun h => h.tail ⟨e, hedge⟩⟩
    have h := hR.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (mem_connectedComponent (x := P a)) (show P c ∈ connectedComponent (P a) by
        rw [show connectedComponent (P a) = _ from hac]; exact mem_connectedComponent)
    simp only [W, hPV, eq_iff_iff] at h
    exact h.1 .refl

end FinePattern
