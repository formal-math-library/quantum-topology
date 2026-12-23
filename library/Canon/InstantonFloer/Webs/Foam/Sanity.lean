/-
Tests for foams, their composition and isotopy.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.InstantonFloer.Webs.Web.Sanity
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.StackCongr
import Canon.Lemmas.InstantonFloer.Webs.FoamEnds
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere
import Canon.Lemmas.InstantonFloer.Webs.Tetrahedron
import Canon.Lemmas.InstantonFloer.Webs.TurnedCylinder
import Canon.Lemmas.GaugeAnalysis.WebsProbes.CreaseModel
import Canon.Lemmas.GaugeAnalysis.WebsProbes.FoamModels
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.FurtherNotions.FoamSeams.Orientation
import Canon.Lemmas.FurtherNotions.FoamSeams.Suspension
import Canon.FurtherTheorems.DottedFoams.DottedFoam
import Canon.Lemmas.InstantonFloer.Webs.ThetaFoams
import Canon.Lemmas.InstantonFloer.Webs.OppositePoints

/-!
# Tests for foams

The cylinder on the theta web has facets and seams, a round sphere is a closed foam, and so is
its image under a bend of space-time, which is isotopic to it and different from it.  A single
point and a solid piece of space-time are no foams, nor are crossing facets or four branches at a
seam, and foams are bounded.  Seams meet four at a time, and one of them ends at each vertex of the
two webs.  There is a foam with two tetrahedral points, and one whose only facet is a Klein bottle.
Dots may be at each finite set of inner points of the facets.  A composite has the three webs
as its slices at the times `0`, `1/2` and `1`.  Isotopy is an equivalence, up to it stacking is
associative and cylinders are units, and two spheres, one after the other, are not isotopic to one.
Nor is a cylinder isotopic to the foam of a web that makes a full turn on the way, and a continuous
isotopy is not enough.
-/

noncomputable section

namespace InstantonWeb

open scoped ContDiff
open Set FurtherNotions.FoamSeams

namespace FoamSanity

open FoamSphere (vec vec_zero vec_one vec_two event_ext sphereSet bend bendHomeomorph)
open Tetrahedron

variable {K₀ K₁ K₂ : Web}

/-- The points of a foam at time `0` are those of the web it starts from. -/
theorem slice_zero (F : Foam K₀ K₁) : {x | ((0 : ℝ), x) ∈ F.carrier} = K₀.carrier := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact Set.ext fun x => (h 0 x).1 le_rfl hε

/-- The points of a foam at time `1` are those of the web it ends at. -/
theorem slice_one (F : Foam K₀ K₁) : {x | ((1 : ℝ), x) ∈ F.carrier} = K₁.carrier := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  exact Set.ext fun x => (h 1 x).2 (by linarith) le_rfl

/-- A foam has no points at negative times, nor after time `1`. -/
theorem not_mem_of_time (F : Foam K₀ K₁) {q : SpaceTime} (hq : q.1 < 0 ∨ 1 < q.1) :
    q ∉ F.carrier := fun h => by
  obtain ⟨⟨a, b⟩, -⟩ := F.subset_slab h
  rcases hq with hq | hq <;> linarith

/-- In a composite the first foam comes first, at double speed. -/
theorem mem_stack {K₀ K₁ K₂ : Web} (G : Foam K₁ K₂) (F : Foam K₀ K₁) (x : Space) :
    (((1 / 4 : ℝ), x) ∈ (Foam.stack G F).carrier ↔ ((1 / 2 : ℝ), x) ∈ F.carrier) ∧
      (((3 / 4 : ℝ), x) ∈ (Foam.stack G F).carrier ↔ ((1 / 2 : ℝ), x) ∈ G.carrier) := by
  constructor <;>
    · simp only [Foam.stack, mem_union, mem_preimage, Foam.rescale_apply]
      norm_num
      intro h
      first
        | linarith [(G.subset_slab h).1.1]
        | linarith [(F.subset_slab h).1.2]

/-- At time `1/2` a composite shows the web in the middle. -/
theorem stack_slice_half (G : Foam K₁ K₂) (F : Foam K₀ K₁) :
    {x | ((1 / 2 : ℝ), x) ∈ (G.stack F).carrier} = K₁.carrier := by
  ext x
  have e0 : Foam.rescale 0 ((1 / 2 : ℝ), x) = (1, x) := by simp [Foam.rescale_apply]
  have e1 : Foam.rescale 1 ((1 / 2 : ℝ), x) = (0, x) := by simp [Foam.rescale_apply]
  change Foam.rescale 0 ((1 / 2 : ℝ), x) ∈ F.carrier ∨
    Foam.rescale 1 ((1 / 2 : ℝ), x) ∈ G.carrier ↔ _
  rw [e0, e1]
  exact ⟨fun h => h.elim (fun h => (Set.ext_iff.1 (slice_one F) x).1 h)
    (fun h => (Set.ext_iff.1 (slice_zero G) x).1 h),
    fun h => Or.inl ((Set.ext_iff.1 (slice_one F) x).2 h)⟩

/-- A closed foam followed by the empty cylinder lies in the first half of the time. -/
theorem time_le_of_mem_stack_cylinder (F : Foam Web.empty Web.empty) :
    ∀ q ∈ ((Foam.cylinder Web.empty).stack F).carrier, q.1 ≤ 1 / 2 := by
  rintro q (hq | hq)
  · have := (F.subset_slab hq).1.2
    rw [Foam.rescale_apply] at this
    linarith
  · exact hq.2.elim

/-- The cylinder is a unit for itself: stacking two cylinders gives the cylinder. -/
theorem stack_cylinder (K : Web) : (Foam.cylinder K).stack (Foam.cylinder K) = Foam.cylinder K := by
  refine Foam.ext (Set.ext fun q => ?_)
  change Foam.rescale 0 q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier ∨
    Foam.rescale 1 q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier ↔ q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier
  simp only [Foam.rescale_apply, mem_prod, mem_Icc]
  constructor
  · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) <;> exact ⟨⟨by linarith, by linarith⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩
    rcases le_total q.1 (1 / 2) with h | h
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, c⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, c⟩

/-- The cylinder on the theta web is a foam with two seams: along the line over each vertex it
looks like three half-planes with a common boundary line. -/
theorem cylinder_theta_seam {v : Space} (hv : v ∈ WebSanity.theta.vertices) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    ∃ d : Fin 3 → Space, (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
      HasLocalModel (Foam.cylinder WebSanity.theta).carrier (t, v) (seamModel d) := by
  obtain ⟨d, -, h2, -, h3⟩ := WebSanity.theta.planar_vertex v hv
  exact ⟨d, h2, (h3.line_prod t).congr (isOpen_Ioo.prod isOpen_univ)
    (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨⟨h0, h1⟩, mem_univ _⟩
    fun x hx => ⟨fun h => ⟨Ioo_subset_Icc_self hx.1, h⟩, fun h => h.2⟩⟩

/-- The round sphere in the middle of the slab is a closed foam. -/
def sphereFoam : Foam Web.empty Web.empty where
  carrier := sphereSet
  isCompact_carrier := FoamSphere.isCompact_sphereSet
  subset_slab q hq := by
    obtain ⟨a, b⟩ := FoamSphere.time_mem_Icc hq
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false (fun h => by linarith [(FoamSphere.time_mem_Icc h).1]) id,
      fun h0 _ => iff_of_false (fun h => by linarith [(FoamSphere.time_mem_Icc h).2]) id⟩⟩
  model _ hq _ _ := Or.inl (FoamSphere.hasLocalModel_sphereSet hq)

/-- The bent sphere, again a closed foam. -/
def bentSphereFoam : Foam Web.empty Web.empty where
  carrier := bendHomeomorph 1 ⁻¹' sphereSet
  isCompact_carrier := (bendHomeomorph 1).isCompact_preimage.2 FoamSphere.isCompact_sphereSet
  subset_slab q hq := by
    obtain ⟨a, b⟩ := FoamSphere.time_mem_Icc (q := bend 1 q) hq
    change 1 / 4 ≤ q.1 at a
    change q.1 ≤ 3 / 4 at b
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false
        (fun h => by
          linarith [show 1 / 4 ≤ t from (FoamSphere.time_mem_Icc (q := bend 1 (t, x)) h).1])
        id,
      fun h0 _ => iff_of_false
        (fun h => by
          linarith [show t ≤ 3 / 4 from (FoamSphere.time_mem_Icc (q := bend 1 (t, x)) h).2])
        id⟩⟩
  model _ hq _ _ := Or.inl (FoamSphere.hasLocalModel_bentSphere 1 hq)

/-- Closed foams need not be empty: there is one through the event `(1/4, 0)`. -/
theorem exists_closed_foam :
    ∃ F : Foam Web.empty Web.empty, ((1 / 4 : ℝ), (0 : Space)) ∈ F.carrier :=
  ⟨sphereFoam, FoamSphere.quarter_mem_sphereSet⟩

/-- Two points of space with the same coordinates are equal. -/
theorem space_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y :=
  WebSanity.ext3 h0 h1 h2

/-- An arc contains its ends and its middle. -/
theorem mem_arcSector (a b c : Space) :
    a ∈ arcSector a b c ∧ b ∈ arcSector a b c ∧ c ∈ arcSector a b c :=
  ⟨⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp⟩,
    ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by simp⟩,
    ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by simp⟩⟩

/-- The arcs of a regular tetrahedron meet only at common ends. -/
theorem isTetrahedralData_corner : IsTetrahedralData corner middleArc := by
  have hne : ∀ i j, i ≠ j → corner i ≠ corner j := fun i j h e => by
    have := inner_corner i j
    rw [← e, inner_corner, if_pos rfl, if_neg h] at this
    norm_num at this
  have hsum : ∀ j k, j ≠ k → ‖corner j + corner k‖ = 2 / Real.sqrt 3 := fun j k h => by
    rw [← Real.sqrt_mul_self (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm]
    simp only [inner_add_left, inner_add_right, inner_corner, if_true, if_neg h, if_neg h.symm]
    norm_num
  refine ⟨norm_corner, fun i j e => by_contra fun h => hne i j h e, fun j k hjk => ?_, ?_⟩
  · have h3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [middleArc, if_pos hjk]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, hsum j k hjk.ne, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    · simp [real_inner_smul_right, inner_add_right, inner_sub_left, inner_corner, hjk.ne,
        hjk.ne', norm_corner]
    · rw [hsum j k hjk.ne, smul_smul, show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp,
        one_smul]
  intro j k l m hjk hlm hne' x hx hn
  have split : ∀ {a b : Fin 4} {y : Space}, a < b →
      y ∈ arcSector (corner a) (corner b) (middleArc a b) →
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ y = s • corner a + t • corner b := by
    rintro a b y hab ⟨s, t, u, hs, ht, hu, rfl⟩
    refine ⟨s + u * (Real.sqrt 3 / 2), t + u * (Real.sqrt 3 / 2), by positivity, by positivity, ?_⟩
    rw [middleArc, if_pos hab]
    module
  obtain ⟨s, t, hs, ht, rfl⟩ := split hjk hx.1
  obtain ⟨s', t', hs', ht', e⟩ := split hlm hx.2
  set c : Fin 4 → ℝ := fun i => (if j = i then s else 0) + (if k = i then t else 0) with hc
  set c' : Fin 4 → ℝ := fun i => (if l = i then s' else 0) + (if m = i then t' else 0) with hc'
  have key : ∀ i, c i - c' i = ((s + t) - (s' + t')) / 4 := fun i => by
    have := congrArg (fun y : Space => inner ℝ y (corner i)) e
    simp only [inner_add_left, real_inner_smul_left, inner_corner] at this
    simp only [hc, hc']
    split_ifs at this ⊢ <;> linarith
  have avoid : ∀ a b : Fin 4, ∃ i, i ≠ a ∧ i ≠ b := by decide
  have same : ∀ i, c i = c' i := fun i => by
    obtain ⟨i₁, a, b⟩ := avoid j k
    obtain ⟨i₂, a', b'⟩ := avoid l m
    have h1 : c i₁ = 0 := by simp [hc, a.symm, b.symm]
    have h2 : c' i₂ = 0 := by simp [hc', a'.symm, b'.symm]
    have h3 : 0 ≤ c' i₁ := by simp only [hc']; split_ifs <;> linarith
    have h4 : 0 ≤ c i₂ := by simp only [hc]; split_ifs <;> linarith
    linarith [key i, key i₁, key i₂]
  have other : j ≠ l ∧ j ≠ m ∨ k ≠ l ∧ k ≠ m := by
    by_contra h
    simp only [not_or, not_and, not_not] at h
    rcases eq_or_ne j l with rfl | a
    · rcases eq_or_ne k j with rfl | b
      · exact lt_irrefl _ hjk
      · exact hne' (Prod.ext rfl (h.2 b))
    · have := h.1 a
      subst this
      rcases eq_or_ne k l with rfl | b
      · exact lt_asymm hjk hlm
      · exact hjk.ne' (h.2 b)
  have unit : ∀ {r : ℝ} {i}, 0 ≤ r → ‖r • corner i‖ = 1 → r = 1 := fun hr h => by
    rwa [norm_smul, norm_corner, mul_one, Real.norm_eq_abs, abs_of_nonneg hr] at h
  rcases other with ⟨a, b⟩ | ⟨a, b⟩
  · have h := same j
    simp only [hc, hc', hjk.ne', a.symm, b.symm, if_true, if_false, add_zero] at h
    subst h
    simp only [zero_smul, zero_add] at hn ⊢
    rw [unit ht hn, one_smul]
    refine ⟨Or.inr rfl, ?_⟩
    by_contra hk
    have h := same k
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hk
    simp [hc, hc', unit ht hn, show l ≠ k from fun e => hk.1 (congrArg _ e.symm),
      show m ≠ k from fun e => hk.2 (congrArg _ e.symm)] at h
  · have h := same k
    simp only [hc, hc', hjk.ne, a.symm, b.symm, if_true, if_false, add_zero, zero_add] at h
    subst h
    simp only [zero_smul, add_zero] at hn ⊢
    rw [unit hs hn, one_smul]
    refine ⟨Or.inl rfl, ?_⟩
    by_contra hk
    have h := same j
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hk
    simp [hc, hc', unit hs hn, show l ≠ j from fun e => hk.1 (congrArg _ e.symm),
      show m ≠ j from fun e => hk.2 (congrArg _ e.symm)] at h

/-- The cone contains the chosen half plane between two opposite points and lies in the
time-zero slice. -/
theorem mem_tetrahedralModel :
    ((0 : ℝ), vec 0 1 0) ∈ tetrahedralModel ![vec 1 0 0, vec (-1) 0 0, vec 0 0 1, vec 0 (-1) 0]
        (fun j k => if j < k ∧ j = 0 ∧ k = 1 then vec 0 1 0 else 0) ∧
      ((1 : ℝ), (0 : Space)) ∉ tetrahedralModel corner middleArc := by
  refine ⟨⟨rfl, 0, 1, by decide, 0, 0, 1, le_rfl, le_rfl, zero_le_one, ?_⟩, fun h => ?_⟩
  · simp
  · exact one_ne_zero h.1

/-- Four points with one on the arc between two others give no tetrahedral cone. -/
theorem not_isTetrahedralData_crossing (f : Fin 4 → Fin 4 → Space) :
    ¬ IsTetrahedralData ![vec 1 0 0, vec 0 1 0, vec (3 / 5) (4 / 5) 0, vec 0 0 1] f := by
  rintro ⟨hn, -, -, hx⟩
  have h := hx 0 1 2 3 (by decide) (by decide) (by decide) (vec (3 / 5) (4 / 5) 0)
    ⟨⟨3 / 5, 4 / 5, 0, by norm_num, by norm_num, le_rfl,
        space_ext (by simp) (by simp) (by simp)⟩,
      1, 0, 0, zero_le_one, le_rfl, le_rfl, space_ext (by simp) (by simp) (by simp)⟩ (hn 2)
  rcases h.1 with e | e <;>
    · have := congrArg (fun y : Space => y 1) e
      norm_num at this

/-- Whatever an inner point of a foam looks like, that is one of the models. -/
theorem hasFoamModel_of_hasLocalModel (F : Foam K₀ K₁) {q : SpaceTime} (hq : q ∈ F.carrier)
    (h0 : 0 < q.1) (h1 : q.1 < 1) {X : Set SpaceTime} (h : HasLocalModel F.carrier q X) :
    HasFoamModel X 0 :=
  (F.model q hq h0 h1).imp (WebSanity.hasLocalModel_models h) <| Or.imp
    (Exists.imp fun _ ⟨hd, hne, hm⟩ => ⟨hd, hne, WebSanity.hasLocalModel_models h hm⟩)
    (Exists.imp fun _ => Exists.imp fun _ ⟨hv, hm⟩ => ⟨hv, WebSanity.hasLocalModel_models h hm⟩)

/-- Arcs join four different points, so one point taken four times gives no cone, although all
its arcs are then that point. -/
theorem tetrahedral_vertices_distinct :
    (∀ a : Space, ¬ ∃ f, IsTetrahedralData (Function.const (Fin 4) a) f) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q facetModel →
          (∀ d : Fin 3 → Space, ¬ HasLocalModel F.carrier q (seamModel d)) →
            ∃ v f, Function.Injective v ∧ HasLocalModel F.carrier q (tetrahedralModel v f) := by
  refine ⟨fun a ⟨_, h⟩ => zero_ne_one (α := Fin 4) (h.2.1 rfl), fun K₀ K₁ F q hq h0 h1 hf hs => ?_⟩
  rcases F.model q hq h0 h1 with h | ⟨d, -, -, h⟩ | ⟨v, f, hv, h⟩
  exacts [(hf h).elim, (hs d h).elim, ⟨v, f, hv.2.1, h⟩]

/-- The middle of an arc lies on the side of its ends: the arc is the shorter one. -/
theorem tetrahedral_middle_between {v : Fin 4 → Space} {f : Fin 4 → Fin 4 → Space}
    (h : IsTetrahedralData v f) {j k : Fin 4} (hjk : j < k) :
    0 ≤ inner ℝ (v j + v k) (f j k) := by
  obtain ⟨h1, -, he⟩ := h.2.2.1 j k hjk
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, h1]
  positivity

/-- The ends of an arc determine its middle unless they are opposite, so the sectors are flat. -/
theorem tetrahedral_middle_unique {v : Fin 4 → Space} {f g : Fin 4 → Fin 4 → Space}
    (hf : IsTetrahedralData v f) (hg : IsTetrahedralData v g) {j k : Fin 4} (hjk : j < k)
    (h : v j + v k ≠ 0) : f j k = g j k :=
  smul_right_injective _ (norm_ne_zero_iff.2 h)
    ((hf.2.2.1 j k hjk).2.2.symm.trans (hg.2.2.1 j k hjk).2.2)

/-- Between opposite points the middle is half way, on the equator: it is neither end.  So at a
tetrahedral point of a foam each middle is at equal angles to the ends of its arc, and between
them. -/
theorem tetrahedral_middle_not_end :
    (¬ ∃ f, IsTetrahedralData ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 0 1] f ∧
      (f 0 1 = vec 1 0 0 ∨ f 0 1 = vec (-1) 0 0)) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q facetModel →
          (∀ d : Fin 3 → Space, ¬ HasLocalModel F.carrier q (seamModel d)) →
            ∃ v f, HasLocalModel F.carrier q (tetrahedralModel v f) ∧ ∀ j k, j < k →
              inner ℝ (v j) (f j k) = inner ℝ (v k) (f j k) ∧
                0 ≤ inner ℝ (v j + v k) (f j k) := by
  refine ⟨?_, fun K₀ K₁ F q hq h0 h1 hfa hs => ?_⟩
  · rintro ⟨f, ⟨-, -, hm, -⟩, hf | hf⟩ <;>
    · have h := (hm 0 1 (by decide)).2.1
      rw [hf] at h
      norm_num [PiLp.inner_apply, Fin.sum_univ_three] at h
  · rcases F.model q hq h0 h1 with h | ⟨d, -, -, h⟩ | ⟨v, f, hv, h⟩
    exacts [(hfa h).elim, (hs d h).elim, ⟨v, f, h, fun j k hjk =>
      ⟨sub_eq_zero.1 ((inner_sub_left _ _ _).symm.trans (hv.2.2.1 j k hjk).2.1),
        tetrahedral_middle_between hv hjk⟩⟩]

/-- Each of the three models has points as close as wished to the origin and different from it, so
a single point has no model of a foam. -/
theorem not_hasFoamModel_singleton :
    (∀ p : SpaceTime, ¬ HasFoamModel ({p} : Set SpaceTime) p) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q {0} := by
  suffices H : ∀ p : SpaceTime, ¬ HasFoamModel ({p} : Set SpaceTime) p from
    ⟨H, fun K₀ K₁ F q hq h0 h1 h => H 0 (hasFoamModel_of_hasLocalModel F hq h0 h1 h)⟩
  intro p
  have key : ∀ (S : Set SpaceTime) (w : SpaceTime), w ≠ 0 →
      (∀ s : ℝ, 0 ≤ s → s • w ∈ S) → ¬ HasLocalModel ({p} : Set SpaceTime) p S := by
    rintro S w hw hS ⟨φ, hp, h0, -, -, hm⟩
    have hc : Filter.Tendsto (fun s : ℝ => s • w) (nhdsWithin 0 (Ioi 0)) (nhds (0 : SpaceTime)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ w))
    obtain ⟨s, hst, hs⟩ := ((hc.eventually (φ.open_target.mem_nhds (h0 ▸ φ.map_source hp))).and
      self_mem_nhdsWithin).exists
    have h : φ.symm (s • w) = p := (hm _ (φ.map_target hst)).2 (by
      rw [φ.right_inv hst]
      exact hS s (le_of_lt hs))
    have h' := congrArg φ h
    rw [φ.right_inv hst, h0, smul_eq_zero] at h'
    exact h'.elim (ne_of_gt hs) hw
  rintro (h | ⟨d, -, -, h⟩ | ⟨w, f, hw, h⟩)
  · exact key _ (1, 0) (by simp) (fun s _ => by simp [facetModel]) h
  · exact key (seamModel d) (1, 0) (by simp) (fun s _ => ⟨0, 0, le_rfl, by simp⟩) h
  · refine key _ (0, w 0) (fun e => ?_) (fun s hs => ?_) h
    · simpa [show w 0 = 0 from (Prod.ext_iff.1 e).2] using hw.1 0
    · exact ⟨by simp, 0, 1, by decide, s, 0, 0, hs, le_rfl, le_rfl, by simp⟩

/-- A single event is no foam between empty webs. -/
theorem not_exists_foam_point :
    ¬ ∃ F : Foam Web.empty Web.empty, F.carrier = {((1 / 2 : ℝ), (0 : Space))} := by
  rintro ⟨F, hF⟩
  have h := F.model ((1 / 2 : ℝ), 0) (by rw [hF]; rfl) (by norm_num) (by norm_num)
  rw [hF] at h
  exact not_hasFoamModel_singleton.1 _ h

/-- Four directions in space no two of which are on one ray. -/
def direction : Fin 4 → Space := ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0]

/-- Of the four directions at least one is on none of three given rays. -/
theorem exists_direction_not_mem (d : Fin 3 → Space) :
    ∃ a, ∀ s : ℝ, 0 < s → s • direction a ∉ rays d := by
  by_contra! H
  choose s hs hmem using H
  choose i t ht hi using hmem
  obtain ⟨a, b, hab, hib⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  have hne : ∀ a : Fin 4, t a ≠ 0 := fun a e => by
    have := hi a
    rw [e, zero_smul, smul_eq_zero] at this
    refine this.elim (hs a).ne' fun e' => ?_
    have e0 := congrArg (fun v : Space => v 0) e'
    have e1 := congrArg (fun v : Space => v 1) e'
    fin_cases a <;> simp [direction] at e0 e1
  have key : direction a = (t a / s a * (s b / t b)) • direction b := by
    have ha : direction a = (t a / s a) • d (i a) := by
      rw [div_eq_inv_mul, mul_smul, ← hi a, inv_smul_smul₀ (hs a).ne']
    have hb : d (i b) = (s b / t b) • direction b := by
      rw [div_eq_inv_mul, mul_smul, hi b, inv_smul_smul₀ (hne b)]
    rw [ha, hib, hb, smul_smul]
  set r := t a / s a * (s b / t b) with hr
  have hpos : 0 < r := by
    have hta := lt_of_le_of_ne (ht a) (hne a).symm
    have htb := lt_of_le_of_ne (ht b) (hne b).symm
    have := hs a
    have := hs b
    positivity
  have e0 := congrArg (fun v : Space => v 0) key
  have e1 := congrArg (fun v : Space => v 1) key
  fin_cases a <;> fin_cases b <;> simp [direction] at e0 e1 hab <;> linarith

/-- No model of a foam has an inner point: the whole of space-time has no such model anywhere, so
no solid region is a foam. -/
theorem not_hasFoamModel_univ :
    (∀ p : SpaceTime, ¬ HasFoamModel (univ : Set SpaceTime) p) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q univ := by
  suffices H : ∀ p : SpaceTime, ¬ HasFoamModel (univ : Set SpaceTime) p from
    ⟨H, fun K₀ K₁ F q hq h0 h1 h => H 0 (hasFoamModel_of_hasLocalModel F hq h0 h1 h)⟩
  intro p
  have key : ∀ (S : Set SpaceTime) (w : SpaceTime),
      (∀ s : ℝ, 0 < s → s • w ∉ S) → ¬ HasLocalModel (univ : Set SpaceTime) p S := by
    rintro S w hS ⟨φ, hp, h0, -, -, hm⟩
    have hc : Filter.Tendsto (fun s : ℝ => s • w) (nhdsWithin 0 (Ioi 0)) (nhds (0 : SpaceTime)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ w))
    obtain ⟨s, hst, hs⟩ := ((hc.eventually (φ.open_target.mem_nhds (h0 ▸ φ.map_source hp))).and
      self_mem_nhdsWithin).exists
    have h := (hm _ (φ.map_target hst)).1 (mem_univ _)
    rw [φ.right_inv hst] at h
    exact hS s hs h
  rintro (h | ⟨d, -, -, h⟩ | ⟨w, f, -, h⟩)
  · exact key _ (0, vec 0 1 0) (fun s hs e => hs.ne' (by simpa [facetModel] using e)) h
  · obtain ⟨a, ha⟩ := exists_direction_not_mem d
    exact key _ (0, direction a) (fun s hs => ha s hs) h
  · exact key _ (1, 0) (fun s hs e => hs.ne' (by simpa using e.1)) h

/-- The cone on the arcs of the regular tetrahedron holds the middle of an edge and leaves out
the middle of a face. -/
theorem tetrahedralModel_edge_face :
    ((0 : ℝ), vec 2 0 0) ∈ tetrahedralModel corner middleArc ∧
      ((0 : ℝ), vec 1 1 (-1)) ∉ tetrahedralModel corner middleArc := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨⟨rfl, 0, 1, by decide, Real.sqrt 3, Real.sqrt 3, 0, by positivity, by positivity,
    le_rfl, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [corner, vec] <;> field_simp <;> norm_num
  · rintro ⟨-, j, k, hjk, s, t, u, hs, ht, hu, e⟩
    rw [middleArc, if_pos hjk, smul_smul, smul_add] at e
    have hu' : 0 ≤ u * (Real.sqrt 3 / 2) := by positivity
    have h3' : 0 < (Real.sqrt 3)⁻¹ := by positivity
    have e0 := congrArg (fun v : Space => v 0) e
    have e1 := congrArg (fun v : Space => v 1) e
    have e2 := congrArg (fun v : Space => v 2) e
    fin_cases j <;> fin_cases k <;> simp [corner, vec] at e0 e1 e2 hjk <;> nlinarith

/-- Two half-planes meeting at an angle are no model of a foam: a seam has three distinct ones. -/
theorem not_hasFoamModel_crease :
    ¬ HasFoamModel {q : SpaceTime | q.2 2 = 0 ∧
      ((q.2 1 = 0 ∧ 0 ≤ q.2 0) ∨ (q.2 0 = 0 ∧ 0 ≤ q.2 1))} (0 : SpaceTime) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q {q : SpaceTime | q.2 2 = 0 ∧
          ((q.2 1 = 0 ∧ 0 ≤ q.2 0) ∨ (q.2 0 = 0 ∧ 0 ≤ q.2 1))} :=
  ⟨GaugeAnalysis.WebsProbes.not_hasFoamModel_crease, fun _ _ F _ hq h0 h1 h =>
    GaugeAnalysis.WebsProbes.not_hasFoamModel_crease
      (hasFoamModel_of_hasLocalModel F hq h0 h1 h)⟩

/-- The third model is needed: the cone at a tetrahedral point looks neither like a facet nor
like a seam. -/
theorem tetrahedral_point_third_model :
    HasFoamModel (tetrahedralModel corner middleArc) (0 : SpaceTime) ∧
      ¬ (HasLocalModel (tetrahedralModel corner middleArc) 0 facetModel ∨
        ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
          HasLocalModel (tetrahedralModel corner middleArc) 0 (seamModel d)) ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier,
        HasLocalModel F.carrier q (tetrahedralModel corner middleArc) →
          ¬ HasLocalModel F.carrier q facetModel ∧ ∀ d : Fin 3 → Space, (∀ i, d i ≠ 0) →
            ¬ HasLocalModel F.carrier q (seamModel d) :=
  have h := GaugeAnalysis.WebsProbes.hasFoamModel_tetrahedralCone isTetrahedralData_corner
  ⟨h.1, fun h' => h'.elim h.2.1 fun ⟨d, hd, hm⟩ => h.2.2 d hd hm, fun _ _ _ _ _ hT =>
    ⟨fun hf => h.2.1 (WebSanity.hasLocalModel_models hT hf), fun d hd hs =>
      h.2.2 d hd (WebSanity.hasLocalModel_models hT hs)⟩⟩

/-- A foam is embedded: two planes crossing at one event have none of the models there. -/
theorem not_hasFoamModel_crossing :
    ¬ HasFoamModel {q : SpaceTime | q.2 1 = 0 ∧ q.2 2 = 0 ∨ q.1 = 0 ∧ q.2 0 = 0} 0 ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q
          {q : SpaceTime | q.2 1 = 0 ∧ q.2 2 = 0 ∨ q.1 = 0 ∧ q.2 0 = 0} :=
  ⟨GaugeAnalysis.WebsProbes.not_hasFoamModel_doublePoint, fun _ _ F _ hq h0 h1 h =>
    GaugeAnalysis.WebsProbes.not_hasFoamModel_doublePoint
      (hasFoamModel_of_hasLocalModel F hq h0 h1 h)⟩

/-- Three half-planes meet at a seam and never four. -/
theorem not_hasFoamModel_four_branches :
    ¬ HasFoamModel {q : SpaceTime | ∃ i, ∃ t ≥ (0 : ℝ),
      q.2 = t • (![vec 1 0 0, vec 0 1 0, vec 0 0 1, vec (-1) (-1) (-1)] : Fin 4 → Space) i} 0 ∧
      ∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), ∀ q ∈ F.carrier, 0 < q.1 → q.1 < 1 →
        ¬ HasLocalModel F.carrier q {q : SpaceTime | ∃ i, ∃ t ≥ (0 : ℝ),
          q.2 = t • (![vec 1 0 0, vec 0 1 0, vec 0 0 1, vec (-1) (-1) (-1)] : Fin 4 → Space) i} :=
  ⟨GaugeAnalysis.WebsProbes.not_hasFoamModel_fourSheets, fun _ _ F _ hq h0 h1 h =>
    GaugeAnalysis.WebsProbes.not_hasFoamModel_fourSheets
      (hasFoamModel_of_hasLocalModel F hq h0 h1 h)⟩

/-- Unlike the vertices of webs, seams may have branches in independent directions. -/
theorem seam_not_coplanar :
    HasFoamModel (seamModel ![vec 1 0 0, vec 0 1 0, vec 0 0 1]) 0 :=
  GaugeAnalysis.WebsProbes.hasFoamModel_spreadSeam

/-- A foam is compact, so it is bounded in space as in time. -/
theorem exists_bound (F : Foam K₀ K₁) : ∃ R, ∀ q ∈ F.carrier, ‖q.2‖ ≤ R :=
  F.isCompact_carrier.isBounded.exists_norm_le.imp fun _ h q hq => (norm_snd_le q).trans (h q hq)

/-! ### Seams and facets -/

/-- The points of a foam between its ends that lie on no facet: its seams and tetrahedral points. -/
def seamGraph (F : Foam K₀ K₁) : Set SpaceTime :=
  {q ∈ F.carrier | 0 < q.1 ∧ q.1 < 1 ∧ ¬ HasLocalModel F.carrier q facetModel}

/-- **Seams meet four at a time:** near each of its points the graph of seams is a line or four
different rays in space. -/
theorem seamGraph_model (F : Foam K₀ K₁) {q : SpaceTime} (hq : q ∈ seamGraph F) :
    HasLocalModel (seamGraph F) q {p | p.2 = 0} ∨
      ∃ v : Fin 4 → Space, Function.Injective v ∧ (∀ i, ‖v i‖ = 1) ∧
        HasLocalModel (seamGraph F) q {p | p.1 = 0 ∧ ∃ i, ∃ r : ℝ, 0 ≤ r ∧ p.2 = r • v i} := by
  obtain ⟨hF, h0, h1, hn⟩ := hq
  have key {S : Set SpaceTime} (h : HasLocalModel F.carrier q S) :
      HasLocalModel (seamGraph F) q (offFacets S) :=
    (hasLocalModel_offFacets h).congr (isOpen_Ioo.prod isOpen_univ)
      (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨⟨h0, h1⟩, mem_univ _⟩
      fun x hx => ⟨fun h => ⟨h.1, hx.1.1, hx.1.2, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩
  rcases F.model q hF h0 h1 with h | ⟨d, hd, hne, h⟩ | ⟨v, mid, hv, h⟩
  · exact (hn h).elim
  · exact Or.inl (offFacets_seamModel hd hne ▸ key h)
  · exact Or.inr ⟨v, hv.2.1, hv.1, offFacets_tetrahedralModel hv ▸ key h⟩

/-- **One seam ends at each vertex of the two webs:** near the ends the graph of seams is the
product of the vertices with an interval. -/
theorem seamGraph_ends (F : Foam K₀ K₁) : ∃ ε > 0, ∀ (t : ℝ) (x : Space),
    (0 < t → t < ε → ((t, x) ∈ seamGraph F ↔ x ∈ K₀.vertices)) ∧
      (1 - ε < t → t < 1 → ((t, x) ∈ seamGraph F ↔ x ∈ K₁.vertices)) := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  -- the product of a web with the line
  have key (K : Web) (t : ℝ) (x : Space) {V : Set SpaceTime} (hV : IsOpen V) (hx : (t, x) ∈ V)
      (hXY : ∀ q ∈ V, q ∈ F.carrier ↔ q.2 ∈ K.carrier) :
      (t, x) ∈ F.carrier ∧ ¬ HasLocalModel F.carrier (t, x) facetModel ↔ x ∈ K.vertices := by
    rw [hXY _ hx]
    constructor
    · rintro ⟨hK, hn⟩
      by_contra hv
      exact hn (((K.smooth_edge x ⟨hK, hv⟩).line_prod t).congr hV hx fun q hq => (hXY q hq).symm)
    · intro hv
      obtain ⟨d, hd, hne, -, hm⟩ := K.planar_vertex x hv
      exact ⟨K.vertices_subset hv, FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam hd hne
        ((hm.line_prod t).congr hV hx fun q hq => (hXY q hq).symm)⟩
  refine ⟨min ε 1, by positivity, fun t x => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
  · rw [lt_min_iff] at h1
    rw [← key K₀ t x (V := Ioo 0 ε ×ˢ univ) (isOpen_Ioo.prod isOpen_univ) ⟨⟨h0, h1.1⟩, mem_univ _⟩
      fun q hq => (h q.1 q.2).1 hq.1.1.le hq.1.2]
    exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, h0, h1.2, h.2⟩⟩
  · have e := min_le_left ε 1
    have e' := min_le_right ε 1
    rw [← key K₁ t x (V := Ioo (1 - ε) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
      ⟨⟨by linarith, h1⟩, mem_univ _⟩ fun q hq => (h q.1 q.2).2 hq.1.1 hq.1.2.le]
    exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, by linarith, h1, h.2⟩⟩

/-- Six arcs between four points of a sphere, shrunk to a point in both directions of time: a closed
foam with two tetrahedral points. -/
def suspensionFoam {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}
    (h : IsTetrahedralData v mid) : Foam Web.empty Web.empty where
  carrier := suspension v mid
  isCompact_carrier := isCompact_suspension h
  subset_slab q hq := by
    obtain ⟨a, b⟩ := time_mem_Icc_suspension hq
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).1]) id,
      fun h0 _ => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).2]) id⟩⟩
  model _ hq _ _ := hasFoamModel_suspension h hq

/-- The foam of the corners of a regular tetrahedron. -/
abbrev tetrahedronFoam : Foam Web.empty Web.empty := suspensionFoam isTetrahedralData_corner

/-- A Klein bottle in space-time: a closed foam with one facet and no seams. -/
def kleinFoam : Foam Web.empty Web.empty where
  carrier := kleinSet
  isCompact_carrier := isCompact_kleinSet
  subset_slab q hq := by
    obtain ⟨a, b⟩ := FurtherNotions.FoamSeams.time_mem_Icc hq
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  exists_collar := ⟨1 / 8, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false (fun h => by linarith [(FurtherNotions.FoamSeams.time_mem_Icc h).1]) id,
      fun h0 _ => iff_of_false
        (fun h => by linarith [(FurtherNotions.FoamSeams.time_mem_Icc h).2]) id⟩⟩
  model _ hq _ _ := Or.inl (hasLocalModel_kleinSet hq)

/-- At each of the two tetrahedral points four seams meet. -/
theorem suspensionFoam_apex {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}
    (hv : IsTetrahedralData v mid) {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) :
    (t, (0 : Space)) ∈ seamGraph (suspensionFoam hv) ∧
      HasLocalModel (seamGraph (suspensionFoam hv)) (t, 0)
        {p | p.1 = 0 ∧ ∃ i, ∃ r : ℝ, 0 ≤ r ∧ p.2 = r • v i} := by
  obtain ⟨hq, hm⟩ := hasLocalModel_suspension_apex (v := v) (mid := mid) ht
  have h := hasLocalModel_offFacets hm
  rw [offFacets_tetrahedralModel hv] at h
  have h01 : 0 < t ∧ t < 1 := by rcases ht with rfl | rfl <;> norm_num
  have hn := (mem_iff_of_hasLocalModel h).2 ⟨rfl, 0, 0, le_rfl, by simp⟩
  exact ⟨⟨hq, h01.1, h01.2, hn.2⟩, h.congr (isOpen_Ioo.prod isOpen_univ)
    (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨h01, mem_univ _⟩
    fun x hx => ⟨fun h => ⟨h.1, hx.1.1, hx.1.2, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩⟩

/-- **An arc may be half of a great circle:** two of the four points at a tetrahedral point may be
opposite, and then two of the seams form one smooth curve. -/
theorem exists_opposite_seams : ∃ (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space)
    (F : Foam Web.empty Web.empty), v 0 + v 1 = 0 ∧ IsTetrahedralData v mid ∧
      HasLocalModel F.carrier ((1 / 4 : ℝ), 0) (tetrahedralModel v mid) :=
  ⟨bentVertex, bentMiddle, suspensionFoam isTetrahedralData_bent,
    space_ext (by simp [bentVertex]) (by simp [bentVertex]) (by simp [bentVertex]),
    isTetrahedralData_bent, (hasLocalModel_suspension_apex (.inl rfl)).2⟩

/-- A surface in space-time is orientable when a continuous field of skew forms is non-zero on any
two independent tangent vectors of it. -/
def IsOrientableSurface (S : Set SpaceTime) : Prop :=
  ∃ o : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ, ContinuousOn o S ∧ (∀ q u, o q u u = 0) ∧
    ∀ q ∈ S, ∀ u ∈ tangentConeAt ℝ S q, ∀ w ∈ tangentConeAt ℝ S q,
      LinearIndependent ℝ ![u, w] → o q u w ≠ 0

/-- **Facets need not be orientable:** the Klein bottle is a closed foam with a single facet, which
is not orientable, unlike the sphere. -/
theorem kleinFoam_not_orientable : IsConnected kleinFoam.carrier ∧ seamGraph kleinFoam = ∅ ∧
    ¬ IsOrientableSurface kleinFoam.carrier ∧ IsOrientableSurface sphereFoam.carrier := by
  refine ⟨isConnected_kleinSet, eq_empty_of_forall_notMem fun q hq =>
    hq.2.2.2 (hasLocalModel_kleinSet hq.1), ?_, exists_ne_zero_sphereSet⟩
  rintro ⟨o, ho, -, h⟩
  obtain ⟨q, hq, u, hu, w, hw, hi, h0⟩ := exists_eq_zero_kleinSet ho
  exact h q hq u hu w hw hi h0

/-! ### Dots -/

/-- **Dots on a cylinder:** they lie over the edges of the web, never over its vertices, between the
two ends; each finite set of such points is the set of dots of a foam. -/
theorem exists_dotted_cylinder_iff {K : Web} {D : Set SpaceTime} :
    (∃ F : Foam K K D, F.carrier = (Foam.cylinder K).carrier) ↔
      D.Finite ∧ D ⊆ Ioo 0 1 ×ˢ (K.carrier \ K.vertices) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.finite_dots, fun q hq => ?_⟩
    have h := F.isFacetPoint q hq
    have ht := F.time_mem_Ioo_of_facet h
    rw [hF] at h
    refine ⟨ht, ((mem_iff_of_hasLocalModel h).2 ⟨rfl, rfl⟩).2, fun hv => ?_⟩
    obtain ⟨d, hd, hne, hs⟩ := FurtherTheorems.DottedFoams.cylinder_seam hv ht
    exact FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam hd hne hs h
  · rintro ⟨hD, h⟩
    exact ⟨{ Foam.cylinder K with
      finite_dots := hD
      isFacetPoint := fun q hq => FurtherTheorems.DottedFoams.cylinder_facet (h hq).2 (h hq).1 }, rfl⟩

/-- **A sphere with dots:** each finite set of points of the round sphere is the set of dots of a
closed foam. -/
def dottedSphere {D : Set SpaceTime} (hD : D.Finite) (hs : D ⊆ sphereSet) :
    Foam Web.empty Web.empty D where
  __ := sphereFoam
  finite_dots := hD
  isFacetPoint _ hq := FoamSphere.hasLocalModel_sphereSet (hs hq)

/-- **Dots are inner points of facets:** a foam may carry each finite set of points that are neither
on its seams nor at its ends, and no other set. -/
theorem exists_dotted_iff (F : Foam K₀ K₁) {D : Set SpaceTime} :
    (∃ G : Foam K₀ K₁ D, G.carrier = F.carrier) ↔
      D.Finite ∧ ∀ q ∈ D, q ∈ F.carrier \ seamGraph F ∧ 0 < q.1 ∧ q.1 < 1 := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.finite_dots, fun q hq => ?_⟩
    have h := G.isFacetPoint q hq
    have ht := G.time_mem_Ioo_of_facet h
    rw [hG] at h
    exact ⟨⟨(mem_iff_of_hasLocalModel h).2 ⟨rfl, rfl⟩, fun hn => hn.2.2.2 h⟩, ht⟩
  · rintro ⟨hD, h⟩
    refine ⟨{ F with finite_dots := hD, isFacetPoint := fun q hq => ?_ }, rfl⟩
    by_contra hn
    exact (h q hq).1.2 ⟨(h q hq).1.1, (h q hq).2.1, (h q hq).2.2, hn⟩

/-- The foams with the dots `D` are the members of `DottedFoam` with these dots. -/
theorem exists_equiv_dottedFoam (D : Set SpaceTime) :
    ∃ e : Foam K₀ K₁ D ≃ {G : FurtherTheorems.DottedFoams.DottedFoam K₀ K₁ // G.dots = D},
      ∀ F, (e F).1.foam.carrier = F.carrier :=
  ⟨{
    toFun F := ⟨{
      foam := { F with finite_dots := finite_empty, isFacetPoint := fun _ h => h.elim }
      dots := D
      finite_dots := F.finite_dots
      isFacetPoint := fun q hq =>
        have h := F.isFacetPoint q hq
        ⟨(F.time_mem_Ioo_of_facet h).1, (F.time_mem_Ioo_of_facet h).2, h⟩ }, rfl⟩
    invFun G := { G.1.foam with
      finite_dots := G.2 ▸ G.1.finite_dots
      isFacetPoint := fun q hq => (G.1.isFacetPoint q (G.2.symm ▸ hq)).2.2 }
    left_inv _ := rfl
    right_inv G := Subtype.ext (FurtherTheorems.DottedFoams.DottedFoam.ext rfl G.2.symm) },
    fun _ => rfl⟩

/-! ### Isotopy -/

/-- Every foam is isotopic to itself. -/
theorem isIsotopic_refl (F : Foam K₀ K₁) : F.IsIsotopic F :=
  ⟨fun p => p.2, fun p => p.2, contDiff_snd.contDiffOn, contDiff_snd.contDiffOn,
    fun _ => ⟨fun _ h => h, fun _ h => h, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩,
    fun _ _ => rfl, image_id' _⟩

/-- Isotopy of foams is symmetric. -/
theorem isIsotopic_symm {F F' : Foam K₀ K₁} (h : F.IsIsotopic F') : F'.IsIsotopic F := by
  obtain ⟨h, k, hh, hk, hs, h0, himg⟩ := h
  have hk1 : ContDiffOn ℝ ∞ (fun p : ℝ × SpaceTime => k (1, p.2)) (univ ×ˢ Foam.slab) :=
    hk.comp (contDiffOn_const.prodMk contDiffOn_snd) fun p hp => ⟨mem_univ _, hp.2⟩
  have hk' : ContDiffOn ℝ ∞ (fun p : ℝ × SpaceTime => k (1 - p.1, p.2)) (univ ×ˢ Foam.slab) :=
    hk.comp ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd)
      fun p hp => ⟨mem_univ _, hp.2⟩
  refine ⟨fun p => h (1 - p.1, k (1, p.2)), fun p => h (1, k (1 - p.1, p.2)),
    hh.comp ((contDiffOn_const.sub contDiffOn_fst).prodMk hk1)
      (fun p hp => ⟨mem_univ _, (hs 1).2.1 hp.2⟩),
    hh.comp (contDiffOn_const.prodMk hk') (fun p hp => ⟨mem_univ _, (hs (1 - p.1)).2.1 hp.2⟩),
    fun s => ⟨fun q hq => (hs (1 - s)).1 ((hs 1).2.1 hq),
      fun q hq => (hs 1).1 ((hs (1 - s)).2.1 hq), fun q hq => ?_⟩, fun q hq => ?_, ?_⟩
  · have a := (hs 1).2.1 hq
    have b := (hs (1 - s)).2.1 hq
    refine ⟨?_, ?_, fun hb => ?_⟩
    · change h (1, k (1 - s, h (1 - s, k (1, q)))) = q
      rw [((hs (1 - s)).2.2 _ a).1, ((hs 1).2.2 q hq).2.1]
    · change h (1 - s, k (1, h (1, k (1 - s, q)))) = q
      rw [((hs 1).2.2 _ b).1, ((hs (1 - s)).2.2 q hq).2.1]
    · have e : k (1, q) = q := by
        conv_lhs => rw [← ((hs 1).2.2 q hq).2.2 hb]
        exact ((hs 1).2.2 q hq).1
      change h (1 - s, k (1, q)) = q
      rw [e, ((hs (1 - s)).2.2 q hq).2.2 hb]
  · change h (1 - 0, k (1, q)) = q
    rw [sub_zero, ((hs 1).2.2 q hq).2.1]
  · have hF : ∀ x ∈ F.carrier, x ∈ Foam.slab := fun x hx => F.subset_slab hx
    rw [← himg, image_image]
    refine (image_congr fun x hx => ?_).trans (image_id' _)
    change h (1 - 1, k (1, h (1, x))) = x
    rw [sub_self, ((hs 1).2.2 x (hF x hx)).1, h0 x (hF x hx)]

/-- An isotopy fixes both ends, so isotopic foams join the same points of the two ends. -/
theorem joinedIn_of_isIsotopic {K₀ K₁ : Web} {F F' : Foam K₀ K₁} (h : Foam.IsIsotopic F F')
    {x y : Space} (hj : JoinedIn F.carrier ((0 : ℝ), x) ((1 : ℝ), y)) :
    JoinedIn F'.carrier ((0 : ℝ), x) ((1 : ℝ), y) := by
  obtain ⟨g, k, hg, -, hs, -, he⟩ := h
  have hc : ContinuousOn (fun q => g (1, q)) F.carrier :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨mem_univ _, F.subset_slab hq⟩
  have hp := hj.map_continuousOn hc
  rw [he] at hp
  rwa [((hs 1).2.2 _ (F.subset_slab hj.source_mem)).2.2 (Or.inl rfl),
    ((hs 1).2.2 _ (F.subset_slab hj.target_mem)).2.2 (Or.inr rfl)] at hp

/-- Bending moves the sphere through an isotopy to a different foam. -/
theorem exists_isIsotopic_ne : ∃ F F' : Foam Web.empty Web.empty, F.IsIsotopic F' ∧ F ≠ F' := by
  refine ⟨sphereFoam, bentSphereFoam, ⟨fun p => bend (-1 * p.1) p.2, fun p => bend (1 * p.1) p.2,
    (FoamSphere.contDiff_bend_family (-1)).contDiffOn,
    (FoamSphere.contDiff_bend_family 1).contDiffOn,
    fun s => ⟨fun q hq => ⟨hq.1, mem_univ _⟩, fun q hq => ⟨hq.1, mem_univ _⟩, fun q _ => ?_⟩,
    fun q _ => event_ext rfl rfl rfl (by simp [bend]), ?_⟩, fun e => ?_⟩
  · refine ⟨event_ext rfl rfl rfl (by simp [bend]), event_ext rfl rfl rfl (by simp [bend]),
      fun hb => event_ext rfl rfl rfl ?_⟩
    rcases hb with hb | hb <;> simp [bend, hb]
  · change (fun q : SpaceTime => bend (-1 * 1) q) '' sphereSet = bend 1 ⁻¹' sphereSet
    rw [mul_one]
    exact congrFun (image_eq_preimage_of_inverse (f := bend (-1)) (g := bend 1)
      (fun q => by simpa using FoamSphere.bend_neg_bend (-1) q)
      (fun q => FoamSphere.bend_neg_bend 1 q)) sphereSet
  · have h := congrArg Foam.carrier e
    have hm : bend 1 ((1 / 4 : ℝ), (0 : Space)) ∈ sphereSet :=
      (Set.ext_iff.1 h _).1 FoamSphere.quarter_mem_sphereSet
    have := hm.1
    norm_num [bend] at this

/-- Isotopy of foams is transitive, so it is an equivalence relation. -/
theorem equivalence_isIsotopic (K₀ K₁ : Web) :
    Equivalence (Foam.IsIsotopic (K₀ := K₀) (K₁ := K₁)) :=
  ⟨isIsotopic_refl, isIsotopic_symm, GaugeAnalysis.FoamIsotopy.isIsotopic_trans⟩

/-- A cylinder before or after a foam changes it only by an isotopy: cylinders are the identities
of the category of webs and isotopy classes of foams. -/
theorem isIsotopic_cylinder_units (F : Foam K₀ K₁) :
    F.IsIsotopic (F.stack (Foam.cylinder K₀)) ∧ F.IsIsotopic ((Foam.cylinder K₁).stack F) :=
  ⟨GaugeAnalysis.FoamIsotopy.isIsotopic_stack_cylinder F,
    GaugeAnalysis.FoamIsotopy.isIsotopic_cylinder_stack F⟩

/-- Stacking is associative up to isotopy. -/
theorem isIsotopic_stack_assoc {K₃ : Web} (H : Foam K₂ K₃) (G : Foam K₁ K₂) (F : Foam K₀ K₁) :
    (H.stack (G.stack F)).IsIsotopic ((H.stack G).stack F) :=
  GaugeAnalysis.FoamIsotopy.isIsotopic_stack_assoc H G F

/-- Composites of isotopic foams are isotopic: stacking passes to isotopy classes. -/
theorem isIsotopic_stack {G G' : Foam K₁ K₂} {F F' : Foam K₀ K₁} (hG : G.IsIsotopic G')
    (hF : F.IsIsotopic F') : (G.stack F).IsIsotopic (G'.stack F') :=
  GaugeAnalysis.FoamIsotopy.isIsotopic_stack_congr hG hF

/-- The round sphere is connected. -/
theorem isPreconnected_sphereSet : IsPreconnected sphereSet := by
  let a : Space → SpaceTime := fun v => (1 / 2 + v 0 / 4, vec (v 1 / 4) (v 2 / 4) 0)
  have he : sphereSet = a '' Metric.sphere 0 1 := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨h2, h⟩
      refine ⟨vec (4 * (t - 1 / 2)) (4 * x 0) (4 * x 1), ?_, ?_⟩
      · simp only [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
          Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, vec_zero, vec_one, vec_two]
        linear_combination 16 * h
      · exact event_ext (by simp [a]) (by simp [a]) (by simp [a]) (by simpa [a] using h2.symm)
    · rintro ⟨v, hv, e⟩
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hv
      rw [← e]
      refine ⟨by simp [a], ?_⟩
      simp only [a, vec_zero, vec_one]
      linear_combination hv / 16
  have hc : ∀ i : Fin 3, Continuous fun v : Space => v i := fun i => PiLp.continuous_apply 2 _ i
  rw [he]
  refine ((isConnected_sphere ?_ (0 : Space) zero_le_one).isPreconnected).image _
    (((continuous_const.add ((hc 0).div_const 4)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))).continuousOn)
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  · fin_cases i <;> simp <;> fun_prop

/-- Two spheres, one after the other, are a closed foam with points in both halves and none at
time `1/2`; it is not isotopic to one sphere, which is connected. -/
theorem not_isIsotopic_two_spheres :
    ((1 / 8 : ℝ), (0 : Space)) ∈ (sphereFoam.stack sphereFoam).carrier ∧
      ((5 / 8 : ℝ), (0 : Space)) ∈ (sphereFoam.stack sphereFoam).carrier ∧
      ¬ sphereFoam.IsIsotopic (sphereFoam.stack sphereFoam) := by
  have h1 : ((1 / 8 : ℝ), (0 : Space)) ∈ (sphereFoam.stack sphereFoam).carrier := by
    rw [GaugeAnalysis.FoamIsotopy.mem_stack_of_le _ _ _ (by norm_num)]
    norm_num
    exact FoamSphere.quarter_mem_sphereSet
  have h2 : ((5 / 8 : ℝ), (0 : Space)) ∈ (sphereFoam.stack sphereFoam).carrier := by
    rw [GaugeAnalysis.FoamIsotopy.mem_stack_of_ge _ _ _ (by norm_num)]
    norm_num
    exact FoamSphere.quarter_mem_sphereSet
  refine ⟨h1, h2, ?_⟩
  rintro ⟨g, k, hg, -, hs, -, he⟩
  have hp : IsPreconnected (sphereFoam.stack sphereFoam).carrier :=
    he ▸ isPreconnected_sphereSet.image _ (hg.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨mem_univ _, sphereFoam.subset_slab hq⟩)
  obtain ⟨q, hq, hq'⟩ := hp.image _ continuous_fst.continuousOn |>.ordConnected.out
    ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ (show (1 / 2 : ℝ) ∈ Icc (1 / 8) (5 / 8) by norm_num)
  have hx : q.2 ∈ Web.empty.carrier := by
    rw [← stack_slice_half sphereFoam sphereFoam]
    change ((1 / 2 : ℝ), q.2) ∈ (sphereFoam.stack sphereFoam).carrier
    rwa [show ((1 / 2 : ℝ), q.2) = q from Prod.ext hq'.symm rfl]
  exact hx

/-- Isotopy does not relate every two foams: no foam with points is isotopic to the empty one. -/
theorem not_isIsotopic_empty : ¬ sphereFoam.IsIsotopic (Foam.cylinder Web.empty) := by
  rintro ⟨g, k, -, -, -, -, he⟩
  exact ((Set.ext_iff.1 he _).1 ⟨_, FoamSphere.quarter_mem_sphereSet, rfl⟩).2

/-- A closed foam in the middle half of the time, with facets and seams only. -/
def sheetFoam {X : Set SpaceTime} (hc : IsCompact X)
    (ht : ∀ q ∈ X, q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hm : ∀ q ∈ X, ThetaFoams.HasSheets X q) :
    Foam Web.empty Web.empty where
  carrier := X
  isCompact_carrier := hc
  subset_slab q hq := ⟨⟨by linarith [(ht q hq).1], by linarith [(ht q hq).2]⟩, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false (fun h => by linarith [(ht _ h).1]) id,
      fun h0 _ => iff_of_false (fun h => by linarith [(ht _ h).2]) id⟩⟩
  model q hq _ _ := (hm q hq).imp_right Or.inl

/-- **Isotopies are smooth:** a disc with two paraboloids over its boundary circle is not isotopic
to the disc with a round sphere over it, though a continuous family of homeomorphisms carries the
first foam to the second (`ThetaFoams.exists_continuous_isotopy`). -/
theorem exists_not_isIsotopic_of_continuous :
    ∃ F F' : Foam Web.empty Web.empty, F.carrier = ThetaFoams.capSet ∧
      F'.carrier = ThetaFoams.roundSet ∧ ¬ F.IsIsotopic F' := by
  refine ⟨sheetFoam ThetaFoams.isCompact_capSet
      (fun _ h => (ThetaFoams.mem_cylinder_of_capSet h).2.1) fun _ => ThetaFoams.hasSheets_capSet,
    sheetFoam ThetaFoams.isCompact_roundSet
      (fun _ h => (ThetaFoams.mem_cylinder_of_roundSet h).2.1)
      fun _ => ThetaFoams.hasSheets_roundSet, rfl, rfl, ?_⟩
  rintro ⟨h, k, hh, hk, hs, -, he⟩
  have hc : ContDiff ℝ ∞ fun q : SpaceTime => ((1 : ℝ), q) := contDiff_const.prodMk contDiff_id
  exact ThetaFoams.image_ne (hh.comp hc.contDiffOn fun q hq => ⟨mem_univ _, hq⟩)
    (hk.comp hc.contDiffOn fun q hq => ⟨mem_univ _, hq⟩) (fun q hq => ((hs 1).2.2 q hq).1)
    (fun q hq => ((hs 1).2.2 q hq).2.1) he

/-- The foam of a web that makes a full turn about an axis on the way. -/
def turnedCylinder (K : Web) : Foam K K where
  carrier := FullTurn.fullTurn ⁻¹' (Icc 0 1 ×ˢ K.carrier)
  isCompact_carrier :=
    FullTurn.fullTurn.isCompact_preimage.2 (isCompact_Icc.prod K.isCompact_carrier)
  subset_slab _ hq := ⟨(FullTurn.mem_preimage_fullTurn.1 hq).1, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x => ⟨fun h0 h1 => by
    rw [mem_preimage, FullTurn.fullTurn_of_end (Or.inl h1.le)]
    exact ⟨fun h => h.2, fun h => ⟨⟨h0, by linarith⟩, h⟩⟩, fun h0 h1 => by
    rw [mem_preimage, FullTurn.fullTurn_of_end (q := (t, x)) (Or.inr (by linarith))]
    exact ⟨fun h => h.2, fun h => ⟨⟨by linarith, h1⟩, h⟩⟩⟩⟩
  model q hq h0 h1 := by
    have key {S : Set SpaceTime}
        (h : HasLocalModel (Foam.cylinder K).carrier (FullTurn.fullTurn q) S) :
        HasLocalModel (FullTurn.fullTurn ⁻¹' (Icc 0 1 ×ˢ K.carrier)) q S :=
      FoamSphere.hasLocalModel_preimage _ FullTurn.contDiff_fullTurn
        FullTurn.contDiff_fullTurn_symm h
    exact ((Foam.cylinder K).model (FullTurn.fullTurn q) hq
      ((FullTurn.fullTurn_fst q).symm ▸ h0) ((FullTurn.fullTurn_fst q).symm ▸ h1)).imp key (Or.imp
        (Exists.imp fun _ h => ⟨h.1, h.2.1, key h.2.2⟩)
        (Exists.imp fun _ => Exists.imp fun _ h => ⟨h.1, key h.2⟩))

/-- An isotopy fixes both ends, so it cannot undo the full turn of a web with a vertex. -/
theorem not_isIsotopic_turnedCylinder {K : Web} (hK : K.vertices.Nonempty) :
    ¬ (Foam.cylinder K).IsIsotopic (turnedCylinder K) := by
  rintro ⟨h, k, hh, hk, hm, h0, h1⟩
  obtain ⟨v, hv⟩ := hK
  exact FullTurn.false_of_isotopy K hv FullTurn.contDiff_angle
    (FullTurn.angle_of_le (by norm_num)) (FullTurn.angle_of_ge (by norm_num)) hh hk hm h0
    fun q hq => (FullTurn.mem_preimage_fullTurn.1 (h1.subset (mem_image_of_mem _ hq))).2

/-- **An isotopy keeps the ends in place:** a web with a vertex bounds a foam that turns once on the
way and is not isotopic to the cylinder, though turns that move the later end lead from one to the
other. -/
theorem exists_not_isIsotopic_fullTurn {K : Web} (hK : K.vertices.Nonempty) :
    ∃ F : Foam K K, F.carrier = FullTurn.fullTurn ⁻¹' (Foam.cylinder K).carrier ∧
      ¬ (Foam.cylinder K).IsIsotopic F :=
  ⟨turnedCylinder K, rfl, not_isIsotopic_turnedCylinder hK⟩

end FoamSanity

end InstantonWeb

end
