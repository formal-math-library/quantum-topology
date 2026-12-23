/-
Singular points of a simple polyhedron, by neighbourhoods homeomorphic to an open disc.
-/
import Canon.Lemmas.Topology.SpineModels.PlanarPoint
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Special spines by neighbourhoods homeomorphic to a disc

In the source a point of a spine is singular when it has no neighbourhood homeomorphic to a disc;
a special spine is one in which the points that are not singular form a disjoint union of open
discs, and the singular points other than the vertices have intervals as components.  In the
library the singular set is made of the points of the triple lines and the vertices.  The two
definitions are shown to agree.  The disc around a point is read as an open disc, so that a boundary
point of a surface has none.

## Main results

* `Checks.SpecialSpine.mem_spineSingularSet_iff`: singular points are those without a disc around
  them.
* `Checks.SpecialSpine.isSpecialPolyhedron_iff`: special polyhedra as in the source.
* `Checks.SpecialSpine.isOpen_connectedComponentIn`: the discs are open in the polyhedron.
-/

noncomputable section

open Set Topology Metric SpineModel SpineWitness

namespace Checks.SpecialSpine

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `x` has a neighbourhood homeomorphic to an open disc. -/
def HasDisc {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ N ∈ 𝓝 x, Nonempty (N ≃ₜ ball (0 : Plane) 1)

/-- An inner point of a closed disc that is a neighbourhood of it has an open disc around it. -/
theorem hasDisc_of_homeomorph {X : Type*} [TopologicalSpace X] {x : X} {N : Set X} (hN : N ∈ 𝓝 x)
    (e : N ≃ₜ closedBall (0 : Plane) 1) (h : ‖(e ⟨x, mem_of_mem_nhds hN⟩ : Plane)‖ < 1) :
    HasDisc x := by
  let g : ball (0 : Plane) 1 → X := fun p => e.symm (inclusion ball_subset_closedBall p)
  have hg : IsEmbedding g :=
    .comp .subtypeVal (e.symm.isEmbedding.comp (.inclusion ball_subset_closedBall))
  refine ⟨range g, ?_, ⟨hg.toHomeomorph.symm⟩⟩
  rw [← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hN) hN]
  refine Filter.mem_map.2 (Filter.mem_of_superset (((continuous_norm.comp
    continuous_subtype_val).comp e.continuous).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h)) fun z hz => ⟨⟨e z, mem_ball_zero_iff.2 hz⟩, ?_⟩)
  exact congrArg Subtype.val (e.symm_apply_apply z)

/-- A boundary point of a closed disc has no open disc around it. -/
theorem not_hasDisc_of_norm_eq_one {x : closedBall (0 : Plane) 1} (hx : ‖(x : Plane)‖ = 1) :
    ¬ HasDisc x := by
  classical
  rintro ⟨N, hN, ⟨e⟩⟩
  let g : Plane → Plane := fun p => if hp : p ∈ ball 0 1 then e.symm ⟨p, hp⟩ else 0
  have hg : ∀ p : ball (0 : Plane) 1, g p = e.symm p := fun p => dif_pos p.2
  have hsub : g '' ball 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact hg ⟨p, hp⟩ ▸ (e.symm ⟨p, hp⟩ : closedBall (0 : Plane) 1).2
  have ho : IsOpen (g '' ball 0 1) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
      (continuousOn_iff_continuous_domRestrict.2 ?_) fun p hp q hq h => ?_
    · exact (continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous)).congr
        fun p => (hg p).symm
    · rw [hg ⟨p, hp⟩, hg ⟨q, hq⟩] at h
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext (Subtype.ext h)))
  have hx' := interior_maximal hsub ho
    ⟨e ⟨x, mem_of_mem_nhds hN⟩, Subtype.coe_prop _, by rw [hg, e.symm_apply_apply]⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hx] at hx'
  exact lt_irrefl _ hx'

/-- The square of the disc model is homeomorphic to the round disc, its centre going to an inner
point. -/
theorem exists_homeomorph_disc : ∃ e : disc ≃ₜ closedBall (0 : Plane) 1,
    ∀ x : disc, (x : Fin 3 → ℝ) = 0 → ‖(e x : Plane)‖ < 1 := by
  let s : Set Plane := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 1}
  have hle : ∀ (z : Plane) i, |z i| ≤ ‖z‖ := fun z i => PiLp.norm_apply_le z i
  have hs : IsClosed s := by
    change IsClosed ({z : Plane | |z 0| ≤ 1} ∩ {z : Plane | |z 1| ≤ 1})
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hc : Convex ℝ s := by
    have h : ∀ i : Fin 2, Convex ℝ {z : Plane | |z i| ≤ 1} := fun i => by
      simp only [abs_le]
      exact (convex_Icc (-1 : ℝ) 1).linear_preimage
        (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).toLinearMap
    exact (h 0).inter (h 1)
  have hb : Bornology.IsBounded s := by
    refine (isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left two_pos.le]
    have h0 := hz.1
    have h1 := hz.2
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have hi : 0 ∈ interior s := mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) fun z hz =>
      have hz' := mem_closedBall_zero_iff.1 hz
      ⟨(hle z 0).trans hz', (hle z 1).trans hz'⟩)
  obtain ⟨h, h0, h1, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc ⟨0, hi⟩ hb
  rw [hs.closure_eq] at h1
  have hd : ∀ i, Continuous fun x : disc => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  let e : disc ≃ₜ s :=
    { toFun := fun x => ⟨WithLp.toLp 2 ![x.1 0, x.1 1], x.2.2⟩
      invFun := fun z => ⟨![z.1 0, z.1 1, 0], rfl, z.2⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        fin_cases i
        exacts [rfl, rfl, x.2.1.symm])
      right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> rfl)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        exacts [hd 0, hd 1]
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact (by fun_prop : Continuous fun z : s => (z : Plane) 0)
        · exact (by fun_prop : Continuous fun z : s => (z : Plane) 1)
        · exact continuous_const }
  refine ⟨e.trans ((h.image s).trans (Homeomorph.setCongr h1)), fun x hx => ?_⟩
  have hx0 : (e x : Plane) = 0 := by
    ext i
    fin_cases i <;> simp [e, hx]
  exact mem_ball_zero_iff.1 (h0 ▸ mem_image_of_mem h (hx0 ▸ hi))

/-- A point with a disc around it is planar. -/
theorem isPlanarAt_of_hasDisc {X : Type*} [TopologicalSpace X] {x : X} (h : HasDisc x) :
    IsPlanarAt x := by
  obtain ⟨N, hN, ⟨e⟩⟩ := h
  refine (isPlanarAt_iff e (y := ⟨x, mem_of_mem_nhds hN⟩) hN).2 ⟨univ, Filter.univ_mem,
    fun z => ((z : Plane) 0, (z : Plane) 1), by fun_prop, fun z _ w _ hzw => ?_⟩
  have h' := Prod.ext_iff.1 hzw
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h'.1, h'.2]

/-- The centre of the triple line is not planar. -/
theorem not_isPlanarAt_tripleLine {y : tripleLine} (hy : (y : Fin 3 → ℝ) = 0) :
    ¬ IsPlanarAt y := by
  refine not_isPlanarAt_wings (fun x hx => ?_) (by simp [hy]) (by simp [hy]) (by simp [hy])
  obtain ⟨h0, ⟨h2, h, h'⟩ | ⟨h1, h, h'⟩ | ⟨h1, h, h'⟩⟩ := hx
  · exact ⟨x 0, 0, x 1, h0, h, h', funext fun i => by fin_cases i <;> simp [wingEnd, h2]⟩
  · exact ⟨x 0, 1, x 2, h0, h, h', funext fun i => by fin_cases i <;> simp [wingEnd, h1]⟩
  · exact ⟨x 0, 2, -x 1, h0, by linarith, by linarith,
      funext fun i => by fin_cases i <;> simp [wingEnd, h1]⟩

/-- A combination of two corners in the cone over their edge. -/
theorem combination_mem_vertexCone {i j : Fin 4} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : a • tetrahedronCorner i + b • tetrahedronCorner j ∈ vertexCone := by
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, ?_⟩⟩⟩
  have h := (convex_convexHull ℝ {0, tetrahedronCorner i, tetrahedronCorner j}).sum_mem
    (t := Finset.univ) (w := ![1 - a - b, a, b])
    (z := ![0, tetrahedronCorner i, tetrahedronCorner j])
    (fun k _ => by fin_cases k <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (fun k _ => subset_convexHull ℝ _ (by fin_cases k <;> simp))
  simpa [Fin.sum_univ_three] using h

/-- The apex of the cone over the edges of a tetrahedron is not planar. -/
theorem not_isPlanarAt_vertexCone {y : vertexCone} (hy : (y : Fin 3 → ℝ) = 0) :
    ¬ IsPlanarAt y := by
  -- the cone over four of the edges is a disc, and a fifth edge gives a curve that leaves it
  let r : ℝ → ℝ := fun a => max (-(1 / 2)) (min a (1 / 2))
  have hr : ∀ a, |r a| ≤ 1 / 2 := fun a =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  let G : ℝ × ℝ → Fin 3 → ℝ := fun p => ![r p.1 + r p.2, |r p.1| - |r p.2|, r p.1 - r p.2]
  let C : ℝ → Fin 3 → ℝ := fun s => ![0, min |s| 1, 0]
  have hG : ∀ p, G p ∈ vertexCone := fun p => by
    have h1 := hr p.1
    have h2 := hr p.2
    simp only [G]
    generalize r p.1 = a at h1 ⊢
    generalize r p.2 = b at h2 ⊢
    have key : ∀ i j : Fin 4, i ≠ j → |a| • tetrahedronCorner i + |b| • tetrahedronCorner j =
        ![a + b, |a| - |b|, a - b] → ![a + b, |a| - |b|, a - b] ∈ vertexCone := fun i j hij h =>
      h ▸ combination_mem_vertexCone hij (abs_nonneg a) (abs_nonneg b) (by linarith)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · refine key 0 1 (by decide) ?_
      rw [abs_of_nonneg ha, abs_of_nonneg hb]
      ext i
      fin_cases i <;> simp [tetrahedronCorner] <;> ring
    · refine key 0 3 (by decide) ?_
      rw [abs_of_nonneg ha, abs_of_nonpos hb]
      ext i
      fin_cases i <;> simp [tetrahedronCorner]
      ring
    · refine key 2 1 (by decide) ?_
      rw [abs_of_nonpos ha, abs_of_nonneg hb]
      ext i
      fin_cases i <;> simp [tetrahedronCorner] <;> ring
    · refine key 2 3 (by decide) ?_
      rw [abs_of_nonpos ha, abs_of_nonpos hb]
      ext i
      fin_cases i <;> simp [tetrahedronCorner]
      ring
  have hC : ∀ s, C s ∈ vertexCone := fun s => by
    have h := combination_mem_vertexCone (i := 0) (j := 2) (by decide)
      (a := min |s| 1 / 2) (b := min |s| 1 / 2) (by positivity) (by positivity)
      (by linarith [min_le_right |s| 1])
    convert h using 1
    ext i
    fin_cases i <;> simp [C, tetrahedronCorner]
  let S : Set (ℝ × ℝ) := Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(1 / 2)) (1 / 2)
  have hS : S ∈ 𝓝 (0 : ℝ × ℝ) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by simp)
  have hrS : ∀ a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), r a = a := fun a ha => by
    simp only [r]
    rw [min_eq_left ha.2.le, max_eq_right ha.1.le]
  refine not_isPlanarAt (fun p => ⟨G p, hG p⟩) (fun s => ⟨C s, hC s⟩) hS ?_ ?_ ?_ ?_ ?_ one_pos ?_
  · refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).continuousOn
    have hrc : Continuous r := by fun_prop
    fin_cases i <;> simp [G] <;> fun_prop
  · intro p hp q hq hpq
    have h := congrArg Subtype.val hpq
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp only [G, Matrix.cons_val, hrS _ hp.1, hrS _ hp.2, hrS _ hq.1, hrS _ hq.2] at h0 h2
    exact Prod.ext (by linarith) (by linarith)
  · refine Subtype.ext ?_
    have h0 : r 0 = 0 := hrS 0 ⟨by norm_num, by norm_num⟩
    rw [hy]
    ext i
    fin_cases i <;> simp [G, h0]
  · refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).continuousAt
    fin_cases i <;> simp [C] <;> fun_prop
  · refine Subtype.ext ?_
    rw [hy]
    ext i
    fin_cases i <;> simp [C]
  · intro s hs _ p hp h
    have h' := congrArg Subtype.val h
    have h0 := congrFun h' 0
    have h1 := congrFun h' 1
    have h2 := congrFun h' 2
    simp only [G, C, Matrix.cons_val, hrS _ hp.1, hrS _ hp.2] at h0 h1 h2
    have hp1 : p.1 = 0 := by linarith
    have hp2 : p.2 = 0 := by linarith
    rw [hp1, hp2, sub_self] at h1
    have := lt_min (abs_pos.2 hs.ne') one_pos
    linarith

variable {X : Type*} [TopologicalSpace X]

/-- **Singular points**: a point of a simple polyhedron belongs to a triple line or is a vertex
exactly when it has no neighbourhood homeomorphic to an open disc. -/
theorem mem_spineSingularSet_iff (h : IsSimpleSpine X) (x : X) :
    x ∈ spineSingularSet X ↔ ¬ HasDisc x := by
  constructor
  · rintro hx hd
    have hp := isPlanarAt_of_hasDisc hd
    rcases hx with ⟨N, hN, -, e, hxN, h0⟩ | ⟨N, hN, -, e, hxN, h0⟩
    · exact not_isPlanarAt_tripleLine h0 ((isPlanarAt_iff e (y := ⟨x, hxN⟩) hN).1 hp)
    · exact not_isPlanarAt_vertexCone h0 ((isPlanarAt_iff e (y := ⟨x, hxN⟩) hN).1 hp)
  · intro hd
    refine (h.2.2.2 x).resolve_left fun ⟨N, hN, _, e, _, h0⟩ => hd ?_
    obtain ⟨f, hf⟩ := exists_homeomorph_disc
    exact hasDisc_of_homeomorph hN (e.trans f) (hf _ h0)

/-- **Special spines as in the source**: a simple polyhedron is special when the points that are
not singular have open discs as components, and the singular points other than the vertices have
open intervals as components. -/
theorem isSpecialPolyhedron_iff :
    IsSpecialPolyhedron X ↔ IsSimpleSpine X ∧
      (∀ x : X, HasDisc x →
        Nonempty (connectedComponentIn {y : X | HasDisc y} x ≃ₜ ball (0 : Plane) 1)) ∧
      ∀ x : X, ¬ HasDisc x → x ∉ spineVertices X →
        Nonempty (connectedComponentIn {y : X | ¬ HasDisc y ∧ y ∉ spineVertices X} x ≃ₜ
          Ioo (-1 : ℝ) 1) := by
  refine and_congr_right fun h => ?_
  have h1 : (spineSingularSet X)ᶜ = {y : X | HasDisc y} := by
    ext y
    rw [mem_compl_iff, mem_spineSingularSet_iff h, not_not]
    rfl
  have h2 : spineSingularSet X \ spineVertices X =
      {y : X | ¬ HasDisc y ∧ y ∉ spineVertices X} := by
    ext y
    rw [mem_sdiff, mem_spineSingularSet_iff h]
    rfl
  rw [h1, h2]
  have e1 : Plane ≃ₜ ball (0 : Plane) 1 := Homeomorph.unitBall
  have e2 : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo]; norm_num))
  refine and_congr (forall₂_congr fun x _ => ?_) ⟨fun h x hx hv => ?_, fun h x hx => ?_⟩
  · exact ⟨fun ⟨e⟩ => ⟨e.trans e1⟩, fun ⟨e⟩ => ⟨e.trans e1.symm⟩⟩
  · obtain ⟨e⟩ := h x ⟨hx, hv⟩
    exact ⟨e.trans e2⟩
  · obtain ⟨e⟩ := h x hx.1 hx.2
    exact ⟨e.trans e2.symm⟩

/-- The components of the points that are not singular are open, so these points form a disjoint
union of open discs when the polyhedron is special. -/
theorem isOpen_connectedComponentIn (x : X) :
    IsOpen (connectedComponentIn {y : X | HasDisc y} x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨N, hN, ⟨e⟩⟩ := connectedComponentIn_subset _ _ hy
  have hyN : y ∈ N := mem_of_mem_nhds hN
  -- the inner points of the disc around `y` have a disc around them
  have hin : ∀ z ∈ interior N, HasDisc z := fun z hz => ⟨N, mem_interior_iff_mem_nhds.1 hz, ⟨e⟩⟩
  let g : ball (0 : Plane) 1 → X := fun p => e.symm p
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hpre : g ⁻¹' interior N ∈ 𝓝 (e ⟨y, hyN⟩) := by
    refine hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    simpa [g] using mem_interior_iff_mem_nhds.2 hN
  rw [nhds_subtype, Filter.mem_comap] at hpre
  obtain ⟨O, hO, hsub⟩ := hpre
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  let V : Set (ball (0 : Plane) 1) := Subtype.val ⁻¹' ball (e ⟨y, hyN⟩ : Plane) ε
  have hV : IsPreconnected V := by
    rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe]
    exact ((convex_ball 0 1).inter (convex_ball _ ε)).isPreconnected
  have hgV : IsPreconnected (g '' V) := hV.image g hg.continuousOn
  have hyV : y ∈ g '' V := ⟨e ⟨y, hyN⟩, by simp [V, hε], by simp [g]⟩
  have hVN : g '' V ∈ 𝓝 y := by
    have h : Filter.map g (𝓝 (e ⟨y, hyN⟩)) = 𝓝 y := by
      rw [show g = Subtype.val ∘ e.symm from rfl, ← Filter.map_map, e.symm.map_nhds_eq,
        e.symm_apply_apply, map_nhds_subtype_coe_eq_nhds hyN hN]
    exact h ▸ Filter.image_mem_map
      ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hε))
  rw [connectedComponentIn_eq hy]
  exact Filter.mem_of_superset hVN (hgV.subset_connectedComponentIn hyV (by
    rintro _ ⟨p, hp, rfl⟩
    exact hin _ (hsub (hball hp))))

end Checks.SpecialSpine

end
