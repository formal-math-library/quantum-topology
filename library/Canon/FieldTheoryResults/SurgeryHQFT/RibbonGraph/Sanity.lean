import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample
import Canon.Manifold.Orientation.Sanity
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Tests for ribbon graphs and their colourings

* The round loop through one coupon is a graph in the sphere, its arc is coloured by any object of
  neutral degree and its coupon by any endomorphism.
* A box that reverses orientation, or is constant, is no box of a graph.
* Arcs start on the bottom and end on the top base of coupons, with the parallel copies, and
  meet the coupons nowhere else; the ports run from left to right and do not overlap.
* The loop around an arc avoids the graph and is clockwise seen along the arc.
* The degrees and detours of a colouring are fixed by the map and the tracks; for a constant map
  all colours are neutral.
-/

namespace FieldTheoryResults.SurgeryHQFT.RibbonGraphSanity

universe w w' v' v u

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT
open scoped Manifold ContDiff unitInterval

variable {W : HQFT.Cobordism.{0} 2}

/-- **Example.**  The sphere holds a graph with one coupon and one arc, which closes up. -/
theorem exists_loop : ∃ Γ : RibbonGraph sphereBare.toCobordism,
    Γ.coupons = 1 ∧ (∀ c, Γ.size c = 1) ∧ ∀ a, Γ.perm a = a :=
  ⟨loopGraph, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Example.**  The sphere also holds the graph without coupons, whose support is empty. -/
theorem support_emptyGraph : (emptyGraph W).support = ∅ := by
  ext y
  simp only [RibbonGraph.support, mem_union, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro (⟨c, -⟩ | ⟨a, -⟩)
  exacts [c.elim0, a.1.elim0]

/-- The graph is in the interior. -/
theorem support_loop_interior :
    loopGraph.support ⊆ (𝓡∂ (2 + 1)).interior sphereBare.W :=
  loopGraph.support_subset_interior

/-- The middle of an arc is on the graph. -/
theorem arc_middle_mem (Γ : RibbonGraph W) (a : Γ.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ.arc a (1 / 2, t, 0) ∈ Γ.support :=
  Or.inr (mem_iUnion.2 ⟨a, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩)

/-- The whole square of a coupon is on the graph. -/
theorem coupon_square_mem (Γ : RibbonGraph W) (c : Fin Γ.coupons) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : Γ.coupon c (s, t, 0) ∈ Γ.support :=
  Or.inl (mem_iUnion.2 ⟨c, (s, t, 0), ⟨hs, ht, rfl⟩, rfl⟩)

/-- An arc starts on the bottom base of the coupon of its input, at the port of the input. -/
theorem arc_top (Γ : RibbonGraph W) (a : Γ.Arc) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc a (1 / 2, 1, z) = Γ.coupon a.1 (portPlace (Γ.size a.1) a.2 (1 / 2), 0, z) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
  simpa using H (1 / 2) ⟨by norm_num, by norm_num⟩ z hz 0 (by simpa using hδ)

/-- An arc ends on the top base of the coupon of its output, at the port of the output. -/
theorem arc_bottom (Γ : RibbonGraph W) (a : Γ.Arc) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc a (1 / 2, 0, z) =
      Γ.coupon (Γ.perm a).1 (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 (1 / 2), 1, z) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
  simpa using H (1 / 2) ⟨by norm_num, by norm_num⟩ z hz 0 (by simpa using hδ)

/-- The track of an arc starts over the port of its input, on the bottom base of the parallel
copy of the coupon; and there are graphs with arcs. -/
theorem arcBase_port :
    (∀ (W : HQFT.Cobordism.{0} 2) (Γ : RibbonGraph W) (a : Γ.Arc),
      (Γ.arcBase a : W.W) = Γ.coupon a.1 (portPlace (Γ.size a.1) a.2 (1 / 2), 0, 1)) ∧
    ∃ (W : HQFT.Cobordism.{0} 2) (Γ : RibbonGraph W), Nonempty Γ.Arc :=
  ⟨fun _ Γ a => arc_top Γ a ⟨by norm_num, le_rfl⟩,
    sphereBare.toCobordism, loopGraph, ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩⟩⟩

/-- The track of a coupon with one input starts over the port, half way up the parallel copy; and
there are such coupons. -/
theorem couponBase_port :
    (∀ (W : HQFT.Cobordism.{0} 2) (Γ : RibbonGraph W) (c : Fin Γ.coupons), Γ.size c = 1 →
      (Γ.couponBase c : W.W) = Γ.coupon c (portPlace 1 0 (1 / 2), 1 / 2, 1)) ∧
    ∃ (W : HQFT.Cobordism.{0} 2) (Γ : RibbonGraph W) (c : Fin Γ.coupons), Γ.size c = 1 :=
  ⟨fun _ Γ c _ => congrArg (Γ.coupon c) (Prod.ext (by norm_num [portPlace]) rfl),
    sphereBare.toCobordism, loopGraph, (0 : Fin 1), rfl⟩

/-- Every coupon has an arc that starts at it. -/
theorem exists_arc_of_coupon :
    ∀ (W : HQFT.Cobordism.{0} 2) (Γ : RibbonGraph W) (c : Fin Γ.coupons),
      ∃ a : Γ.Arc, a.1 = c :=
  fun _ Γ c => ⟨⟨c, ⟨0, Γ.size_pos c⟩⟩, rfl⟩

/-- Between its ends an arc meets no coupon. -/
theorem arc_interior_notMem (Γ : RibbonGraph W) (a : Γ.Arc) (c : Fin Γ.coupons) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : Γ.arc a (1 / 2, t, 0) ∉ Γ.coupon c '' box := by
  rintro ⟨q, hq, e⟩
  have hp : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨h0.le, h1.le⟩, by norm_num, by norm_num⟩
  rcases Γ.arc_coupon a c _ hp q hq e.symm with ⟨h, -⟩ | ⟨h, -⟩
  · exact h1.ne h
  · exact h0.ne' h

/-- **Ports.**  One port is the middle third; two ports are symmetric and apart. -/
theorem portPlace_values :
    portPlace 1 0 0 = 1 / 3 ∧ portPlace 1 0 1 = 2 / 3 ∧ portPlace 2 0 0 = 1 / 7 ∧
      portPlace 2 0 1 = 2 / 7 ∧ portPlace 2 1 0 = 5 / 7 ∧ portPlace 2 1 1 = 6 / 7 := by
  norm_num [portPlace]

/-- The ports of a coupon run from left to right. -/
theorem portPlace_lt {n i j : ℕ} (h : i < j) (hj : j < n) :
    portPlace n i 1 < portPlace n j 0 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold portPlace
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- **Non-example.**  The mirror image of a box is no box: boxes preserve orientation. -/
theorem not_isBoxEmbedding_mirror {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) :
    ¬ IsBoxEmbedding W fun q => e (q.1, q.2.1, -q.2.2) := by
  intro hm
  obtain ⟨U, hU, hbU, hd, -, -, hp⟩ := he
  obtain ⟨V, hV, hbV, -, -, -, hq⟩ := hm
  let μ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, -q.2.2)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hL : μ = L := rfl
  have h0 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  set p : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0) with hpdef
  have hμp : μ p = p := by simp [μ, hpdef]
  have hμ := Manifold.Orientation.PreservesAt.of_comp_left (f := μ) (g := e)
    (hμp.symm ▸ hp p (hbU h0)) (hq p (hbV h0))
    (hμp.symm ▸ ((hd.contMDiffAt (hU.mem_nhds (hbU h0))).mdifferentiableAt (by simp)))
    (hL ▸ L.differentiableAt.mdifferentiableAt)
  rw [Manifold.Orientation.preservesAt_ofModel_self_iff, hL, L.fderiv] at hμ
  have hdet : LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = -1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord),
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply, RibbonGraphB.spaceCoord]
  rw [hdet] at hμ
  linarith

/-- **Non-example.**  A constant map is no box. -/
theorem not_isBoxEmbedding_const (y : W.W) : ¬ IsBoxEmbedding W fun _ => y := by
  rintro ⟨U, -, hU, -, hi, -⟩
  have h := hi (x₁ := (0, 0, 0)) (hU ⟨by norm_num, by norm_num, by norm_num⟩)
    (x₂ := (1, 0, 0)) (hU ⟨by norm_num, by norm_num, by norm_num⟩) rfl
  simp at h

/-- **The meridian.**  It starts at the parallel copy, passes the left, the back and the right. -/
theorem meridianLoop_values :
    meridianLoop 0 = (1 / 2, 1 / 2, 1) ∧ meridianLoop (1 / 4) = (0, 1 / 2, 0) ∧
      meridianLoop (1 / 2) = (1 / 2, 1 / 2, -1) ∧ meridianLoop (3 / 4) = (1, 1 / 2, 0) := by
  have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have e' : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have e'' : 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi := by ring
  simp only [meridianLoop, e, e', e'']
  norm_num [Real.sin_add_pi, Real.cos_add_pi]

/-- The meridian turns clockwise about the arc, seen along its direction `(0, -1, 0)`. -/
theorem meridianLoop_clockwise (s : ℝ) :
    0 < RibbonGraphB.det3 (meridianLoop s - (1 / 2, 1 / 2, 0)) (deriv meridianLoop s) (0, -1, 0) := by
  have ha : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h : HasDerivAt meridianLoop
      (-(Real.cos (2 * Real.pi * s) * (2 * Real.pi) / 2), 0,
        -Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
    ((ha.sin.div_const 2).const_sub (1 / 2)).prodMk
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ha.cos)
  rw [h.deriv]
  simp only [meridianLoop, RibbonGraphB.det3, Prod.fst_sub, Prod.snd_sub]
  have := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  calc (0 : ℝ) < Real.pi := Real.pi_pos
    _ = _ := by linear_combination -Real.pi * this

/-- The meridian of every arc of every graph avoids the graph. -/
theorem meridian_notMem (Γ : RibbonGraph W) (a : Γ.Arc) (s : ℝ) :
    Γ.arc a (meridianLoop s) ∉ Γ.support :=
  arc_meridianLoop_notMem Γ a s

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Example.**  The loop is coloured by any object of neutral degree and any endomorphism. -/
theorem exists_colouring (V : C) (hV : S.grading.component 1 V) (f : loopObj S V ⟶ loopObj S V) :
    ∃ u : Colouring S φ loopGraph (ContinuousMap.const _ x), ∀ a, u.colour a = V ∧ u.degree a = 1 :=
  ⟨(loopFilling S φ hV f).colouring, fun _ => ⟨rfl, rfl⟩⟩

/-- The degree of an arc depends only on the map and on the track of the arc. -/
theorem degree_congr {Γ : RibbonGraph W} {g : C(↥Γ.supportᶜ, X)} (u u' : Colouring S φ Γ g)
    (a : Γ.Arc) (h : u.arcTrack a = u'.arcTrack a) : u.degree a = u'.degree a := by
  obtain ⟨y, p, l, hp, hl, e⟩ := u.degree_eq a
  obtain ⟨y', p', l', hp', hl', e'⟩ := u'.degree_eq a
  obtain rfl : y = y' := p.target.symm.trans
    ((hp 1).choose_spec.trans ((hp' 1).choose_spec.symm.trans p'.target))
  obtain rfl : p = p' := Path.ext (funext fun s =>
    (hp s).choose_spec.trans (hp' s).choose_spec.symm)
  obtain rfl : l = l' := Path.ext (funext fun s =>
    (hl s).choose_spec.trans (hl' s).choose_spec.symm)
  rw [← e, ← e', h]

/-- The element of a detour to an input depends only on the map and on the two tracks. -/
theorem inElem_congr {Γ : RibbonGraph W} {g : C(↥Γ.supportᶜ, X)} (u u' : Colouring S φ Γ g)
    (c : Fin Γ.coupons) (i : Fin (Γ.size c)) (h : u.couponTrack c = u'.couponTrack c)
    (h' : u.arcTrack ⟨c, i⟩ = u'.arcTrack ⟨c, i⟩) : u.inElem c i = u'.inElem c i := by
  obtain ⟨p, hp, e⟩ := u.inElem_eq c i
  obtain ⟨p', hp', e'⟩ := u'.inElem_eq c i
  obtain rfl : p = p' := Path.ext (funext fun s =>
    (hp s).choose_spec.trans (hp' s).choose_spec.symm)
  rw [← e, ← e', h, h']

/-- **A constant map** gives all arcs the neutral degree, whatever the tracks are. -/
theorem degree_eq_one_of_const {Γ : RibbonGraph W}
    (u : Colouring S φ Γ (ContinuousMap.const _ x)) (a : Γ.Arc) : u.degree a = 1 := by
  obtain ⟨y, p, l, hp, hl, e⟩ := u.degree_eq a
  obtain rfl : x = y := ((hp 1).choose_spec.symm.trans p.target)
  obtain rfl : p = Path.refl x := Path.ext (funext fun s => (hp s).choose_spec)
  obtain rfl : l = Path.refl x := Path.ext (funext fun s => (hl s).choose_spec)
  have key : ∀ t : Path x x, φ (FundamentalGroup.Concat.mk
      ((t.trans (((Path.refl x).trans (Path.refl x)).trans (Path.refl x).symm)).trans t.symm))
        = 1 := fun t => by
    simp only [← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.inv_mk,
      ← FundamentalGroup.Concat.one_eq_mk_refl, inv_one, mul_one, mul_inv_cancel, map_one]
  exact e.symm.trans (key _)

/-- With a constant map only neutral objects colour the arcs. -/
theorem colour_mem_one_of_const {Γ : RibbonGraph W}
    (u : Colouring S φ Γ (ContinuousMap.const _ x)) (a : Γ.Arc) :
    S.grading.component 1 (u.colour a) :=
  degree_eq_one_of_const u a ▸ u.colour_mem a

/-- A coupon has one label for each input and one for each output. -/
theorem length_inputs_outputs {Γ : RibbonGraph W} {g : C(↥Γ.supportᶜ, X)}
    (u : Colouring S φ Γ g) (c : Fin Γ.coupons) :
    (u.inputs c).length = Γ.size c ∧ (u.outputs c).length = Γ.size c :=
  ⟨List.length_ofFn, List.length_ofFn⟩

end FieldTheoryResults.SurgeryHQFT.RibbonGraphSanity
