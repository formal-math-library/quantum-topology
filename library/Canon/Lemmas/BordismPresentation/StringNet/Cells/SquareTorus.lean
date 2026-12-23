/-
The square torus as an oriented piecewise-linear surface with a cell decomposition.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Covering.AddCircle

/-!
# The square torus

The quotient of the plane by the translations with integral coordinates, with the local inverses
of the quotient map as positive charts, and its decomposition into one vertex, the images of the
two axes and one square.

## Main definitions

* `BordismPresentation.StringNet.Torus.proj`: the quotient map.
* `BordismPresentation.StringNet.Torus.orientation`: the orientation.
* `BordismPresentation.StringNet.Torus.map`: the combinatorial map of the decomposition with one
  square.
-/

namespace BordismPresentation.StringNet.Torus

open Set Filter Topology
open scoped Manifold

/-- The square torus. -/
def T : Type :=
  AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Its topology, that of the product. -/
noncomputable instance topologicalSpace : TopologicalSpace T :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- It is Hausdorff. -/
instance t2Space : T2Space T :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The quotient map from the plane. -/
noncomputable def proj (z : ℂ) : T :=
  ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

/-- The quotient map is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  refine IsLocalHomeomorph.mk _ fun z => ?_
  obtain ⟨e₁, h₁, e₁'⟩ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) z.re
  obtain ⟨e₂, h₂, e₂'⟩ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) z.im
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e₁.prod e₂,
    ⟨mem_univ _, h₁, h₂⟩, fun w hw => ?_⟩
  exact Prod.ext (congrFun e₁' _) (congrFun e₂' _)

/-- The quotient map is onto. -/
theorem surjective_proj : Function.Surjective proj := by
  rintro ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y => exact ⟨⟨x, y⟩, rfl⟩

/-- Two points with the same image differ by integral coordinates. -/
theorem proj_eq_iff {z w : ℂ} :
    proj z = proj w ↔ (∃ m : ℤ, z.re - w.re = m) ∧ ∃ m : ℤ, z.im - w.im = m := by
  have key : ∀ a b : ℝ, (a : AddCircle (1 : ℝ)) = b ↔ ∃ m : ℤ, a - b = m := fun a b => by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  unfold proj
  exact Prod.ext_iff.trans (and_congr (key _ _) (key _ _))

/-- The charts of the torus: the local sections of the quotient map. -/
noncomputable instance chartedSpace : ChartedSpace ℂ T where
  atlas := {e | ∀ p ∈ e.source, proj (e p) = p}
  chartAt p := (isLocalHomeomorph_proj (surjective_proj p).choose).choose.symm
  mem_chart_source p := by
    obtain ⟨h, he⟩ := (isLocalHomeomorph_proj (surjective_proj p).choose).choose_spec
    have := OpenPartialHomeomorph.map_source _ h
    rw [← congrFun he, (surjective_proj p).choose_spec] at this
    exact this
  chart_mem_atlas p := by
    intro q hq
    obtain ⟨-, he⟩ := (isLocalHomeomorph_proj (surjective_proj p).choose).choose_spec
    exact (congrFun he _).trans (OpenPartialHomeomorph.right_inv _ hq)

/-- A continuous lift of the identity differs near a point by a translation. -/
theorem eventually_eq_translation {f : ℂ → ℂ} {x : ℂ} (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, proj (f y) = proj y) : ∀ᶠ y in 𝓝 x, f y = y + (f x - x) := by
  obtain ⟨e, hx, he⟩ := isLocalHomeomorph_proj x
  have hg : ContinuousAt (fun y => f y - (f x - x)) x := hf.sub continuousAt_const
  have hgx : (fun y => f y - (f x - x)) x = x := by simp
  filter_upwards [h, e.open_source.mem_nhds hx,
    hg.preimage_mem_nhds (t := e.source) (e.open_source.mem_nhds
      (by simpa using hx))] with y hy hys hgs
  have hfx : proj (f x) = proj x := h.self_of_nhds
  have hp : proj (f y - (f x - x)) = proj y := by
    rw [proj_eq_iff] at hy hfx ⊢
    obtain ⟨⟨m, hm⟩, n, hn⟩ := hy
    obtain ⟨⟨m', hm'⟩, n', hn'⟩ := hfx
    refine ⟨⟨m - m', ?_⟩, n - n', ?_⟩ <;> push_cast <;>
      simp only [Complex.sub_re, Complex.sub_im] <;> linarith
  have := e.injOn hgs hys (by rw [← he]; exact hp)
  linear_combination this

/-- The translation by a vector. -/
noncomputable def translation (c : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ c

/-- The changes of charts are locally translations. -/
theorem transition_eventually {e e' : OpenPartialHomeomorph T ℂ}
    (he : ∀ p ∈ e.source, proj (e p) = p) (he' : ∀ p ∈ e'.source, proj (e' p) = p) {x : ℂ}
    (hx : x ∈ (e.symm ≫ₕ e').source) :
    ∀ᶠ y in 𝓝 x, (e.symm ≫ₕ e') y = translation ((e.symm ≫ₕ e') x - x) y := by
  refine (eventually_eq_translation ((e.symm ≫ₕ e').continuousAt hx) ?_).mono fun y hy => by
    rw [hy]; simp [translation]
  filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hx] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, he' _ hy.2]
  conv_rhs => rw [← e.right_inv hy.1]
  exact (he _ (e.map_target hy.1)).symm

/-- The torus is a piecewise-linear surface. -/
instance hasGroupoid : HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ)) where
  compatible {e e'} he he' := by
    refine PL.mem_plGroupoid.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact PL.isAffineSelectionAt_of_eventually_eq_affine _ (transition_eventually he he' hx)
    · have hx' : x ∈ (e'.symm ≫ₕ e).source := by
        rw [← OpenPartialHomeomorph.symm_source,
            OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] at hx
        exact hx
      exact PL.isAffineSelectionAt_of_eventually_eq_affine _ (transition_eventually he' he hx')

/-- The orientation of the torus: all sections of the quotient map are positive. -/
noncomputable def orientation : SurfaceOrientation T where
  charts := atlas ℂ T
  subset_maximalAtlas := StructureGroupoid.subset_maximalAtlas _
  exists_chart x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩
  compatible e he e' he' x hx := by
    have hx' : e x ∈ (e.symm ≫ₕ e').source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source hx.1, by rw [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
    refine ⟨{y | (e.symm ≫ₕ e') y = translation ((e.symm ≫ₕ e') (e x) - e x) y},
      transition_eventually he he' hx', {translation ((e.symm ≫ₕ e') (e x) - e x)},
      fun a ha => ?_, fun y hy => ⟨_, Finset.mem_singleton_self _, hy⟩⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    simp [translation]

/-- A map of the plane followed by the quotient map, read in a chart, is near a point that map
and a translation. -/
theorem chart_proj_eventually {e : OpenPartialHomeomorph T ℂ}
    (he : ∀ p ∈ e.source, proj (e p) = p) {z : ℂ} (hz : proj z ∈ e.source) :
    ∀ᶠ y in 𝓝 z, e (proj y) = translation (e (proj z) - z) y := by
  refine (eventually_eq_translation (f := fun y => e (proj y))
    ((e.continuousAt hz).comp isLocalHomeomorph_proj.continuous.continuousAt) ?_).mono
    fun y hy => by rw [hy]; simp [translation]
  filter_upwards [isLocalHomeomorph_proj.continuous.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds hz)] with y hy
  exact he _ hy

/-- A piecewise-linear map into the plane followed by the quotient map is piecewise linear. -/
theorem isPLMap_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}
    {g : V → ℂ} (hg : Continuous (P.domRestrict g))
    (h : ∀ p : P, PL.IsAffineSelectionAt (Subtype.val : P → V) (P.domRestrict g) p) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict (proj ∘ g)) := by
  refine ⟨isLocalHomeomorph_proj.continuous.comp hg, fun e he p hp => ?_⟩
  set e₀ := chartAt ℂ (proj (g p)) with he₀
  have hp₀ : proj (g p) ∈ e₀.source := mem_chart_source ℂ _
  have hmem : e₀.symm ≫ₕ e ∈ PL.plGroupoid 𝓘(ℝ, ℂ) :=
    (PL.plGroupoid _).compatible_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas ℂ _)) he
  have hx : e₀ (proj (g p)) ∈ (e₀.symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e₀.map_source hp₀, by rw [mem_preimage, e₀.left_inv hp₀]; exact hp⟩
  suffices hsel : PL.IsAffineSelectionAt (Subtype.val : P → V)
      (fun q => e₀ (proj (g q))) p by
    refine ((hmem.1 _ hx).comp (f' := fun q : P => e₀ (proj (g q))) hsel
      (ContinuousAt.comp (g := e₀) (f := fun q : P => proj (g q)) (e₀.continuousAt hp₀)
        (isLocalHomeomorph_proj.continuous.comp hg).continuousAt)).congr_of_eventuallyEq ?_
    filter_upwards [(isLocalHomeomorph_proj.continuous.comp hg).continuousAt.preimage_mem_nhds
      (e₀.open_source.mem_nhds hp₀)] with q hq
    exact congrArg e (e₀.left_inv hq).symm
  have hsel : PL.IsAffineSelectionAt (id : ℂ → ℂ)
      (fun y => chartAt ℂ (proj (g p)) (proj y)) (g p) :=
    PL.isAffineSelectionAt_of_eventually_eq_affine _ (chart_proj_eventually
      (chart_mem_atlas ℂ (proj (g p)) :) (mem_chart_source ℂ _))
  exact hsel.comp (f' := P.domRestrict g) (κ := id) (h p) hg.continuousAt

/-- A map that is near a point an affine map of positive determinant stays positive when followed
by the quotient map. -/
theorem isPositiveAt_proj {g : ℂ → ℂ} {z : ℂ} {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear)
    (hc : ContinuousAt g z) (A : Finset (ℂ →ᵃ[ℝ] ℂ)) (hA : ∀ b ∈ A, 0 < LinearMap.det b.linear)
    (hg : ∀ᶠ y in 𝓝 z, ∃ b, (b = a ∨ b ∈ A) ∧ g y = b y) :
    orientation.IsPositiveAt (proj ∘ g) z := by
  classical
  intro e he hz
  have h1 := hc.preimage_mem_nhds (chart_proj_eventually he hz)
  refine ⟨_, inter_mem h1 hg, (insert a A).image fun b =>
    (translation (e (proj (g z)) - g z)).comp b, fun b hb => ?_, fun y hy => ?_⟩
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have : 0 < LinearMap.det b'.linear := by
      rcases Finset.mem_insert.1 hb' with rfl | h
      · exact ha
      · exact hA _ h
    simpa [translation] using this
  · obtain ⟨b, hb, hb'⟩ := hy.2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert.2 hb), ?_⟩
    have := hy.1
    simp only [mem_preimage, mem_ofPred_eq] at this
    simpa [← hb'] using this

/-- The unit vectors along the four darts: east, north, west, south. -/
noncomputable def dir : Fin 4 → ℂ :=
  ![1, Complex.I, -1, -Complex.I]

/-- The combinatorial map of the square torus: four darts at one vertex, counterclockwise. -/
def map : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 1) :=
  CombinatorialMapB.ofTables ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    ![0, 0, 0, 0] ![0, 1, 0, 1] ![0, 0, 0, 0] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The first side of the square: the dart to the east. -/
def base : {b : Fin 1 → Fin 4 // ∀ f, map.face (b f) = f} :=
  ⟨fun _ => 0, by decide⟩

/-- The sides of the square. -/
theorem walk_base : _root_.StringNet.walk map (base.1 0) = [0, 1, 2, 3] := by
  have h4 : Function.minimalPeriod (⇑(map.rot⁻¹ * map.flip)) (0 : Fin 4) ∣ 2 ^ 2 :=
    Function.IsPeriodicPt.minimalPeriod_dvd (by decide)
  obtain ⟨i, hi, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
  have hper := Function.isPeriodicPt_minimalPeriod (⇑(map.rot⁻¹ * map.flip)) (0 : Fin 4)
  show List.iterate _ _ _ = _
  rw [show base.1 0 = (0 : Fin 4) from rfl]
  interval_cases i
  · rw [hp] at hper; exact absurd hper (by decide)
  · rw [hp] at hper; exact absurd hper (by decide)
  · rw [hp]; decide

/-- An integer strictly between `-1` and `1` is zero. -/
theorem int_eq_zero {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) {m : ℤ} (hm : r = m) : r = 0 := by
  have a : (-1 : ℤ) < m := by exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) < m)
  have b : m < (1 : ℤ) := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((1 : ℤ) : ℝ))
  simp [hm, show m = 0 by omega]

/-- A real number strictly between `0` and `1` is no integer. -/
theorem ne_int {r : ℝ} (h₁ : 0 < r) (h₂ : r < 1) (m : ℤ) : r ≠ m := fun hm => by
  linarith [int_eq_zero (by linarith) h₂ hm]

/-- The edge along a dart. -/
noncomputable def arc (d : Fin 4) (t : ℝ) : T :=
  proj (t • dir d)

/-- The edges are piecewise linear. -/
theorem isPLPath_arc (d : Fin 4) : IsPLPath (arc d) := by
  refine isPLMap_proj (g := fun t => t • dir d) (by fun_prop) fun p => ?_
  exact PL.isAffineSelectionAt_of_eventually_eq_affine
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (dir d)).toAffineMap (Eventually.of_forall fun t => rfl)

/-- Inside the square the quotient map is injective. -/
theorem injOn_proj : InjOn proj openUnitSquare := by
  intro z hz w hw h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
  obtain ⟨⟨c0, c1⟩, d0, d1⟩ := hw
  apply Complex.ext
  · linarith [int_eq_zero (r := z.re - w.re) (by linarith) (by linarith) hm]
  · linarith [int_eq_zero (r := z.im - w.im) (by linarith) (by linarith) hn]

/-- Inside the square the quotient map avoids the images of the axes. -/
theorem proj_ne {z w : ℂ} (hz : z ∈ openUnitSquare) (hw : w.re = 0 ∨ w.im = 0) :
    proj z ≠ proj w := by
  intro h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
  rcases hw with h0 | h0
  · exact ne_int a0 a1 m (by linarith)
  · exact ne_int b0 b1 n (by linarith)

/-- The points along the edges lie on the axes. -/
theorem smul_dir_axis (d : Fin 4) (t : ℝ) : (t • dir d).re = 0 ∨ (t • dir d).im = 0 := by
  fin_cases d <;> simp [dir]

/-- The positive darts: east and north. -/
def mapOrientation : _root_.StringNet.Orientation map :=
  ⟨![true, true, false, false], by decide⟩

end BordismPresentation.StringNet.Torus
