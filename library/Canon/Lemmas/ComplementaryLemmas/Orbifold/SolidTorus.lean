import Canon.Lemmas.ComplementaryLemmas.Orbifold.Fold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The solid torus

A three-manifold with boundary is an orbifold with boundary whose isotropy groups are trivial. The
solid torus is the product of the circle with the closed unit disc. The disc without the point `1`
is the closed half-plane, by the Cayley transform, and this gives the charts.

## Main definitions and results

* `ComplementaryLemmas.boundedAtlas`: the orbifold of a three-manifold with boundary.
* `ComplementaryLemmas.SolidTorus.orbifold`: the solid torus.
* `ComplementaryLemmas.SolidTorus.false_of_disc`: a longitude does not bound a disc in it.
-/

open Set Topology TopologicalSpace ComplementaryLemmas.FreeChart

universe u

noncomputable section

namespace ComplementaryLemmas

/-- The half-space. -/
abbrev HalfSpace : Type := EuclideanHalfSpace 3

/-- The half-space is Hausdorff. -/
theorem t2Space_halfSpace : T2Space HalfSpace :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})

section Manifold

variable {X : Type u} [TopologicalSpace X] [T2Space X] (S : Set X)
  (hX : ∀ x, ∃ (V : Opens HalfSpace) (f : V → X), IsOpenEmbedding f ∧
    (∀ y, f y ∈ S ↔ (y : HalfSpace).1 0 = 0) ∧ x ∈ range f)

/-- **The orbifold of a three-manifold** whose boundary is `S`. -/
def boundedAtlas : OrbifoldWithBoundary 3 X where
  atlas := {c | ∃ (V : Opens HalfSpace) (f : V → X) (hf : IsOpenEmbedding f),
    (∀ y, f y ∈ S ↔ (y : HalfSpace).1 0 = 0) ∧ c = freeChart V f hf}
  t2Space := inferInstance
  covers x := by
    obtain ⟨V, f, hf, hS, y, rfl⟩ := hX x
    exact ⟨_, ⟨V, f, hf, hS, rfl⟩, y, rfl⟩
  compatible := by
    rintro _ ⟨V, f, hf, hS, rfl⟩ _ ⟨W, g, hg, -, rfl⟩ _ ⟨⟨y, rfl⟩, w, hw⟩
    let U : Opens HalfSpace := ⟨Subtype.val '' (f ⁻¹' range g),
      V.isOpen.isOpenMap_subtype_val _ (hg.isOpen_range.preimage hf.continuous)⟩
    have hU : ∀ a : U, ∃ b : V, (b : HalfSpace) = a ∧ f b ∈ range g := fun a => by
      obtain ⟨b, hb, h⟩ := a.2
      exact ⟨b, h, hb⟩
    choose i hi hig using hU
    choose φ hφ using hig
    have hi' : IsOpenEmbedding i := (IsOpenEmbedding.of_comp_iff _
      V.isOpen.isOpenEmbedding_subtypeVal).1
        ((funext hi : Subtype.val ∘ i = Subtype.val) ▸ U.isOpen.isOpenEmbedding_subtypeVal)
    have hφ' : IsOpenEmbedding φ := (IsOpenEmbedding.of_comp_iff _ hg).1
      ((funext hφ : g ∘ φ = f ∘ i) ▸ hf.comp hi')
    exact ⟨_, ⟨U, f ∘ i, hf.comp hi', fun a => (hS _).trans (by rw [hi]), rfl⟩,
      ⟨⟨y, y, ⟨w, hw⟩, rfl⟩, congrArg f (Subtype.ext (hi _))⟩, ⟨freeHom i hi' fun _ => rfl⟩,
      ⟨freeHom φ hφ' hφ⟩⟩

/-- The isotropy groups of a manifold are trivial. -/
theorem isManifold_boundedAtlas : (boundedAtlas S hX).IsManifold := by
  have := t2Space_halfSpace
  refine isManifold_of_forall_exists fun x => ?_
  obtain ⟨c, hc, y, hy⟩ := (boundedAtlas S hX).covers x
  refine ⟨c, isChart_of_mem hc, y, hy, ?_⟩
  obtain ⟨V, f, hf, -, rfl⟩ := hc
  exact isotropy_freeChart _

/-- The isotropy groups of a manifold are trivial. -/
theorem isotropyGroup_boundedAtlas (x : X) : (boundedAtlas S hX).isotropyGroup x = ⊥ := by
  have := t2Space_halfSpace
  exact isotropy_eq_bot (isManifold_boundedAtlas S hX)
    (isChart_of_mem ((boundedAtlas S hX).covers x).choose_spec.1) _

/-- The boundary of a manifold. -/
theorem exists_height_eq_zero_iff (x : X) : (∃ c ∈ (boundedAtlas S hX).atlas, ∃ y : c.source,
    c.proj y = x ∧ (y : HalfSpace).1 0 = 0) ↔ x ∈ S := by
  constructor
  · rintro ⟨_, ⟨V, f, hf, hS, rfl⟩, y, rfl, hy⟩
    exact (hS y).2 hy
  · intro h
    obtain ⟨_, ⟨V, f, hf, hS, rfl⟩, y, rfl⟩ := (boundedAtlas S hX).covers x
    exact ⟨_, ⟨V, f, hf, hS, rfl⟩, y, rfl, (hS y).1 h⟩

end Manifold

namespace SolidTorus

/-- The closed half-plane. -/
abbrev HalfPlane : Type := {z : ℂ // 0 ≤ z.im}

/-- The closed disc. -/
abbrev Disc : Type := {w : ℂ // ‖w‖ ≤ 1}

/-- The point `1` of the disc. -/
def one : Disc := ⟨1, by simp⟩

/-- The denominator of the Cayley transform. -/
theorem add_I_ne_zero (z : HalfPlane) : z.1 + Complex.I ≠ 0 := fun h => by
  have h1 : z.1.im + 1 = 0 := congrArg Complex.im h
  linarith [z.2]

/-- The distances from `I` and from `-I`. -/
theorem normSq_sub_I (z : ℂ) :
    Complex.normSq (z - Complex.I) = Complex.normSq (z + Complex.I) - 4 * z.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

/-- The Cayley transform. -/
def cayley (z : HalfPlane) : Disc := ⟨(z.1 - Complex.I) / (z.1 + Complex.I), by
  have h := z.2
  rw [norm_div, div_le_one (norm_pos_iff.2 (add_I_ne_zero z)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_sub_I]
  linarith⟩

/-- The boundary of the half-plane goes to the boundary of the disc. -/
theorem norm_cayley (z : HalfPlane) : ‖(cayley z).1‖ = 1 ↔ z.1.im = 0 := by
  rw [cayley, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (add_I_ne_zero z)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_sub_I]
  constructor <;> intro h <;> linarith

/-- The inverse of the Cayley transform. -/
def cayleyInv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- A point other than `1`. -/
theorem one_sub_ne_zero {w : Disc} (hw : w ≠ one) : 1 - w.1 ≠ 0 := fun h =>
  hw (Subtype.ext (sub_eq_zero.1 h).symm)

/-- The inverse of the Cayley transform maps the disc to the half-plane. -/
theorem cayleyInv_im {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (cayleyInv w).im := by
  have h1 : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hw
  rw [Complex.normSq_apply] at h1
  have h2 : (cayleyInv w).im = (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 - w) := by
    simp only [cayleyInv, Complex.div_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [h2]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- **The closed half-plane is the closed disc without a point.** -/
def cayleyHomeo : HalfPlane ≃ₜ {w : Disc // w ≠ one} where
  toFun z := ⟨cayley z, fun h => by
    have h1 : (z.1 - Complex.I) / (z.1 + Complex.I) = 1 := congrArg Subtype.val h
    rw [div_eq_one_iff_eq (add_I_ne_zero z)] at h1
    have h2 : z.1.im - 1 = z.1.im + 1 := congrArg Complex.im h1
    linarith⟩
  invFun w := ⟨cayleyInv w.1.1, cayleyInv_im w.1.2⟩
  left_inv z := Subtype.ext (by
    have h1 := add_I_ne_zero z
    have h2 : 1 - (z.1 - Complex.I) / (z.1 + Complex.I) = 2 * Complex.I / (z.1 + Complex.I) := by
      field_simp
      ring
    show Complex.I * (1 + (z.1 - Complex.I) / (z.1 + Complex.I)) /
      (1 - (z.1 - Complex.I) / (z.1 + Complex.I)) = z.1
    rw [h2]
    field_simp
    ring)
  right_inv w := Subtype.ext (Subtype.ext (by
    have h1 := one_sub_ne_zero w.2
    have h2 : cayleyInv w.1.1 + Complex.I = 2 * Complex.I / (1 - w.1.1) := by
      rw [cayleyInv]
      field_simp
      ring
    show (cayleyInv w.1.1 - Complex.I) / (cayleyInv w.1.1 + Complex.I) = w.1.1
    rw [h2, cayleyInv]
    field_simp
    ring))
  continuous_toFun := ((((continuous_subtype_val.sub continuous_const).div
    (continuous_subtype_val.add continuous_const) add_I_ne_zero).subtype_mk _)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun w : {w : Disc // w ≠ one} => w.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_const.mul (continuous_const.add h)).div (continuous_const.sub h)
      fun w => one_sub_ne_zero w.2).subtype_mk _

/-- The point reflection of the disc. -/
def neg : Disc ≃ₜ Disc where
  toFun w := ⟨-w.1, (norm_neg _).trans_le w.2⟩
  invFun w := ⟨-w.1, (norm_neg _).trans_le w.2⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)
  continuous_toFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

/-- Two charts of the disc: the Cayley transform and its opposite. -/
def discChart (s : Bool) (z : HalfPlane) : Disc := if s then cayley z else neg (cayley z)

/-- The charts of the disc are open embeddings. -/
theorem isOpenEmbedding_discChart (s : Bool) : IsOpenEmbedding (discChart s) := by
  have h : IsOpenEmbedding cayley :=
    (isOpen_ne (x := one)).isOpenEmbedding_subtypeVal.comp cayleyHomeo.isOpenEmbedding
  cases s
  · exact neg.isOpenEmbedding.comp h
  · exact h

/-- The charts of the disc respect the boundary. -/
theorem norm_discChart (s : Bool) (z : HalfPlane) : ‖(discChart s z).1‖ = 1 ↔ z.1.im = 0 := by
  rw [← norm_cayley]
  cases s
  · show ‖-(cayley z).1‖ = 1 ↔ _
    rw [norm_neg]
  · exact Iff.rfl

/-- The charts of the disc cover it. -/
theorem exists_discChart_eq (w : Disc) : ∃ s z, discChart s z = w := by
  by_cases hw : w = one
  · refine ⟨false, ⟨0, le_rfl⟩, ?_⟩
    rw [hw]
    refine Subtype.ext ?_
    show -((0 - Complex.I) / (0 + Complex.I)) = 1
    rw [zero_sub, zero_add, neg_div, neg_neg, div_self Complex.I_ne_zero]
  · exact ⟨true, cayleyHomeo.symm ⟨w, hw⟩,
      congrArg Subtype.val (cayleyHomeo.apply_symm_apply ⟨w, hw⟩)⟩

/-- The half-space is the product of a line with the closed half-plane, in two ways. The line is the
first or the second axis of the bounding plane. -/
def coords (k : Bool) : HalfSpace ≃ₜ ℝ × HalfPlane where
  toFun y := if k then (y.1 2, ⟨⟨y.1 1, y.1 0⟩, y.2⟩) else (y.1 1, ⟨⟨y.1 2, y.1 0⟩, y.2⟩)
  invFun p := if k then ⟨!₂[p.2.1.im, p.2.1.re, p.1], p.2.2⟩
    else ⟨!₂[p.2.1.im, p.1, p.2.1.re], p.2.2⟩
  left_inv y := by
    cases k <;> exact Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv p := by cases k <;> rfl
  continuous_toFun := by
    have h : ∀ i : Fin 3, Continuous fun y : HalfSpace => y.1 i := fun i => by fun_prop
    have h1 : ∀ i j : Fin 3, Continuous fun y : HalfSpace => (⟨y.1 i, y.1 j⟩ : ℂ) := fun i j =>
      Complex.equivRealProdCLM.symm.continuous.comp ((h i).prodMk (h j))
    cases k
    · exact (h 1).prodMk ((h1 2 0).subtype_mk _)
    · exact (h 2).prodMk ((h1 1 0).subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous fun p : ℝ × HalfPlane => p.2.1.re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : ℝ × HalfPlane => p.2.1.im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    cases k <;> refine Continuous.subtype_mk ?_ _ <;> fun_prop

/-- The circle. -/
abbrev Loop : Type := AddCircle (1 : ℝ)

/-- The domain of the charts of the solid torus. -/
def chartSet (k : Bool) : Opens HalfSpace where
  carrier := {y | |(coords k y).1| < 1 / 2}
  is_open' := isOpen_lt (coords k).continuous.fst.abs continuous_const

/-- The charts of the solid torus. -/
def torusChart (a : ℝ) (k s : Bool) (y : chartSet k) : Loop × Disc :=
  (((a + (coords k y).1 : ℝ) : Loop), discChart s (coords k y).2)

/-- Two close points of the line are equal if they give the same point of the circle. -/
theorem eq_of_coe_eq {a t t' : ℝ} (ht : |t| < 1 / 2) (ht' : |t'| < 1 / 2)
    (h : ((a + t : ℝ) : Loop) = ((a + t' : ℝ) : Loop)) : t = t' := by
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h
  have h1 : (n : ℝ) = t - t' := by
    have h2 : (n : ℝ) = a + t - (a + t') := by simpa using hn
    linarith
  have h2 := abs_lt.1 ht
  have h3 := abs_lt.1 ht'
  have h4 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have h5 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have h6 : n = 0 := by omega
  rw [h6, Int.cast_zero] at h1
  linarith

/-- The charts of the solid torus are open embeddings. -/
theorem isOpenEmbedding_torusChart (a : ℝ) (k s : Bool) : IsOpenEmbedding (torusChart a k s) := by
  have h := isOpenEmbedding_discChart s
  have hq : Continuous fun t : ℝ => ((a + t : ℝ) : Loop) :=
    (AddCircle.continuous_mk' 1).comp (continuous_const_add a)
  refine .of_continuous_injective_isOpenMap ((hq.prodMap h.continuous).comp
    ((coords k).continuous.comp continuous_subtype_val)) (fun y y' hy => ?_) ?_
  · refine Subtype.ext ((coords k).injective (Prod.ext ?_ (h.injective (congrArg Prod.snd hy))))
    exact eq_of_coe_eq y.2 y'.2 (congrArg Prod.fst hy)
  · exact ((QuotientAddGroup.isOpenMap_coe.comp (Homeomorph.addLeft a).isOpenMap).prodMap
      h.isOpenMap).comp ((coords k).isOpenMap.comp (chartSet k).isOpen.isOpenMap_subtype_val)

/-- The boundary of the solid torus. -/
def boundary : Set (Loop × Disc) := {x | ‖x.2.1‖ = 1}

/-- The charts of the solid torus respect the boundary. -/
theorem torusChart_mem_boundary (a : ℝ) (k s : Bool) (y : chartSet k) :
    torusChart a k s y ∈ boundary ↔ (y : HalfSpace).1 0 = 0 := by
  refine (norm_discChart s _).trans ?_
  cases k <;> exact Iff.rfl

/-- The charts of the solid torus cover it. -/
theorem exists_torusChart_eq (k : Bool) (a : ℝ) (w : Disc) :
    ∃ s, ∃ y : chartSet k, torusChart a k s y = ((a : Loop), w) := by
  obtain ⟨s, z, rfl⟩ := exists_discChart_eq w
  have h : coords k ((coords k).symm (0, z)) = (0, z) := (coords k).apply_symm_apply _
  refine ⟨s, ⟨(coords k).symm (0, z), ?_⟩, ?_⟩
  · show |(coords k ((coords k).symm (0, z))).1| < 1 / 2
    rw [h, abs_zero]
    norm_num
  · show (((a + (coords k ((coords k).symm (0, z))).1 : ℝ) : Loop), discChart s _) = _
    rw [h, add_zero]

/-- **The solid torus.** -/
def orbifold : OrbifoldWithBoundary 3 (Loop × Disc) := boundedAtlas boundary fun x => by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨s, y, h⟩ := exists_torusChart_eq false a x.2
  exact ⟨_, _, isOpenEmbedding_torusChart a false s, torusChart_mem_boundary a false s, y,
    h.trans (Prod.ext ha rfl)⟩

/-- The charts of the solid torus are charts. -/
theorem isChart_torusChart (a : ℝ) (k s : Bool) : orbifold.IsChart
    (freeChart (chartSet k) (torusChart a k s) (isOpenEmbedding_torusChart a k s)) :=
  isChart_of_mem ⟨_, _, isOpenEmbedding_torusChart a k s, torusChart_mem_boundary a k s, rfl⟩

/-- The longitude: the circle times the point `1`. -/
def longitude : Set (Loop × Disc) := {x | x.2 = one}

/-- The meridian disc. -/
def disc : Set (Loop × Disc) := {x | x.1 = 0}

/-- The meridian: the boundary of the meridian disc. -/
def meridian : Set (Loop × Disc) := {x | x.1 = 0 ∧ ‖x.2.1‖ = 1}

/-- The longitude is a one-suborbifold of the boundary. -/
theorem exists_isChart_longitude {x : Loop × Disc} (hx : x ∈ longitude) : ∃ d,
    orbifold.IsChart d ∧ x ∈ range d.proj ∧ d.proj ⁻¹' longitude =
      {y : d.source | (y : HalfSpace).1 0 = 0 ∧ (y : HalfSpace).1 1 = 0} := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨s, y, h⟩ := exists_torusChart_eq true a x.2
  have h0 : discChart false ⟨0, le_rfl⟩ = one := Subtype.ext (by
    show -((0 - Complex.I) / (0 + Complex.I)) = 1
    rw [zero_sub, zero_add, neg_div, neg_neg, div_self Complex.I_ne_zero])
  have hs : s = false := by
    cases s
    · rfl
    · have h1 : cayley (coords true y).2 = one := (congrArg Prod.snd h).trans hx
      exact absurd h1 (cayleyHomeo (coords true y).2).2
  subst hs
  refine ⟨_, isChart_torusChart a true false, ⟨y, h.trans (Prod.ext ha rfl)⟩, ?_⟩
  ext y
  show discChart false (coords true y).2 = one ↔ _
  rw [← h0, (isOpenEmbedding_discChart false).injective.eq_iff, Subtype.ext_iff, Complex.ext_iff]
  exact and_comm

/-- The meridian disc is a two-suborbifold. -/
theorem exists_isChart_disc {x : Loop × Disc} (hx : x ∈ disc) : ∃ d,
    orbifold.IsChart d ∧ x ∈ range d.proj ∧
      d.proj ⁻¹' disc = {y : d.source | (y : HalfSpace).1 1 = 0} ∧
      d.proj ⁻¹' meridian = {y : d.source | (y : HalfSpace).1 0 = 0 ∧ (y : HalfSpace).1 1 = 0} := by
  obtain ⟨s, y, h⟩ := exists_torusChart_eq false 0 x.2
  have hx0 : ((0 : ℝ) : Loop) = x.1 := hx.symm
  have key : ∀ y : chartSet false, (torusChart 0 false s y).1 = 0 ↔ (y : HalfSpace).1 1 = 0 := by
    intro y
    constructor
    · intro hy
      exact eq_of_coe_eq (a := 0) y.2 (by norm_num) (by rw [add_zero]; exact hy)
    · intro hy
      show (((0 : ℝ) + (y : HalfSpace).1 1 : ℝ) : Loop) = 0
      rw [hy, add_zero]
      rfl
  refine ⟨_, isChart_torusChart 0 false s, ⟨y, h.trans (Prod.ext hx0 rfl)⟩, ?_, ?_⟩
  · ext y
    exact key y
  · ext y
    exact ((key y).and (torusChart_mem_boundary 0 false s y)).trans and_comm

/-- The longitude is a circle. -/
def longitudeHomeo : Circle ≃ₜ longitude :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.trans
    { toFun a := ⟨(a, one), rfl⟩
      invFun x := x.1.1
      left_inv _ := rfl
      right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
      continuous_toFun := (Continuous.prodMk continuous_id continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }

/-- The meridian is a circle. -/
def meridianHomeo : Circle ≃ₜ meridian where
  toFun z := ⟨(0, ⟨z, z.norm_coe.le⟩), rfl, z.norm_coe⟩
  invFun x := ⟨x.1.2.1, mem_sphere_zero_iff_norm.2 x.2.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.2.1.symm rfl)
  continuous_toFun :=
    (Continuous.prodMk continuous_const (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The meridian disc is a disc. -/
def discHomeo : Metric.closedBall (0 : ℂ) 1 ≃ₜ disc where
  toFun z := ⟨(0, ⟨z, mem_closedBall_zero_iff.1 z.2⟩), rfl⟩
  invFun x := ⟨x.1.2.1, mem_closedBall_zero_iff.2 x.1.2.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  continuous_toFun :=
    (Continuous.prodMk continuous_const (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- **The longitude does not bound a disc** in the solid torus: a disc in it lifts to the line, and
a circle does not embed into the line. -/
theorem false_of_disc {D : Set (Loop × Disc)}
    (c : OrbifoldChart (continuousGroupoid (Metric.closedBall (0 : ℂ) 1)) D) (hc : c.source = ⊤)
    (hiso : ∀ y, Nonempty (c.isotropy y ≃* orbifold.isotropyGroup (c.proj y)))
    (hlin : ∀ g ∈ c.group, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z,
      ((g z : Metric.closedBall (0 : ℂ) 1) : ℂ) = L ((z : Metric.closedBall (0 : ℂ) 1) : ℂ))
    (h : ∀ y : c.source, ‖(y : Metric.closedBall (0 : ℂ) 1).1‖ = 1 →
      (c.proj y : Loop × Disc) ∈ longitude) : False := by
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, z ∈ c.source := fun z => hc ▸ trivial
  let o : c.source := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, hmem _⟩
  -- the local group fixes the centre, so it is trivial
  have hgroup : ∀ g ∈ c.group, g = 1 := by
    intro g hg
    obtain ⟨L, hL⟩ := hlin g hg
    have h1 : g ∈ c.isotropy o := ⟨hg, Subtype.ext (Subtype.ext ((hL o).trans L.map_zero))⟩
    obtain ⟨e⟩ := hiso o
    have h2 : orbifold.isotropyGroup (c.proj o) = ⊥ := isotropyGroup_boundedAtlas _ _ _
    rw [h2] at e
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨g, h1⟩) (e 1)))
  have hinj : Function.Injective c.proj := fun x y hxy => by
    obtain ⟨g, hg, rfl⟩ := (c.proj_eq_proj_iff x y).1 hxy
    rw [hgroup g hg]
    rfl
  let u : unitInterval × Circle → c.source := fun p => ⟨⟨(p.1 : ℝ) • (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1, p.2.norm_coe, mul_one]
    exact p.1.2.2⟩, hmem _⟩
  have hu : Continuous u := (((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _
  let H : C(unitInterval × Circle, Loop) := ⟨fun p => (c.proj (u p) : Loop × Disc).1,
    continuous_fst.comp (continuous_subtype_val.comp (c.continuous_proj.comp hu))⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (c.proj o : Loop × Disc).1
  have hH : ∀ a, H (0, a) = ((ContinuousMap.const Circle r a : ℝ) : Loop) := fun a => by
    have h1 : u (0, a) = o := Subtype.ext (Subtype.ext (zero_smul ℝ _))
    exact (congrArg (fun y => (c.proj y : Loop × Disc).1) h1).trans hr.symm
  let g : Circle → ℝ := fun z => (AddCircle.isCoveringMap_coe 1).liftHomotopy H _ hH (1, z)
  have hg : ∀ z, ((g z : ℝ) : Loop) = (c.proj (u (1, z)) : Loop × Disc).1 := fun z =>
    congrFun ((AddCircle.isCoveringMap_coe 1).liftHomotopy_lifts H _ hH) (1, z)
  have hgc : Continuous g := (ContinuousMap.continuous _).comp (by fun_prop)
  have hu1 : ∀ z, (c.proj (u (1, z)) : Loop × Disc) ∈ longitude := fun z => h _ (by
    show ‖((1 : unitInterval) : ℝ) • (z : ℂ)‖ = 1
    rw [norm_smul, z.norm_coe]
    simp)
  have hgi : Function.Injective g := fun z w hzw => by
    have h1 : u (1, z) = u (1, w) := hinj (Subtype.ext (Prod.ext
      ((hg z).symm.trans ((congrArg _ hzw).trans (hg w))) ((hu1 z).trans (hu1 w).symm)))
    have h2 : ((1 : unitInterval) : ℝ) • (z : ℂ) = ((1 : unitInterval) : ℝ) • (w : ℂ) :=
      congrArg (fun y : c.source => (y : Metric.closedBall (0 : ℂ) 1).1) h1
    exact Circle.ext (by simpa using h2)
  -- opposite points of the circle go to the same point of the line
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge (hgc.sub (hgc.comp continuous_neg))
    (c := 0) (by
      rcases le_total (g 1) (g (-1)) with h1 | h1
      · exact ⟨1, sub_nonpos.2 h1⟩
      · exact ⟨-1, by simpa using h1⟩) (by
      rcases le_total (g 1) (g (-1)) with h1 | h1
      · exact ⟨-1, by simpa using h1⟩
      · exact ⟨1, sub_nonneg.2 h1⟩)
  exact z.neg_ne_self (hgi (sub_eq_zero.1 hz).symm)

end SolidTorus

end ComplementaryLemmas
