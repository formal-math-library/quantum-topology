/-
The category of smoothings and of embedded cobordisms in the cylinder over a disc.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.BarNatan.CylinderGlue
import Canon.Lemmas.BarNatan.Reparam
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category `Cob³(B)` of smoothings and embedded cobordisms

Let `B` be a finite set of points of the unit circle.  Bar-Natan's category `Cob³(B)` has the
smoothings with boundary `B` as its objects, and a morphism from a smoothing `S` to a smoothing
`S'` is a cobordism between them in the cylinder over the disc, with `S` on top and `S'` at the
bottom, vertical near the two discs, up to an isotopy that preserves the boundary.  Cobordisms
are composed by stacking: the first one is put on top of the second one and the vertical
interval is rescaled.

Curves and surfaces are the subsets of the disc and of the solid cylinder that
`Canon.BarNatan.CylinderCobordism` describes by local equations.  This file adds what a category
needs: the surfaces are vertical near the two discs, so that a stack is a smooth surface, and the
isotopies are the identity near the two discs, so that two of them can be stacked.

## Main definitions

* `BarNatan.EmbeddedCob3 B`: the category `Cob³(B)`, with objects `EmbeddedCob3.of T h`, whose
  curve is `EmbeddedCob3.curve`, and morphisms `EmbeddedCob3.homMk C hC hv`.
* `BarNatan.EmbeddedCob3.IsVertical C`: the set `C` is a product near the two discs.
* `BarNatan.EmbeddedCob3.BoundaryIsotopic C C'`: an isotopy of the cylinder that preserves its
  boundary carries `C` to `C'`.
* `BarNatan.EmbeddedCob3.stack C D`: the set `C` on top of the set `D`.
* `BarNatan.EmbeddedCob3.curtain S`: the vertical curtain over the curve `S`.

## Main results

* `BarNatan.EmbeddedCob3.isCobordism_stack`: a stack of two cobordisms is a cobordism.
* `BarNatan.EmbeddedCob3.BoundaryIsotopic.stack`: stacking respects isotopy.
* `BarNatan.EmbeddedCob3.boundaryIsotopic_stack_curtain_left`,
  `BarNatan.EmbeddedCob3.boundaryIsotopic_stack_curtain_right`,
  `BarNatan.EmbeddedCob3.boundaryIsotopic_stack_assoc`: the unit laws and the associativity of
  stacking, up to isotopy.

## Implementation notes

The isotopies that give the unit laws and the associativity move every point vertically, also
the points of the side wall.  So an isotopy is asked to keep each vertical line of the wall, not
each of its points, and to be the identity near the two discs.
-/

open Set Metric Filter Topology CategoryTheory
open scoped ContDiff

namespace BarNatan

namespace EmbeddedCob3

open CylinderCobordism

/-- The set `C` is vertical near the bottom and near the top disc of the cylinder: at the levels
close to `0` it is the product of its bottom edge with a short interval, and at the levels close
to `1` it is the product of its top edge with a short interval. -/
def IsVertical (C : Set (ℂ × ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
    (0 ≤ t → t < ε → ((z, t) ∈ C ↔ (z, (0 : ℝ)) ∈ C)) ∧
    (1 - ε < t → t ≤ 1 → ((z, t) ∈ C ↔ (z, (1 : ℝ)) ∈ C))

/-- An isotopy of the solid cylinder that preserves its boundary carries the set `C` to the set
`C'`: there is a smooth family `H s`, for `s` in `[0, 1]`, of diffeomorphisms of the solid
cylinder, each of which is the identity near the bottom and near the top disc and moves the
points of the side wall only vertically, as does its inverse, such that `H 0` is the identity
and `H 1` maps `C` onto `C'`. -/
def BoundaryIsotopic (C C' : Set (ℂ × ℝ)) : Prop :=
  ∃ (H : ℝ → ℂ × ℝ → ℂ × ℝ) (ε : ℝ), 0 < ε ∧
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ G : ℂ × ℝ → ℂ × ℝ, ContDiffOn ℝ ∞ G solidCylinder ∧
      MapsTo (H s) solidCylinder solidCylinder ∧ MapsTo G solidCylinder solidCylinder ∧
      ∀ p ∈ solidCylinder, G (H s p) = p ∧ H s (G p) = p ∧
        (‖p.1‖ = 1 → (H s p).1 = p.1 ∧ (G p).1 = p.1) ∧
        (p.2 < ε ∨ 1 - ε < p.2 → H s p = p)) ∧
    (∀ p ∈ solidCylinder, H 0 p = p) ∧ H 1 '' C = C'

/-- The set `C` stacked on top of the set `D`, with the vertical interval rescaled: `D` is
squeezed into the lower half of the cylinder and `C` into the upper half. -/
def stack (C D : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {p | (p.1, 2 * p.2) ∈ D ∨ (p.1, 2 * p.2 - 1) ∈ C}

/-- The vertical curtain over the curve `S`: the product of `S` with the interval `[0, 1]`. -/
def curtain (S : Set ℂ) : Set (ℂ × ℝ) :=
  S ×ˢ Icc (0 : ℝ) 1

/-! ### The solid cylinder -/

theorem mem_solidCylinder {z : ℂ} {t : ℝ} :
    (z, t) ∈ solidCylinder ↔ ‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := by
  simp [solidCylinder]

theorem mem_solidCylinder' {p : ℂ × ℝ} :
    p ∈ solidCylinder ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
  mem_solidCylinder (z := p.1) (t := p.2)

/-! ### Vertical curtains -/

/-- A set which, at the levels of an open interval about the level of the point `p`, is the
curtain over a smooth curve in the disc is a smooth surface near `p`. -/
theorem exists_chart_of_isNeatCurve {S : Set ℂ} (hS : IsNeatCurve S) {p : ℂ × ℝ} (hp : p.1 ∈ S)
    {a b : ℝ} (hab : p.2 ∈ Ioo a b) {C : Set (ℂ × ℝ)}
    (hC : ∀ q : ℂ × ℝ, q.2 ∈ Ioo a b → (q ∈ C ↔ q.1 ∈ S ∧ q.2 ∈ Icc (0 : ℝ) 1)) :
    ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
      C ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
  obtain ⟨U₀, g₀, hU₀, hpU₀, hg₀, hv₀, heq₀⟩ := hS p.1 hp
  refine ⟨{q | q.1 ∈ U₀ ∧ q.2 ∈ Ioo a b}, fun q => g₀ q.1,
    (hU₀.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd), ⟨hpU₀, hab⟩,
    hg₀.comp contDiff_fst, fun q hq => ?_, ?_⟩
  · obtain ⟨v, hv, hne⟩ := hv₀ q.1 hq.1
    refine ⟨(v, 0), ⟨hv, fun _ => rfl⟩, ?_⟩
    rw [Reparam.fderiv_comp_fst_apply hg₀]
    exact hne
  · ext q
    constructor
    · rintro ⟨hqC, hqU⟩
      have h1 := (hC q hqU.2).1 hqC
      have h2 : q.1 ∈ {z | z ∈ U₀ ∧ z ∈ closedBall (0 : ℂ) 1 ∧ g₀ z = 0} :=
        heq₀ ▸ (⟨h1.1, hqU.1⟩ : q.1 ∈ S ∩ U₀)
      exact ⟨hqU, mem_solidCylinder'.2 ⟨mem_closedBall_zero_iff.1 h2.2.1, h1.2.1, h1.2.2⟩, h2.2.2⟩
    · rintro ⟨hqU, hqc, hq0⟩
      have hqc' := mem_solidCylinder'.1 hqc
      have h2 : q.1 ∈ S ∩ U₀ :=
        heq₀ ▸ (⟨hqU.1, mem_closedBall_zero_iff.2 hqc'.1, hq0⟩ :
          q.1 ∈ {z | z ∈ U₀ ∧ z ∈ closedBall (0 : ℂ) 1 ∧ g₀ z = 0})
      exact ⟨(hC q hqU.2).2 ⟨h2.1, hqc'.2⟩, hqU⟩

/-- The vertical curtain over a smoothing is a cobordism from this smoothing to itself. -/
theorem isCobordism_curtain {B S : Set ℂ} (hS : IsSmoothing B S) :
    IsCobordism B S S (curtain S) := by
  obtain ⟨-, hc, hsub, hneat, hB⟩ := id hS
  refine ⟨hS, hS, hc.prod isCompact_Icc, fun q hq => ⟨hsub hq.1, hq.2⟩, fun p hp => ?_,
    fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
  · exact exists_chart_of_isNeatCurve hneat hp.1 (a := p.2 - 1) (b := p.2 + 1)
      ⟨by linarith, by linarith⟩ fun q _ => Iff.rfl
  · simp [curtain]
  · simp [curtain]
  · have : z ∈ S ↔ z ∈ B := by
      rw [← hB]
      exact ⟨fun h => ⟨h, mem_sphere_zero_iff_norm.2 hz⟩, fun h => h.1⟩
    simp [curtain, this]

theorem isVertical_curtain (S : Set ℂ) : IsVertical (curtain S) :=
  ⟨1, one_pos, fun z t => ⟨fun h0 h1 => by simp [curtain, h0, h1.le],
    fun h0 h1 => by simp only [curtain, mem_prod, mem_Icc]; constructor <;> intro h <;>
      exact ⟨h.1, by constructor <;> linarith⟩⟩⟩

/-! ### Stacking -/

theorem mem_stack {C D : Set (ℂ × ℝ)} {z : ℂ} {t : ℝ} :
    (z, t) ∈ stack C D ↔ (z, 2 * t) ∈ D ∨ (z, 2 * t - 1) ∈ C :=
  Iff.rfl

theorem mem_stack_of_lt {C D : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) {z : ℂ} {t : ℝ}
    (ht : t < 1 / 2) : (z, t) ∈ stack C D ↔ (z, 2 * t) ∈ D := by
  rw [mem_stack]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  have := (mem_solidCylinder.1 (hC h')).2.1
  linarith

theorem mem_stack_of_gt {C D : Set (ℂ × ℝ)} (hD : D ⊆ solidCylinder) {z : ℂ} {t : ℝ}
    (ht : 1 / 2 < t) : (z, t) ∈ stack C D ↔ (z, 2 * t - 1) ∈ C := by
  rw [mem_stack]
  refine ⟨fun h => h.resolve_left fun h' => ?_, Or.inr⟩
  have := (mem_solidCylinder.1 (hD h')).2.2
  linarith

theorem stack_eq_union (C D : Set (ℂ × ℝ)) :
    stack C D = (fun p : ℂ × ℝ => (p.1, p.2 / 2)) '' D ∪
      (fun p : ℂ × ℝ => (p.1, (p.2 + 1) / 2)) '' C := by
  ext p
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨(p.1, 2 * p.2), h, Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)⟩
    · exact Or.inr ⟨(p.1, 2 * p.2 - 1), h,
        Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · left
      show (w.1, 2 * (w.2 / 2)) ∈ D
      have : 2 * (w.2 / 2) = w.2 := by ring
      rw [this]
      exact hw
    · right
      show (w.1, 2 * ((w.2 + 1) / 2) - 1) ∈ C
      have : 2 * ((w.2 + 1) / 2) - 1 = w.2 := by ring
      rw [this]
      exact hw

theorem stack_subset {C D : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hD : D ⊆ solidCylinder) :
    stack C D ⊆ solidCylinder := by
  rintro ⟨z, t⟩ (h | h)
  · have := mem_solidCylinder.1 (hD h)
    exact mem_solidCylinder.2 ⟨this.1, by linarith, by linarith⟩
  · have := mem_solidCylinder.1 (hC h)
    exact mem_solidCylinder.2 ⟨this.1, by linarith, by linarith⟩

/-- A set which, near the point `p`, is the preimage of a smooth surface under the vertical
rescaling `(z, t) ↦ (z, 2 * t - c)` is a smooth surface near `p`. -/
theorem exists_chart_rescale {X C : Set (ℂ × ℝ)} (c : ℝ) {p : ℂ × ℝ} (hC : IsNeatSurface C)
    (hp : (p.1, 2 * p.2 - c) ∈ C) {V : Set (ℂ × ℝ)} (hV : IsOpen V) (hpV : p ∈ V)
    (hX : ∀ q ∈ V, (q ∈ X ↔ (q.1, 2 * q.2 - c) ∈ C))
    (hcyl : ∀ q ∈ V, (q ∈ solidCylinder ↔ (q.1, 2 * q.2 - c) ∈ solidCylinder))
    (hlev : ∀ q ∈ V, q.2 = 0 ∨ q.2 = 1 → 2 * q.2 - c = 0 ∨ 2 * q.2 - c = 1) :
    ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
      X ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hC _ hp
  have hcont : Continuous fun q : ℂ × ℝ => (q.1, 2 * q.2 - c) := by fun_prop
  refine ⟨V ∩ (fun q : ℂ × ℝ => (q.1, 2 * q.2 - c)) ⁻¹' U, fun q => g (q.1, 2 * q.2 - c),
    hV.inter (hU.preimage hcont), ⟨hpV, hpU⟩,
    hg.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)),
    fun q hq => ?_, ?_⟩
  · obtain ⟨v, hvt, hne⟩ := hv _ hq.2
    refine ⟨(v.1, v.2 / 2), ⟨hvt.1, fun h => ?_⟩, ?_⟩
    · have : v.2 = 0 := hvt.2 (hlev q hq.1 h)
      show v.2 / 2 = 0
      rw [this, zero_div]
    · rw [Reparam.fderiv_comp_rescale_apply hg c]
      have : (2 : ℝ) * (v.2 / 2) = v.2 := by ring
      show fderiv ℝ g (q.1, 2 * q.2 - c) (v.1, 2 * (v.2 / 2)) ≠ 0
      rw [this]
      exact hne
  · ext q
    constructor
    · rintro ⟨hqX, hqV, hqU⟩
      have : (q.1, 2 * q.2 - c) ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} :=
        heq ▸ (⟨(hX q hqV).1 hqX, hqU⟩ : (q.1, 2 * q.2 - c) ∈ C ∩ U)
      exact ⟨⟨hqV, hqU⟩, (hcyl q hqV).2 this.2.1, this.2.2⟩
    · rintro ⟨⟨hqV, hqU⟩, hqc, hq0⟩
      have : (q.1, 2 * q.2 - c) ∈ C ∩ U :=
        heq ▸ (⟨hqU, (hcyl q hqV).1 hqc, hq0⟩ :
          (q.1, 2 * q.2 - c) ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0})
      exact ⟨(hX q hqV).2 this.1, hqV, hqU⟩

/-- A cobordism from `S` to `S'` stacked on top of a cobordism from `S'` to `S''`, both vertical
near the two discs, is a cobordism from `S` to `S''`.  (The first smoothing of `IsCobordism` is
the bottom edge, the second one is the top edge.) -/
theorem isCobordism_stack {B S S' S'' : Set ℂ} {C D : Set (ℂ × ℝ)} (hC : IsCobordism B S' S C)
    (hCv : IsVertical C) (hD : IsCobordism B S'' S' D) (hDv : IsVertical D) :
    IsCobordism B S'' S (stack C D) := by
  obtain ⟨-, hS, hCc, hCsub, hCn, hC0, hC1, hCw⟩ := hC
  obtain ⟨hS'', hS', hDc, hDsub, hDn, hD0, hD1, hDw⟩ := hD
  obtain ⟨εC, hεC, hCv⟩ := hCv
  obtain ⟨εD, hεD, hDv⟩ := hDv
  refine ⟨hS'', hS, ?_, stack_subset hCsub hDsub, fun p hp => ?_, fun z => ?_, fun z => ?_,
    fun z t hz => ?_⟩
  · rw [stack_eq_union]
    exact (hDc.image (by fun_prop)).union (hCc.image (by fun_prop))
  · rcases lt_trichotomy p.2 (1 / 2) with h | h | h
    · refine exists_chart_rescale 0 hDn (p := p) ?_ (V := {q | q.2 < 1 / 2})
        (isOpen_lt continuous_snd continuous_const) h (fun q hq => ?_) (fun q hq => ?_)
        (fun q hq hq' => ?_)
      · rw [sub_zero]
        exact (mem_stack_of_lt hCsub h).1 hp
      · rw [sub_zero]
        exact mem_stack_of_lt hCsub hq
      · have hq' : q.2 < 1 / 2 := hq
        rw [mem_solidCylinder', mem_solidCylinder]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
      · have hq'' : q.2 < 1 / 2 := hq
        rcases hq' with h0 | h1
        · left
          rw [h0]
          norm_num
        · rw [h1] at hq''
          norm_num at hq''
    · have hp1 : p.1 ∈ S' := by
        rcases hp with hp | hp
        · rw [h] at hp
          norm_num at hp
          exact (hD1 _).1 hp
        · rw [h] at hp
          norm_num at hp
          exact (hC0 _).1 hp
      set ε : ℝ := min (min εC εD) 1 with hε
      have hε0 : 0 < ε := lt_min (lt_min hεC hεD) one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have hεC' : ε ≤ εC := (min_le_left _ _).trans (min_le_left _ _)
      have hεD' : ε ≤ εD := (min_le_left _ _).trans (min_le_right _ _)
      refine exists_chart_of_isNeatCurve hS'.2.2.2.1 hp1 (a := 1 / 2 - ε / 2)
        (b := 1 / 2 + ε / 2) ⟨by rw [h]; linarith, by rw [h]; linarith⟩ fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := hq
      constructor
      · rintro (hqD | hqC)
        · have h1 := (mem_solidCylinder.1 (hDsub hqD)).2.2
          exact ⟨(hD1 _).1 (((hDv q.1 (2 * q.2)).2 (by linarith) h1).1 hqD),
            by linarith, by linarith⟩
        · have h1 := (mem_solidCylinder.1 (hCsub hqC)).2.1
          exact ⟨(hC0 _).1 (((hCv q.1 (2 * q.2 - 1)).1 h1 (by linarith)).1 hqC),
            by linarith, by linarith⟩
      · rintro ⟨hq', -⟩
        rcases le_total q.2 (1 / 2) with h1 | h1
        · exact Or.inl (((hDv q.1 (2 * q.2)).2 (by linarith) (by linarith)).2 ((hD1 _).2 hq'))
        · exact Or.inr (((hCv q.1 (2 * q.2 - 1)).1 (by linarith) (by linarith)).2
            ((hC0 _).2 hq'))
    · refine exists_chart_rescale 1 hCn (p := p) ((mem_stack_of_gt hDsub h).1 hp)
        (V := {q | 1 / 2 < q.2}) (isOpen_lt continuous_const continuous_snd) h
        (fun q hq => mem_stack_of_gt hDsub hq) (fun q hq => ?_) (fun q hq hq' => ?_)
      · have hq' : 1 / 2 < q.2 := hq
        rw [mem_solidCylinder', mem_solidCylinder]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
      · have hq'' : 1 / 2 < q.2 := hq
        rcases hq' with h0 | h1
        · rw [h0] at hq''
          norm_num at hq''
        · right
          rw [h1]
          norm_num
  · rw [mem_stack_of_lt hCsub (by norm_num), mul_zero]
    exact hD0 z
  · rw [mem_stack_of_gt hDsub (by norm_num)]
    norm_num
    exact hC1 z
  · rw [mem_stack, hDw z _ hz, hCw z _ hz]
    simp only [mem_Icc]
    constructor
    · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩)
      · exact ⟨hb, by linarith, by linarith⟩
      · exact ⟨hb, by linarith, by linarith⟩
    · rintro ⟨hb, h1, h2⟩
      rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨hb, by linarith, by linarith⟩
      · exact Or.inr ⟨hb, by linarith, by linarith⟩

/-- The stack of two sets in the cylinder that are vertical near the two discs is vertical near
the two discs. -/
theorem isVertical_stack {C D : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hD : D ⊆ solidCylinder)
    (hCv : IsVertical C) (hDv : IsVertical D) : IsVertical (stack C D) := by
  obtain ⟨εC, hεC, hCv⟩ := hCv
  obtain ⟨εD, hεD, hDv⟩ := hDv
  set ε : ℝ := min (min εC εD) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min hεC hεD) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεC' : ε ≤ εC := (min_le_left _ _).trans (min_le_left _ _)
  have hεD' : ε ≤ εD := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε / 2, by positivity, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
  · rw [mem_stack_of_lt hC (by linarith), mem_stack_of_lt hC (by norm_num), mul_zero]
    exact (hDv z (2 * t)).1 (by linarith) (by linarith)
  · rw [mem_stack_of_gt hD (by linarith), mem_stack_of_gt hD (by norm_num)]
    have : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [this]
    exact (hCv z (2 * t - 1)).2 (by linarith) (by linarith)

/-! ### Boundary-preserving isotopies -/

/-- Every set is carried to itself by the constant isotopy. -/
theorem BoundaryIsotopic.refl (C : Set (ℂ × ℝ)) : BoundaryIsotopic C C := by
  refine ⟨fun _ p => p, 1, one_pos, contDiff_snd.contDiffOn, fun s _ => ⟨fun p => p,
    contDiff_id.contDiffOn, fun p hp => hp, fun p hp => hp,
    fun p _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩, fun p _ => rfl, ?_⟩
  simp only [image_id']

/-- For sets in the solid cylinder the relation is symmetric: the isotopy is run backwards. -/
theorem BoundaryIsotopic.symm {C C' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder)
    (h : BoundaryIsotopic C C') : BoundaryIsotopic C' C := by
  obtain ⟨H, ε, hε, hH, hs, h0, h1⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sub : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  obtain ⟨G₁, hG₁, hHm₁, hGm₁, hinv₁⟩ := hs 1 one
  have hH1 : ContDiffOn ℝ ∞ (H 1) solidCylinder :=
    hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp => ⟨one, hp⟩
  refine ⟨fun s p => H (1 - s) (G₁ p), ε, hε, ?_, fun s hs' => ?_, fun p hp => ?_, ?_⟩
  · have hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => ((1 : ℝ) - x.1, G₁ x.2))
        (Icc (0 : ℝ) 1 ×ˢ solidCylinder) :=
      (contDiff_const.sub contDiff_fst).contDiffOn.prodMk
        (hG₁.comp contDiff_snd.contDiffOn fun x hx => hx.2)
    exact hH.comp hG fun x hx => ⟨sub x.1 hx.1, hGm₁ hx.2⟩
  · obtain ⟨G, hG, hHm, hGm, hinv⟩ := hs (1 - s) (sub s hs')
    refine ⟨fun p => H 1 (G p), hH1.comp hG hGm, fun p hp => hHm (hGm₁ hp),
      fun p hp => hHm₁ (hGm hp), fun p hp => ⟨?_, ?_, fun hw => ⟨?_, ?_⟩, fun hc => ?_⟩⟩
    · show H 1 (G (H (1 - s) (G₁ p))) = p
      rw [(hinv _ (hGm₁ hp)).1]
      exact (hinv₁ p hp).2.1
    · show H (1 - s) (G₁ (H 1 (G p))) = p
      rw [(hinv₁ _ (hGm hp)).1]
      exact (hinv p hp).2.1
    · show (H (1 - s) (G₁ p)).1 = p.1
      have hg : (G₁ p).1 = p.1 := ((hinv₁ p hp).2.2.1 hw).2
      have hn : ‖(G₁ p).1‖ = 1 := by rw [hg]; exact hw
      rw [((hinv _ (hGm₁ hp)).2.2.1 hn).1, hg]
    · show (H 1 (G p)).1 = p.1
      have hg : (G p).1 = p.1 := ((hinv p hp).2.2.1 hw).2
      have hn : ‖(G p).1‖ = 1 := by rw [hg]; exact hw
      rw [((hinv₁ _ (hGm hp)).2.2.1 hn).1, hg]
    · show H (1 - s) (G₁ p) = p
      have hg : G₁ p = p := by
        have h2 := (hinv₁ p hp).1
        rwa [(hinv₁ p hp).2.2.2 hc] at h2
      rw [hg]
      exact (hinv p hp).2.2.2 hc
  · show H (1 - 0) (G₁ p) = p
    rw [sub_zero]
    exact (hinv₁ p hp).2.1
  · show (fun p => H (1 - 1) (G₁ p)) '' C' = C
    rw [← h1]
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      show H (1 - 1) (G₁ (H 1 q)) ∈ C
      rw [(hinv₁ q (hC hq)).1, sub_self, h0 q (hC hq)]
      exact hq
    · intro hp
      refine ⟨H 1 p, ⟨p, hp, rfl⟩, ?_⟩
      show H (1 - 1) (G₁ (H 1 p)) = p
      rw [(hinv₁ p (hC hp)).1, sub_self, h0 p (hC hp)]

/-- The relation is transitive: the isotopies are composed. -/
theorem BoundaryIsotopic.trans {C C' C'' : Set (ℂ × ℝ)} (h : BoundaryIsotopic C C')
    (h' : BoundaryIsotopic C' C'') : BoundaryIsotopic C C'' := by
  obtain ⟨H, ε, hε, hH, hs, h0, h1⟩ := h
  obtain ⟨H', ε', hε', hH', hs', h0', h1'⟩ := h'
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (H s) solidCylinder solidCylinder := fun s hs₁ => by
    obtain ⟨G, -, hHm, -⟩ := hs s hs₁
    exact hHm
  refine ⟨fun s p => H' s (H s p), min ε ε', lt_min hε hε', ?_, fun s hs₁ => ?_,
    fun p hp => ?_, ?_⟩
  · have hHp : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => (x.1, H x.1 x.2))
        (Icc (0 : ℝ) 1 ×ˢ solidCylinder) := contDiff_fst.contDiffOn.prodMk hH
    exact hH'.comp hHp fun x hx => ⟨hx.1, hmaps x.1 hx.1 hx.2⟩
  · obtain ⟨G, hG, hHm, hGm, hinv⟩ := hs s hs₁
    obtain ⟨G', hG', hHm', hGm', hinv'⟩ := hs' s hs₁
    refine ⟨fun p => G (G' p), hG.comp hG' hGm', fun p hp => hHm' (hHm hp),
      fun p hp => hGm (hGm' hp), fun p hp => ⟨?_, ?_, fun hw => ⟨?_, ?_⟩, fun hc => ?_⟩⟩
    · show G (G' (H' s (H s p))) = p
      rw [(hinv' _ (hHm hp)).1]
      exact (hinv p hp).1
    · show H' s (H s (G (G' p))) = p
      rw [(hinv _ (hGm' hp)).2.1]
      exact (hinv' p hp).2.1
    · show (H' s (H s p)).1 = p.1
      have hh : (H s p).1 = p.1 := ((hinv p hp).2.2.1 hw).1
      have hn : ‖(H s p).1‖ = 1 := by rw [hh]; exact hw
      rw [((hinv' _ (hHm hp)).2.2.1 hn).1, hh]
    · show (G (G' p)).1 = p.1
      have hg : (G' p).1 = p.1 := ((hinv' p hp).2.2.1 hw).2
      have hn : ‖(G' p).1‖ = 1 := by rw [hg]; exact hw
      rw [((hinv _ (hGm' hp)).2.2.1 hn).2, hg]
    · show H' s (H s p) = p
      have hc1 : p.2 < ε ∨ 1 - ε < p.2 :=
        hc.imp (fun h => h.trans_le (min_le_left _ _))
          fun h => lt_of_le_of_lt (by linarith [min_le_left ε ε']) h
      have hc2 : p.2 < ε' ∨ 1 - ε' < p.2 :=
        hc.imp (fun h => h.trans_le (min_le_right _ _))
          fun h => lt_of_le_of_lt (by linarith [min_le_right ε ε']) h
      rw [(hinv p hp).2.2.2 hc1]
      exact (hinv' p hp).2.2.2 hc2
  · show H' 0 (H 0 p) = p
    rw [h0 p hp, h0' p hp]
  · rw [← h1', ← h1, image_image]

/-- Stacking respects the relation: two isotopies, each the identity near the two discs, are
glued along the middle level. -/
theorem BoundaryIsotopic.stack {C C' D D' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder)
    (hD : D ⊆ solidCylinder) (h : BoundaryIsotopic C C') (h' : BoundaryIsotopic D D') :
    BoundaryIsotopic (stack C D) (stack C' D') := by
  obtain ⟨H₁, ε₁, hε₁, hH₁, hs₁, h0₁, h1₁⟩ := h
  obtain ⟨H₂, ε₂, hε₂, hH₂, hs₂, h0₂, h1₂⟩ := h'
  set ε : ℝ := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hle₁ : ε ≤ ε₁ := min_le_left _ _
  have hle₂ : ε ≤ ε₂ := min_le_right _ _
  have hid₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → H₁ s p = p :=
    fun s hs p hp hc => by
      obtain ⟨G, -, -, -, hinv⟩ := hs₁ s hs
      exact (hinv p hp).2.2.2 (hc.imp (fun h => by linarith) fun h => by linarith)
  have hid₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → H₂ s p = p :=
    fun s hs p hp hc => by
      obtain ⟨G, -, -, -, hinv⟩ := hs₂ s hs
      exact (hinv p hp).2.2.2 (hc.imp (fun h => by linarith) fun h => by linarith)
  refine ⟨fun s => CylinderGlue.glue (H₁ s) (H₂ s), ε / 2, by positivity, ?_, fun s hs => ?_,
    fun p hp => ?_, ?_⟩
  · exact CylinderGlue.contDiffOn_glue hε hH₁ hH₂ (fun s hs p hp h => hid₁ s hs p hp (Or.inl h))
      fun s hs p hp h => hid₂ s hs p hp (Or.inr h)
  · obtain ⟨G₁, hG₁, hHm₁, hGm₁, hinv₁⟩ := hs₁ s hs
    obtain ⟨G₂, hG₂, hHm₂, hGm₂, hinv₂⟩ := hs₂ s hs
    have hidG₁ : ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → G₁ p = p := fun p hp hc => by
      have h2 := (hinv₁ p hp).1
      rwa [hid₁ s hs p hp hc] at h2
    have hidG₂ : ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → G₂ p = p := fun p hp hc => by
      have h2 := (hinv₂ p hp).1
      rwa [hid₂ s hs p hp hc] at h2
    refine ⟨CylinderGlue.glue G₁ G₂, ?_, CylinderGlue.mapsTo_glue hHm₁ hHm₂,
      CylinderGlue.mapsTo_glue hGm₁ hGm₂, fun p hp => ⟨?_, ?_, fun hw => ⟨?_, ?_⟩, fun hc => ?_⟩⟩
    · have hc₁ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => G₁ x.2) (univ ×ˢ solidCylinder) :=
        hG₁.comp contDiff_snd.contDiffOn fun x hx => hx.2
      have hc₂ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => G₂ x.2) (univ ×ˢ solidCylinder) :=
        hG₂.comp contDiff_snd.contDiffOn fun x hx => hx.2
      have hg := CylinderGlue.contDiffOn_glue (A := univ) (F₁ := fun _ => G₁) (F₂ := fun _ => G₂)
        hε hc₁ hc₂ (fun _ _ p hp h => hidG₁ p hp (Or.inl h))
        fun _ _ p hp h => hidG₂ p hp (Or.inr h)
      exact hg.comp (f := fun p : ℂ × ℝ => ((0 : ℝ), p))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
    · exact CylinderGlue.glue_glue hp hε hHm₁ hHm₂ (fun p hp => (hinv₁ p hp).1)
        (fun p hp => (hinv₂ p hp).1) fun p hp h => hid₁ s hs p hp (Or.inl h)
    · exact CylinderGlue.glue_glue hp hε hGm₁ hGm₂ (fun p hp => (hinv₁ p hp).2.1)
        (fun p hp => (hinv₂ p hp).2.1) fun p hp h => hidG₁ p hp (Or.inl h)
    · exact CylinderGlue.glue_fst hp hw (fun p hp hw => ((hinv₁ p hp).2.2.1 hw).1)
        fun p hp hw => ((hinv₂ p hp).2.2.1 hw).1
    · exact CylinderGlue.glue_fst hp hw (fun p hp hw => ((hinv₁ p hp).2.2.1 hw).2)
        fun p hp hw => ((hinv₂ p hp).2.2.1 hw).2
    · exact CylinderGlue.glue_eq_self_of_end hp (hid₁ s hs) (hid₂ s hs) hc
  · show CylinderGlue.glue (H₁ 0) (H₂ 0) p = p
    rcases le_or_gt p.2 (1 / 2) with h | h
    · rw [CylinderGlue.glue_of_le h, h0₂ _ (CylinderGlue.lower_mem hp h)]
      exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
    · rw [CylinderGlue.glue_of_gt h, h0₁ _ (CylinderGlue.upper_mem hp h.le)]
      exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)
  · have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    ext q
    rw [← h1₁, ← h1₂]
    exact CylinderGlue.mem_glue_image_iff hC hD hε (fun p hp h => hid₁ 1 one p hp (Or.inl h))
      (fun p hp h => hid₂ 1 one p hp (Or.inr h)) q

/-- A vertical reparametrisation of the cylinder that is the identity near the two discs
carries a set `C` to a set `C'` isotopic to it. -/
theorem boundaryIsotopic_of_reparam {φ : ℝ → ℝ} {δ : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) (hδ : 0 < δ) (hid : ∀ t, t < δ ∨ 1 - δ < t → φ t = t)
    {C C' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hC' : C' ⊆ solidCylinder)
    (h : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ((z, t) ∈ C ↔ (z, φ t) ∈ C')) :
    BoundaryIsotopic C C' := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t, ψ (t + s * (φ t - t)) = t) ∧ (∀ t, ψ t + s * (φ (ψ t) - ψ t) = t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t + s * (φ t - t) ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have hsm : ContDiff ℝ ∞ (fun t => t + s * (φ t - t)) :=
      contDiff_id.add (contDiff_const.mul (hφ.sub contDiff_id))
    have hd := Reparam.deriv_lerp_pos hφ hφ' hs
    have hids : ∀ t, t < δ ∨ 1 - δ < t → t + s * (φ t - t) = t := fun t ht => by
      rw [hid t ht]
      ring
    obtain ⟨ψ, hψ, hψ1, hψ2⟩ := Reparam.exists_inverse hsm hd hids hδ
    have hmono : StrictMono (fun t => t + s * (φ t - t)) := strictMono_of_deriv_pos hd
    have h0 : (0 : ℝ) + s * (φ 0 - 0) = 0 := hids 0 (Or.inl hδ)
    have h1 : (1 : ℝ) + s * (φ 1 - 1) = 1 := hids 1 (Or.inr (by linarith))
    refine ⟨ψ, hψ, hψ1, hψ2, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
    · have h2 : (0 : ℝ) + s * (φ 0 - 0) ≤ t + s * (φ t - t) := hmono.monotone ht.1
      linarith
    · have h2 : t + s * (φ t - t) ≤ (1 : ℝ) + s * (φ 1 - 1) := hmono.monotone ht.2
      linarith
    · by_contra hneg
      have h2 : ψ t + s * (φ (ψ t) - ψ t) < (0 : ℝ) + s * (φ 0 - 0) := hmono (not_le.1 hneg)
      rw [hψ2 t, h0] at h2
      linarith [ht.1]
    · by_contra hgt
      have h2 : (1 : ℝ) + s * (φ 1 - 1) < ψ t + s * (φ (ψ t) - ψ t) := hmono (not_le.1 hgt)
      rw [hψ2 t, h1] at h2
      linarith [ht.2]
  refine ⟨fun s p => (p.1, p.2 + s * (φ p.2 - p.2)), δ, hδ, ?_, fun s hs => ?_, fun p hp => ?_,
    ?_⟩
  · exact (contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_fst.mul
      ((hφ.comp contDiff_snd.snd).sub contDiff_snd.snd)))).contDiffOn
  · obtain ⟨ψ, hψ, hψ1, hψ2, hm, hm'⟩ := key s hs
    refine ⟨fun p => (p.1, ψ p.2), (contDiff_fst.prodMk (hψ.comp contDiff_snd)).contDiffOn,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩, fun hc => ?_⟩⟩
    · have h2 := mem_solidCylinder'.1 hp
      exact mem_solidCylinder.2 ⟨h2.1, (hm p.2 ⟨h2.2.1, h2.2.2⟩).1, (hm p.2 ⟨h2.2.1, h2.2.2⟩).2⟩
    · have h2 := mem_solidCylinder'.1 hp
      exact mem_solidCylinder.2 ⟨h2.1, (hm' p.2 ⟨h2.2.1, h2.2.2⟩).1,
        (hm' p.2 ⟨h2.2.1, h2.2.2⟩).2⟩
    · exact Prod.ext rfl (hψ1 p.2)
    · exact Prod.ext rfl (hψ2 p.2)
    · exact Prod.ext rfl (by show p.2 + s * (φ p.2 - p.2) = p.2; rw [hid p.2 hc]; ring)
  · exact Prod.ext rfl (by show p.2 + 0 * (φ p.2 - p.2) = p.2; ring)
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h2 := mem_solidCylinder'.1 (hC hp)
      have e : p.2 + 1 * (φ p.2 - p.2) = φ p.2 := by ring
      show (p.1, p.2 + 1 * (φ p.2 - p.2)) ∈ C'
      rw [e]
      exact (h p.1 p.2 ⟨h2.2.1, h2.2.2⟩).1 hp
    · intro hq
      obtain ⟨ψ, hψ, hψ1, hψ2, hm, hm'⟩ := key 1 ⟨zero_le_one, le_rfl⟩
      have hqc := mem_solidCylinder'.1 (hC' hq)
      have hψq := hm' q.2 ⟨hqc.2.1, hqc.2.2⟩
      have e : φ (ψ q.2) = q.2 := by
        have h2 := hψ2 q.2
        linarith
      refine ⟨(q.1, ψ q.2), (h q.1 (ψ q.2) hψq).2 (by rw [e]; exact hq), ?_⟩
      exact Prod.ext rfl (hψ2 q.2)

/-! ### The laws of stacking -/

theorem mem_curtain {S : Set ℂ} {z : ℂ} {t : ℝ} : (z, t) ∈ curtain S ↔ z ∈ S ∧ 0 ≤ t ∧ t ≤ 1 :=
  Iff.rfl

theorem curtain_subset {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) 1) :
    curtain S ⊆ solidCylinder :=
  prod_mono hS Subset.rfl

/-- The levels of a cobordism that is vertical near the two discs: it has no point below the
level `0` or above the level `1`, its levels near `0` are its bottom edge, and its levels near
`1` are its top edge. -/
theorem exists_levels {B S₀ S₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B S₀ S₁ C)
    (hv : IsVertical C) :
    ∃ η : ℝ, 0 < η ∧ (∀ (z : ℂ) (t : ℝ), t < 0 ∨ 1 < t → (z, t) ∉ C) ∧
      (∀ (z : ℂ) (t : ℝ), 0 ≤ t → t < η → ((z, t) ∈ C ↔ z ∈ S₀)) ∧
      ∀ (z : ℂ) (t : ℝ), 1 - η < t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S₁) := by
  obtain ⟨-, -, -, hsub, -, h0, h1, -⟩ := hC
  obtain ⟨η, hη, hv⟩ := hv
  refine ⟨η, hη, fun z t ht hmem => ?_, fun z t ht ht' => ((hv z t).1 ht ht').trans (h0 z),
    fun z t ht ht' => ((hv z t).2 ht ht').trans (h1 z)⟩
  have h2 := mem_solidCylinder.1 (hsub hmem)
  rcases ht with ht | ht
  · linarith [h2.2.1]
  · linarith [h2.2.2]

/-- Two sets stacked along a common edge `S`: at a level close to the seam, where the lower set
`E` is the curtain over `S` up to its top level `1` and the upper set `D` is the curtain over
`S` from its bottom level `0`, the stack is the curtain over `S`.  Here `a` and `b` are the
levels of the point in `E` and in `D`. -/
theorem seam_iff {E D : Set (ℂ × ℝ)} {S : Set ℂ} {z : ℂ} {a b : ℝ}
    (hE : a ≤ 1 → ((z, a) ∈ E ↔ z ∈ S)) (hE' : 1 < a → (z, a) ∉ E)
    (hD : 0 ≤ b → ((z, b) ∈ D ↔ z ∈ S)) (hD' : b < 0 → (z, b) ∉ D) (hab : a ≤ 1 ∨ 0 ≤ b) :
    (z, a) ∈ E ∨ (z, b) ∈ D ↔ z ∈ S := by
  constructor
  · rintro (h | h)
    · rcases le_or_gt a 1 with c | c
      · exact (hE c).1 h
      · exact absurd h (hE' c)
    · rcases lt_or_ge b 0 with c | c
      · exact absurd h (hD' c)
      · exact (hD c).1 h
  · intro h
    rcases hab with c | c
    · exact Or.inl ((hE c).2 h)
    · exact Or.inr ((hD c).2 h)

/-- The curtain over the top edge of a cobordism, stacked on top of it, gives a surface which a
boundary-preserving isotopy carries to the cobordism. -/
theorem boundaryIsotopic_stack_curtain_left {B S₀ S₁ : Set ℂ} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B S₀ S₁ C) (hv : IsVertical C) :
    BoundaryIsotopic (stack (curtain S₁) C) C := by
  obtain ⟨η, hη, hout, hbot, htop⟩ := exists_levels hC hv
  have hCsub : C ⊆ solidCylinder := hC.2.2.2.1
  have hKsub : curtain S₁ ⊆ solidCylinder := curtain_subset hC.2.1.2.2.1
  set ε : ℝ := min η 1 / 4 with hεdef
  have hmin : 0 < min η 1 := lt_min hη one_pos
  have hε : 0 < ε := by positivity
  have hεη : 4 * ε ≤ η := by
    have := min_le_left η 1
    linarith
  have hε1 : 4 * ε ≤ 1 := by
    have := min_le_right η 1
    linarith
  obtain ⟨φ, hφ, hφ', h1, h2, h3⟩ := Reparam.exists_lower hε (by linarith)
  have hmono : Monotone φ := (strictMono_of_deriv_pos hφ').monotone
  have v0 : φ 0 = 0 := h1 0 (by linarith)
  have v1 : φ ε = ε / 2 := h2 ε le_rfl (by linarith)
  have v2 : φ (1 - ε) = (1 - ε) / 2 := h2 _ (by linarith) le_rfl
  have v3 : φ 1 = 1 := h3 1 (by linarith)
  refine (boundaryIsotopic_of_reparam hφ hφ' (δ := ε / 4) (by positivity) (fun t ht => ?_) hCsub
    (stack_subset hKsub hCsub) fun z t ht => ?_).symm hCsub
  · rcases ht with ht | ht
    · exact h1 t ht.le
    · exact h3 t (by linarith)
  · rw [mem_stack]
    rcases le_total t ε with z1 | z1
    · have b1 : 0 ≤ φ t := by
        have := hmono ht.1
        rwa [v0] at this
      have b2 : φ t ≤ ε / 2 := by
        have := hmono z1
        rwa [v1] at this
      have a1 := hbot z t ht.1 (by linarith)
      have a2 := hbot z (2 * φ t) (by linarith) (by linarith)
      have a3 : (z, 2 * φ t - 1) ∉ curtain S₁ := fun hh => by
        have := (mem_curtain.1 hh).2.1
        linarith
      tauto
    rcases le_total t (1 - ε) with z2 | z2
    · rw [h2 t z1 z2]
      have e : 2 * (t / 2) = t := by ring
      rw [e]
      have a3 : (z, t - 1) ∉ curtain S₁ := fun hh => by
        have := (mem_curtain.1 hh).2.1
        linarith
      tauto
    · have b1 : (1 - ε) / 2 ≤ φ t := by
        have := hmono z2
        rwa [v2] at this
      have b2 : φ t ≤ 1 := by
        have := hmono ht.2
        rwa [v3] at this
      have a1 := htop z t (by linarith) ht.2
      have a2 : (z, 2 * φ t) ∈ C ∨ (z, 2 * φ t - 1) ∈ curtain S₁ ↔ z ∈ S₁ :=
        seam_iff (fun c => htop z _ (by linarith) c) (fun c => hout z _ (Or.inr c))
          (fun c => ⟨fun hh => hh.1, fun hh => ⟨hh, c, by linarith⟩⟩)
          (fun c hh => by
            have := (mem_curtain.1 hh).2.1
            linarith)
          ((le_total (φ t) (1 / 2)).imp (fun c => by linarith) fun c => by linarith)
      exact a1.trans a2.symm

/-- A cobordism stacked on top of the curtain over its bottom edge gives a surface which a
boundary-preserving isotopy carries to the cobordism. -/
theorem boundaryIsotopic_stack_curtain_right {B S₀ S₁ : Set ℂ} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B S₀ S₁ C) (hv : IsVertical C) :
    BoundaryIsotopic (stack C (curtain S₀)) C := by
  obtain ⟨η, hη, hout, hbot, htop⟩ := exists_levels hC hv
  have hCsub : C ⊆ solidCylinder := hC.2.2.2.1
  have hKsub : curtain S₀ ⊆ solidCylinder := curtain_subset hC.1.2.2.1
  set ε : ℝ := min η 1 / 4 with hεdef
  have hmin : 0 < min η 1 := lt_min hη one_pos
  have hε : 0 < ε := by positivity
  have hεη : 4 * ε ≤ η := by
    have := min_le_left η 1
    linarith
  have hε1 : 4 * ε ≤ 1 := by
    have := min_le_right η 1
    linarith
  obtain ⟨φ, hφ, hφ', h1, h2, h3⟩ := Reparam.exists_upper hε (by linarith)
  have hmono : Monotone φ := (strictMono_of_deriv_pos hφ').monotone
  have v0 : φ 0 = 0 := h1 0 (by linarith)
  have v1 : φ ε = (ε + 1) / 2 := h2 ε le_rfl (by linarith)
  have v2 : φ (1 - ε) = (1 - ε + 1) / 2 := h2 _ (by linarith) le_rfl
  have v3 : φ 1 = 1 := h3 1 (by linarith)
  refine (boundaryIsotopic_of_reparam hφ hφ' (δ := ε / 4) (by positivity) (fun t ht => ?_) hCsub
    (stack_subset hCsub hKsub) fun z t ht => ?_).symm hCsub
  · rcases ht with ht | ht
    · exact h1 t (by linarith)
    · exact h3 t ht.le
  · rw [mem_stack]
    rcases le_total t ε with z1 | z1
    · have b1 : 0 ≤ φ t := by
        have := hmono ht.1
        rwa [v0] at this
      have b2 : φ t ≤ (ε + 1) / 2 := by
        have := hmono z1
        rwa [v1] at this
      have a1 := hbot z t ht.1 (by linarith)
      have a2 : (z, 2 * φ t) ∈ curtain S₀ ∨ (z, 2 * φ t - 1) ∈ C ↔ z ∈ S₀ :=
        seam_iff (fun c => ⟨fun hh => hh.1, fun hh => ⟨hh, by linarith, c⟩⟩)
          (fun c hh => by
            have := (mem_curtain.1 hh).2.2
            linarith)
          (fun c => hbot z _ c (by linarith)) (fun c => hout z _ (Or.inl c))
          ((le_total (φ t) (1 / 2)).imp (fun c => by linarith) fun c => by linarith)
      exact a1.trans a2.symm
    rcases le_total t (1 - ε) with z2 | z2
    · rw [h2 t z1 z2]
      have e : 2 * ((t + 1) / 2) - 1 = t := by ring
      rw [e]
      have a3 : (z, 2 * ((t + 1) / 2)) ∉ curtain S₀ := fun hh => by
        have := (mem_curtain.1 hh).2.2
        linarith
      tauto
    · have b1 : (1 - ε + 1) / 2 ≤ φ t := by
        have := hmono z2
        rwa [v2] at this
      have b2 : φ t ≤ 1 := by
        have := hmono ht.2
        rwa [v3] at this
      have a1 := htop z t (by linarith) ht.2
      have a2 := htop z (2 * φ t - 1) (by linarith) (by linarith)
      have a3 : (z, 2 * φ t) ∉ curtain S₀ := fun hh => by
        have := (mem_curtain.1 hh).2.2
        linarith
      tauto

/-- The levels of two triple stacks correspond under a reparametrisation `φ` of the interval
which rescales the three pieces of the first stack to the three pieces of the second one and is
increasing across the two seams: the point at the level `t` lies in the stack of the stack of
`C` on `D` on `E` exactly when the point at the level `φ t` lies in the stack of `C` on the
stack of `D` on `E`.  The three sets have no point above or below the cylinder, and near their
ends they are curtains over `S₁` (bottom of `C`, top of `D`), `S₂` (bottom of `D`, top of `E`),
`S₀` (top of `C`) and `S₃` (bottom of `E`). -/
theorem mem_stack_assoc_iff {S₀ S₁ S₂ S₃ : Set ℂ} {C D E : Set (ℂ × ℝ)} {η ε : ℝ} {φ : ℝ → ℝ}
    (hCout : ∀ (z : ℂ) (t : ℝ), t < 0 ∨ 1 < t → (z, t) ∉ C)
    (hCbot : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → t < η → ((z, t) ∈ C ↔ z ∈ S₁))
    (hCtop : ∀ (z : ℂ) (t : ℝ), 1 - η < t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S₀))
    (hDout : ∀ (z : ℂ) (t : ℝ), t < 0 ∨ 1 < t → (z, t) ∉ D)
    (hDbot : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → t < η → ((z, t) ∈ D ↔ z ∈ S₂))
    (hDtop : ∀ (z : ℂ) (t : ℝ), 1 - η < t → t ≤ 1 → ((z, t) ∈ D ↔ z ∈ S₁))
    (hEout : ∀ (z : ℂ) (t : ℝ), t < 0 ∨ 1 < t → (z, t) ∉ E)
    (hEbot : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → t < η → ((z, t) ∈ E ↔ z ∈ S₃))
    (hEtop : ∀ (z : ℂ) (t : ℝ), 1 - η < t → t ≤ 1 → ((z, t) ∈ E ↔ z ∈ S₂))
    (hε : 0 < ε) (hεη : 16 * ε ≤ η) (hε1 : 16 * ε ≤ 1) (hmono : Monotone φ) (v0 : φ 0 = 0)
    (h2 : ∀ t, ε ≤ t → t ≤ 1 / 2 - ε → φ t = t / 2)
    (h3 : ∀ t, 1 / 2 + ε ≤ t → t ≤ 3 / 4 - ε → φ t = t - 1 / 4)
    (h4 : ∀ t, 3 / 4 + ε ≤ t → t ≤ 1 - ε → φ t = 2 * t - 1) (v7 : φ 1 = 1) (z : ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (z, t) ∈ stack (stack C D) E ↔ (z, φ t) ∈ stack C (stack D E) := by
  show ((z, 2 * t) ∈ E ∨ (z, 2 * (2 * t - 1)) ∈ D ∨ (z, 2 * (2 * t - 1) - 1) ∈ C) ↔
    (((z, 2 * (2 * φ t)) ∈ E ∨ (z, 2 * (2 * φ t) - 1) ∈ D) ∨ (z, 2 * φ t - 1) ∈ C)
  obtain ⟨ht0, ht1⟩ := ht
  rcases le_total t ε with z1 | z1
  · have b1 : 0 ≤ φ t := v0 ▸ hmono ht0
    have b2 : φ t ≤ ε / 2 := h2 ε le_rfl (by linarith) ▸ hmono z1
    have a1 := hEbot z (2 * t) (by linarith) (by linarith)
    have a2 := hDout z (2 * (2 * t - 1)) (Or.inl (by linarith))
    have a3 := hCout z (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a4 := hEbot z (2 * (2 * φ t)) (by linarith) (by linarith)
    have a5 := hDout z (2 * (2 * φ t) - 1) (Or.inl (by linarith))
    have a6 := hCout z (2 * φ t - 1) (Or.inl (by linarith))
    simp only [a1, a2, a3, a4, a5, a6, or_false]
  rcases le_total t (1 / 2 - ε) with z2 | z2
  · rw [h2 t z1 z2]
    have e : 2 * (2 * (t / 2)) = 2 * t := by ring
    rw [e]
    have a2 := hDout z (2 * (2 * t - 1)) (Or.inl (by linarith))
    have a3 := hCout z (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a5 := hDout z (2 * t - 1) (Or.inl (by linarith))
    have a6 := hCout z (2 * (t / 2) - 1) (Or.inl (by linarith))
    simp only [a2, a3, a5, a6, or_false]
  rcases le_total t (1 / 2 + ε) with z3 | z3
  · have b1 : (1 / 2 - ε) / 2 ≤ φ t := h2 (1 / 2 - ε) (by linarith) le_rfl ▸ hmono z2
    have b2 : φ t ≤ 1 / 2 + ε - 1 / 4 := h3 (1 / 2 + ε) le_rfl (by linarith) ▸ hmono z3
    have a3 := hCout z (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a6 := hCout z (2 * φ t - 1) (Or.inl (by linarith))
    have L : (z, 2 * t) ∈ E ∨ (z, 2 * (2 * t - 1)) ∈ D ↔ z ∈ S₂ :=
      seam_iff (fun c => hEtop z _ (by linarith) c) (fun c => hEout z _ (Or.inr c))
        (fun c => hDbot z _ c (by linarith)) (fun c => hDout z _ (Or.inl c))
        ((le_total t (1 / 2)).imp (fun c => by linarith) fun c => by linarith)
    have R : (z, 2 * (2 * φ t)) ∈ E ∨ (z, 2 * (2 * φ t) - 1) ∈ D ↔ z ∈ S₂ :=
      seam_iff (fun c => hEtop z _ (by linarith) c) (fun c => hEout z _ (Or.inr c))
        (fun c => hDbot z _ c (by linarith)) (fun c => hDout z _ (Or.inl c))
        ((le_total (φ t) (1 / 4)).imp (fun c => by linarith) fun c => by linarith)
    simp only [a3, a6, or_false, L, R]
  rcases le_total t (3 / 4 - ε) with z4 | z4
  · rw [h3 t z3 z4]
    have e : 2 * (2 * (t - 1 / 4)) - 1 = 2 * (2 * t - 1) := by ring
    rw [e]
    have a1 := hEout z (2 * t) (Or.inr (by linarith))
    have a3 := hCout z (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a4 := hEout z (2 * (2 * (t - 1 / 4))) (Or.inr (by linarith))
    have a6 := hCout z (2 * (t - 1 / 4) - 1) (Or.inl (by linarith))
    simp only [a1, a3, a4, a6, or_false, false_or]
  rcases le_total t (3 / 4 + ε) with z5 | z5
  · have b1 : 3 / 4 - ε - 1 / 4 ≤ φ t := h3 (3 / 4 - ε) (by linarith) le_rfl ▸ hmono z4
    have b2 : φ t ≤ 2 * (3 / 4 + ε) - 1 := h4 (3 / 4 + ε) le_rfl (by linarith) ▸ hmono z5
    have a1 := hEout z (2 * t) (Or.inr (by linarith))
    have a4 := hEout z (2 * (2 * φ t)) (Or.inr (by linarith))
    have L : (z, 2 * (2 * t - 1)) ∈ D ∨ (z, 2 * (2 * t - 1) - 1) ∈ C ↔ z ∈ S₁ :=
      seam_iff (fun c => hDtop z _ (by linarith) c) (fun c => hDout z _ (Or.inr c))
        (fun c => hCbot z _ c (by linarith)) (fun c => hCout z _ (Or.inl c))
        ((le_total t (3 / 4)).imp (fun c => by linarith) fun c => by linarith)
    have R : (z, 2 * (2 * φ t) - 1) ∈ D ∨ (z, 2 * φ t - 1) ∈ C ↔ z ∈ S₁ :=
      seam_iff (fun c => hDtop z _ (by linarith) c) (fun c => hDout z _ (Or.inr c))
        (fun c => hCbot z _ c (by linarith)) (fun c => hCout z _ (Or.inl c))
        ((le_total (φ t) (1 / 2)).imp (fun c => by linarith) fun c => by linarith)
    simp only [a1, a4, false_or, L, R]
  rcases le_total t (1 - ε) with z6 | z6
  · rw [h4 t z5 z6]
    have a1 := hEout z (2 * t) (Or.inr (by linarith))
    have a2 := hDout z (2 * (2 * t - 1)) (Or.inr (by linarith))
    have a4 := hEout z (2 * (2 * (2 * t - 1))) (Or.inr (by linarith))
    have a5 := hDout z (2 * (2 * (2 * t - 1)) - 1) (Or.inr (by linarith))
    simp only [a1, a2, a4, a5, false_or]
  · have b1 : 2 * (1 - ε) - 1 ≤ φ t := h4 (1 - ε) (by linarith) le_rfl ▸ hmono z6
    have b2 : φ t ≤ 1 := v7 ▸ hmono ht1
    have a1 := hEout z (2 * t) (Or.inr (by linarith))
    have a2 := hDout z (2 * (2 * t - 1)) (Or.inr (by linarith))
    have a3 := hCtop z (2 * (2 * t - 1) - 1) (by linarith) (by linarith)
    have a4 := hEout z (2 * (2 * φ t)) (Or.inr (by linarith))
    have a5 := hDout z (2 * (2 * φ t) - 1) (Or.inr (by linarith))
    have a6 := hCtop z (2 * φ t - 1) (by linarith) (by linarith)
    simp only [a1, a2, a3, a4, a5, a6, false_or]

/-- Stacking is associative up to a boundary-preserving isotopy. -/
theorem boundaryIsotopic_stack_assoc {B S₀ S₁ S₂ S₃ : Set ℂ} {C D E : Set (ℂ × ℝ)}
    (hC : IsCobordism B S₁ S₀ C) (hCv : IsVertical C) (hD : IsCobordism B S₂ S₁ D)
    (hDv : IsVertical D) (hE : IsCobordism B S₃ S₂ E) (hEv : IsVertical E) :
    BoundaryIsotopic (stack (stack C D) E) (stack C (stack D E)) := by
  obtain ⟨ηC, hηC, hCout, hCbot, hCtop⟩ := exists_levels hC hCv
  obtain ⟨ηD, hηD, hDout, hDbot, hDtop⟩ := exists_levels hD hDv
  obtain ⟨ηE, hηE, hEout, hEbot, hEtop⟩ := exists_levels hE hEv
  have hCsub : C ⊆ solidCylinder := hC.2.2.2.1
  have hDsub : D ⊆ solidCylinder := hD.2.2.2.1
  have hEsub : E ⊆ solidCylinder := hE.2.2.2.1
  obtain ⟨η, hη, hηC', hηD', hηE', hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ηC ∧ η ≤ ηD ∧ η ≤ ηE ∧ η ≤ 1 :=
    ⟨min (min ηC ηD) (min ηE 1), lt_min (lt_min hηC hηD) (lt_min hηE one_pos),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hε : 0 < η / 16 := by positivity
  obtain ⟨φ, hφ, hφ', h1, h2, h3, h4, h5⟩ := Reparam.exists_assoc hε (by linarith)
  refine boundaryIsotopic_of_reparam hφ hφ' (δ := η / 16 / 4) (by positivity) (fun t ht => ?_)
    (stack_subset (stack_subset hCsub hDsub) hEsub)
    (stack_subset hCsub (stack_subset hDsub hEsub)) fun z t ht => ?_
  · rcases ht with ht | ht
    · exact h1 t ht.le
    · exact h5 t (by linarith)
  · exact mem_stack_assoc_iff hCout (fun z t h h' => hCbot z t h (by linarith))
      (fun z t h h' => hCtop z t (by linarith) h') hDout
      (fun z t h h' => hDbot z t h (by linarith)) (fun z t h h' => hDtop z t (by linarith) h')
      hEout (fun z t h h' => hEbot z t h (by linarith))
      (fun z t h h' => hEtop z t (by linarith) h') hε (by linarith) (by linarith)
      (strictMono_of_deriv_pos hφ').monotone (h1 0 (by linarith)) h2 h3 h4 (h5 1 (by linarith))
      z ht

/-! ### The category -/

/-- The relation of boundary-preserving isotopy on the cobordisms with top edge `S` and bottom
edge `S'` that are vertical near the two discs. -/
instance setoid (B S S' : Set ℂ) :
    Setoid {C : Set (ℂ × ℝ) // IsCobordism B S' S C ∧ IsVertical C} where
  r C C' := BoundaryIsotopic C.1 C'.1
  iseqv :=
    ⟨fun C => BoundaryIsotopic.refl C.1, fun {C _} h => h.symm C.2.1.2.2.2.1,
      fun h h' => h.trans h'⟩

/-- The smoothings with boundary `B`: the curves in the closed unit disc which are smoothings
with boundary `B`. -/
def Smoothing (B : Set ℂ) : Type :=
  {T : Set ℂ // IsSmoothing B T}

variable {B : Set ℂ}

/-- The curve of a smoothing with boundary `B` is a smoothing with boundary `B`. -/
theorem Smoothing.isSmoothing (S : Smoothing B) : IsSmoothing B S.1 :=
  S.2

/-- The morphisms from the smoothing `S` to the smoothing `S'`: the cobordisms with top edge
`S` and bottom edge `S'` that are vertical near the two discs, up to boundary-preserving
isotopy. -/
def Hom (S S' : Smoothing B) : Type :=
  Quotient (setoid B S.1 S'.1)

/-- The morphism from `S` to `S'` that the surface `C` is, up to isotopy. -/
def Hom.mk {S S' : Smoothing B} (C : Set (ℂ × ℝ)) (hC : IsCobordism B S'.1 S.1 C)
    (hv : IsVertical C) : Hom S S' :=
  Quotient.mk _ ⟨C, hC, hv⟩

/-- The identity of a smoothing: the vertical curtain over it. -/
def Hom.id (S : Smoothing B) : Hom S S :=
  Hom.mk (curtain S.1) (isCobordism_curtain S.isSmoothing) (isVertical_curtain S.1)

/-- The composite of a morphism from `S` to `S'` and a morphism from `S'` to `S''`: the first
cobordism is stacked on top of the second one. -/
def Hom.comp {S S' S'' : Smoothing B} (f : Hom S S') (g : Hom S' S'') : Hom S S'' :=
  Quotient.map₂
    (fun C D => ⟨stack C.1 D.1, isCobordism_stack C.2.1 C.2.2 D.2.1 D.2.2,
      isVertical_stack C.2.1.2.2.2.1 D.2.1.2.2.2.1 C.2.2 D.2.2⟩)
    (fun C _ h D _ h' => BoundaryIsotopic.stack C.2.1.2.2.2.1 D.2.1.2.2.2.1 h h') f g

/-- Smoothings with boundary `B` and cobordisms up to boundary-preserving isotopy form a
category: curtains are identities, and composition is stacking. -/
instance category (B : Set ℂ) : Category (Smoothing B) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by
    rintro S S' ⟨C⟩
    exact Quotient.sound (boundaryIsotopic_stack_curtain_left C.2.1 C.2.2)
  comp_id := by
    rintro S S' ⟨C⟩
    exact Quotient.sound (boundaryIsotopic_stack_curtain_right C.2.1 C.2.2)
  assoc := by
    rintro S₀ S₁ S₂ S₃ ⟨C⟩ ⟨D⟩ ⟨E⟩
    exact Quotient.sound (boundaryIsotopic_stack_assoc C.2.1 C.2.2 D.2.1 D.2.2 E.2.1 E.2.2)

end EmbeddedCob3

/-- The category **`Cob³(B)`** of Bar-Natan, for a finite set `B` of points of the unit circle.
Its objects are the smoothings with boundary `B`: the compact curves in the closed unit disc,
made of disjoint simple arcs and closed loops, which meet the circle exactly in `B`, at the end
points of the arcs.  A morphism from a smoothing `S` to a smoothing `S'` is a cobordism between
them: a compact smooth surface in the cylinder over the disc whose top edge is `S`, whose bottom
edge is `S'`, which meets the side wall exactly in the vertical segments over `B` and which is
vertical near the top and the bottom disc; two surfaces are the same morphism when an isotopy of
the cylinder that preserves its boundary carries one to the other.  The identity of `S` is the
vertical curtain over `S`, and the composite of `S → S' → S''` is the first cobordism stacked on
top of the second one, the vertical interval being rescaled.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.9
See more: bar-natan-tangles-cobordisms p.10
Convention: for `B = ∅` the curves lie in the closed unit disc of `ℂ`, off the circle, not in the plane; an isotopy is a smooth family of diffeomorphisms of the cylinder that are the identity near the two discs and move wall points vertically; if `B` is infinite or not on the circle there is no object. -/
def EmbeddedCob3 (B : Set ℂ) : CategoryTheory.Cat.{0, 0} :=
  CategoryTheory.Cat.of (EmbeddedCob3.Smoothing B)

namespace EmbeddedCob3

variable {B : Set ℂ}

/-- The object of `Cob³(B)` that the curve `T`, a smoothing with boundary `B`, is. -/
def of (T : Set ℂ) (h : CylinderCobordism.IsSmoothing B T) : EmbeddedCob3 B :=
  (⟨T, h⟩ : Smoothing B)

/-- The curve of an object of `Cob³(B)`. -/
def curve (S : EmbeddedCob3 B) : Set ℂ :=
  (S : Smoothing B).1

/-- The morphism of `Cob³(B)` from `S` to `S'` that the surface `C` is up to isotopy: `C` is a
cobordism with top edge the curve of `S` and bottom edge the curve of `S'`, vertical near the
two discs. -/
def homMk {S S' : EmbeddedCob3 B} (C : Set (ℂ × ℝ))
    (hC : CylinderCobordism.IsCobordism B (curve S') (curve S) C) (hv : IsVertical C) : S ⟶ S' :=
  Hom.mk C hC hv

end EmbeddedCob3

end BarNatan
