/-
Coordinates on a lifted cusp component.
-/
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coordinates on a lifted cusp component

A lifted cusp component that is kept by a nontrivial deck transformation is a plane or a strip on
which what keeps it translates, in no single direction in a plane, and so that what translates
along one direction forms a cyclic group.  Lifted sets are read in these coordinates.

## Main definitions

* `Manifold3.Pattern.CuspPlane`: the coordinates.
* `Manifold3.Pattern.CuspPlane.pull`: a lifted set in coordinates.
* `Manifold3.Pattern.CuspPlane.push`: back again.
* `Manifold3.Pattern.CuspPlane.linear`: a linear change of coordinates on a plane.
-/

noncomputable section

open Set Topology Filter
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace W]

/-- Coordinates on the lifted component `Q` in which what keeps it translates; the edges of a strip
are what `Q` has over the sides `D`, and over `O`. -/
structure CuspPlane (p : W → X) (Q : Set W) (D O : Set X) where
  /-- The levels. -/
  levels : Set ℝ
  /-- A plane or a strip. -/
  levels_cases : levels = univ ∨ levels = Icc (-1) 1
  /-- The coordinates. -/
  chart : ↥((univ : Set ℝ) ×ˢ levels) ≃ₜ Q
  /-- The translation of an element that keeps the component. -/
  shift : MulAction.stabilizer (Canon.deckTransformations p) Q → ℝ × ℝ
  /-- It determines the element. -/
  shift_injective : Function.Injective shift
  /-- It is additive. -/
  shift_mul : ∀ a b, shift (a * b) = shift a + shift b
  /-- A strip moves along itself. -/
  shift_snd : levels ≠ univ → ∀ c, (shift c).2 = 0
  /-- The element is the translation. -/
  smul_chart : ∀ c, ∀ x y : ↥((univ : Set ℝ) ×ˢ levels), (y : ℝ × ℝ) = x + shift c →
    (chart y : W) = c.1 • (chart x : W)
  /-- A plane moves in two directions. -/
  exists_moved : levels = univ → ∀ f : ℝ × ℝ →ₗ[ℝ] ℝ, f ≠ 0 → ∃ c, f (shift c) ≠ 0
  /-- One direction gives a cyclic group. -/
  isCyclic_kept : ∀ f : ℝ × ℝ →ₗ[ℝ] ℝ, f ≠ 0 → ∀ H : Subgroup ↥(MulAction.stabilizer
    (Canon.deckTransformations p) Q), (∀ c ∈ H, f (shift c) = 0) → IsCyclic H
  /-- The edges lie over the sides, and nothing else does. -/
  mem_side : ∀ x, p (chart x) ∈ D ↔ x.1.2 ∈ frontier levels
  /-- They lie over `O`, and nothing else does. -/
  mem_outer : ∀ x, p (chart x) ∈ O ↔ x.1.2 ∈ frontier levels

namespace CuspPlane

variable {p : W → X} {Q : Set W} {D O : Set X} (χ : CuspPlane p Q D O)

/-- The plane or strip. -/
abbrev domain : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ χ.levels

/-- A lifted set in coordinates. -/
def pull (Z : Set W) : Set (ℝ × ℝ) :=
  {x | ∃ h : x ∈ (univ : Set ℝ) ×ˢ χ.levels, (χ.chart ⟨x, h⟩ : W) ∈ Z}

/-- A set of coordinates in the component. -/
def push (U : Set (ℝ × ℝ)) : Set W :=
  {w | ∃ x ∈ U, ∃ h : x ∈ (univ : Set ℝ) ×ˢ χ.levels, (χ.chart ⟨x, h⟩ : W) = w}

theorem ordConnected_levels : χ.levels.OrdConnected := by
  rcases χ.levels_cases with h | h <;> rw [h] <;> infer_instance

theorem isClosed_levels : IsClosed χ.levels := by
  rcases χ.levels_cases with h | h <;> rw [h]
  exacts [isClosed_univ, isClosed_Icc]

theorem isClosed_domain : IsClosed χ.domain := isClosed_univ.prod χ.isClosed_levels

theorem pull_subset (Z : Set W) : χ.pull Z ⊆ χ.domain := fun _ ⟨h, _⟩ => h

theorem pull_mono {Z Z' : Set W} (h : Z ⊆ Z') : χ.pull Z ⊆ χ.pull Z' :=
  fun _ ⟨hx, hZ⟩ => ⟨hx, h hZ⟩

theorem pull_inter (Z Z' : Set W) : χ.pull (Z ∩ Z') = χ.pull Z ∩ χ.pull Z' :=
  Set.ext fun _ => ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, h1⟩, ⟨h, h2⟩⟩, fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ => ⟨h, h1, h2⟩⟩

theorem pull_self : χ.pull Q = χ.domain :=
  Subset.antisymm (χ.pull_subset Q) fun _ h => ⟨h, Subtype.coe_prop _⟩

theorem pull_eq_image (Z : Set W) :
    χ.pull Z = Subtype.val '' ((fun x => (χ.chart x : W)) ⁻¹' Z) :=
  Set.ext fun _ => ⟨fun ⟨h, hZ⟩ => ⟨⟨_, h⟩, hZ, rfl⟩, fun ⟨⟨_, h⟩, hZ, he⟩ => he ▸ ⟨h, hZ⟩⟩

theorem isClosed_pull {Z : Set W} (hZ : IsClosed Z) : IsClosed (χ.pull Z) := by
  rw [χ.pull_eq_image]
  exact χ.isClosed_domain.isClosedEmbedding_subtypeVal.isClosedMap _
    (hZ.preimage (continuous_subtype_val.comp χ.chart.continuous))

theorem isPreconnected_pull {Z : Set W} (hZ : IsPreconnected (Q ∩ Z)) :
    IsPreconnected (χ.pull Z) := by
  rw [χ.pull_eq_image]
  refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
  show IsPreconnected (χ.chart ⁻¹' (Subtype.val ⁻¹' Z))
  rw [← χ.chart.image_symm]
  refine IsPreconnected.image ?_ _ χ.chart.symm.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact hZ

theorem isCompact_pull {Z : Set W} (hZ : IsCompact (Q ∩ Z)) : IsCompact (χ.pull Z) := by
  rw [χ.pull_eq_image]
  refine IsCompact.image ?_ continuous_subtype_val
  show IsCompact (χ.chart ⁻¹' (Subtype.val ⁻¹' Z))
  rw [← χ.chart.image_symm]
  refine IsCompact.image ?_ χ.chart.symm.continuous
  rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
  exact hZ

theorem mem_push {U : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ U)
    (h : x ∈ (univ : Set ℝ) ×ˢ χ.levels) : (χ.chart ⟨x, h⟩ : W) ∈ χ.push U := ⟨x, hx, h, rfl⟩

theorem push_eq_image (U : Set (ℝ × ℝ)) :
    χ.push U = (fun x => (χ.chart x : W)) '' (Subtype.val ⁻¹' U) :=
  Set.ext fun _ => ⟨fun ⟨x, hx, h, he⟩ => ⟨⟨x, h⟩, hx, he⟩, fun ⟨⟨x, h⟩, hx, he⟩ => ⟨x, hx, h, he⟩⟩

theorem isPreconnected_push {U : Set (ℝ × ℝ)} (hU : IsPreconnected U) (hd : U ⊆ χ.domain) :
    IsPreconnected (χ.push U) := by
  rw [χ.push_eq_image]
  refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp χ.chart.continuous).continuousOn
  rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hd]

theorem disjoint_push {U : Set (ℝ × ℝ)} {Z : Set W} (h : Disjoint U (χ.pull Z)) :
    Disjoint (χ.push U) Z :=
  disjoint_left.2 fun _ ⟨_, hx, hd, he⟩ hZ =>
    disjoint_left.1 h hx ⟨hd, show (χ.chart ⟨_, hd⟩ : W) ∈ Z from he ▸ hZ⟩

theorem exists_eq {w : W} (hw : w ∈ Q) :
    ∃ x : ↥((univ : Set ℝ) ×ˢ χ.levels), (χ.chart x : W) = w :=
  ⟨χ.chart.symm ⟨w, hw⟩, congrArg Subtype.val (χ.chart.apply_symm_apply _)⟩

theorem mem_closure_pull {Z : Set W} {x : ↥((univ : Set ℝ) ×ˢ χ.levels)}
    (hx : (χ.chart x : W) ∈ closure (Q ∩ Z)) : (x : ℝ × ℝ) ∈ closure (χ.pull Z) := by
  have h : χ.chart x ∈ closure (Subtype.val ⁻¹' Z : Set Q) := by
    rw [closure_subtype, Subtype.image_preimage_coe]
    exact hx
  have h' := χ.chart.symm.continuous.continuousAt.continuousWithinAt.mem_closure_image h
  rw [χ.chart.symm_apply_apply, χ.chart.image_symm] at h'
  rw [χ.pull_eq_image]
  exact image_closure_subset_closure_image continuous_subtype_val ⟨x, h', rfl⟩

theorem shift_one : χ.shift 1 = 0 := by
  have h := χ.shift_mul 1 1
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem shift_inv (c) : χ.shift c⁻¹ = -χ.shift c := by
  have h := χ.shift_mul c⁻¹ c
  rw [inv_mul_cancel, χ.shift_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem shift_zpow (c) (n : ℤ) : χ.shift (c ^ n) = n • χ.shift c := by
  let f : MulAction.stabilizer (Canon.deckTransformations p) Q →* Multiplicative (ℝ × ℝ) :=
    MonoidHom.mk' (fun c => Multiplicative.ofAdd (χ.shift c)) fun a b =>
      congrArg Multiplicative.ofAdd (χ.shift_mul a b)
  exact congrArg Multiplicative.toAdd (map_zpow f c n)

theorem shift_ne_zero {c} (hc : c ≠ 1) : χ.shift c ≠ 0 :=
  fun h => hc (χ.shift_injective (h.trans χ.shift_one.symm))

theorem add_shift_mem {x : ℝ × ℝ} (hx : x ∈ χ.domain) (c) : x + χ.shift c ∈ χ.domain := by
  refine ⟨mem_univ _, ?_⟩
  rcases χ.levels_cases with h | h
  · rw [h]; exact mem_univ _
  · have hne : χ.levels ≠ univ := fun e => by
      have : (2 : ℝ) ∈ χ.levels := e ▸ mem_univ _
      rw [h] at this
      linarith [this.2]
    show (x + χ.shift c).2 ∈ χ.levels
    rw [Prod.snd_add, χ.shift_snd hne c, add_zero]
    exact hx.2

theorem add_shift_mem_pull {Z : Set W} {x : ℝ × ℝ} (hx : x ∈ χ.pull Z) (c) :
    x + χ.shift c ∈ χ.pull (c.1 • Z) := by
  obtain ⟨hd, hZ⟩ := hx
  refine ⟨χ.add_shift_mem hd c, ?_⟩
  rw [χ.smul_chart c ⟨x, hd⟩ ⟨_, χ.add_shift_mem hd c⟩ rfl]
  exact smul_mem_smul_set hZ

/-- Translation by a shift moves a pulled set with its element. -/
theorem image_add_shift (Z : Set W) (c) :
    (fun x => x + χ.shift c) '' χ.pull Z = χ.pull (c.1 • Z) := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => χ.add_shift_mem_pull hx c) fun x hx => ?_
  refine ⟨x + χ.shift c⁻¹, ?_, by simp [χ.shift_inv]⟩
  have h := χ.add_shift_mem_pull hx c⁻¹
  rwa [smul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul] at h

/-- A linear change of coordinates on a plane. -/
def linear (h : χ.levels = univ) (M : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : CuspPlane p Q D O where
  levels := univ
  levels_cases := .inl rfl
  chart :=
    (Homeomorph.subtype M.toHomeomorph fun x => by simp [h]).trans χ.chart
  shift c := M.symm (χ.shift c)
  shift_injective := M.symm.injective.comp χ.shift_injective
  shift_mul a b := by rw [χ.shift_mul, map_add]
  shift_snd hne := absurd rfl hne
  smul_chart c x y hy := χ.smul_chart c _ _ <| by
    show M (y : ℝ × ℝ) = M x + χ.shift c
    rw [hy, map_add, M.apply_symm_apply]
  exists_moved _ f hf := by
    obtain ⟨c, hc⟩ := χ.exists_moved h (f ∘ₗ (M.symm : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) fun e => hf <|
      LinearMap.ext fun x => by simpa using LinearMap.congr_fun e (M x)
    exact ⟨c, hc⟩
  isCyclic_kept f hf H hH := χ.isCyclic_kept (f ∘ₗ (M.symm : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (fun e => hf <| LinearMap.ext fun x => by simpa using LinearMap.congr_fun e (M x)) H hH
  mem_side x := by
    refine (χ.mem_side _).trans ?_
    simp [h]
  mem_outer x := by
    refine (χ.mem_outer _).trans ?_
    simp [h]

theorem pull_linear (h : χ.levels = univ) (M : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (Z : Set W) :
    (χ.linear h M).pull Z = M.symm '' χ.pull Z := by
  ext x
  constructor
  · rintro ⟨hx, hZ⟩
    exact ⟨M x, ⟨by simp [h], hZ⟩, M.symm_apply_apply x⟩
  · rintro ⟨y, ⟨hy, hZ⟩, rfl⟩
    refine ⟨by simp [linear], ?_⟩
    show (χ.chart ⟨M (M.symm y), _⟩ : W) ∈ Z
    simpa only [M.apply_symm_apply] using hZ

end CuspPlane

end Manifold3.Pattern

end
