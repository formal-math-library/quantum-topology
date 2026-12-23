/-
The curves of the torus without `n` open discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Surface

/-!
# The curves of the torus without discs

The torus without the `n` open discs carries upright annuli, along which the second coordinate runs
around the circle, and level annuli, along which the first coordinate does.  An upright annulus and
a level annulus cross once.  The plane with `n` holes is an open part of the surface.

## Main definitions

* `ComplementaryLemmas.TorusFrame.upright`, `ComplementaryLemmas.TorusFrame.level`: the annuli.
* `ComplementaryLemmas.TorusFrame.holeChart`: the plane with `n` holes in the surface.

## Main results

* `ComplementaryLemmas.TorusFrame.positive_holeChart`, `ComplementaryLemmas.TorusFrame.exists_closedHoleChart`:
  the plane with `n` holes is a positive chart, which extends to the boundary circles.
* `ComplementaryLemmas.TorusFrame.positive_upright`, `ComplementaryLemmas.TorusFrame.positive_level`
* `ComplementaryLemmas.TorusFrame.cross_upright_level`
-/

open Set Topology TorusWinding unitInterval
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

universe v

variable {n : ℕ} {C : Type v} (label : Fin n → C)

/-- The plane without `n` closed discs. -/
abbrev openPlane (n : ℕ) : Set ℂ := {z | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖}

/-- The plane without `n` open discs. -/
abbrev closedPlane (n : ℕ) : Set ℂ := {z | ∀ k : Fin n, (1 / 4 : ℝ) ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖}

/-- The plane without `n` closed discs as a part of the torus without `n` open discs. -/
def holeChart (z : openPlane n) : surface label :=
  ⟨plane z, plane_mem_compl_iff.2 fun k => (z.2 k).le⟩

/-- The plane without `n` open discs as a part of the torus without `n` open discs. -/
def closedHoleChart (z : closedPlane n) : surface label := ⟨plane z, plane_mem_compl_iff.2 z.2⟩

/-- The plane without `n` closed discs is an open part of the surface. -/
theorem isOpenEmbedding_holeChart : IsOpenEmbedding (holeChart label) := by
  refine isOpenEmbedding_of_val (isOpenEmbedding_plane.comp (IsOpen.isOpenEmbedding_subtypeVal ?_))
  rw [openPlane, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)

/-- The chart of the plane with `n` holes carries the square of side `1/8` to a positive square. -/
theorem positive_holeChart : ∃ h : IsOpenEmbedding (holeChart label), ∀ φ : C(I × I, openPlane n),
    (∀ p, (φ p : ℂ) = (⟨fun p => ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) / 8, by fun_prop⟩ :
      C(I × I, ℂ)) p) →
      (⟨holeChart label, h.continuous⟩ : C(openPlane n, surface label)).comp φ ∈
        (surface label).orientation.discs := by
  refine ⟨isOpenEmbedding_holeChart label, fun φ hφ => ?_⟩
  have hmono : StrictMono fun s : I => squeeze (s / 8) := fun a b h =>
    strictMono_squeeze (div_lt_div_of_pos_right h (by norm_num))
  have hcont : Continuous fun s : I => squeeze (s / 8) := continuous_squeeze.comp (by fun_prop)
  have hlt : squeeze ((1 : I) / 8) - squeeze ((0 : I) / 8) < 1 := by
    linarith [(squeeze_mem ((1 : I) / 8)).2, (squeeze_mem ((0 : I) / 8)).1]
  refine grid_mem hcont hcont hmono hmono hlt hlt fun p => ?_
  show plane (φ p) = _
  rw [hφ, plane]
  simp

/-- The chart of the plane with `n` holes extends to the boundary circles, carries the circle `k` of
the plane onto the boundary circle `k`, and its leftmost point to the distinguished point. -/
theorem exists_closedHoleChart : ∃ Ψ' : closedPlane n → surface label, IsEmbedding Ψ' ∧
    (∀ (z : closedPlane n) (w : openPlane n), (z : ℂ) = w → Ψ' z = holeChart label w) ∧
    ∀ k : Fin n, Ψ' '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4} =
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {circles n k}) ∧
      ∀ z : closedPlane n, (z : ℂ) = (k : ℕ) + 1 - 1 / 4 →
        Ψ' z = (surface label).point (circles n k) := by
  refine ⟨closedHoleChart label, ?_, fun z w h => Subtype.ext (congrArg plane h), fun k =>
    ⟨?_, fun z hz => ?_⟩⟩
  · exact IsEmbedding.of_comp ((isOpenEmbedding_plane.continuous.comp
      continuous_subtype_val).subtype_mk _) continuous_subtype_val
      (isOpenEmbedding_plane.isEmbedding.comp IsEmbedding.subtypeVal)
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4 := hz
      have h1 : ‖4 * ((z : ℂ) - ((k : ℕ) + 1 : ℂ))‖ = 1 := by
        rw [norm_mul, hz']
        norm_num
      let w : Circle :=
        ⟨4 * ((z : ℂ) - ((k : ℕ) + 1 : ℂ)), by simpa [Submonoid.unitSphere] using h1⟩
      refine ⟨rim k w, mk_eq_circles k w, Subtype.ext ?_⟩
      show plane ((k : ℕ) + 1 + 1 / 4 * (4 * (z - ((k : ℕ) + 1 : ℂ)))) = plane z
      congr 1
      ring
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨l, w, rfl⟩ := exists_rim q
      have hlk : l = k := (circles n).injective ((mk_eq_circles l w).symm.trans hq)
      subst hlk
      exact ⟨⟨(l : ℕ) + 1 + 1 / 4 * w, plane_mem_compl_iff.1 (rim l w).1.2⟩, norm_rim l w, rfl⟩
  · show closedHoleChart label z = ((marked ((circles n).symm (circles n k)) : _) : Holed n)
    rw [(circles n).symm_apply_apply]
    exact Subtype.ext ((congrArg plane hz).trans (coe_marked k).symm)

/-- The upright annulus whose points have the first coordinates `u r`. -/
def upright (u : ℝ → ℝ) (hu : ∀ r y, ((u r : UnitAddCircle), y) ∈ (holes n)ᶜ)
    (q : UnitAddCircle × ℝ) : surface label :=
  ⟨((u q.2 : UnitAddCircle), q.1), hu _ _⟩

/-- The level annulus whose points have the second coordinates `w r`; the first coordinate runs
backwards, from the point `a`. -/
def level (a : ℝ) (w : ℝ → ℝ) (hw : ∀ r x, (x, (w r : UnitAddCircle)) ∈ (holes n)ᶜ)
    (q : UnitAddCircle × ℝ) : surface label :=
  ⟨((a : UnitAddCircle) - q.1, (w q.2 : UnitAddCircle)), hw _ _⟩

/-- The square of the model annulus that a positive annulus carries to a positive square. -/
def modelSquare : C(I × I, UnitAddCircle × ℝ) :=
  ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩

section Annuli

variable {u w : ℝ → ℝ} (hu : ∀ r y, ((u r : UnitAddCircle), y) ∈ (holes n)ᶜ)
  (hw : ∀ r x, (x, (w r : UnitAddCircle)) ∈ (holes n)ᶜ)

/-- An upright annulus with increasing first coordinates is positive. -/
theorem positive_upright (he : IsOpenEmbedding u) (hm : StrictMono u) (h1 : ∀ x y, u x - u y < 1) :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => upright label u hu z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs := by
  refine ⟨isOpenEmbedding_of_val ?_, fun φ hφ => ?_⟩
  · exact ((isOpenEmbedding_coe he h1).prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodComm _ _).isOpenEmbedding.comp (Homeomorph.Set.univ _).isOpenEmbedding)
  · refine grid_mem (f := fun s => u s) (g := fun s => (s : ℝ) / 2)
      (he.continuous.comp continuous_subtype_val) (by fun_prop) (fun a b h => hm h)
      (fun a b h => div_lt_div_of_pos_right h (by norm_num)) (h1 _ _) (by norm_num) fun p => ?_
    show ((u (φ p : UnitAddCircle × ℝ).2 : UnitAddCircle), (φ p : UnitAddCircle × ℝ).1) = _
    rw [hφ]
    rfl

/-- A level annulus with increasing second coordinates is an open part of the surface. -/
theorem isOpenEmbedding_level (a : ℝ) (he : IsOpenEmbedding w) (h1 : ∀ x y, w x - w y < 1) :
    IsOpenEmbedding (level label a w hw) :=
  isOpenEmbedding_of_val ((Homeomorph.subLeft (a : UnitAddCircle)).isOpenEmbedding.prodMap
    (isOpenEmbedding_coe he h1))

/-- A level annulus with increasing second coordinates carries the model square to a positive
square. -/
theorem level_comp_mem (a : ℝ) (he : IsOpenEmbedding w) (hm : StrictMono w)
    (h1 : ∀ x y, w x - w y < 1) {φ : C(I × I, Holed n)}
    (hφ : ∀ p, φ p = level label a w hw (modelSquare p)) : incl.comp φ ∈ posSquares := by
  have hcont : Continuous fun s : I => w s := he.continuous.comp continuous_subtype_val
  let ψ : C(I × I, T2) :=
    ⟨fun p => ((w p.1 : UnitAddCircle), (((p.2 : ℝ) / 2 - a : ℝ) : UnitAddCircle)),
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (hcont.comp continuous_fst)).prodMk (by fun_prop)⟩
  have hψ : ψ ∈ posSquares := grid_mem (f := fun s => w s) (g := fun s => (s : ℝ) / 2 - a)
    hcont (by fun_prop) (fun b c h => hm h) (fun b c h => sub_lt_sub_right
      (div_lt_div_of_pos_right (show (b : ℝ) < c from h) (by norm_num)) _) (h1 _ _)
    (by norm_num) fun _ => rfl
  refine turned_mem hψ fun p => ?_
  show (φ p).1 = _
  rw [hφ]
  refine Prod.ext ?_ rfl
  show (a : UnitAddCircle) - (((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle) =
    -(((p.2 : ℝ) / 2 - a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_sub, neg_sub]

/-- A level annulus with increasing second coordinates is positive. -/
theorem positive_level (a : ℝ) (he : IsOpenEmbedding w) (hm : StrictMono w)
    (h1 : ∀ x y, w x - w y < 1) :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => level label a w hw z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs :=
  ⟨(isOpenEmbedding_level label hw a he h1).comp (Homeomorph.Set.univ _).isOpenEmbedding,
    fun _ hφ => level_comp_mem label hw a he hm h1 fun p => congrArg (level label a w hw) (hφ p)⟩

/-- An upright annulus and a level annulus around the circle of height `0` cross once: a positive
square has its midlines on the two cores, which meet only in its centre. -/
theorem cross_upright_level (a : ℝ) (hw0 : w (1 / 2) = 0) :
    ∃ φ ∈ (surface label).orientation.discs,
      (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ upright label u hu '' univ ×ˢ {1 / 2}) ∧
      (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ level label a w hw '' univ ×ˢ {1 / 2}) ∧
      upright label u hu '' univ ×ˢ {1 / 2} ∩ level label a w hw '' univ ×ˢ {1 / 2} ⊆
        φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2} := by
  refine ⟨cross (u (1 / 2)), cross_mem _, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · refine ⟨((((p.2 : ℝ) - 1 / 2) / 8 : ℝ), 1 / 2), ⟨mem_univ _, rfl⟩,
      Subtype.ext (Prod.ext ?_ rfl)⟩
    show ((u (1 / 2) : ℝ) : UnitAddCircle) =
      ((u (1 / 2) + ((p.1 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle)
    rw [hp]
    norm_num
  · refine ⟨((a : UnitAddCircle) - ((u (1 / 2) + ((p.1 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle),
      1 / 2), ⟨mem_univ _, rfl⟩, Subtype.ext (Prod.ext (sub_sub_cancel _ _) ?_)⟩
    show ((w (1 / 2) : ℝ) : UnitAddCircle) = ((((p.2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle)
    rw [hp, hw0]
    norm_num
  · rintro _ ⟨⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩, ⟨⟨s', r'⟩, ⟨-, hr'⟩, h⟩⟩
    have hr1 : r = 1 / 2 := hr
    have hr1' : r' = 1 / 2 := hr'
    subst hr1 hr1'
    have h2 : ((w (1 / 2) : ℝ) : UnitAddCircle) = s := congrArg (fun q : Holed n => q.1.2) h
    have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    refine ⟨(⟨1 / 2, hhalf⟩, ⟨1 / 2, hhalf⟩), ⟨rfl, rfl⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show ((u (1 / 2) + ((1 / 2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle) =
        ((u (1 / 2) : ℝ) : UnitAddCircle)
      norm_num
    · show ((((1 / 2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle) = s
      rw [← h2, hw0]
      norm_num

end Annuli

end ComplementaryLemmas.TorusFrame
