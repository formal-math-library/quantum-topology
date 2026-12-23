/-
Tests of shaded planar tangles.
-/
import Canon.Lemmas.Planar.MultiplicationExchange
import Canon.Lemmas.Planar.MultiplicationReflections
import Canon.Lemmas.Planar.VoidDiagram
import Canon.Lemmas.FurtherNotions.ShadedTangle.Picture
import Canon.FurtherNotions.Agreement.ShadedTangle

/-!
# Tests of shaded planar tangles

* The multiplication tangle with distinguished intervals on either side of its strings: all signs
  occur, independently for the three discs, and diffeomorphisms keep them.
* The shading alternates. Reversing it changes the signs of all discs.
* The tangles of Jones's planar operad are the shaded planar tangles in which the discs with marked
  points have the sign `+`, and they have the same diffeomorphisms.
* The pictures in standard form up to planar isotopy are the shaded planar tangles up to
  diffeomorphism.
-/

noncomputable section

namespace FurtherNotions.ShadedTangle.Sanity

open Set Metric PlanarCurve PlanarAlgebra.MulPicture ShadedPlanar
open PlanarAlgebra hiding Colour

/-! ### Distinguished intervals in regions of either shading -/

/-- The multiplication tangle, shaded on the right: two internal discs on the imaginary axis and
three strings along it. The distinguished interval of the disc `i` is the right half of its boundary
circle when `σ i` is true, and the left half otherwise. -/
def mul (σ : Fin 3 → Bool) : ShadedTangle where
  diagram := mulDiagram
  shaded := mulSide 1
  shaded_sub := mulTangle.black_sub
  shaded_union := mulTangle.black_union
  alternate := mulTangle.alternate
  interval i := halfCircle (σ i) i
  interval_spec i := exists_halfCircle_eq (σ i) i

/-- A disc has the sign `-` when its distinguished interval lies at the shaded side, whatever the
signs of the other discs are. -/
theorem colour_mul (σ : Fin 3 → Bool) (i : Fin 3) : (mul σ).colour i = (σ i, 1) :=
  Prod.ext (Bool.eq_iff_iff.2 <| ((mul σ).colour_fst_eq_true_iff i).trans <|
    halfCircle_subset_closure_iff (σ i) i) rfl

/-- The region at a distinguished interval may be shaded. -/
theorem exists_one_mem_interval :
    ∃ T : ShadedTangle, T.diagram = mulDiagram ∧ T.shaded = mulSide 1 ∧ 1 ∈ T.interval 0 :=
  ⟨mul fun _ => true, rfl, rfl, ⟨1, by simp, rfl⟩, by simp⟩

/-- The distinguished intervals are part of the tangle. -/
theorem diffeomorphic_mul_iff (σ τ : Fin 3 → Bool) : (mul σ).Diffeomorphic (mul τ) ↔ σ = τ := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ .refl _⟩
  have h1 := h.colour_eq (i := i) (j := i) rfl
  rw [colour_mul, colour_mul] at h1
  exact congrArg Prod.fst h1

/-- The distinguished interval of a disc is a part of its boundary circle which is determined by any
of its points. -/
theorem interval_eq_of_mem (T : ShadedTangle) (i : Fin (T.diagram.n + 1)) :
    (T.interval i).Nonempty ∧ ∀ z ∈ T.interval i, T.interval i =
      connectedComponentIn (T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i)) z := by
  obtain ⟨w, hw, h⟩ := T.interval_spec i
  exact ⟨⟨w, h ▸ mem_connectedComponentIn hw⟩, fun z hz => (interval_eq hz).2⟩

/-! ### The shading -/

/-- Regions on the two sides of a string have different shadings: the left and the right side of the
multiplication tangle are not both unshaded. -/
theorem not_exists_shaded_eq_empty :
    ¬ ∃ T : ShadedTangle, T.diagram = mulDiagram ∧ T.shaded = ∅ := by
  rintro ⟨⟨D, s, -, -, h, -, -⟩, rfl, rfl⟩
  have hx : xy (1 / 2) 0 ∈ mulSide 1 := ray_subset_mulSide ⟨1 / 2, by norm_num, rfl⟩
  have hy := xy_mem_mulSide_neg_one
  have h1 : (0 : ℂ) ∈ closure (mulSide 1) := by
    refine closure_mono ray_subset_mulSide (image_closure_subset_closure_image
      (continuous_xy continuous_id continuous_const) ⟨0, ?_, by simp [xy]⟩)
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  have h2 : (0 : ℂ) ∈ closure (mulSide (-1)) := by
    rw [mulSide_neg_one]
    exact image_closure_subset_closure_image Complex.continuous_conj.neg ⟨0, h1, by simp⟩
  have h3 := h _ (mulDiagram_complement_eq.ge (Or.inl hx)) _
    (mulDiagram_complement_eq.ge (Or.inr hy))
  rw [component_mulSide_one hx, component_mulSide_neg_one hy] at h3
  exact (h3 (fun e => notMem_mulSide_one hy (e ▸ hy)) ⟨0, h1, h2⟩).2 (notMem_empty _)

/-- A region is shaded as a whole: the unit disc without strings and internal discs has two
shadings. -/
theorem shaded_of_voidDiagram (T : ShadedTangle) (hT : T.diagram = voidDiagram) :
    T.shaded = ∅ ∨ T.shaded = ball 0 1 := by
  refine T.shaded.eq_empty_or_nonempty.imp_right fun ⟨x, hx⟩ => ?_
  have h1 : T.diagram.complement = ball 0 1 := hT ▸ voidDiagram_complement
  have h2 := T.shaded_union x hx
  rw [h1, (convex_ball _ _).isPreconnected.connectedComponentIn (h1 ▸ T.shaded_sub hx)] at h2
  exact (h1 ▸ T.shaded_sub).antisymm h2

/-- A tangle with the opposite shading. -/
def reverse (T : ShadedTangle) : ShadedTangle where
  diagram := T.diagram
  shaded := T.diagram.complement \ T.shaded
  shaded_sub := sdiff_subset
  shaded_union x hx := fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hs => hx.2 <|
    T.shaded_union y hs (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hx.1)⟩
  alternate x hx y hy hne hcl := by
    have h := T.alternate x hx y hy hne hcl
    simp only [mem_sdiff, hx, hy, true_and]
    tauto
  interval := T.interval
  interval_spec := T.interval_spec

/-- The opposite shading changes the signs of all discs. -/
theorem colour_reverse (T : ShadedTangle) (i : Fin (T.diagram.n + 1)) :
    (reverse T).colour i = (!(T.colour i).1, (T.colour i).2) := by
  refine Prod.ext (Bool.eq_iff_iff.2 (((reverse T).colour_fst_eq_true_iff i).trans ?_)) rfl
  exact (T.colour_fst_eq_false_iff i).symm.trans (by simp)

/-- No tangle is diffeomorphic to the one with the opposite shading. -/
theorem not_diffeomorphic_reverse (T : ShadedTangle) : ¬ T.Diffeomorphic (reverse T) := fun h => by
  have h1 := (h.colour_eq (i := 0) (j := 0) rfl).trans (colour_reverse T 0)
  exact (Bool.eq_not_self _).1 (congrArg Prod.fst h1)

/-! ### Diffeomorphisms -/

/-- Diffeomorphy is an equivalence relation. -/
theorem equivalence_diffeomorphic : Equivalence Diffeomorphic :=
  ⟨.refl, .symm, .trans⟩

/-- The multiplication tangle with its internal discs exchanged, which is the mirror image of the
multiplication tangle under the reflection in the real axis. -/
def mulSwap : ShadedTangle where
  diagram := mulTangleSwap.diagram
  shaded := mulTangleSwap.black
  shaded_sub := mulTangleSwap.black_sub
  shaded_union := mulTangleSwap.black_union
  alternate := mulTangleSwap.alternate
  interval := mulTangleSwap.star
  interval_spec i := (mulTangleSwap.star_spec i one_ne_zero).1

/-- The diffeomorphisms preserve the orientation and the numbers of the discs: the multiplication
tangle is not diffeomorphic to its mirror image. -/
theorem not_diffeomorphic_mulSwap : ¬ (mul fun _ => false).Diffeomorphic mulSwap := by
  rintro ⟨φ, hφ, -, hd, hs, hb⟩
  have h1 := (hd 1 1 rfl).1
  have h2 := (hd 2 2 rfl).1
  have e1 : mulDiagram.disc 1 = closedBall (axisPt (1 / 2)) (1 / 4) :=
    mulChart_image_closedBall_succ 0
  have e2 : mulDiagram.disc 2 = closedBall (axisPt (-1 / 2)) (1 / 4) :=
    mulChart_image_closedBall_succ 1
  exact not_exchange hφ hs.subset hb.subset (e1 ▸ e2 ▸ h1.subset) (e1 ▸ e2 ▸ h2.subset)

/-- The tangles of Jones's planar operad are the shaded planar tangles in which the discs with
marked points have the sign `+`, and they are compared in the same way. -/
theorem ofPlanarTangle_spec : (∀ T, (∃ P, ofPlanarTangle P = T) ↔
      ∀ i, T.diagram.colour i ≠ 0 → (T.colour i).1 = false) ∧
    ∀ P Q, (ofPlanarTangle P).Diffeomorphic (ofPlanarTangle Q) ↔ P.Equiv Q :=
  ⟨fun _ => exists_ofPlanarTangle_eq_iff, fun _ _ => ofPlanarTangle_diffeomorphic_iff⟩

/-- The shaded planar tangles up to diffeomorphism are the pictures in standard form up to planar
isotopy. -/
theorem exists_picture {ι : Type} (R : ShadedTangle) (e : ι ≃ Fin R.diagram.n) :
    ∃ T : Picture (fun i => R.colour (e i).succ) (R.colour 0),
      ∀ T', R.IsTangleOf T' e ↔ Isotopic T T' :=
  R.exists_picture_forall_iff e

end FurtherNotions.ShadedTangle.Sanity

end
