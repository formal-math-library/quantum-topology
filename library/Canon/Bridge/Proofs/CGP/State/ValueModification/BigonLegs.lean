/-
The ribbons and the squares of the bigon, listed by legs.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Legs
import Canon.Lemmas.CGP.Modification.Bigon

/-!
# The figure of the bigon, by legs

The ribbons of `RibbonDiagramB.bigon` are the six legs `y = 1 / 2 + s * bigonWidth t` of
`CGP.ModelBox`, and its squares are the two squares of the coupons.

## Main results

* `CGP.ModelBox.figure_bigon_fst_eq`: the ribbons.
* `CGP.ModelBox.figure_bigon_snd`: the squares.
* `CGP.ModelBox.figure_id_of_true`: a vertical ribbon is the leg with `s = 0` at all heights.
-/

universe v u

open Set CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

namespace CGP.ModelBox

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured points of a leg of the bigon on the side `s` at the heights of `J`. -/
def legRibbons (P : C) (s : ℝ) (J : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ t ∈ J, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ((1 / 2, 1 / 2 + s * bigonWidth t, t), x • ((0 : ℝ), s * bigonSlope t, (1 : ℝ)),
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), s * bigonSlope t, (1 : ℝ)), P)}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg of a coupon, retracted to one half of the cube, is a leg of the bigon. -/
private theorem image_legFigure (half top : Bool) (m : Block) (P : C) (s a : ℝ)
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, squeeze half (leg top (m.app (1 / 2, 1 / 2)).2 u) =
      (1 / 2, 1 / 2 + s * bigonWidth (a + u / 6), a + u / 6))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, squeezeL (deriv (leg top (m.app (1 / 2, 1 / 2)).2) u) =
      (1 / 6 : ℝ) • ((0 : ℝ), s * bigonSlope (a + u / 6), (1 : ℝ))) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (squeeze half z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
      (legFigure top m (P, true)).1 = legRibbons P s (Icc a (a + 1 / 6)) := by
  have he : squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    rw [squeezeL_apply, zero_div]
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, x, hx, b, hb, c, rfl⟩, rfl⟩
    refine ⟨a + u / 6, ⟨by linarith [hu.1], by linarith [hu.2]⟩, x / 6, by positivity, b, hb,
      c / 6, ?_⟩
    refine Prod.ext (hl u hu) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [outward, if_true, mul_one, map_smul, hd u hu, smul_smul]
      congr 1
      ring
    · simp only [map_add, map_smul, hd u hu, he, smul_smul]
      congr 2
      ring
  · rintro ⟨t, ht, x, hx, b, hb, c, rfl⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, t = a + u / 6 :=
      ⟨6 * (t - a), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    refine ⟨_, ⟨u, hu, 6 * x, by positivity, b, hb, 6 * c, rfl⟩, ?_⟩
    refine Prod.ext (hl u hu) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [outward, if_true, mul_one, map_smul, hd u hu, smul_smul]
      congr 1
      ring
    · simp only [map_add, map_smul, hd u hu, he, smul_smul]
      congr 2
      ring

/-- The derivative of the sideways progress of a leg. -/
private theorem squeezeL_deriv_leg (top : Bool) (y u : ℝ) :
    squeezeL (deriv (leg top y) u) = ((0 : ℝ), deriv (legStep top) u * (1 / 4 - y / 2),
      (1 / 6 : ℝ)) := by
  rw [deriv_leg, squeezeL_apply]
  norm_num

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- **The ribbons of the bigon are its six legs.** -/
theorem figure_bigon_fst_eq :
    (RibbonDiagramB.bigon f g).figure.1 = ⋃ i : Fin 6, legRibbons (![P, V, W, V, W, P] i)
      (legSide i) (Icc (legBase i / 2) (legBase i / 2 + 1 / 6)) := by
  rw [figure_bigon_fst, image_union, image_union, image_union, image_union,
    image_legFigure false false Block.one P 0 0 ?_ ?_,
    image_legFigure false true (Block.lHalf.comp Block.one) V (-1) (1 / 3) ?_ ?_,
    image_legFigure false true (Block.rHalf.comp Block.one) W 1 (1 / 3) ?_ ?_,
    image_legFigure true false (Block.lHalf.comp Block.one) V (-1) (1 / 2) ?_ ?_,
    image_legFigure true false (Block.rHalf.comp Block.one) W 1 (1 / 2) ?_ ?_,
    image_legFigure true true Block.one P 0 (5 / 6) ?_ ?_]
  · ext z
    simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, legBase, legSide,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
    tauto
  all_goals intro u hu
  all_goals simp only [one_app, lHalf_one_app, rHalf_one_app, squeezeL_deriv_leg,
    deriv_legStep_true, deriv_legStep_false, leg_apply, squeeze, level, Prod.smul_mk,
    smul_eq_mul, mul_zero, mul_one, zero_mul, zero_add, add_zero, if_true,
    Bool.false_eq_true, if_false, Prod.mk.injEq, true_and, and_true, legStep]
  all_goals first
    | (constructor <;> ring1)
    | ring1
    | (rw [bigonWidth_of_le (by linarith [hu.2]), show 6 * (1 / 3 + u / 6) - 2 = u by ring]
       constructor <;> ring1)
    | (rw [bigonWidth_of_ge (by linarith [hu.1]), show 6 * (1 / 2 + u / 6) - 3 = u by ring]
       constructor <;> ring1)
    | (rw [bigonSlope_of_le (by linarith [hu.2]), show 6 * (1 / 3 + u / 6) - 2 = u by ring]
       ring1)
    | (rw [bigonSlope_of_ge (by linarith [hu.1]), show 6 * (1 / 2 + u / 6) - 3 = u by ring]
       ring1)

/-- **The squares of the bigon are the squares of its two coupons.** -/
theorem figure_bigon_snd :
    (RibbonDiagramB.bigon f g).figure.2 =
      {(squeeze false ∘ unitSquare.domRestrict square,
        Arrow.mk ((rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
          (rowIso ((FreeMonoidalCategory.of (V, true)).tensor
            (FreeMonoidalCategory.of (W, true)))).inv)),
      (squeeze true ∘ unitSquare.domRestrict square,
        Arrow.mk ((rowIso ((FreeMonoidalCategory.of (V, true)).tensor
          (FreeMonoidalCategory.of (W, true)))).hom ≫ g ≫
            (rowIso (FreeMonoidalCategory.of (P, true))).inv))} := by
  show (Figure.map (squeeze false) _).2 ∪ (Figure.map (squeeze true) _).2 = _
  simp only [Figure.map, RibbonDiagramB.figure, Prod.snd_sup, Prod.snd_iSup, legFigure,
    iSup_eq_iUnion, sup_eq_union, iUnion_empty, empty_union, image_singleton, union_empty]
  rfl

/-- A vertical ribbon in the cube is the leg on the axis at all heights. -/
theorem figure_id_of_true (P : C) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure =
      (legRibbons P 0 (Icc 0 1), ∅) := by
  show (Boundary.point (1 / 2, 1 / 2) centre_mem_openSquare P true).cylinder = _
  simp [Boundary.cylinder, Boundary.point, legRibbons, outward]

end CGP.ModelBox

end
