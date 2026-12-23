/-
An expression for the coupon under straight ribbons of which some adjacent ones turn once.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnExpression
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# The column with a turn

Over a coupon without source the ribbons of the middle part of a row `L ⊗ (P ⊗ R)` make a full
turn about the centre of their block, and the other ones stay straight.  A diffeomorphism supported
in the open block carries this figure of the column onto that of an expression whose value is the
coupon followed by the twist of `P`.

## Main definitions

* `FieldTheoryResults.DGGPR.slabFigure`: the figure of a column with a given figure in its cube.
* `FieldTheoryResults.DGGPR.blockColumn`, `FieldTheoryResults.DGGPR.turnedColumn`: the column with a figure in the
  block of the middle part, and with a turn there.

## Main results

* `FieldTheoryResults.DGGPR.exists_blockExpression`, `FieldTheoryResults.DGGPR.exists_turnedExpression`.
-/

open scoped ContDiff Manifold Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a column which shows `T` in its cube and the straight ribbons over the two rows
below and above. -/
def slabFigure (X Y : FreeMonoidalCategory (C × Bool)) (T : Figure C) : Figure C :=
  ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 ∪ T.1 ∪
      ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab}, T.2)

theorem columnFigure_eq_slabFigure {X Y : FreeMonoidalCategory (C × Bool)}
    (E : RibbonDiagramB C X Y) : columnFigure E = slabFigure X Y E.figure :=
  rfl

/-- Straight ribbons over `L` and `R`, and the figure `T` between them. -/
def blockLayer (L R : FreeMonoidalCategory (C × Bool)) (T : Figure C) : Figure C :=
  (RibbonDiagramB.boundary L).cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
    (T.map (Block.tube fun _ => Block.lHalf) ⊔
      (RibbonDiagramB.boundary R).cylinder.map (Block.tube fun _ => Block.rHalf)).map
        (Block.tube fun _ => Block.rHalf)

/-- **The column with a block**: a coupon, over it straight ribbons and a figure from `P` to `Q`
in the block of the middle part, and the straight ribbons above. -/
def blockColumn (L R : FreeMonoidalCategory (C × Bool)) {P : FreeMonoidalCategory (C × Bool)}
    (Q : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R))) (T : Figure C) : Figure C :=
  slabFigure FreeMonoidalCategory.unit (L.tensor (Q.tensor R))
    ((RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false) ⊔
      (blockLayer L R T).map (squeeze true))

/-- **The column with a turn**: the coupon, and over it the turning layer. -/
def turnedColumn (L P R : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R))) (φ : ℝ → ℝ) : Figure C :=
  blockColumn L R P f ((RibbonDiagramB.boundary P).tubeFigure fun t => Block.spin 1 (φ t))

/-- The block of the middle part of the row in the upper half of the cube. -/
def turnBox (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 1 / 2 + p.2.1 / 4, (1 + p.2.2) / 2)

theorem contDiff_turnBox : ContDiff ℝ ∞ turnBox := by
  unfold turnBox
  fun_prop

theorem turnBox_eq :
    squeeze true ∘ (Block.tube fun _ => Block.rHalf) ∘ (Block.tube fun _ => Block.lHalf) =
      turnBox := by
  funext p
  simp [turnBox, squeeze, level, Block.tube, Block.rHalf, Block.lHalf, Block.rect, Block.app,
    Prod.ext_iff]
  ring

theorem fderiv_turnBox (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ turnBox p v = (v.1, v.2.1 / 4, v.2.2 / 2) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (((((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).mul_const (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)).prodMk
      ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_add (1 : ℝ)).mul_const (1 / 2 : ℝ)))
  rw [(h.congr_of_eventuallyEq (f₁ := turnBox)
    (Eventually.of_forall fun q => by simp [turnBox, div_eq_mul_inv])).fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- The image of the open cube under the block. -/
theorem turnBox_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    turnBox p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨h1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [turnBox] <;>
    linarith [h2.1, h2.2, h3.1, h3.2]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem fst_mem_cylinder {A : Boundary C} (hA : A.IsCentred)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ A.cylinder.1) :
    z.1.1 = 1 / 2 ∧ z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, ha, s, hs, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨(hA a ha).1, (A.mem_openSquare a ha).2, hs⟩

theorem fst_mem_coupon {Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) :
    (∀ z ∈ (RibbonDiagramB.coupon _ Y f).figure.1, z.1.2.2 ≤ 1) ∧
      ∀ w ∈ (RibbonDiagramB.coupon _ Y f).figure.2, ∀ q, (w.1 q).2.2 ≤ 1 := by
  simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, Prod.snd_sup, Prod.fst_iSup,
    Prod.snd_iSup, iSup_eq_iUnion, mem_union, mem_iUnion, RibbonDiagramB.places, List.zip_nil_left,
    List.not_mem_nil, IsEmpty.exists_iff, false_or, RibbonDiagramB.legFigure,
    mem_ofPred_eq, mem_empty_iff_false, or_false, exists_false, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, _, s, hs, _, _, _, _, _, rfl⟩
    simp [RibbonDiagramB.leg]
    linarith [hs.2]
  · rintro _ rfl ⟨q, hq⟩
    simp [RibbonDiagramB.square]
    linarith [hq.2.2]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map supported in the block fixes what lies outside the block. -/
theorem map_eq_self_of_block {T : Figure C} {K : Set (ℝ × ℝ × ℝ)}
    (Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKo : K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1)
    (hfix : ∀ x ∉ K, Ψ x = x)
    (h₁ : ∀ z ∈ T.1, z.1 ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1)
    (h₂ : ∀ w ∈ T.2, ∀ q,
      w.1 q ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1) :
    T.map Ψ = T := by
  have hout : ∀ p : ℝ × ℝ × ℝ,
      p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 →
      Ψ p = p ∧ fderiv ℝ Ψ p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun p hp => by
    have e : (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 p] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h' => hp (hKo h'))
        fun x hx => hfix x hx
    exact ⟨e.eq_of_nhds, by rw [e.fderiv_eq, fderiv_id]⟩
  exact Figure.map_eq_self (fun z hz => hout _ (h₁ z hz)) fun w hw q => (hout _ (h₂ w hw q)).1

/-- **A column with a block is carried onto an expression.** If a diffeomorphism supported in the
open cube carries `T` onto the figure of `D`, one supported in the block carries the column with
the block `T` onto that of `D` between straight ribbons over the coupon. -/
theorem exists_blockExpression (L R : FreeMonoidalCategory (C × Bool))
    {P Q : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R)))
    (D : RibbonDiagramB C P Q) {T : Figure C}
    (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K₀ : Set (ℝ × ℝ × ℝ)} (hK₀ : IsCompact K₀) (hK₀o : K₀ ⊆ openCube)
    (hfix : ∀ x ∉ K₀, Θ x = x)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) (hfig : D.figure = T.map Θ) :
    ∃ (Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧
        K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 ∧
        (∀ x ∉ K, Ψ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Ψ x (1, 0, 0)) (fderiv ℝ Ψ x (0, 1, 0))
          (fderiv ℝ Ψ x (0, 0, 1))) ∧
        columnFigure ((RibbonDiagramB.coupon _ _ f).comp
          ((RibbonDiagramB.id L).tensor (D.tensor (RibbonDiagramB.id R)))) =
            (blockColumn L R Q f T).map Ψ := by
  set βi : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, 4 * p.2.1 - 2, 2 * p.2.2 - 1) with hβi
  have hβis : ContDiff ℝ ∞ βi := by rw [hβi]; fun_prop
  have e1 : ∀ p, βi (turnBox p) = p := fun p => by
    simp [hβi, turnBox, Prod.ext_iff]; constructor <;> ring
  have e2 : ∀ p, turnBox (βi p) = p := fun p => by
    simp [hβi, turnBox, Prod.ext_iff]; ring
  let Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => turnBox (Θ (βi p))
      invFun := fun p => turnBox (Θ.symm (βi p))
      left_inv := fun p => by simp [e1, e2]
      right_inv := fun p => by simp [e1, e2]
      contMDiff_toFun :=
        (contDiff_turnBox.comp (Θ.contMDiff.contDiff.comp hβis)).contMDiff
      contMDiff_invFun :=
        (contDiff_turnBox.comp (Θ.symm.contMDiff.contDiff.comp hβis)).contMDiff }
  have hK : IsCompact (turnBox '' K₀) := hK₀.image contDiff_turnBox.continuous
  have hKo : turnBox '' K₀ ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact turnBox_mem (hK₀o hp)
  have hfix' : ∀ x ∉ turnBox '' K₀, Ψ x = x := fun x hx => by
    show turnBox (Θ (βi x)) = x
    rw [hfix _ fun h' => hx ⟨_, h', e2 x⟩, e2]
  have hd : ∀ x v, fderiv ℝ Ψ x v = fderiv ℝ turnBox (Θ (βi x))
      (fderiv ℝ Θ (βi x) (fderiv ℝ βi x v)) := fun x v => by
    have a := (contDiff_turnBox.differentiable (by simp)) (Θ (βi x))
    have b := (Θ.contMDiff.contDiff.differentiable (by simp)) (βi x)
    have c := (hβis.differentiable (by simp)) x
    rw [show (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = turnBox ∘ (Θ ∘ βi) from rfl,
      fderiv_comp x a (b.comp x c), fderiv_comp x b c]
    rfl
  have hdβi : ∀ x v : ℝ × ℝ × ℝ, fderiv ℝ βi x v = (v.1, 4 * v.2.1, 2 * v.2.2) := fun x v => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)).comp x
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).const_mul (4 : ℝ)).sub_const (2 : ℝ)).prodMk
        ((((hasFDerivAt_snd (𝕜 := ℝ) (p := x.2)).comp x
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).const_mul (2 : ℝ)).sub_const (1 : ℝ)))
    rw [(h.congr_of_eventuallyEq (f₁ := βi) (Eventually.of_forall fun q => rfl)).fderiv]
    simp
  refine ⟨Ψ, _, hK, hKo, hfix', fun x => ?_, ?_⟩
  · have hx := hdet (βi x)
    have c1 : fderiv ℝ βi x (1, 0, 0) = (1, 0, 0) := by rw [hdβi]; simp
    have c2 : fderiv ℝ βi x (0, 1, 0) = (4 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by rw [hdβi]; simp
    have c3 : fderiv ℝ βi x (0, 0, 1) = (2 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by rw [hdβi]; simp
    simp only [hd, c1, c2, c3, map_smul, fderiv_turnBox]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
    convert hx using 1
    ring
  have hkeep := fun T : Figure C => map_eq_self_of_block (T := T) Ψ hK hKo hfix'
  have hsq : Differentiable ℝ (squeeze true) := by
    have : ContDiff ℝ ∞ (squeeze true) := by unfold squeeze; fun_prop
    exact this.differentiable (by simp)
  have hl := (Block.contDiff_tube_const Block.lHalf).differentiable (by simp)
  have hr := (Block.contDiff_tube_const Block.rHalf).differentiable (by simp)
  -- the middle part is the turn, carried
  have hmid : ((T.map (Block.tube fun _ => Block.lHalf)).map
      (Block.tube fun _ => Block.rHalf)).map (squeeze true) = T.map turnBox := by
    rw [Figure.map_map hl hr, Figure.map_map (hr.comp hl) hsq, turnBox_eq]
  have hmidD : ((D.figure.map (Block.tube fun _ => Block.lHalf)).map
      (Block.tube fun _ => Block.rHalf)).map (squeeze true) = (T.map turnBox).map Ψ := by
    have hb := contDiff_turnBox.differentiable (by simp)
    have hΘ := Θ.contMDiff.contDiff.differentiable (by simp)
    rw [Figure.map_map hl hr, Figure.map_map (hr.comp hl) hsq, turnBox_eq, hfig,
      Figure.map_map hΘ hb, Figure.map_map hb (Ψ.contMDiff.contDiff.differentiable (by simp))]
    congr 1
    funext p
    show turnBox (Θ p) = turnBox (Θ (βi (turnBox p)))
    rw [e1]
  obtain ⟨hc1, hc2⟩ := fst_mem_coupon f
  have hlow : ((RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false)).map
      Ψ = (RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false) := by
    refine hkeep _ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ hm
      have := hm.2.2.1
      simp only [squeeze, level, Bool.false_eq_true, if_false] at this
      linarith [hc1 z hz]
    · rintro _ ⟨w, hw, rfl⟩ q hm
      have := hm.2.2.1
      simp only [Function.comp_apply, squeeze, level, Bool.false_eq_true, if_false] at this
      linarith [hc2 w hw q]
  have hside : ∀ T : FreeMonoidalCategory (C × Bool),
      ((((RibbonDiagramB.boundary T).cylinder.map (Block.tube fun _ => Block.lHalf))).map
          (squeeze true)).map Ψ =
        ((RibbonDiagramB.boundary T).cylinder.map (Block.tube fun _ => Block.lHalf)).map
          (squeeze true) ∧
      ((((RibbonDiagramB.boundary T).cylinder.map (Block.tube fun _ => Block.rHalf)).map
          (Block.tube fun _ => Block.rHalf)).map (squeeze true)).map Ψ =
        (((RibbonDiagramB.boundary T).cylinder.map (Block.tube fun _ => Block.rHalf)).map
          (Block.tube fun _ => Block.rHalf)).map (squeeze true) := fun T => by
    constructor <;> refine hkeep _ ?_ fun w hw => ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hm
      obtain ⟨-, hy, -⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary T) hz
      have := hm.2.1.1
      simp [squeeze, Block.tube, Block.lHalf, Block.rect, Block.app] at this
      linarith [hy.2]
    · simp [Figure.map, Boundary.cylinder] at hw
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ hm
      obtain ⟨-, hy, -⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary T) hz
      have := hm.2.1.2
      simp [squeeze, Block.tube, Block.rHalf, Block.rect, Block.app] at this
      linarith [hy.1]
    · simp [Figure.map, Boundary.cylinder] at hw
  have hshift : ∀ (T : FreeMonoidalCategory (C × Bool)) (a : ℝ), a = -1 ∨ a = 1 →
      ((RibbonDiagramB.boundary T).cylinder.map (shift a)).map Ψ =
        (RibbonDiagramB.boundary T).cylinder.map (shift a) := fun T a ha => by
    refine hkeep _ ?_ fun w hw => by simp [Figure.map, Boundary.cylinder] at hw
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨-, -, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary T) hz
    obtain ⟨h1', h2'⟩ := hm.2.2
    simp only [shift] at h1' h2'
    rcases ha with rfl | rfl <;> linarith [ht.1, ht.2]
  -- the two figures
  set U := (RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false) ⊔
    (blockLayer L R T).map (squeeze true) with hU
  have hUmap : ((RibbonDiagramB.coupon _ _ f).comp
      ((RibbonDiagramB.id L).tensor (D.tensor (RibbonDiagramB.id R)))).figure = U.map Ψ := by
    rw [show ((RibbonDiagramB.coupon _ _ f).comp ((RibbonDiagramB.id L).tensor
        (D.tensor (RibbonDiagramB.id R)))).figure =
      (RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false) ⊔
        ((RibbonDiagramB.boundary L).cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
          (D.figure.map (Block.tube fun _ => Block.lHalf) ⊔
            (RibbonDiagramB.boundary R).cylinder.map (Block.tube fun _ => Block.rHalf)).map
              (Block.tube fun _ => Block.rHalf)).map (squeeze true) from rfl]
    simp only [hU, blockLayer, Figure.map_sup, hlow, (hside L).1, (hside R).2, hmid, hmidD]
  rw [columnFigure_eq_slabFigure, hUmap, blockColumn, ← hU]
  have hslab : ∀ p, Ψ p ∈ columnSlab ↔ p ∈ columnSlab := fun p => by
    by_cases hp : p ∈ turnBox '' K₀
    · have hp' : Ψ p ∈ turnBox '' K₀ := by
        by_contra h'
        exact h' ((Ψ.injective (hfix' _ h')).symm ▸ hp)
      have hin : ∀ q ∈ turnBox '' K₀, q ∈ columnSlab := fun q hq => by
        obtain ⟨a, b, c⟩ := hKo hq
        exact ⟨⟨Ioo_subset_Icc_self a, by linarith [b.1], by linarith [b.2]⟩,
          by linarith [c.1], by linarith [c.2]⟩
      exact iff_of_true (hin _ hp') (hin _ hp)
    · rw [hfix' p hp]
  refine Prod.ext ?_ rfl
  simp only [slabFigure, Figure.map]
  have h₁ := congrArg Prod.fst (hshift FreeMonoidalCategory.unit (-1) (Or.inl rfl))
  have h₂ := congrArg Prod.fst (hshift (L.tensor (Q.tensor R)) 1 (Or.inr rfl))
  simp only [Figure.map] at h₁ h₂
  conv_lhs => rw [← h₁, ← h₂, ← image_union, ← image_union]
  ext z
  constructor
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
    exact ⟨z₀, ⟨hz₀, (hslab _).1 hz⟩, rfl⟩
  · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
    exact ⟨⟨z₀, hz₀, rfl⟩, (hslab _).2 hz⟩

variable {θ : 𝟭 C ≅ 𝟭 C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

/-- **The column with a turn is carried onto an expression.** -/
theorem exists_turnedExpression (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) (L P R : FreeMonoidalCategory (C × Bool)) {φ : ℝ → ℝ}
    (h : IsRestingAngle φ) (h0 : φ 0 = 0) (h1 : φ 1 = 2 * Real.pi)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R))) :
    ∃ E : RibbonDiagramB C FreeMonoidalCategory.unit (L.tensor (P.tensor R)),
      RibbonDiagramB.eval θ E = f ≫ (RibbonDiagramB.obj L ◁
        (θ.hom.app (RibbonDiagramB.obj P) ▷ RibbonDiagramB.obj R)) ∧
      ∃ (Ψ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
        (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧
          K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Ioo (1 / 2 : ℝ) 1 ∧
          (∀ x ∉ K, Ψ x = x) ∧
          (∀ x, 0 < det3 (fderiv ℝ Ψ x (1, 0, 0)) (fderiv ℝ Ψ x (0, 1, 0))
            (fderiv ℝ Ψ x (0, 0, 1))) ∧
          columnFigure E = (turnedColumn L P R f φ).map Ψ := by
  obtain ⟨D, hD, Θ, K₀, hK₀, hK₀o, hfix, hdet, hfig⟩ := exists_turnExpression k hθ P h h0 h1
  refine ⟨(RibbonDiagramB.coupon _ _ f).comp
    ((RibbonDiagramB.id L).tensor (D.tensor (RibbonDiagramB.id R))), ?_,
    exists_blockExpression L R f D Θ hK₀ hK₀o hfix hdet hfig⟩
  simp only [RibbonDiagramB.eval, hD]
  exact congrArg (f ≫ ·) ((id_tensorHom _ _).trans (congrArg (_ ◁ ·) (tensorHom_id _ _)))

end FieldTheoryResults.DGGPR

end
