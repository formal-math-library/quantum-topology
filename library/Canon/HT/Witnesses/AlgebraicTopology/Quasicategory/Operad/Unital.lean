import Canon.AlgebraicTopology.Quasicategory.Operad.Unital
import Canon.AlgebraicTopology.Quasicategory.Operad.Unital.Sanity

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (HA Example 2.1.1.18). -/
def commOperad : InfinityOperad.{u} where
  toSSet := finPointedNerve.{u}
  proj := 𝟙 _
  isInfinityOperad := by
    refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩,
      ?_, ?_⟩
    · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
      exact ⟨τ₀, by simpa using h₀, by simp, fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
    · intro n c hc
      exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
        ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
          Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- `⟨0⟩` is initial in `Fin∗`. -/
def isInitialZero : IsInitial (FinPointed.of 0) :=
  IsInitial.ofUniqueHom (fun _ => FinPointed.ofPartial Fin.elim0) fun _ m =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      rcases o with _ | k
      · exact m.hom.map_point
      · exact k.elim0))

/-- Maps into `N(Fin∗)` agree if they agree on vertices and on edges. -/
theorem finNerve_hom_ext {Z : SSet.{u}} {f g : Z ⟶ finPointedNerve.{u}}
    (h0 : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) (h1 : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) :
    f = g := by
  ext ⟨⟨n⟩⟩ : 3
  funext σ
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun i hi => ?_)
  · have e := congrArg (fun τ : finPointedNerve.{u} _⦋0⦌ => τ.down.obj 0)
      (h0 (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))
    simp only [NatTrans.naturality_apply] at e
    exact e
  · have e := congrArg ULift.down (h1 (Z.map (SimplexCategory.mkOfSucc ⟨i, hi⟩).op σ))
    simp only [NatTrans.naturality_apply] at e
    exact Functor.congr_hom e (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- Two edges of `N(Fin∗)` out of `⟨0⟩` with the same target agree. -/
theorem finNerve_edge_eq {e e' : finPointedNerve.{u} _⦋1⦌}
    (h : finPointedNerve.δ 1 e = finStarVertex 0) (h' : finPointedNerve.δ 1 e' = finStarVertex 0)
    (ht : finPointedNerve.δ 0 e = finPointedNerve.δ 0 e') : e = e' := by
  rcases e with ⟨e⟩
  rcases e' with ⟨e'⟩
  have l : e.obj 0 = FinPointed.of 0 := congrArg (fun τ => τ.down.obj 0) h
  have l' : e'.obj 0 = FinPointed.of 0 := congrArg (fun τ => τ.down.obj 0) h'
  have r : e.obj 1 = e'.obj 1 := congrArg (fun τ => τ.down.obj 0) ht
  apply ULift.ext
  exact ComposableArrows.ext₁ (l.trans l'.symm) r
    ((isInitialZero.ofIso (eqToIso l.symm)).hom_ext _ _)

/-- The condition of the pullback defining `Map(a, b)`, on its two components. -/
theorem homSpace_condition (C : SSet.{u}) (a b : C _⦋0⦌) :
    (pullback.fst _ _ : homSpace C a b ⟶ _) ≫
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C = const a ∧
      (pullback.fst _ _ : homSpace C a b ⟶ _) ≫
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C = const b := by
  have h := pullback.condition
    (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C))
    (g := lift (const (X := Δ[0]) a) (const b))
  exact ⟨by simpa only [Category.assoc, lift_fst, comp_const] using h =≫ fst _ _,
    by simpa only [Category.assoc, lift_snd, comp_const] using h =≫ snd _ _⟩

/-- Evaluating a curried map `Δ¹ ⊗ Y ⟶ Z` at a vertex `i` of `Δ¹`. -/
theorem curry_evAt {Y Z : SSet.{u}} (h : Δ[1] ⊗ Y ⟶ Z) (i : Δ[1] _⦋0⦌) :
    curry h ≫ lift (const i) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z = lift (const i) (𝟙 _) ≫ h := by
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const i) (curry h) = lift (const i) (𝟙 Y) ≫ (Δ[1] ◁ curry h) by
      rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← uncurry_eq, uncurry_curry]

/-- A map `Δ¹ ⊗ Y ⟶ Z` at a simplex `(i, y)` with `i` constant is its curry evaluated at
`i`, at `y`. -/
theorem uncurry_app_const {Y Z : SSet.{u}} (v : Y ⟶ (ihom Δ[1]).obj Z) (i : Δ[1] _⦋0⦌)
    {n : SimplexCategoryᵒᵖ} (y : Y.obj n) :
    (uncurry v).app n (((const i : Y ⟶ Δ[1]).app n y, y) : (Δ[1] ⊗ Y).obj n) =
      (v ≫ lift (const i) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z).app n y := by
  rw [← curry_uncurry v, curry_evAt, uncurry_curry]
  rfl

/-- A constant map takes every vertex to its value. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Y.map_id]
  rfl

/-- An edge of `Δ¹` starting at `1` is the degenerate edge at `1`. -/
theorem edge_eq_const_one {Y : SSet.{u}} (s : Δ[1] _⦋1⦌) (h : s 0 = 1) (w : Y _⦋1⦌) :
    s = (const (stdSimplex.obj₀Equiv.symm 1) : Y ⟶ Δ[1]).app _ w := by
  refine DFunLike.ext _ _ fun k => ?_
  show s k = 1
  have : s 0 ≤ s k := stdSimplex.monotone_apply s (Fin.zero_le k)
  rw [h] at this
  exact le_antisymm (Fin.le_last _) this

variable (b : finPointedNerve.{u} _⦋0⦌)

/-- Two maps into `Map_{N(Fin∗)}(⟨0⟩, b)` have the same underlying family of paths. -/
theorem homSpace_zero_fst_eq {Y : SSet.{u}}
    (r s : Y ⟶ homSpace finPointedNerve (finStarVertex 0) b) :
    r ≫ pullback.fst _ _ = s ≫ pullback.fst _ _ := by
  have e0 (t : Y ⟶ homSpace finPointedNerve (finStarVertex 0) b) {n : SimplexCategoryᵒᵖ}
      (y : Y.obj n) : (uncurry (t ≫ pullback.fst _ _)).app n
        (((const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[1]).app n y, y) : (Δ[1] ⊗ Y).obj n) =
        (const (finStarVertex 0) : Y ⟶ _).app n y := by
    rw [uncurry_app_const]
    exact congrArg (fun φ : Y ⟶ finPointedNerve.{u} => φ.app n y)
      (((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (homSpace_condition _ _ _).1)).trans
        (comp_const _ _))
  have e1 (t : Y ⟶ homSpace finPointedNerve (finStarVertex 0) b) {n : SimplexCategoryᵒᵖ}
      (y : Y.obj n) : (uncurry (t ≫ pullback.fst _ _)).app n
        (((const (stdSimplex.obj₀Equiv.symm 1) : Y ⟶ Δ[1]).app n y, y) : (Δ[1] ⊗ Y).obj n) =
        (const b : Y ⟶ _).app n y := by
    rw [uncurry_app_const]
    exact congrArg (fun φ : Y ⟶ finPointedNerve.{u} => φ.app n y)
      (((Category.assoc _ _ _).trans (congrArg (t ≫ ·) (homSpace_condition _ _ _).2)).trans
        (comp_const _ _))
  have hv (t t' : Y ⟶ homSpace finPointedNerve (finStarVertex 0) b) (z : (Δ[1] ⊗ Y) _⦋0⦌) :
      (uncurry (t ≫ pullback.fst _ _)).app _ z = (uncurry (t' ≫ pullback.fst _ _)).app _ z := by
    obtain ⟨i, y⟩ := z
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm j) y]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [e0, e0]
    · rw [e1, e1]
  apply uncurry_injective
  refine finNerve_hom_ext (hv r s) fun z => ?_
  obtain ⟨i, y⟩ := z
  rcases (by generalize i 0 = a; fin_cases a <;> simp : i 0 = 0 ∨ i 0 = 1) with h | h
  · have hi : (Δ[1] : SSet.{u}).δ 1 i =
        (const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[1]).app _ (Y.δ 1 y) := by
      rw [const_app_zero]
      exact stdSimplex.obj₀Equiv.injective h
    have hs (t : Y ⟶ homSpace finPointedNerve (finStarVertex 0) b) :
        finPointedNerve.δ 1 ((uncurry (t ≫ pullback.fst _ _)).app _ ((i, y) : (Δ[1] ⊗ Y) _⦋1⦌)) =
          finStarVertex 0 := by
      refine (NatTrans.naturality_apply (uncurry (t ≫ pullback.fst _ _))
        (SimplexCategory.δ 1).op ((i, y) : (Δ[1] ⊗ Y) _⦋1⦌)).symm.trans ?_
      change (uncurry (t ≫ pullback.fst _ _)).app _
        (((Δ[1] : SSet.{u}).δ 1 i, Y.δ 1 y) : (Δ[1] ⊗ Y) _⦋0⦌) = _
      rw [hi, e0, const_app_zero]
    refine finNerve_edge_eq (hs r) (hs s) ?_
    refine (NatTrans.naturality_apply _ (SimplexCategory.δ 0).op _).symm.trans
      ((hv r s _).trans (NatTrans.naturality_apply _ (SimplexCategory.δ 0).op _))
  · rw [edge_eq_const_one i h y, e1, e1]

/-- The edge `⟨0⟩ → b` of `N(Fin∗)`, the unique map out of the initial object. -/
abbrev zeroEdge : finPointedNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (isInitialZero.to (b.down.obj 0)))

/-- The point of `Map_{N(Fin∗)}(⟨0⟩, b)` given by `zeroEdge b`. -/
def zeroPoint : Δ[0] ⟶ homSpace finPointedNerve.{u} (finStarVertex 0) b :=
  pullback.lift (curry (fst _ _ ≫ yonedaEquiv.symm (zeroEdge b))) (𝟙 _) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, curry_evAt, lift_fst_assoc, const_comp,
        Category.id_comp]
      exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    · simp only [Category.assoc, lift_snd, curry_evAt, lift_fst_assoc, const_comp,
        Category.id_comp]
      exact congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))

/-- `Map_{N(Fin∗)}(⟨0⟩, b)` is a point. -/
def isTerminalHomSpaceZero : IsTerminal (homSpace finPointedNerve.{u} (finStarVertex 0) b) :=
  IsTerminal.ofUniqueHom (fun Y => stdSimplex.isTerminalObj₀.from Y ≫ zeroPoint b)
    fun _ _ => pullback.hom_ext (homSpace_zero_fst_eq b _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `⟨0⟩` is an initial vertex of `N(Fin∗)`: every mapping space out of it is contractible. -/
theorem isHomInitial_finStarVertex_zero : IsHomInitial finPointedNerve.{u} (finStarVertex 0) :=
  fun b => by
    have := isIso_of_isTerminal (isTerminalHomSpaceZero b) isTerminalTensorUnit (toUnit _)
    exact MorphismProperty.rlp_of_isIso _ _

/-- The commutative ∞-operad is unital (HA Example 2.3.1.2, Definition 2.3.1.1): its only vertex
over `⟨0⟩` is `⟨0⟩`, which is initial in `N(Fin∗)`. -/
theorem isUnitalInfinityOperad_commOperad : IsUnitalInfinityOperad commOperad.{u}.proj := by
  intro x₀ y hx _
  obtain rfl : x₀ = finStarVertex 0 := hx
  exact isHomInitial_finStarVertex_zero y

/-- The commutative ∞-operad `Comm^⊗ = N(Fin∗)` is its own unitalization: it is unital, so the
identity `Comm^⊗ → Comm^⊗` exhibits it as a unitalization of itself (HA Definition 2.3.1.10).
Catalogue: ht-def-unitalization. -/
def commUnitalization : InfinityOperad.Unitalization commOperad.{u} :=
  ⟨commOperad, 𝟙 _, OperadUnitalSanity.isUnitalization_id _ isUnitalInfinityOperad_commOperad⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unital
