/-
The operator of a half twist of neighbouring punctures in a Reshetikhin–Turaev theory.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.HalfTwists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BraidMove

/-!
# The operator of a half twist

The end of a motion of the sphere with the trace `k` takes the state of a morphism `u` to that of
`u` followed by the value of `k`.  The half twist of two neighbouring punctures is, up to isotopy,
such a motion after the two punctures have been moved together, and its trace is the crossing.

## Main results

* `DefectTQFT.RTDefect.operator_coupon`: the ends of motions.
* `DefectTQFT.RTDefect.acts_half_twist`: half twists act by the braiding.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ParametrizedSurface DGGPR RibbonGraphB
open BordismPresentation.ModularFunctor Set Filter Function TensorCat
open Braid (BraidGroup)
open DefectTQFT.MappingCylinder (operator operator_trans map_relabelOut)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Exchange

variable {C : Type u}

/-- The exchange of two neighbours in a list. -/
theorem swapAt_append (X Y : C) (B : List C) : ∀ A : List C,
    Anyon.swapAt A.length (A ++ X :: Y :: B) = A ++ Y :: X :: B
  | [] => rfl
  | U :: A => congrArg (U :: ·) (swapAt_append X Y B A)

variable [Category.{v} C] [MonoidalCategory C]

/-- Equal rows have one object. -/
theorem rowMap_eqToHom [RightRigidCategory C] {X Y : FreeMonoidalCategory (C × Bool)} (h : X = Y) :
    RibbonDiagramB.rowMap (eqToHom h) = eqToHom (congrArg RibbonDiagramB.obj h) := by
  subst h
  exact RibbonDiagramB.rowMap_id X

variable [BraidedCategory C]

/-- Exchanges in equal lists. -/
theorem crossAt_congr {i j : ℕ} {l l' : List C} (h : i = j) (hl : l = l') :
    (Anyon.crossAt i l).hom = eqToHom (by rw [hl]) ≫ (Anyon.crossAt j l').hom ≫
      eqToHom (by rw [h, hl]) := by
  subst h hl
  simp

/-- The exchange of two neighbours in a list of charges is their braiding in a word. -/
theorem crossAt_append (X Y : C) (B : List C) : ∀ (A : List C)
    (e : Anyon.chargeTensor (Anyon.swapAt A.length (A ++ X :: Y :: B)) =
      tensorWord (A ++ Y :: X :: B)),
    eqToHom (tensorWord_eq_chargeTensor _) ≫ (Anyon.crossAt A.length (A ++ X :: Y :: B)).hom ≫
      eqToHom e = braidAt A X Y B
  | [], e => by
    have key {R T : C} (h : R = T) (p : X ⊗ Y ⊗ R = X ⊗ Y ⊗ T) (q : Y ⊗ X ⊗ T = Y ⊗ X ⊗ R) :
        eqToHom p ≫ ((α_ X Y T).inv ≫ (β_ X Y).hom ▷ T ≫ (α_ Y X T).hom) ≫ eqToHom q =
          (α_ X Y R).inv ≫ (β_ X Y).hom ▷ R ≫ (α_ Y X R).hom := by
      subst h
      simp
    exact key (tensorWord_eq_chargeTensor B) (tensorWord_eq_chargeTensor (X :: Y :: B)) e
  | U :: A, e => by
    have key {R T R' T' : C} (h : R = T) (h' : T' = R') (f : T ⟶ T') (p : U ⊗ R = U ⊗ T)
        (q : U ⊗ T' = U ⊗ R') :
        eqToHom p ≫ U ◁ f ≫ eqToHom q = U ◁ (eqToHom h ≫ f ≫ eqToHom h') := by
      subst h h'
      simp
    have h' : Anyon.chargeTensor (Anyon.swapAt A.length (A ++ X :: Y :: B)) =
        tensorWord (A ++ Y :: X :: B) := by rw [swapAt_append, tensorWord_eq_chargeTensor]
    refine (key (tensorWord_eq_chargeTensor (A ++ X :: Y :: B)) h'
      (Anyon.crossAt A.length (A ++ X :: Y :: B)).hom _ e).trans ?_
    exact congrArg (U ◁ ·) (crossAt_append X Y B A h')

/-- The value of the crossing of two neighbours in a row is the action of a generator. -/
theorem braidMor_eq_eval [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {N : ℕ} (i : Fin (N - 1))
    (V V' : Fin N → C) (hV : ∀ j, V' (BraidGroup.toPerm N (BraidGroup.σ i) j) = V j)
    {A : List C} {X Y : C} {B : List C} (hA : A.length = i) (hL : List.ofFn V = A ++ X :: Y :: B)
    (hL' : List.ofFn V' = A ++ Y :: X :: B) :
    eqToHom (obj_wordRow_ofFn V).symm ≫
        RibbonDiagramB.rowMap (eqToHom (congrArg wordRow hL) ≫ toPairRow A X Y B) ≫
          RibbonDiagramB.eval θ (crossExpr A X Y B) ≫
            RibbonDiagramB.rowMap (ofPairRow A Y X B ≫ eqToHom (congrArg wordRow hL'.symm)) =
      Anyon.braidMor (BraidGroup.σ i) V V' hV ≫ eqToHom (obj_wordRow_ofFn V').symm := by
  obtain ⟨e, he⟩ := Anyon.braidMor_σ i V V' hV
  have h := rowMap_eval_crossExpr θ A X Y B
  rw [← crossAt_append X Y B A (by rw [swapAt_append, tensorWord_eq_chargeTensor])] at h
  rw [he, RibbonDiagramB.rowMap_comp, RibbonDiagramB.rowMap_comp, rowMap_eqToHom, rowMap_eqToHom,
    crossAt_congr hA.symm hL, Category.assoc, reassoc_of% h]
  simp

end Exchange

open scoped Manifold ContDiff Topology

section Operator

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D) (M : CGP.UnitBall.Model)
  {Y Y' : FreeMonoidalCategory (C × Bool)}

/-- The state of a ball with a drawing is that of a coupon with its value. -/
theorem fillingVector_drawnBall (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (G : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y))
    (hG : G.figure = (ballExpr F (.id Y)).figure) :
    fillingVector Z.map Z.unit (drawnBall M G) = fillingVector Z.map Z.unit
      (drawnBall M (couponDrawing (.id Y) (RibbonDiagramB.eval θ F))) := by
  have hF : IsFusion k C := Z.isModular.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  exact Z.vector_eq_of_eval_eq Z.isModular Z.sq_eq_premodularDim
    (E := ![F, .coupon FreeMonoidalCategory.unit Y (RibbonDiagramB.eval θ F)]) rfl
    (isCubeFamily_drawnBall M _ (.id Y) ![G, couponDrawing (.id Y) (RibbonDiagramB.eval θ F)]
      (Fin.forall_fin_two.2 ⟨hG, figure_couponDrawing _ _⟩))

/-- **The end of a motion** with the trace `e` takes the state of `u` to that of `u` followed by the
value of `e`. -/
theorem operator_coupon (φ : PlaneMotion) (e : RibbonDiagramB C Y Y')
    (he : e.figure = (RibbonDiagramB.boundary Y).cylinder.map (motionMap φ))
    (g : SurfaceIso (faceSphere (RibbonDiagramB.boundary Y))
      (faceSphere (RibbonDiagramB.boundary Y'))) (hg : g.toDiffeomorph = φ.sphereDiffeo 1)
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    (operator Z.isGraphTQFT.1 g).hom.hom
        (fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id Y) u))) =
      fillingVector Z.map Z.unit
        (drawnBall M (couponDrawing (.id Y') (u ≫ RibbonDiagramB.eval θ e))) := by
  have hg' (x) : g.toDiffeomorph x = φ.sphereDiffeo 1 x := congrArg (· x) hg
  obtain ⟨G, hG⟩ := RibbonDiagramB.isDrawn (motionExpr u (.id Y))
  obtain ⟨G', hG'⟩ := RibbonDiagramB.isDrawn (motionExpr u e)
  have h₀ := fillingVector_drawnBall Z M _ G hG
  have h₁ := fillingVector_drawnBall Z M _ G' hG'
  rw [RibbonDiagramB.eval_comp, RibbonDiagramB.eval_id, Category.comp_id] at h₀
  rw [RibbonDiagramB.eval_comp] at h₁
  refine (congrArg _ h₀.symm).trans (Eq.trans ?_ h₁)
  have h₂ : Z.map (drawnBall M G') = Z.map (drawnBall M G) ≫ (operator Z.isGraphTQFT.1 g).hom :=
    (Z.isGraphTQFT.1.map_congr _ _ (isDiffeomorphic_relabelOut_drawnBall M G G' φ
      (hG'.trans ((figure_motionExpr u φ e he (cylinder_eq_map_of_surfaceIso φ g hg')).trans
        (hG ▸ rfl))) g hg')).symm.trans (map_relabelOut Z.isGraphTQFT.1 _ g)
  rw [fillingVector, fillingVector, h₂]
  rfl

variable {N : ℕ} {S : ParametrizedSurface} (P : StandardSphere S N)

/-- The exchange of neighbouring punctures is the half twist of the standard sphere. -/
theorem isHalfTwistAt_twistDisc (i : Fin (N - 1)) :
    P.IsHalfTwistAt P i (twistDisc P (.of i)).1 := fun z => by
  have e : z = 2 * (2⁻¹ * z) := by ring
  show onStandard P (exchangeWord N (.of i)) (P.model z) = _
  rw [exchangeWord, FreeGroup.lift_apply_of]
  conv_lhs => rw [e]
  rw [onStandard_model, exchange_apply]
  congr 2
  ring_nf

/-- **Half twists act by the braiding** on the states of a sphere with a row of punctures. -/
theorem acts_half_twist (i : Fin (N - 1)) : Acts Z M P (.of i) := fun V V' hV => by
  have hσ : FreeGroup.lift BraidGroup.σ (.of i) = (BraidGroup.σ i : BraidGroup N) :=
    FreeGroup.lift_apply_of
  have hV' (j) : V' (BraidGroup.toPerm N (BraidGroup.σ i) j) = V j := by
    rw [← hσ]
    exact hV j
  have hs (j) : V' (BraidGroup.adjSwap N i j) = V j := by simpa using hV j
  obtain ⟨e, -⟩ := Anyon.braidMor_σ i V V' hV'
  have hk : (i : ℕ) + 1 < N := by omega
  obtain ⟨A, X, Y, B, hA, hL⟩ : ∃ (A : List C) (X Y : C) (B : List C),
      A.length = (i : ℕ) ∧ List.ofFn V = A ++ X :: Y :: B :=
    ⟨(List.ofFn V).take i, (List.ofFn V)[(i : ℕ)]'(by simp; omega),
      (List.ofFn V)[(i : ℕ) + 1]'(by simpa using hk), (List.ofFn V).drop (i + 1 + 1),
      by simp; omega, by
        rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]⟩
  have hL' : List.ofFn V' = A ++ Y :: X :: B := by rw [← e, hL, ← hA, swapAt_append]
  have hturn := isHalfTwistAt_twistDisc P i
  rw [← hA] at hk hturn
  have h₁ := isPlacedRow_wordRow (f := V) rfl
  have h₂ := isPlacedRow_pairRow (f := V) hL.symm
  have h₃ := isPlacedRow_pairRow (f := V') hL'.symm
  have h₄ := isPlacedRow_wordRow (f := V') rfl
  have r₁ := (wordPlacement N).represents_slideMotion (pairPlacement A.length N) P
  have r₂ := represents_crossMotion P P hk hturn
  have r₃ := (pairPlacement A.length N).represents_slideMotion (wordPlacement N) P
  obtain ⟨g₁, hg₁⟩ := exists_surfaceIso_of_represents _ _ P P _ _ (fun i => V (P.order.symm i)) r₁
    (by simpa using h₁.boundary_pts) (by simpa using h₂.boundary_pts)
  obtain ⟨g₂, hg₂⟩ := exists_surfaceIso_of_represents _ _ P P _ _ (fun i => V' (P.order.symm i)) r₂
    (by simpa [circlePerm, hs] using h₂.boundary_pts) (by simpa using h₃.boundary_pts)
  obtain ⟨g₃, hg₃⟩ := exists_surfaceIso_of_represents _ _ P P _ _ (fun i => V' (P.order.symm i)) r₃
    (by simpa using h₃.boundary_pts) (by simpa using h₄.boundary_pts)
  refine ⟨(g₁.trans g₂).trans g₃, ?_, fun u => ?_⟩
  · rw [← hg₁] at r₁
    rw [← hg₂] at r₂
    rw [← hg₃] at r₃
    exact ((r₁.trans r₂).trans r₃).of_eq rfl
  · have h₅ := operator_trans Z.isGraphTQFT.1 (g₁.trans g₂) g₃
    rw [operator_trans _ g₁] at h₅
    have o₁ := operator_coupon Z M _
      (.struct (eqToHom (congrArg wordRow hL) ≫ toPairRow A X Y B))
      (figure_struct_eq_slideMotion h₁ h₂ _) g₁ hg₁ (u ≫ eqToHom (obj_wordRow_ofFn V).symm)
    have o₂ := operator_coupon Z M _ (crossExpr A X Y B) (figure_crossExpr A X Y B) g₂ hg₂
    have o₃ := operator_coupon Z M _
      (.struct (ofPairRow A Y X B ≫ eqToHom (congrArg wordRow hL'.symm)))
      (figure_struct_eq_slideMotion h₃ h₄ _) g₃ hg₃
    refine (congr(($h₅).hom.hom (rowState Z M V u))).trans
      ((congrArg (fun x => (operator _ g₃).hom.hom ((operator _ g₂).hom.hom x)) o₁).trans
        ((congrArg (operator _ g₃).hom.hom (o₂ _)).trans ((o₃ _).trans ?_)))
    refine congrArg (fun v => fillingVector Z.map Z.unit
      (drawnBall M (couponDrawing (.id (wordRow (List.ofFn V'))) v))) ?_
    rw [Anyon.braidMor_congr hσ]
    refine Eq.trans ?_ ((congrArg (u ≫ ·) (braidMor_eq_eval θ i V V' hV' hA hL hL')).trans
      (Category.assoc _ _ _).symm)
    simp only [Category.assoc]
    rfl

end Operator

end DefectTQFT.RTDefect

end
