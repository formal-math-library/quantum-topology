/-
Joins of natural surfaces to their surfaces without colours, natural in the length.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces

/-!
# Natural joins

Let natural surfaces lie above lines whose composite to the base forgets through a retraction
with a section.  Their lines in the base are then in one class with those of their composites with
the retraction and its section.  A map of lines into a fibrant simplicial diagram in one class with
that composite is joined to it by one homotopy natural in the length, fixed on the section and on
the units, and the strict values of all closed cells are joined to those of their retracts by a
homotopy with ends at units which on the strict closed cells is that natural one.  So members with
equal faces have equal joins, and the joins stand still on the section.

## Main results

* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_lineDiagram_familyObjUnit`: **fibrancy.**
* `FusionFieldTheory.CosliceTwo.sameClass_gammaLines_strictify`: **strict models of one component
  give lines in one class.**
* `FusionFieldTheory.CosliceTwo.sameClass_forget`: **lines which forget.**
* `FusionFieldTheory.CosliceTwo.exists_naturalPaths`: **the natural homotopy.**
* `FusionFieldTheory.CosliceTwo.exists_strictJoin`: **the join with that restriction.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (IsBelow)
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Whisker

variable {J J' : Type} [SmallCategory J] [SmallCategory J'] (L : J' ⥤ J) {F G H : J ⥤ SSet.{0}}

/-- A whiskered product of fibrant diagrams is fibrant. -/
theorem isInjectivelyFibrant_whiskered_tensor (hF : Canon.IsInjectivelyFibrant (L ⋙ F))
    (hG : Canon.IsInjectivelyFibrant (L ⋙ G)) : Canon.IsInjectivelyFibrant (L ⋙ (F ⊗ G)) :=
  Canon.isInjectivelyFibrant_tensor hF hG

/-- A whiskered homotopy fibre product of fibrant diagrams is fibrant. -/
theorem isInjectivelyFibrant_whiskered_hoPullback (f : F ⟶ H) (g : G ⟶ H)
    (hF : Canon.IsInjectivelyFibrant (L ⋙ F)) (hG : Canon.IsInjectivelyFibrant (L ⋙ G))
    (hH : Canon.IsInjectivelyFibrant (L ⋙ H)) :
    Canon.IsInjectivelyFibrant (L ⋙ hoPullbackFunctor f g) :=
  isInjectivelyFibrant_hoPullbackFunctor (f := Functor.whiskerLeft L f)
    (g := Functor.whiskerLeft L g) hF hG hH

end Whisker

variable {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The lines of one length in the family are a total simplicial space. -/
def familyLevelIso (m : ℕ) (a : SimplexCategory) :
    lineLevelFunctor.op ⋙ ((familyObj T).obj (m : SegalGamma)).curry.obj (op a) ≅
      Codiagonal.total (T.obj (op a)) m :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun c ↦
    (Category.comp_id _).trans ((familyObj_map_lineLevel T m a (lineHom c.unop)).trans
      (Category.id_comp _).symm)

/-- **The lines of a family of targets are injectively fibrant.** -/
theorem isInjectivelyFibrant_lineDiagram_familyObjUnit (hT : ∀ n, IsTarget (T.obj n)) :
    Canon.IsInjectivelyFibrant (lineDiagram (familyObjUnit T)) := by
  have h : ∀ (m : ℕ) a, Canon.IsInjectivelyFibrant
      (lineLevelFunctor.op ⋙ ((familyObj T).obj (m : SegalGamma)).curry.obj (op a)) := fun m a ↦
    Bridge.isInjectivelyFibrant_of_iso (familyLevelIso m a).symm
      (Codiagonal.isInjectivelyFibrant_total (hT _))
  exact isInjectivelyFibrant_whiskered_hoPullback lineLevelFunctor.op _ _ (h 1 ⦋1⦌)
    (isInjectivelyFibrant_whiskered_tensor _ (h 0 ⦋0⦌) (h 0 ⦋0⦌))
    (isInjectivelyFibrant_whiskered_tensor _ (h 1 ⦋0⦌) (h 1 ⦋0⦌))

end FusionFieldTheory.CosliceTwo

namespace FusionFieldTheory.CosliceTwo

/-- A natural map to lines in one length. -/
abbrev linesApp {U X : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (Λ : R ⟶ lineDiagram u) (n : SimplexCategory) :
    R.obj (op n) ⟶ (relHom u).obj (op (lineLevel n)) :=
  Λ.app (op n)

/-- A natural map to lines followed by a map of lines, in one length. -/
theorem toLineDiagram_comp_app {U X U' X' : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X} {u' : U' ⟶ X'}
    {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (t : ∀ a, R.obj (op a) ⟶ (relHom u).obj (op (lineLevel a)))
    (h : ∀ {a b : SimplexCategory} (c : a ⟶ b),
      R.map c.op ≫ t a = t b ≫ (relHom u).map (lineHom c).op)
    (a : U ⟶ U') (b : X ⟶ X') (hab : u ≫ b = a ≫ u') (n : SimplexCategory) :
    linesApp (toLineDiagram t h ≫ lineDiagramMap a b hab) n =
      t n ≫ (relHomMap a b hab).app (op (lineLevel n)) :=
  rfl

section Gamma

variable {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- The map of lines of a map of functors out of `Γ`, in all lengths. -/
abbrev gammaLines (φ : A ⟶ B) : lineDiagram (gammaUnit A) ⟶ lineDiagram (gammaUnit B) :=
  lineDiagramMap (u := gammaUnit A) (u' := gammaUnit B) (φ.app ((0 : ℕ) : SegalGamma))
    (φ.app ((1 : ℕ) : SegalGamma)) (φ.naturality _)

/-- Maps of lines compose. -/
@[reassoc]
theorem gammaLines_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    gammaLines (φ ≫ ψ) = gammaLines φ ≫ gammaLines ψ := by
  refine Eq.trans ?_ (Functor.whiskerLeft_comp _ _ _)
  exact congrArg (Functor.whiskerLeft _) (relHomMap_comp (u := gammaUnit A) (u' := gammaUnit B)
    (u'' := gammaUnit C) _ _ (φ.naturality _) _ _ (ψ.naturality _))

/-- The identity gives the identity of lines. -/
theorem gammaLines_id : gammaLines (𝟙 A) = 𝟙 (lineDiagram (gammaUnit A)) :=
  (congrArg (Functor.whiskerLeft _) (relHomMap_id (gammaUnit A))).trans (Functor.whiskerLeft_id' _)

/-- Equivalences of functors out of `Γ` give equivalences of lines. -/
theorem isLevelwiseWeakEquivalence_gammaLines (φ : A ⟶ B)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    (hφ : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K)) :
    Canon.IsLevelwiseWeakEquivalence (gammaLines φ) := fun n ↦
  (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_lineDiagramMap_app _ _ _ (kA _) (kA _) (kB _) (kB _) (hφ _) (hφ _) n)

/-- **Strict models of one component have images in one class**, for every assignment of
diagrams to the functors out of `Γ` which carries equivalences to equivalences. -/
theorem sameClass_map_strictify {J : Type} [SmallCategory J]
    {O : (SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) → J ⥤ SSet.{0}}
    (map : ∀ {A B}, (A ⟶ B) → (O A ⟶ O B))
    (hcomp : ∀ {A B C} (φ : A ⟶ B) (ψ : B ⟶ C), map (φ ≫ ψ) = map φ ≫ map ψ)
    (hid : ∀ A, map (𝟙 A) = 𝟙 (O A))
    (hw : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (φ : A ⟶ B),
      (∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) →
      (∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K)) →
      (∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K)) →
      Canon.IsLevelwiseWeakEquivalence (map φ))
    {R : J ⥤ SSet.{0}} (hR : Canon.IsInjectivelyFibrant R)
    (η : O (symmMonoidalFun.resolution B) ⟶ R) {Z Z' : (symmMonoidalFun A B).Obj}
    (h : SSet.π₀.mk Z = SSet.π₀.mk Z') :
    SameClass (map (symmMonoidalFun.strictify Z) ≫ η)
      (map (symmMonoidalFun.strictify Z') ≫ η) := by
  let C := symmMonoidalFun.resolution B
  let c : C ⟶ pathGamma C :=
    { app := fun m =>
        { app := fun M => pathSpace.const ((C.obj m).obj M)
          naturality := fun _ _ φ => (pathSpace.const_map ((C.obj m).map φ)).symm }
      naturality := fun _ _ f => by
        ext M : 2
        exact (pathSpace.const_map ((C.map f).app M)).symm }
  have hc : ∀ i, map c ≫ map (pathGamma.ev C i) = 𝟙 _ := fun i ↦ by
    rw [← hcomp, ← hid]
    exact congrArg (fun t ↦ map t) (by ext m M : 4; exact pathSpace.const_ev _ i)
  have kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K) := fun m K ↦
    symmMonoidalFun.kanComplex_resolution_obj_obj B m K
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma C).obj m).obj M) := fun m M => by
    have := kC m M
    exact kanComplex_pathSpace _
  have hev : SameClass (map (pathGamma.ev C 0) ≫ η) (map (pathGamma.ev C 1) ≫ η) :=
    sameClass_of_precomp hR (hw c kC kP
      fun m M ↦ isWeakEquivalence_pathSpace_const _) (by
      rw [← Category.assoc, ← Category.assoc, hc, hc])
  refine congrArg (SSet.π₀.lift (fun X : (symmMonoidalFun A B).Obj =>
    SSet.π₀.mk (Canon.mapSpace.ofHom (map (symmMonoidalFun.strictify X) ≫ η))) ?_) h
  intro X Y γ
  obtain ⟨β, hβ⟩ := exists_strictify_homotopy γ.edge
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  have h₀ := hβ 0
  have h₁ := hβ 1
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hX : ((symmMonoidalFun A B).obj (op (zeroIndex (0 + 2)))).map (SimplexCategory.δ 1).op
      γ.edge = X := γ.src_eq
  have hY : ((symmMonoidalFun A B).obj (op (zeroIndex (0 + 2)))).map (SimplexCategory.δ 0).op
      γ.edge = Y := γ.tgt_eq
  rw [hX] at h₀
  rw [hY] at h₁
  rw [← h₀, ← h₁, hcomp, hcomp, Category.assoc, Category.assoc]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left _ hev

/-- **Strict models of one component give lines in one class.** -/
theorem sameClass_gammaLines_strictify {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (hR : Canon.IsInjectivelyFibrant R)
    (η : lineDiagram (gammaUnit (symmMonoidalFun.resolution B)) ⟶ R)
    {Z Z' : (symmMonoidalFun A B).Obj} (h : SSet.π₀.mk Z = SSet.π₀.mk Z') :
    SameClass (gammaLines (symmMonoidalFun.strictify Z) ≫ η)
      (gammaLines (symmMonoidalFun.strictify Z') ≫ η) :=
  sameClass_map_strictify (O := fun C ↦ lineDiagram (gammaUnit C)) (fun φ ↦ gammaLines φ)
    (fun φ ψ ↦ gammaLines_comp φ ψ) (fun _ ↦ gammaLines_id)
    (fun φ kA kB hφ ↦ isLevelwiseWeakEquivalence_gammaLines φ kA kB hφ) hR η h

end Gamma

section Forget

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **The lines of the base family of surfaces, in all lengths.** -/
def baseLines : surfaces Z 1 (totalUnitPoint z₀) ⟶
    lineDiagram (familyObjUnit (baseFamily (firstTwo.obj Z))) :=
  surfaceLines z₀ ≫ gammaLines (familyObjMap (levelsBase Z))

/-- In each length they are the lines of the base. -/
theorem baseLines_app (n : SimplexCategory) : linesApp (baseLines z₀) n = baseLine z₀ n := by
  rw [baseLines, surfaceLines]
  exact toLineDiagram_comp_app (lineOfSurface z₀)
    (fun c ↦ lineOfPair_map (constantSimplex_unit z₀) c) _ _ _ n

variable {z₀}

/-- **Lines which forget.**  Natural surfaces above the lines of a map whose composite to the base
factors, up to homotopy, through a retraction are read in the base in the class of their composite
with the retraction and its section. -/
theorem sameClass_forget (hT : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))
    {P P' A M : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ F = 𝟙 P') {ε : familyObj (levels Z) ⟶ A} {α : P ⟶ A} (β : A ⟶ M)
    (δ : familyObj (baseFamily (firstTwo.obj Z)) ⟶ M)
    (hεβ : ε ≫ β = familyObjMap (levelsBase Z) ≫ δ)
    (kM : ∀ (m : SegalGamma) K, SSet.KanComplex ((M.obj m).obj K))
    (hδ : ∀ m K, HigherCat.IsWeakEquivalence ((δ.app m).app K)) {α₀ : P' ⟶ M}
    (hα : SameClass (gammaLines (α ≫ β) ≫ Canon.InjectiveReplacement.unit _)
      (gammaLines (F ≫ α₀) ≫ Canon.InjectiveReplacement.unit _))
    {g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    (hg : SameClass (g ≫ surfaceLines z₀ ≫ gammaLines ε ≫ Canon.InjectiveReplacement.unit _)
      (gammaLines α ≫ Canon.InjectiveReplacement.unit _)) :
    SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀) := by
  let η : lineDiagram (gammaUnit M) ⟶ Canon.InjectiveReplacement.obj (lineDiagram (gammaUnit M)) :=
    Canon.InjectiveReplacement.unit _
  have kM' : ∀ a, SSet.KanComplex ((lineDiagram (gammaUnit M)).obj a) := fun a ↦
    kanComplex_relHom_obj _ (kM _) (kM _) _
  have hR : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj _) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant kM'
  obtain ⟨ζ, hζ⟩ := hR (Canon.InjectiveReplacement.unit (lineDiagram (gammaUnit A))) inferInstance
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) (gammaLines β ≫ η)
  let X := g ≫ baseLines z₀
  let w := gammaLines δ ≫ η
  have hw : Canon.IsLevelwiseWeakEquivalence w := fun a ↦
    ((isLevelwiseWeakEquivalence_gammaLines δ (fun m K ↦ Codiagonal.kanComplex_obj (hT _) _) kM
      hδ) a).comp (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ a)
  have hX : SameClass (X ≫ w) (gammaLines F ≫ gammaLines α₀ ≫ η) := by
    refine Eq.trans ?_ (Eq.trans hα (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_))
    · refine Eq.trans ?_ (Eq.trans (Canon.mapSpace.π₀_mk_ofHom_comp_right hg ζ) ?_) <;>
        refine congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_
      · simp only [X, w, baseLines, Category.assoc, hζ, ← gammaLines_comp_assoc, hεβ]
      · simp only [Category.assoc, hζ, gammaLines_comp, η]
    · simp only [gammaLines_comp, Category.assoc, η]
  refine sameClass_of_postcomp (isInjectivelyFibrant_lineDiagram_familyObjUnit hT) hR hw ?_
  have h' := Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines s) hX
  rw [← Category.assoc (gammaLines s) (gammaLines F), ← gammaLines_comp, hs, gammaLines_id,
    Category.id_comp] at h'
  simp only [Category.assoc] at hX h' ⊢
  exact hX.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines F) h').symm

end Forget

section Retraction

variable {R : SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- **Paths which forget.**  A map of lines into a fibrant diagram in the class of its composite
with a retraction and its section is joined to it by one family of paths, natural in the length,
constant on the section and on the units. -/
theorem exists_naturalPaths (hR : Canon.IsInjectivelyFibrant R)
    {P P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ F = 𝟙 P')
    (hs₀ : F.app ((0 : ℕ) : SegalGamma) ≫ s.app ((0 : ℕ) : SegalGamma) = 𝟙 _)
    {b : lineDiagram (gammaUnit P) ⟶ R}
    (h : SameClass b (gammaLines F ≫ gammaLines s ≫ b)) :
    ∃ q : lineDiagram (gammaUnit P) ⟶ Canon.pathDiagram R,
      q ≫ Canon.pathDiagram.eval _ 0 = b ∧
        q ≫ Canon.pathDiagram.eval _ 1 = gammaLines (F ≫ s) ≫ b ∧
        gammaLines s ≫ q = (gammaLines s ≫ b) ≫ constPaths _ ∧
        unitLines (gammaUnit P) ≫ q = (unitLines (gammaUnit P) ≫ b) ≫ constPaths _ := by
  have hsF : gammaLines s ≫ gammaLines F = 𝟙 _ := by rw [← gammaLines_comp, hs, gammaLines_id]
  have : Mono (gammaLines s) :=
    (IsSplitMono.mk' ⟨gammaLines F, hsF⟩ : IsSplitMono (gammaLines s)).mono
  obtain ⟨q, h₀, h₁, hq⟩ := exists_paths_retraction hR (gammaLines s) (gammaLines F) hsF _ _ rfl h
  refine ⟨q, h₀, by rw [h₁, gammaLines_comp, Category.assoc], hq, ?_⟩
  have hU : unitLines (gammaUnit P) = unitLineMap (F.app ((0 : ℕ) : SegalGamma)) ≫
      unitLines (gammaUnit P') ≫ gammaLines s := by
    rw [unitLines_map, ← Category.assoc, ← Functor.whiskerLeft_comp, ← NatTrans.comp_app,
      ← curryMap_comp, hs₀, curryMap_id, NatTrans.id_app, Functor.whiskerLeft_id']
    exact (Category.id_comp _).symm
  rw [hU]
  simp only [Category.assoc, hq]

end Retraction

section Join

variable {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
  {e : V ⟶ R} {S : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {p : (S.obj (op ⦋0⦌)) _⦋0⦌}

/-- A homotopy of readings on strict lines of lines is strict. -/
theorem exists_lift_whiskerRight_relTwoHomotopy {U' X' : NUpleSimplicialSpace.{0} 2} {u' : U' ⟶ X'}
    {R V : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {e : V ⟶ R}
    (H : lineDiagram u' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (K : unitLineDiagram U' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V)
    (hHK : Functor.whiskerRight (unitLines u') _ ≫ H = K ≫ e) {W : SSet.{0}}
    {x : W ⟶ (relHom u').obj (op (lineLevel ⦋1⦌))}
    {a : W ⟶ (U'.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗ (U'.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds u' = a ≫ ((relUnit u').app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit u').app (op (lineLevel ⦋0⦌)))) :
    ∃ (b : W ⊗ Δ[1] ⟶ V.obj (op ⦋0⦌) ⊗ V.obj (op ⦋0⦌))
      (hb : (x ▷ Δ[1] ≫ H.app (op ⦋1⦌)) ≫ valueEnds R =
        b ≫ (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌))),
      hoPullback.lift ha ▷ Δ[1] ≫ relTwoHomotopy H K hHK = hoPullback.lift hb := by
  unfold relTwoHomotopy
  exact ⟨_, _, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (lift_whiskerRight_cylinder (f := lineEnds u') Δ[1] ha)).trans
      (hoPullback.lift_map _ _ _ _ _ _))⟩

/-- **The strict closed cells**: a part of the closed cells containing those with strict ends. -/
theorem exists_strictCells :
    ∃ (A : SSet.{0}) (i : A ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0))) (_ : Mono i)
      (y : A ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
      (b : A ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (hy : y ≫ lineEnds (gammaUnit P) = b ≫ ((relUnit (gammaUnit P)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
      i ≫ toRelTwo (gammaUnit P) = hoPullback.lift hy ∧
        ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
          (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
          (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha → ∃ t, c = t ≫ i := by
  let uP := gammaUnit P
  let f := lineEnds uP
  let f' := (relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit uP).app (op (lineLevel ⦋0⦌))
  let ℓst : Limits.pullback f f' ⟶ relTwo uP := hoPullback.lift (Limits.pullback.condition (f := f))
  have : Mono ℓst := ⟨fun a b h ↦ Limits.pullback.hom_ext
    (by simpa only [Category.assoc, ℓst, hoPullback.lift_fst]
      using congrArg (· ≫ hoPullback.fst _ _) h)
    (by simpa only [Category.assoc, ℓst, hoPullback.lift_snd]
      using congrArg (· ≫ hoPullback.snd _ _) h)⟩
  have : IsIso (toRelTwo uP) := isIso_toRelTwo uP
  let inv₂ := inv (toRelTwo uP)
  let i : Limits.pullback f f' ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) := ℓst ≫ inv₂
  have hi : i ≫ toRelTwo uP = ℓst :=
    (Category.assoc _ _ _).trans ((congrArg (ℓst ≫ ·) (IsIso.inv_hom_id (toRelTwo uP))).trans
      (Category.comp_id _))
  have : IsIso inv₂ := IsIso.inv_isIso
  have : Mono i := mono_comp ℓst inv₂
  refine ⟨_, i, inferInstance, _, _, Limits.pullback.condition (f := f), hi,
    fun c x a ha hc ↦ ⟨Limits.pullback.lift x a ha, ?_⟩⟩
  refine (cancel_mono (toRelTwo uP)).1 (hc.trans (Eq.trans ?_
    ((congrArg (Limits.pullback.lift x a ha ≫ ·) hi).symm.trans (Category.assoc _ _ _).symm)))
  rw [hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (Limits.pullback.lift_fst _ _ _).symm
    (Limits.pullback.lift_snd _ _ _).symm

/-- **Strict readings**: a fibration of Kan complexes reads the homotopy fibre product as itself on
strict points, over the other leg. -/
theorem exists_strictReading {S Y Z : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex Y]
    [SSet.KanComplex Z] (q : S ⟶ Z) [Fibration q] (pr : Y ⟶ Z) :
    ∃ (ρ : hoPullback q pr ⟶ S) (σ : hoPullback q pr ⟶ Y), ρ ≫ q = σ ≫ pr ∧
      ∀ {W : SSet.{0}} {x : W ⟶ S} {a : W ⟶ Y} (ha : x ≫ q = a ≫ pr),
        hoPullback.lift ha ≫ ρ = x := by
  obtain ⟨ρ, -, hρ, -, -, -⟩ := exists_strictRetraction (f := q) pr
  refine ⟨ρ ≫ Limits.pullback.fst q pr, ρ ≫ Limits.pullback.snd q pr,
    (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) Limits.pullback.condition).trans
      (Category.assoc _ _ _).symm), fun {W x a} ha ↦ ?_⟩
  have e : hoPullback.lift ha = Limits.pullback.lift x a ha ≫
      hoPullback.lift (Limits.pullback.condition (f := q) (g := pr)) :=
    ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ (Limits.pullback.lift_fst _ _ _)
      (Limits.pullback.lift_snd _ _ _))).symm
  rw [e, Category.assoc, reassoc_of% hρ, Limits.pullback.lift_fst]

variable (bl : S ⟶ R) (ι : 𝟙_ _ ⟶ V) (hι : pointFromZero p ≫ bl = ι ≫ e)
  [Fibration (valueEnds R)] (kR : ∀ n, SSet.KanComplex (R.obj n))
  (kV : ∀ n, SSet.KanComplex (V.obj n))

include hι in
omit [Fibration (valueEnds R)] in
/-- **Readings of paths**: a family of paths constant on the units is read on the lines of lines
as a homotopy of the readings of its ends, which on strict lines of lines is itself. -/
theorem exists_pathsReading (φ : P ⟶ P) {g : lineDiagram (gammaUnit P) ⟶ S}
    (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
    {q : lineDiagram (gammaUnit P) ⟶ Canon.pathDiagram R}
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ bl)
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = gammaLines φ ≫ g ≫ bl)
    (hqU : unitLines (gammaUnit P) ≫ q = (unitLines (gammaUnit P) ≫ g ≫ bl) ≫ constPaths _) :
    ∃ Q : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
        hoPullback (valueEnds R)
          (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)),
      SSet.ι₀ ≫ Q = (toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU) ≫ valueRead bl ι hι ∧
        SSet.ι₁ ≫ Q = (closedCellsMap 2 (n := 0) φ).app (op (zeroIndex 0)) ≫
          (toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU) ≫ valueRead bl ι hι ∧
        ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
          (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
          (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
            ∃ (b : W ⊗ Δ[1] ⟶ V.obj (op ⦋0⦌) ⊗
                V.obj (op ⦋0⦌))
              (hb : (x ▷ Δ[1] ≫ (homotopyOf q).app (op ⦋1⦌)) ≫ valueEnds R =
                b ≫ (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌))),
              c ▷ Δ[1] ≫ Q = hoPullback.lift hb := by
  let uP := gammaUnit P
  let v := valueRead bl ι hι
  let K : unitLineDiagram (P.obj ((0 : ℕ) : SegalGamma)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      V :=
    { app := fun n ↦ fst _ _ ≫ (toUnit _ ≫ ι).app n
      naturality := fun n n' f ↦ by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·)
          ((toUnit _ ≫ ι).naturality f)).trans (Category.assoc _ _ _).symm) }
  have hgb : unitLines uP ≫ g ≫ bl = (toUnit _ ≫ ι) ≫ e := by
    rw [← Category.assoc, hgU, Category.assoc, hι, Category.assoc]
  have hHK : Functor.whiskerRight (unitLines uP) _ ≫ homotopyOf q = K ≫ e :=
    NatTrans.ext (funext fun n ↦ (whiskerRight_homotopyOf (unitLines uP) q n).trans (by
      rw [hqU, homotopyOf_constPaths, hgb, NatTrans.comp_app]
      exact (Category.assoc _ _ _).symm))
  let Q := toRelTwo uP ▷ Δ[1] ≫ relTwoHomotopy (homotopyOf q) K hHK
  let f₀ := (closedCellsMap 2 (n := 0) φ).app (op (zeroIndex 0))
  have hK : ∀ v' : Fin 2, ∀ n, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v')) ≫
      K.app n = (toUnit _ ≫ ι).app n := fun v' n ↦
    (CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans (Category.id_comp _)
  have hread : relTwoRead g (toUnit _) hgU ≫ v = relTwoRead (g ≫ bl) _ hgb :=
    relTwoRead_valueRead g _ hgU bl ι hι hgb
  have hφg : unitLines uP ≫ gammaLines φ ≫ g ≫ bl =
      (unitLineMap (φ.app ((0 : ℕ) : SegalGamma)) ≫ toUnit _ ≫ ι) ≫ e := by
    rw [← Category.assoc (unitLines uP), unitLines_map, Category.assoc, hgb]
    simp only [Category.assoc]
  refine ⟨Q, ?_, ?_, fun {W} c x a ha hc ↦ ?_⟩
  · refine (SSet.ι₀_comp_assoc _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (toRelTwo uP ≫ ·) hread).symm.trans (Category.assoc _ _ _).symm)
    exact congrArg (toRelTwo uP ≫ ·) (lift_relTwoHomotopy (homotopyOf q) K hHK 0 _ _ hgb
      (fun n ↦ (homotopyOf_vertex q 0 n).trans (NatTrans.congr_app hq₀ n)) (hK 0))
  · refine (SSet.ι₁_comp_assoc _ _).trans ?_
    refine Eq.trans ?_ ((closedCellsMap_relTwoRead φ (g ≫ bl) _ hgb hφg).symm.trans
      (congrArg (f₀ ≫ ·) ((congrArg (toRelTwo uP ≫ ·) hread).symm.trans
        (Category.assoc _ _ _).symm)))
    exact congrArg (toRelTwo uP ≫ ·) (lift_relTwoHomotopy (homotopyOf q) K hHK 1 _ _ hφg
      (fun n ↦ (homotopyOf_vertex q 1 n).trans (NatTrans.congr_app hq₁ n)) fun n ↦ (hK 1 n).trans
        (congrArg (fun t ↦ NatTrans.app t n) (by
          rw [← Category.assoc,
            CartesianMonoidalCategory.toUnit_unique (_ ≫ toUnit _) (toUnit _)])))
  · obtain ⟨b, hb, eb⟩ := exists_lift_whiskerRight_relTwoHomotopy (homotopyOf q) K hHK ha
    refine ⟨b, hb, ?_⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans ?_)
    rw [hc, eb]

include hι kR kV in
/-- **Joins with a natural restriction**: strict values moved from readings relative to the
strict closed cells are joined to those of a self-map of the closed cells by a strict homotopy
which on the strict closed cells is that of a given family of paths. -/
theorem exists_strictJoin (φ : P ⟶ P) {g : lineDiagram (gammaUnit P) ⟶ S}
    (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
    {q : lineDiagram (gammaUnit P) ⟶ Canon.pathDiagram R}
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ bl)
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = gammaLines φ ≫ g ≫ bl)
    (hqU : unitLines (gammaUnit P) ≫ q = (unitLines (gammaUnit P) ≫ g ≫ bl) ≫ constPaths _)
    {j : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶ S.obj (op ⦋1⦌)}
    {k : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)}
    (hk : j ≫ valueEnds S =
      k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    {D : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
      hoPullback (valueEnds S)
        ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌))}
    (hD₀ : SSet.ι₀ ≫ D = toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU)
    (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hk)
    (hD : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
      (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
      (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
      c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
        c ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU) :
    ∃ (G : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶ R.obj (op ⦋1⦌))
      (d : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
        V.obj (op ⦋0⦌) ⊗ V.obj (op ⦋0⦌)),
      SSet.ι₀ ≫ G = j ≫ bl.app (op ⦋1⦌) ∧
        SSet.ι₁ ≫ G =
          (closedCellsMap 2 (n := 0) φ).app (op (zeroIndex 0)) ≫ j ≫ bl.app (op ⦋1⦌) ∧
        G ≫ valueEnds R = d ≫ (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)) ∧
        ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
          (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
          (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
            c ▷ Δ[1] ≫ G = x ▷ Δ[1] ≫ (homotopyOf q).app (op ⦋1⦌) := by
  let uP := gammaUnit P
  have : SSet.KanComplex (R.obj (op ⦋1⦌)) := kR _
  have : SSet.KanComplex (R.obj (op ⦋0⦌)) := kR _
  have : SSet.KanComplex (V.obj (op ⦋0⦌)) := kV _
  have := kanComplex_tensor (R.obj (op ⦋0⦌)) (R.obj (op ⦋0⦌))
  have := kanComplex_tensor (V.obj (op ⦋0⦌)) (V.obj (op ⦋0⦌))
  have : SSet.KanComplex (hoPullback (valueEnds R)
      (e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌))) := kanComplex_hoPullback _ _
  let v := valueRead bl ι hι
  let f₀ := (closedCellsMap 2 (n := 0) φ).app (op (zeroIndex 0))
  obtain ⟨Q, hQ₀', hQ₁', hQ⟩ := exists_pathsReading bl ι hι φ hgU hq₀ hq₁ hqU
  have hQ₀ : SSet.ι₀ ≫ Q = SSet.ι₀ ≫ D ≫ v :=
    hQ₀'.trans ((congrArg (· ≫ v) hD₀.symm).trans (Category.assoc _ _ _))
  have hQ₁ : SSet.ι₁ ≫ Q = f₀ ≫ SSet.ι₀ ≫ D ≫ v :=
    hQ₁'.trans (congrArg (f₀ ≫ ·) ((congrArg (· ≫ v) hD₀.symm).trans (Category.assoc _ _ _)))
  obtain ⟨A, i, _, xi, ai, hai, hi, hfac⟩ := exists_strictCells (P := P)
  have hDv : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0))),
      (c ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ toRelTwo uP ≫ relTwoRead g (toUnit _) hgU) →
        c ▷ Δ[1] ≫ D ≫ v = fst _ _ ≫ c ≫ SSet.ι₀ ≫ D ≫ v := fun c hc ↦ by
    rw [reassoc_of% hc, reassoc_of% hD₀]
    rfl
  have hDi := hD i _ _ hai hi
  have hφi : ∃ (y : _) (b : _) (hy : y ≫ lineEnds uP = b ≫ ((relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit uP).app (op (lineLevel ⦋0⦌)))),
      (i ≫ f₀) ≫ toRelTwo uP = hoPullback.lift hy := by
    refine ⟨_, _, _, (Category.assoc _ _ _).trans ((congrArg (i ≫ ·)
      (closedCellsMap_app_toRelTwo φ
        (lineEnds_app (lineDiagramMap (u := uP) (u' := uP) _ _ (φ.naturality _)))
        (tensorHom_comp_congr (relUnit_app_map _ _ (φ.naturality _) _)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans
        (hoPullback.lift_map _ _ _ _ _ _))))⟩
  obtain ⟨y, b, hy, hyf⟩ := hφi
  obtain ⟨H, hH₀, hH₁, hHi⟩ := exists_homotopy_conjugate i Q ![D ≫ v, f₀ ▷ Δ[1] ≫ D ≫ v]
    hQ₀.symm ((SSet.ι₀_comp_assoc _ _).trans hQ₁.symm) fun v' ↦ by
      fin_cases v'
      · exact (hDv i hDi).trans rfl
      · change i ▷ Δ[1] ≫ f₀ ▷ Δ[1] ≫ D ≫ v = fst _ _ ≫ i ≫ SSet.ι₀ ≫ f₀ ▷ Δ[1] ≫ D ≫ v
        rw [← MonoidalCategory.comp_whiskerRight_assoc, hDv (i ≫ f₀) (hD _ y b hy hyf),
          SSet.ι₀_comp_assoc, Category.assoc]
  -- strictification
  let pr := e.app (op ⦋0⦌) ⊗ₘ e.app (op ⦋0⦌)
  obtain ⟨ρ, σ, hρσ, hρ⟩ := exists_strictReading (valueEnds R) pr
  have hend : hoPullback.lift hk ≫ v ≫ ρ = j ≫ bl.app (op ⦋1⦌) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_map _ _ _ _ _ _)).trans
      (hρ _))
  refine ⟨H ≫ ρ, H ≫ σ, ?_, ?_, ?_,
    fun {W} c x a ha hc ↦ ?_⟩
  · rw [reassoc_of% hH₀]
    change SSet.ι₁ ≫ (D ≫ v) ≫ _ = _
    rw [Category.assoc, reassoc_of% hD₁, hend]
  · rw [reassoc_of% hH₁]
    change SSet.ι₁ ≫ (f₀ ▷ Δ[1] ≫ D ≫ v) ≫ _ = _
    rw [Category.assoc, Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% hD₁, hend]
  · exact (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) hρσ).trans
      (Category.assoc _ _ _).symm)
  · obtain ⟨t, ht⟩ := hfac c x a ha hc
    obtain ⟨b', hb', eb⟩ := hQ c x a ha hc
    rw [ht, MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% hHi,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← ht, reassoc_of% eb, hρ]

end Join

end FusionFieldTheory.CosliceTwo
