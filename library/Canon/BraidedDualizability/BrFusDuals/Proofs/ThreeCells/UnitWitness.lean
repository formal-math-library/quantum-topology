/-
Degenerate composition witnesses: composition of arrows with an identity.
-/
import Canon.HigherCat.HomSpace
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Degenerate composition witnesses

An arrow from `x` to `y` has two degenerate composition witnesses, with the arrow on one short
side and the long side and with an identity on the other short side. The other short side
factors through the based paths of objects at the repeated end, whose levels are contractible,
and at a based path the two witnesses agree.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.ThreeCells

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y z : X.Obj)

/-- Objects with a path to a given object. -/
def pathsTo : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (𝟙 (X.curry _⦋0⦌)) (X.objPoint y)

/-- The paths to an object form a fold Segal space. -/
theorem isNFoldSegal_pathsTo {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (y : X.Obj) : IsNFoldSegal (pathsTo X y) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋0⦌) (hX.curry_obj ⦋0⦌)
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The levels of the paths to an object are contractible. -/
theorem isWeakEquivalence_lift_id_pathsTo {X : NUpleSimplicialSpace.{u} (n + 1)} (y : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (lift ((𝟙 (pathsTo X y) : _ ⟶ _).app K) ((𝟙 (pathsTo X y) : _ ⟶ _).app K)) := by
  have h : IsWeakEquivalence (hoPullback.snd ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K)
      ((X.objPoint y).app K)) := by
    have : IsIso ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K) := inferInstance
    exact isWeakEquivalence_hoPullback_snd_of_isIso _ _
  let π : (pathsTo X y).obj K ⟶ Δ[0] := hoPullback.snd _ _
  have hπ : IsWeakEquivalence π := h
  have hf : IsWeakEquivalence (fst ((pathsTo X y).obj K) ((pathsTo X y).obj K)) := by
    have h₂ := isWeakEquivalence_tensorHom (isWeakEquivalence_id ((pathsTo X y).obj K)) hπ
    have : IsIso (fst ((pathsTo X y).obj K) (Δ[0] : SSet.{u})) :=
      ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
    have h₃ := h₂.comp (isWeakEquivalence_of_isIso (fst ((pathsTo X y).obj K) (Δ[0] : SSet.{u})))
    rwa [tensorHom_fst, Category.comp_id] at h₃
  exact IsWeakEquivalence.of_comp_right hf (by rw [lift_fst]; exact isWeakEquivalence_id _)

private theorem const_comp {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1)) (j : Fin (b + 1))
    (h : f.toOrderHom i = j := by decide +revert) :
    SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f = SimplexCategory.const ⦋0⦌ ⦋b⦌ j := by
  rw [SimplexCategory.const_comp]
  exact congrArg _ h

private theorem curry_map_const_comp {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1)) (j : Fin (b + 1))
    (h : f.toOrderHom i = j := by decide +revert) :
    X.curry.map f.op ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op =
      X.curry.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ j).op := by
  rw [← Functor.map_comp, ← op_comp, const_comp f i j h]

private theorem curry_map_const_const {b : ℕ} (i : Fin (b + 1)) :
    X.curry.map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op ≫
      X.curry.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ i).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp,
    show SimplexCategory.const ⦋0⦌ ⦋b⦌ i ≫ SimplexCategory.const ⦋b⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
      Subsingleton.elim _ _, op_id, X.curry.map_id]

/-- The source of an arrow, with its path. -/
def startPath : X.homSpace x y ⟶ pathsTo X x :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (𝟙 _) (fst _ _)
    (by simp) (by simp)

/-- The target of an arrow, with its path. -/
def endPath : X.homSpace x y ⟶ pathsTo X y :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (𝟙 _) (snd _ _)
    (by simp) (by simp)

/-- The identity arrow at the start of a path. -/
def pathArrow : pathsTo X y ⟶ X.homSpace y y :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (𝟙 _) (lift (𝟙 _) (𝟙 _))
    (by ext : 1 <;> simp [curry_map_const_const]) (by ext : 1 <;> simp)

/-- The degenerate witness with the arrow first. -/
def rightUnitWitness : X.homSpace x y ⟶ X.compSpace x y y :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.σ (1 : Fin 2)).op) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _) (snd _ _)))
    (by
      ext : 1
      · simp [curry_map_const_comp X (SimplexCategory.σ (1 : Fin 2)) 0 0]
      · ext : 1 <;> simp [curry_map_const_comp X (SimplexCategory.σ (1 : Fin 2)) 1 1,
          curry_map_const_comp X (SimplexCategory.σ (1 : Fin 2)) 2 1])
    (by ext : 1; · simp
        · ext : 1 <;> simp)

/-- The degenerate witness with the arrow second. -/
def leftUnitWitness : X.homSpace x y ⟶ X.compSpace x x y :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.σ (0 : Fin 2)).op) (𝟙 _)
    (lift (fst _ _) (𝟙 _))
    (by
      ext : 1
      · simp [curry_map_const_comp X (SimplexCategory.σ (0 : Fin 2)) 0 0]
      · ext : 1 <;> simp [curry_map_const_comp X (SimplexCategory.σ (0 : Fin 2)) 1 0,
          curry_map_const_comp X (SimplexCategory.σ (0 : Fin 2)) 2 1])
    (by ext : 1; · simp
        · ext : 1 <;> simp)

private theorem hoPullbackFunctor_map_id {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}}
    (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackFunctor.map (f := f) (g := g) (𝟙 F) (𝟙 G) (𝟙 H) (by simp) (by simp) = 𝟙 _ := by
  ext j : 2
  exact hoPullback.map_id _ _

private theorem map_δ_σ (i : Fin 3) (j : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌ := by decide +revert) :
    X.curry.map (SimplexCategory.σ j).op ≫ X.curry.δ i = 𝟙 _ := by
  rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, h, op_id, X.curry.map_id]

/-- The first side of a right unit witness is the arrow. -/
theorem rightUnitWitness_first : rightUnitWitness X x y ≫ X.compFirst x y y = 𝟙 _ := by
  unfold rightUnitWitness compFirst
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (hoPullbackFunctor.map_congr _ _ (map_δ_σ X 2 1) (Category.id_comp _) ?_).trans
    (hoPullbackFunctor_map_id _ _)
  ext : 1 <;> simp

/-- The long side of a right unit witness is the arrow. -/
theorem rightUnitWitness_composite : rightUnitWitness X x y ≫ X.compComposite x y y = 𝟙 _ := by
  unfold rightUnitWitness compComposite
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (hoPullbackFunctor.map_congr _ _ (map_δ_σ X 1 1) (Category.id_comp _) ?_).trans
    (hoPullbackFunctor_map_id _ _)
  ext : 1 <;> simp

/-- The second side of a right unit witness is an identity. -/
theorem rightUnitWitness_second :
    rightUnitWitness X x y ≫ X.compSecond x y y = endPath X x y ≫ pathArrow X y := by
  unfold rightUnitWitness compSecond endPath pathArrow
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    congr 2
    decide +revert
  · ext : 1 <;> simp

/-- The second side of a left unit witness is the arrow. -/
theorem leftUnitWitness_second : leftUnitWitness X x y ≫ X.compSecond x x y = 𝟙 _ := by
  unfold leftUnitWitness compSecond
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (hoPullbackFunctor.map_congr _ _ (map_δ_σ X 0 0) (Category.id_comp _) ?_).trans
    (hoPullbackFunctor_map_id _ _)
  simp

/-- The long side of a left unit witness is the arrow. -/
theorem leftUnitWitness_composite : leftUnitWitness X x y ≫ X.compComposite x x y = 𝟙 _ := by
  unfold leftUnitWitness compComposite
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (hoPullbackFunctor.map_congr _ _ (map_δ_σ X 1 0) (Category.id_comp _) ?_).trans
    (hoPullbackFunctor_map_id _ _)
  ext : 1 <;> simp

/-- The first side of a left unit witness is an identity. -/
theorem leftUnitWitness_first :
    leftUnitWitness X x y ≫ X.compFirst x x y = startPath X x y ≫ pathArrow X x := by
  unfold leftUnitWitness compFirst startPath pathArrow
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    congr 2
    decide +revert
  · ext : 1 <;> simp

/-- At the identity of a path the two witnesses agree. -/
theorem pathArrow_unitWitness :
    pathArrow X y ≫ leftUnitWitness X y y = pathArrow X y ≫ rightUnitWitness X y y := by
  rw [rightUnitWitness, leftUnitWitness, pathArrow]
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    congr 2
  · ext : 1 <;> simp

end BraidedDualizability.ThreeCells
