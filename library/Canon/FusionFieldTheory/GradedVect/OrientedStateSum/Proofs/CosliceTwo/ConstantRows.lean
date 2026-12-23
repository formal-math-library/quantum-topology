import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Base
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows
import Canon.CobordismGeneral.Values.Proofs.Targets.Retraction
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# The total simplicial space of a functor constant in the horizontal direction

A symmetric monoidal Segal space regarded as constant in the first direction is a cartesian
target, and restriction from squares to triangles identifies it with its total simplicial space.
With the extension by a constant second direction this is the base of an undercategory taken in
two stages.

## Main definitions

* `FusionFieldTheory.Codiagonal.constantRows B`: `B` constant in the first direction.
* `FusionFieldTheory.Codiagonal.rowsUnit B`: `B` in the total space of `constantRows B`.

## Main results

* `FusionFieldTheory.Codiagonal.isTarget_constantRows`
* `FusionFieldTheory.Codiagonal.isCartesian_constantRows`
* `FusionFieldTheory.Codiagonal.isWeakEquivalence_rowsUnit`, `mono_rowsUnit_app`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model levelMap vertexIndex)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The second entry of a pair of simplices, as a multi-index with one entry. -/
def lastEntry : (Fin 2 → SimplexCategory) ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ ↦ Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1

/-- A functor to simplicial spaces, constant in a first direction. -/
def constantRows (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  B ⋙ (Functor.whiskeringLeft _ _ _).obj lastEntry.op

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The maps of the extension are those of their second entries. -/
theorem constantRows_map_eq {r : ℕ} {q q' : Fin 2 → SimplexCategory} (v : q ⟶ q') :
    ((constantRows B).obj (r : SegalGamma)).map v.op =
      (B.obj (r : SegalGamma)).map (lastEntry.map v).op :=
  rfl

/-- The squares of the extension by a constant first direction are those of the extension by a
constant second one. -/
def squaresRowsIso (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    B ≅ squares (constantRows B) :=
  squaresIso B

/-- The natural map of a functor to simplicial spaces into the total simplicial space of its
extension by a constant first direction. -/
def rowsUnit (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) : B ⟶ obj (constantRows B) :=
  (squaresRowsIso B).hom ≫ ofSquares (constantRows B)

/-- A map is inverted by the second entry when that entry is an isomorphism. -/
theorem isIso_lastEntry_map {q q' : Fin 2 → SimplexCategory} (v : q ⟶ q') (h : IsIso (v 1)) :
    IsIso (lastEntry.map v) := by
  refine (isIso_pi_iff _).2 fun j ↦ ?_
  exact h

/-- The extension by a constant first direction is a target. -/
theorem isTarget_constantRows (hB : IsSymmetricMonoidal B) : IsTarget (constantRows B) where
  kan d := kanComplex_of_isSymmetricMonoidal hB d.1 _
  special m k := hB.2 m (op (lastEntry.obj k.unop))
  segal r i k := by
    have := kanComplex_of_isSymmetricMonoidal hB (r : SegalGamma) (lastEntry.obj k)
    change IsSegalSpace ((sliceFunctor i k ⋙ lastEntry).op ⋙ B.obj (r : SegalGamma))
    fin_cases i
    · have e : sliceFunctor (0 : Fin 2) k ⋙ lastEntry =
          (Functor.const SimplexCategory).obj (lastEntry.obj k) :=
        Functor.pi_ext _ _ fun _ ↦ rfl
      have hc : ((Functor.const SimplexCategory).obj (lastEntry.obj k)).op ⋙
          B.obj (r : SegalGamma) = (Functor.const SimplexCategoryᵒᵖ).obj
            ((B.obj (r : SegalGamma)).obj (op (lastEntry.obj k))) :=
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp
      change IsSegalSpace ((sliceFunctor (0 : Fin 2) k ⋙ lastEntry).op ⋙ B.obj (r : SegalGamma))
      rw [e, hc]
      exact isSegalSpace_const _
    · have e : sliceFunctor (1 : Fin 2) k ⋙ lastEntry = sliceFunctor (0 : Fin 1) (zeroIndex 1) :=
        Functor.pi_ext _ _ fun j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          rfl
      change IsSegalSpace ((sliceFunctor (1 : Fin 2) k ⋙ lastEntry).op ⋙ B.obj (r : SegalGamma))
      rw [e]
      exact (hB.1 r).1 0 (zeroIndex 1)

/-- The extension by a constant first direction is cartesian. -/
theorem isCartesian_constantRows (hB : IsSymmetricMonoidal B) :
    IsCartesian (constantRows B) := by
  intro r q
  simp only [CobordismLow.Local.uncurry_map_vertexIndex]
  have h₁ := isIso_lastEntry_map (vertexHom (colVertices q)) ⟨𝟙 _, rfl, rfl⟩
  have h₂ := isIso_lastEntry_map (vertexHom (pointRowVertices q))
    ⟨𝟙 _, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _)), SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))⟩
  have : ∀ k, SSet.KanComplex (((constantRows B).obj (r : SegalGamma)).obj (op k)) := fun k ↦
    kanComplex_of_isSymmetricMonoidal hB (r : SegalGamma) (lastEntry.obj k)
  have hiso : ∀ {q q' : Fin 2 → SimplexCategory} (v : q ⟶ q'), IsIso (lastEntry.map v) →
      IsIso (((constantRows B).obj (r : SegalGamma)).map v.op) := fun v _ ↦
    Functor.map_isIso (B.obj (r : SegalGamma)) (lastEntry.map v).op
  have := hiso (vertexHom (colVertices q)) h₁
  have := hiso (vertexHom (pointRowVertices q)) h₂
  refine (isHomotopyPullback_id_left
      (((constantRows B).obj (r : SegalGamma)).map (vertexHom (pointColVertices q)).op)).of_isIso
    (inv (((constantRows B).obj (r : SegalGamma)).map (vertexHom (colVertices q)).op)) (𝟙 _)
    (inv (((constantRows B).obj (r : SegalGamma)).map (vertexHom (pointRowVertices q)).op)) (𝟙 _)
    (by simp) ?_ (by simp) (by simp)
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, constantRows_map_eq, constantRows_map_eq]
  congr 2

/-- The unit followed by restriction to a rectangle whose second side is invertible is a weak
equivalence. -/
theorem isWeakEquivalence_rowsUnit_restrict (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (r : ℕ)
    {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) [IsIso g] :
    IsWeakEquivalence (((rowsUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫
      restrict (constantRows B) r f g h) := by
  have hi : IsIso (lastEntry.map (planeHom f g)) :=
    isIso_lastEntry_map _ (inferInstanceAs (IsIso g))
  have h₂ : IsWeakEquivalence
      (((constantRows B).obj (r : SegalGamma)).map (planeHom f g).op) :=
    @isWeakEquivalence_of_isIso _ _ _
      (Functor.map_isIso (B.obj (r : SegalGamma)) (lastEntry.map (planeHom f g)).op)
  have e := congrArg
    (((squaresRowsIso B).hom.app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫ ·)
    (ofSquares_restrict (constantRows B) r f g h)
  exact ((Category.assoc _ _ _).trans e).symm ▸
    ((isWeakEquivalence_of_isIso _).comp (h₂.comp
      (isWeakEquivalence_toLevels (constantRows B) r _)))

/-- The map to the levels of the replacement is injective. -/
theorem mono_toLevels_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (d : (Fin 2 → SimplexCategory)ᵒᵖ) : Mono ((toLevels C r).app d) := by
  have := CobordismGeneral.Values.mono_unit (Functor.uncurry.obj C)
  exact inferInstanceAs
    (Mono ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app ((r : SegalGamma), d)))

/-- The unit is injective on every level. -/
theorem mono_rowsUnit_app (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (r : ℕ)
    (n : SimplexCategory) :
    Mono (((rowsUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj n))) := by
  let f : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n (Fin.last _)
  have hb : IsBelow f (𝟙 n) := fun _ _ ↦ Fin.le_last _
  suffices h : Mono (((rowsUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫
      restrict (constantRows B) r f (𝟙 n) hb) from
    mono_of_mono _ (restrict (constantRows B) r f (𝟙 n) hb)
  have e := congrArg
    (((squaresRowsIso B).hom.app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫ ·)
    (ofSquares_restrict (constantRows B) r f (𝟙 n) hb)
  have : IsIso (lastEntry.map (planeHom f (𝟙 n))) :=
    isIso_lastEntry_map _ (inferInstanceAs (IsIso (𝟙 n)))
  have hi : Mono (((constantRows B).obj (r : SegalGamma)).map (planeHom f (𝟙 n)).op) :=
    @IsIso.mono_of_iso _ _ _ _ _
      (Functor.map_isIso (B.obj (r : SegalGamma)) (lastEntry.map (planeHom f (𝟙 n))).op)
  refine ((Category.assoc _ _ _).trans e).symm ▸ ?_
  exact mono_comp' inferInstance (mono_comp' hi
    (mono_toLevels_app (constantRows B) r (op (pairIndex ⦋0⦌ n))))

/-- A functor to simplicial spaces is weakly equivalent to the total simplicial space of its
extension by a constant first direction. -/
theorem isWeakEquivalence_rowsUnit (hB : IsSymmetricMonoidal B) (r : SegalGamma)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (((rowsUnit B).app r).app k) := by
  have hC := isTarget_constantRows hB
  let φ := Functor.whiskerLeft lineFunctor.op ((rowsUnit B).app r)
  have hX : IsSegalSpace (lineFunctor.op ⋙ B.obj r) := by
    have h : sliceFunctor (0 : Fin 1) (zeroIndex 1) = lineFunctor :=
      congrArg Functor.pi' (funext fun j ↦ if_pos (Subsingleton.elim j 0))
    have := (hB.1 r).1 0 (zeroIndex 1)
    rwa [NUpleSimplicialSpace.slice, h] at this
  have hY : IsSegalSpace (total (constantRows B) r) :=
    isSegalSpace_total hC (isCartesian_constantRows hB)
  have h₀ : IsWeakEquivalence (φ.app (op ⦋0⦌)) := by
    have := isIso_restrict_zero (constantRows B) r
    exact (isWeakEquivalence_of_isIso _).of_comp_right
      (isWeakEquivalence_rowsUnit_restrict B r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))
  have h₁ : IsWeakEquivalence (φ.app (op ⦋1⦌)) := by
    refine IsWeakEquivalence.of_comp_right ?_
      (isWeakEquivalence_rowsUnit_restrict B r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
        (isBelow_const_last _ _))
    have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
    have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
    have hv : IsWeakEquivalence (levMap (constantRows B) r
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) := by
      have hn := (toLevels (constantRows B) r).naturality
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op
      have hi : IsIso (((constantRows B).obj (r : SegalGamma)).map
          (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op) := by
        rw [constantRows_map_eq]
        have := isIso_lastEntry_map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))
          (inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory))))
        exact Functor.map_isIso (B.obj (r : SegalGamma)) _
      exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLevels (constantRows B) r _)
        (hn ▸ (isWeakEquivalence_of_isIso _).comp
          (isWeakEquivalence_toLevels (constantRows B) r _))
    have : Fibration (levMap (constantRows B) r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) :=
      fibration_levMap_vertex hC 1
    exact isWeakEquivalence_of_isPullback_fibration (isPullback_edge _ r) hv
  have hall := isWeakEquivalence_app_of_isSegalSpace φ hX hY h₀ h₁ (k.unop 0).len
  have he := ((rowsUnit B).app r).naturality (lineIso.app k.unop).hom.op
  exact IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((B.obj r).map (lineIso.app k.unop).hom.op))
    (he.symm ▸ hall.comp (@isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso _ _)))

end FusionFieldTheory.Codiagonal
