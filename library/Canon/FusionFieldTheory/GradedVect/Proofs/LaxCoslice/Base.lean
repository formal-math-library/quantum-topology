import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Completeness
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.SegalLevels
import Canon.Lemmas.HigherCat.ExtensionFoldSegal

/-!
# The total simplicial space of a functor constant in the vertical direction

A symmetric monoidal Segal space regarded as constant in a second direction is a cartesian
target, and restriction from squares to triangles identifies it with its total simplicial space:
a natural weak equivalence. Maps to such a functor give maps of total simplicial spaces to it.

## Main definitions

* `FusionFieldTheory.Codiagonal.constantColumns B`: `B` constant in the second direction.
* `FusionFieldTheory.Codiagonal.baseUnit B`: `B` in the total space of `constantColumns B`.

## Main results

* `FusionFieldTheory.Codiagonal.isTarget_constantColumns`
* `FusionFieldTheory.Codiagonal.isCartesian_constantColumns`
* `FusionFieldTheory.Codiagonal.isWeakEquivalence_baseUnit`
* `FusionFieldTheory.Codiagonal.isSymmetricMonoidalComplete_base`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model levelMap vertexIndex)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A functor to simplicial spaces, constant in a second direction. -/
def constantColumns (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  B ⋙ (Functor.whiskeringLeft _ _ _).obj (initFunctor 1).op

/-- A functor to simplicial spaces is the squares of its extension by a constant direction. -/
def squaresIso (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) : B ≅ squares (constantColumns B) :=
  NatIso.ofComponents
    (fun r ↦ NatIso.ofComponents
      (fun k ↦ (B.obj r).mapIso (Iso.op (lineIso.app k.unop)).symm)
      fun {k k'} u ↦ by
        change _ = (B.obj r).map _ ≫
          ((B.map (𝟙 r)).app _ ≫ (B.obj r).map (lineFunctor.map (u.unop 0)).op)
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
        exact ((B.obj r).map_comp u (lineIso.app k'.unop).inv.op).symm.trans
          ((congrArg (B.obj r).map
            (Quiver.Hom.unop_inj (lineIso.inv.naturality u.unop).symm)).trans
            ((B.obj r).map_comp (lineIso.app k.unop).inv.op (lineFunctor.map (u.unop 0)).op)))
    fun {r r'} f ↦ by
      refine NatTrans.ext (funext fun k ↦ ?_)
      change (B.map f).app k ≫ (B.obj r').map _ =
        (B.obj r).map _ ≫ ((B.map f).app _ ≫ (B.obj r').map (𝟙 _))
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact ((B.map f).naturality _).symm

/-- The natural map of a functor to simplicial spaces into the total simplicial space of its
extension by a constant direction. -/
def baseUnit (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) : B ⟶ obj (constantColumns B) :=
  (squaresIso B).hom ≫ ofSquares (constantColumns B)

/-- The levels of a functor to simplicial spaces are Kan complexes once it is symmetric
monoidal. -/
theorem kanComplex_of_isSymmetricMonoidal (hB : IsSymmetricMonoidal B) (r : SegalGamma)
    (k : Fin 1 → SimplexCategory) : SSet.KanComplex ((B.obj r).obj (op k)) := by
  have := ((hB.1 r).1 0 k).1 (k 0).len
  have e : k = (sliceFunctor (0 : Fin 1) k).obj ⦋(k 0).len⦌ := funext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  rw [e]
  exact this

/-- The extension by a constant direction is a target. -/
theorem isTarget_constantColumns (hB : IsSymmetricMonoidal B) : IsTarget (constantColumns B) where
  kan d := kanComplex_of_isSymmetricMonoidal hB d.1 _
  special m k := hB.2 m (op ((initFunctor 1).obj k.unop))
  segal _ := (NUpleSimplicialSpace.isNFoldSegal_extension
    (kanComplex_of_isSymmetricMonoidal hB _) (hB.1 _)).1

/-- The maps of the extension are those of their first entries. -/
theorem constantColumns_map_eq {r : ℕ} {q q' : Fin 2 → SimplexCategory} (v : q ⟶ q') :
    ((constantColumns B).obj (r : SegalGamma)).map v.op =
      (B.obj (r : SegalGamma)).map ((initFunctor 1).map v).op :=
  rfl

/-- The extension by a constant direction is cartesian. -/
theorem isCartesian_constantColumns (hB : IsSymmetricMonoidal B) :
    IsCartesian (constantColumns B) := by
  intro r q
  let M := fun {a b : Fin 2 → SimplexCategory} (v : a ⟶ b) ↦
    ((constantColumns B).obj (r : SegalGamma)).map v.op
  have h₁ : IsIso ((initFunctor 1).map (vertexHom (rowVertices q))) := by
    refine (isIso_pi_iff _).2 fun j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨𝟙 _, rfl, rfl⟩
  have h₂ : IsIso ((initFunctor 1).map (vertexHom (pointColVertices q))) := by
    refine (isIso_pi_iff _).2 fun j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨𝟙 _, ?_, ?_⟩ <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))
  simp only [CobordismLow.Local.uncurry_map_vertexIndex]
  have w : M (vertexHom (colVertices q)) ≫ M (vertexHom (pointColVertices q)) =
      M (vertexHom (rowVertices q)) ≫ M (vertexHom (pointRowVertices q)) := by
    simp only [M]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, constantColumns_map_eq,
      constantColumns_map_eq]
    congr 2
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    ext x
    rfl
  have hi₁ : IsIso (M (vertexHom (rowVertices q))) :=
    Functor.map_isIso (B.obj (r : SegalGamma)) ((initFunctor 1).map (vertexHom (rowVertices q))).op
  have hi₂ : IsIso (M (vertexHom (pointColVertices q))) :=
    Functor.map_isIso (B.obj (r : SegalGamma))
      ((initFunctor 1).map (vertexHom (pointColVertices q))).op
  have : SSet.KanComplex (((constantColumns B).obj (r : SegalGamma)).obj (op pointIndex)) :=
    kanComplex_of_isSymmetricMonoidal hB _ _
  have : SSet.KanComplex (((constantColumns B).obj (r : SegalGamma)).obj (op (rowIndex q))) :=
    kanComplex_of_isSymmetricMonoidal hB _ _
  let g := M (vertexHom (pointRowVertices q))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := M (vertexHom (rowVertices q))) (α := M (vertexHom (pointColVertices q)))
    (β := 𝟙 _) (γ := 𝟙 _) (a' := g) (b' := 𝟙 _) (f' := 𝟙 _) (g' := g)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _) (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) w ((Category.comp_id _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) w
    ((Category.comp_id _).trans (Category.id_comp _).symm)).2 ?_
  exact .of_isWeakEquivalence_lift ((Category.comp_id _).trans (Category.id_comp _).symm)
    (isWeakEquivalence_hoPullback_lift_id_left g)

/-- A functor to simplicial spaces is weakly equivalent to the total simplicial space of its
extension by a constant direction. -/
theorem isWeakEquivalence_baseUnit (hB : IsSymmetricMonoidal B) (r : SegalGamma)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (((baseUnit B).app r).app k) := by
  have hC := isTarget_constantColumns hB
  have hcart := isCartesian_constantColumns hB
  let φ := Functor.whiskerLeft lineFunctor.op ((baseUnit B).app r)
  have hX : IsSegalSpace (lineFunctor.op ⋙ B.obj r) := by
    have h : sliceFunctor (0 : Fin 1) (zeroIndex 1) = lineFunctor :=
      congrArg Functor.pi' (funext fun j ↦ if_pos (Subsingleton.elim j 0))
    have := (hB.1 r).1 0 (zeroIndex 1)
    rwa [NUpleSimplicialSpace.slice, h] at this
  have hY : IsSegalSpace (total (constantColumns B) r) := isSegalSpace_total hC hcart
  have hlev : ∀ n : SimplexCategory, IsWeakEquivalence
      (levelMap (constantColumns B) (Index.mk r (plane n))) := fun n ↦
    (Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_levelMap _ _)
  have key : ∀ (n a b : SimplexCategory) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g), IsIso f →
      IsWeakEquivalence (φ.app (op n) ≫ restrict (constantColumns B) r f g h) := by
    intro n a b f g h hf
    have e : φ.app (op n) ≫ restrict (constantColumns B) r f g h =
        (((squaresIso B).hom.app r).app (op (lineFunctor.obj n)) ≫
          (Functor.uncurry.obj (constantColumns B)).map (vertexIndex r (planeHom f g))) ≫
          levelMap (constantColumns B) (Index.mk r (pairIndex a b)) ≫
            (CobordismLow.Local.evalModel (constantColumns B)
              (Index.mk r (pairIndex a b))).hom := by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (((squaresIso B).hom.app r).app (op (lineFunctor.obj n)) ≫ ·) ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg
        (· ≫ (CobordismLow.Local.evalModel (constantColumns B) (Index.mk r (pairIndex a b))).hom)
        (CobordismLow.Local.levelMap_naturality (vertexIndex r (planeHom f g))))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (levelMap (constantColumns B) (Index.mk r (plane n)) ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine congrArg (· ≫ (CobordismLow.Local.evalModel (constantColumns B) _).hom) ?_
      exact (Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun u ↦ Canon.mapSpace.precomp u _) (boxLift_ι f g h))
    rw [e]
    have h₁ : IsIso ((initFunctor 1).map (planeHom f g)) := by
      refine (isIso_pi_iff _).2 fun j ↦ ?_
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hf
    have h₂ : IsIso ((Functor.uncurry.obj (constantColumns B)).map
        (vertexIndex r (planeHom f g))) := by
      rw [CobordismLow.Local.uncurry_map_vertexIndex, constantColumns_map_eq]
      exact Functor.map_isIso (B.obj (r : SegalGamma)) ((initFunctor 1).map (planeHom f g)).op
    exact ((isWeakEquivalence_of_isIso (((squaresIso B).hom.app r).app _)).comp
      (isWeakEquivalence_of_isIso
        ((Functor.uncurry.obj (constantColumns B)).map (vertexIndex r (planeHom f g))))).comp
      (((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_levelMap _ _)).comp
        (isWeakEquivalence_of_isIso _))
  have h₀ : IsWeakEquivalence (φ.app (op ⦋0⦌)) := by
    have := isIso_restrict_zero (constantColumns B) r
    exact (isWeakEquivalence_of_isIso _).of_comp_right
      (key ⦋0⦌ ⦋0⦌ ⦋0⦌ (𝟙 _) (𝟙 _) (isBelow_point _ _) inferInstance)
  have h₁ : IsWeakEquivalence (φ.app (op ⦋1⦌)) := by
    refine IsWeakEquivalence.of_comp_right ?_
      (key ⦋1⦌ ⦋1⦌ ⦋0⦌ (𝟙 _) _ (isBelow_const_zero _ _) inferInstance)
    have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
    have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
    have hv : IsWeakEquivalence (levMap (constantColumns B) r (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
      have hn := (toLevels (constantColumns B) r).naturality
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op
      have hi : IsIso (((constantColumns B).obj (r : SegalGamma)).map
          (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) := by
        rw [constantColumns_map_eq]
        have : IsIso ((initFunctor 1).map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) := by
          refine (isIso_pi_iff _).2 fun j ↦ ?_
          obtain rfl : j = 0 := Subsingleton.elim _ _
          exact inferInstanceAs (IsIso (𝟙 _))
        exact Functor.map_isIso (B.obj (r : SegalGamma)) _
      exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLevels (constantColumns B) r _)
        (hn ▸ (isWeakEquivalence_of_isIso _).comp
          (isWeakEquivalence_toLevels (constantColumns B) r _))
    have : Fibration (levMap (constantColumns B) r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :=
      fibration_levMap_column hC 0
    exact isWeakEquivalence_of_isPullback_fibration (isPullback_edge _ r).flip hv
  have hall := isWeakEquivalence_app_of_isSegalSpace φ hX hY h₀ h₁ (k.unop 0).len
  have he := ((baseUnit B).app r).naturality (lineIso.app k.unop).hom.op
  exact IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((B.obj r).map (lineIso.app k.unop).hom.op))
    (he.symm ▸ hall.comp (@isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso _ _)))

/-- The total simplicial space of the extension of a complete functor is complete. -/
theorem isSymmetricMonoidalComplete_base (hB : IsSymmetricMonoidalComplete B) :
    IsSymmetricMonoidalComplete (obj (constantColumns B)) := by
  have hC := isTarget_constantColumns hB.1
  exact ⟨isSymmetricMonoidal_obj hC (isCartesian_constantColumns hB.1), fun m ↦
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((baseUnit B).app m)
      (fun k ↦ isWeakEquivalence_baseUnit hB.1 m k)
      (fun k ↦ (hB.2 m).2.1 k.unop)
      (fun k ↦ kanComplex_obj hC (m, k))).1 (hB.2 m)⟩

end FusionFieldTheory.Codiagonal
