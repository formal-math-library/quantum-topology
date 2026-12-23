import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreLevels

/-!
# The values of families of chains of algebras

A family, indexed by a simplicial set `L`, of chains of maps into the first power of a row is a map
of three variables to the row, by evaluation at the identity of `⟨1⟩`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.levelValue`: the map of three variables.
* `ComparisonTheorems.TCPresentation.levelValue_map`: it is natural in the level.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section Total

variable {O D L P : SSet.{u}}

/-- A family of maps of maps as a map of three variables. -/
noncomputable def totalMap (x : L ⟶ (ihom D).obj ((ihom O).obj P)) : (O ⊗ D) ⊗ L ⟶ P :=
  (α_ _ _ _).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry x)

/-- Restricting a family along a map of its index restricts the map of three variables. -/
theorem totalMap_comp {L' : SSet.{u}} (f : L' ⟶ L) (x : L ⟶ (ihom D).obj ((ihom O).obj P)) :
    totalMap (f ≫ x) = (O ⊗ D) ◁ f ≫ totalMap x := by
  simp [totalMap, MonoidalClosed.uncurry_natural_left]

/-- Composing the maps of a family with a map composes the map of three variables with it. -/
theorem totalMap_map {P' : SSet.{u}} (x : L ⟶ (ihom D).obj ((ihom O).obj P)) (φ : P ⟶ P') :
    totalMap (x ≫ (ihom D).map ((ihom O).map φ)) = totalMap x ≫ φ := by
  simp [totalMap, MonoidalClosed.uncurry_natural_right]

/-- Precomposing the maps of a family precomposes the map of three variables. -/
theorem totalMap_pre {O' D' : SSet.{u}} (x : L ⟶ (ihom D).obj ((ihom O).obj P)) (a : O' ⟶ O)
    (d : D' ⟶ D) : totalMap (x ≫ (ihom D).map ((MonoidalClosed.pre a).app P) ≫
      (MonoidalClosed.pre d).app ((ihom O').obj P)) = (a ⊗ₘ d) ▷ L ≫ totalMap x := by
  rw [totalMap, totalMap, ← Category.assoc x, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_pre_app]
  simp [MonoidalCategory.tensorHom_def']

/-- A map of three variables determines the family. -/
theorem totalMap_injective :
    Function.Injective (totalMap : (L ⟶ (ihom D).obj ((ihom O).obj P)) → _) := fun x y h => by
  refine MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective ?_)
  exact (cancel_epi (α_ _ _ _).hom).1 h

end Total

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The product of the shape of the algebras at a multi-index and of the simplex of the chains. -/
noncomputable abbrev chainDomain (n m : ℕ) (K : Fin (n + 1 + m) → SimplexCategory) : SSet.{u} :=
  NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⊗
    SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))

/-- The map between the shapes of a map of multi-indices. -/
noncomputable abbrev chainDomainMap {K K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K) :
    chainDomain.{u} n m K' ⟶ chainDomain n m K :=
  (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map w)) ⊗ₘ
    SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map w (Fin.last n))

variable {K : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The value, at the identity of `⟨1⟩`, of a family of chains of maps into the first power of a
row. -/
noncomputable def levelValue (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) :
    chainDomain n m K ⊗ L ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  totalMap (P := rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)) x ≫ rowEval 𝒱 (1 : ℕ) _

/-- The value is natural in the index of the family. -/
theorem levelValue_comp {L' : SSet.{u}} (f : L' ⟶ L)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) :
    levelValue (f ≫ x) = chainDomain n m K ◁ f ≫ levelValue x :=
  (congrArg (· ≫ _) (totalMap_comp f _)).trans (Category.assoc _ _ _)

/-- The value is natural in the multi-index. -/
theorem levelValue_map {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) :
    levelValue (x ≫ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).map w.op) =
      chainDomainMap w ▷ L ≫ levelValue x ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op := by
  let l := (dropFunctor (n + 1) m).obj K
  let l' := (dropFunctor (n + 1) m).obj K'
  let φ : rowBase 𝒱 n (1 : ℕ) l ⟶ rowBase 𝒱 n (1 : ℕ) l' :=
    (ihom _).map (𝒱.map ((dropFunctor (n + 1) m).map w).op) ▷ NDelta.{u} n
  have h : levelValue (x ≫ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).map w.op) =
      (chainDomainMap w ▷ L ≫ totalMap (P := rowBase 𝒱 n (1 : ℕ) l) x ≫ φ) ≫
        rowEval 𝒱 (1 : ℕ) l' := by
    refine congrArg (· ≫ rowEval 𝒱 (1 : ℕ) l') ?_
    refine Eq.trans ?_ ((totalMap_pre (x ≫ (ihom _).map ((ihom _).map φ)) _ _).trans
      (congrArg (_ ≫ ·) (totalMap_map (P := rowBase 𝒱 n (1 : ℕ) l) x φ)))
    exact congrArg totalMap (Category.assoc _ _ _).symm
  rw [h, levelValue, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) (rowEval_naturality (1 : ℕ) _)

end ComparisonTheorems.TCPresentation
