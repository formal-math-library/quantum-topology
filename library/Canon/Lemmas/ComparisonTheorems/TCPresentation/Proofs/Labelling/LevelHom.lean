/-
Families of chains of algebras as maps of four variables to the rows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Values

/-!
# Families of chains of algebras as maps of four variables

A family, indexed by a simplicial set `L`, of chains of maps into the `k`-th power of a row is a map
of four variables to the row, together with a map to the base.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.levelHom`: the map of four variables.
* `ComparisonTheorems.TCPresentation.levelHom_map`: it is natural in the level.
* `ComparisonTheorems.TCPresentation.levelValue_eq`: its restriction to the identity of `⟨1⟩`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section Total

variable {U O D L P N : SSet.{u}}

/-- A family of maps of maps of maps as a map of four variables. -/
noncomputable def familyHom (x : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N))) :
    ((U ⊗ O) ⊗ D) ⊗ L ⟶ P :=
  (α_ U O D).hom ▷ L ≫ (α_ U (O ⊗ D) L).hom ≫ MonoidalClosed.uncurry (totalMap x ≫ fst _ _)

/-- The map of four variables is natural in the index of the family. -/
theorem familyHom_comp {L' : SSet.{u}} (f : L' ⟶ L)
    (x : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N))) :
    familyHom (f ≫ x) = ((U ⊗ O) ⊗ D) ◁ f ≫ familyHom x := by
  rw [familyHom, familyHom, totalMap_comp, Category.assoc, MonoidalClosed.uncurry_natural_left]
  simp

/-- The map of four variables is natural in the target. -/
theorem familyHom_map {P' : SSet.{u}}
    (x : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N))) (φ : P ⟶ P') :
    familyHom (x ≫ (ihom D).map ((ihom O).map ((ihom U).map φ ▷ N))) = familyHom x ≫ φ := by
  rw [familyHom, familyHom, totalMap_map, Category.assoc,
    CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc (totalMap x),
    MonoidalClosed.uncurry_natural_right]
  simp

/-- The map of four variables is natural in the other variables. -/
theorem familyHom_pre {O' D' : SSet.{u}}
    (x : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N))) (a : O' ⟶ O) (d : D' ⟶ D) :
    familyHom (x ≫ (ihom D).map ((MonoidalClosed.pre a).app _) ≫
      (MonoidalClosed.pre d).app ((ihom O').obj _)) = ((U ◁ a) ⊗ₘ d) ▷ L ≫ familyHom x := by
  rw [familyHom, familyHom, totalMap_pre, Category.assoc, MonoidalClosed.uncurry_natural_left]
  simp [MonoidalCategory.tensorHom_def]

/-- A map of four variables and the map to the base determine the family. -/
theorem familyHom_injective {x y : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N))}
    (h : familyHom x = familyHom y) (h' : totalMap x ≫ snd _ _ = totalMap y ≫ snd _ _) : x = y :=
  totalMap_injective (CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective
    ((cancel_epi (α_ U (O ⊗ D) L).hom).1 ((cancel_epi ((α_ U O D).hom ▷ L)).1 h))) h')

end Total

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The product of the pointed finite sets under `⟨k⟩`, of the shape of the algebras at a
multi-index and of the simplex of the chains. -/
noncomputable abbrev levelDomain (n m : ℕ) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) : SSet.{u} :=
  (gammaUnder.{u}.obj (op k) ⊗
      NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) ⊗
    SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))

/-- The map between these products of a map of multi-indices. -/
noncomputable abbrev levelDomainMap (k : SegalGamma) {K K' : Fin (n + 1 + m) → SimplexCategory}
    (w : K' ⟶ K) : levelDomain.{u} n m k K' ⟶ levelDomain n m k K :=
  (gammaUnder.{u}.obj (op k) ◁
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map w))) ⊗ₘ
    SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map w (Fin.last n))

variable {k : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- A family of chains of maps into the `k`-th power of a row as a map of four variables. -/
noncomputable def levelHom (x : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)) :
    levelDomain n m k K ⊗ L ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  familyHom (N := NDelta.{u} n) x

/-- The map to the base that belongs to a family of chains of maps into the powers of a row. -/
noncomputable def levelBase (x : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)) :
    chainDomain n m K ⊗ L ⟶ NDelta.{u} n :=
  totalMap (P := rowBase 𝒱 n k ((dropFunctor (n + 1) m).obj K)) x ≫ snd _ _

/-- A family is determined by its two maps. -/
theorem levelHom_ext {x y : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)}
    (h : levelHom x = levelHom y) (h' : levelBase x = levelBase y) : x = y :=
  familyHom_injective h h'

/-- The map of four variables is natural in the index of the family. -/
theorem levelHom_comp {L' : SSet.{u}} (f : L' ⟶ L)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)) :
    levelHom (f ≫ x) = levelDomain n m k K ◁ f ≫ levelHom x :=
  familyHom_comp f _

/-- The map of four variables is natural in the multi-index. -/
theorem levelHom_map {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)) :
    levelHom (x ≫ ((rowsAmbient 𝒱 n).obj k).map w.op) =
      levelDomainMap k w ▷ L ≫ levelHom x ≫ 𝒱.map ((dropFunctor (n + 1) m).map w).op := by
  refine Eq.trans ?_ ((familyHom_pre (N := NDelta.{u} n) (x ≫ (ihom _).map ((ihom _).map
    ((ihom _).map (𝒱.map ((dropFunctor (n + 1) m).map w).op) ▷ NDelta.{u} n))) _ _).trans
      (congrArg (_ ≫ ·) (familyHom_map (N := NDelta.{u} n) x _)))
  exact congrArg (familyHom (N := NDelta.{u} n)) (Category.assoc _ _ _).symm

/-- The map to the base is natural in the multi-index. -/
theorem levelBase_map {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
    (x : L ⟶ ((rowsAmbient 𝒱 n).obj k).obj (op K)) :
    levelBase (x ≫ ((rowsAmbient 𝒱 n).obj k).map w.op) =
      chainDomainMap w ▷ L ≫ levelBase x := by
  let l := (dropFunctor (n + 1) m).obj K
  let φ := (ihom (gammaUnder.{u}.obj (op k))).map
    (𝒱.map ((dropFunctor (n + 1) m).map w).op) ▷ NDelta.{u} n
  have h : levelBase (x ≫ ((rowsAmbient 𝒱 n).obj k).map w.op) =
      (chainDomainMap w ▷ L ≫ totalMap (P := rowBase 𝒱 n k l) x ≫ φ) ≫ snd _ _ := by
    refine congrArg (· ≫ snd _ _) ?_
    refine Eq.trans ?_ ((totalMap_pre (x ≫ (ihom _).map ((ihom _).map φ)) _ _).trans
      (congrArg (_ ≫ ·) (totalMap_map (P := rowBase 𝒱 n k l) x φ)))
    exact congrArg totalMap (Category.assoc _ _ _).symm
  rw [h, levelBase, Category.assoc, Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) (CartesianMonoidalCategory.whiskerRight_snd _ _)

/-- The inclusion at the identity of `⟨1⟩`. -/
noncomputable abbrev atIdentity (n m : ℕ) (K : Fin (n + 1 + m) → SimplexCategory) :
    chainDomain.{u} n m K ⟶ levelDomain n m (1 : ℕ) K :=
  lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ▷ _

/-- The value at the identity of `⟨1⟩` is the restriction of the map of four variables. -/
theorem levelValue_eq (x : L ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) :
    levelValue x = atIdentity n m K ▷ L ≫ levelHom x := by
  let y := totalMap (P := rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)) x ≫ fst _ _
  have h : levelValue x = y ≫ evalAt (gammaIdentity (1 : ℕ)) _ := (Category.assoc _ _ _).symm
  have h' : y ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) =
      lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ _ ◁ y :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [h, evalAt, ← Category.assoc, h', Category.assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id]
  change _ = atIdentity n m K ▷ L ≫ (α_ _ _ _).hom ▷ L ≫ (α_ _ _ _).hom ≫ MonoidalClosed.uncurry y
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ MonoidalClosed.uncurry y)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end ComparisonTheorems.TCPresentation
