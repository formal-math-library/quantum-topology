import Canon.CategoryTheory.Presentable.DGCategory.Linearity
import Canon.Lemmas.SSet.NerveAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Tests for linear functors up to homotopy

On nerves the rules are those of a linear functor between categories with an action. So the nerve of
a linear functor obeys them. A monoid acts trivially on every category, and then a linear structure
on the identity functor of a commutative monoid is a homomorphism to this monoid.
-/

namespace AdditionalLemmas.LinearitySanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet NerveAction

universe u

variable {E D K : Type u} [Category.{u} E] [Category.{u} D] [Category.{u} K] {T : E × E ⥤ E}
  {U : E} {A : E × D ⥤ D} {B : E × K ⥤ K}
  (β : (prod.associativity E E D).inverse ⋙ T.prod (𝟭 D) ⋙ A ⟶ (𝟭 E).prod A ⋙ A)
  (l : Prod.sectR U D ⋙ A ⟶ 𝟭 D)
  (γ : (prod.associativity E E K).inverse ⋙ T.prod (𝟭 K) ⋙ B ⟶ (𝟭 E).prod B ⋙ B)
  (k : Prod.sectR U K ⋙ B ⟶ 𝟭 K) (F : D ⥤ K) (η : A ⋙ F ⟶ (𝟭 E).prod F ⋙ B)

/-- Two simplices of nerves form a simplex of the nerve of the product. -/
def nervePair (E D : Type u) [Category.{u} E] [Category.{u} D] : nerve E ⊗ nerve D ⟶ nerve (E × D)
    where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- The nerve of the functor `F`, with the comparison given by the natural transformation `η`, is
linear for the nerves of the actions `A` and `B`. -/
def NerveIsLinear : Prop :=
  IsLinear (t := nerveTwo T) (u := nerveEquiv.symm U) (a := nerveTwo A) (b := nerveTwo B)
    (homotopyOn (nerveTriple E E D) β rfl rfl) (homotopyOn (𝟙 _) l (lift_const_left A U) rfl)
    (homotopyOn (nerveTriple E E K) γ rfl rfl) (homotopyOn (𝟙 _) k (lift_const_left B U) rfl)
    (F := nerveMap F) (homotopyOn (nervePair E D) η rfl rfl)

/-- The nerve of `F` takes the edge with the morphism `f` to that with the morphism `F f`. -/
theorem homEquiv_map {x y : (nerve D) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap f F

/-- On nerves the rules are those of a linear functor in category theory. -/
theorem nerveIsLinear_iff : NerveIsLinear β l γ k F η ↔
    (∀ (x y : E) (m : D), F.map (β.app (x, y, m)) ≫ η.app (x, A.obj (y, m)) ≫
      B.map (Prod.mkHom (𝟙 x) (η.app (y, m))) = η.app (T.obj (x, y), m) ≫ γ.app (x, y, F.obj m)) ∧
    ∀ m : D, η.app (U, m) ≫ k.app (F.obj m) = F.map (l.app m) := by
  have hβ (x y : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) : nerve.homEquiv
      ((homotopyOn (nerveTriple E E D) β rfl rfl).component (x, y, m)) =
        β.app (nerveEquiv x, nerveEquiv y, nerveEquiv m) :=
    (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hγ (x y : (nerve E) _⦋0⦌) (m : (nerve K) _⦋0⦌) : nerve.homEquiv
      ((homotopyOn (nerveTriple E E K) γ rfl rfl).component (x, y, m)) =
        γ.app (nerveEquiv x, nerveEquiv y, nerveEquiv m) :=
    (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hη (x : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) : nerve.homEquiv
      ((homotopyOn (nervePair E D) η rfl rfl).component (x, m)) =
        η.app (nerveEquiv x, nerveEquiv m) :=
    (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hl (m : (nerve D) _⦋0⦌) : nerve.homEquiv
      ((homotopyOn (𝟙 _) l (lift_const_left A U) rfl).component m) = l.app (nerveEquiv m) :=
    (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hk (m : (nerve K) _⦋0⦌) : nerve.homEquiv
      ((homotopyOn (𝟙 _) k (lift_const_left B U) rfl).component m) = k.app (nerveEquiv m) :=
    (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hp (x y : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) := pentagon_nerve_iff
    ((homEquiv_map F _).trans (congrArg F.map (hβ x y m)))
    (hη x ((nerveTwo A).app _ (y, m)))
    ((homEquiv_mapEdge B _ _).trans (congrArg B.map
      (congrArg₂ Prod.mkHom (nerve.homEquiv_id x) (hη y m))))
    (hη ((nerveTwo T).app _ (x, y)) m) (hγ x y ((nerveMap F).app _ m))
  have ht (m : (nerve D) _⦋0⦌) := triangle_nerve_iff
    (hη ((const (nerveEquiv.symm U) : nerve D ⟶ nerve E).app _ m) m)
    (hk ((nerveMap F).app _ m)) ((homEquiv_map F _).trans (congrArg F.map (hl m)))
  refine ⟨fun h => ⟨fun x y m => ?_, fun m => ?_⟩, fun h => ⟨fun x y m => ?_, fun m => ?_⟩⟩
  · exact (hp (nerveEquiv.symm x) (nerveEquiv.symm y) (nerveEquiv.symm m)).1
      (h.associativity _ _ _)
  · exact (ht (nerveEquiv.symm m)).1 (h.unit _)
  · exact (hp x y m).2 (h.1 _ _ _)
  · exact (ht m).2 (h.2 _)

section Linear

open MonoidalLeftAction Functor.OplaxLeftLinear

variable (E D K : Type u) [Category.{u} E] [MonoidalCategory E] [Category.{u} D]
  [MonoidalLeftAction E D] [Category.{u} K] [MonoidalLeftAction E K]

/-- The associativity of an action of a monoidal category, as a natural transformation. -/
def actionAssoc : (prod.associativity E E D).inverse ⋙ (tensor E).prod (𝟭 D) ⋙ actionFunctor E D ⟶
    (𝟭 E).prod (actionFunctor E D) ⋙ actionFunctor E D where
  app p := (αₗ p.1 p.2.1 p.2.2).hom
  naturality _ _ f := actionAssocIso_hom_naturality f.1 f.2.1 f.2.2

/-- The unit of an action of a monoidal category, as a natural transformation. -/
def actionUnit : Prod.sectR (𝟙_ E) D ⋙ actionFunctor E D ⟶ 𝟭 D where
  app m := (λₗ m).hom
  naturality _ _ f := (congrArg (· ≫ _) (id_actionHom _ f)).trans
    (actionUnitIso_hom_naturality f).symm

/-- The comparison of a linear functor, as a natural transformation. -/
def linearComparison (F : D ⥤ K) [F.OplaxLeftLinear E] :
    actionFunctor E D ⋙ F ⟶ (𝟭 E).prod F ⋙ actionFunctor E K where
  app p := δₗ F p.1 p.2
  naturality p q f := by
    change F.map (f.1 ⊙ₗₘ f.2) ≫ δₗ F q.1 q.2 = δₗ F p.1 p.2 ≫ (f.1 ⊙ₗₘ F.map f.2)
    simp [actionHom_def]

/-- The nerve of a linear functor is linear. -/
theorem nerveIsLinear_of_linear (F : D ⥤ K) [F.OplaxLeftLinear E] :
    NerveIsLinear (T := tensor E) (actionAssoc E D) (actionUnit E D) (actionAssoc E K)
      (actionUnit E K) F (linearComparison E D K F) := by
  refine (nerveIsLinear_iff ..).2 ⟨fun x y m => ?_, fun m => δₗ_unitality_hom F m⟩
  exact (congrArg (F.map _ ≫ _ ≫ ·) (id_actionHom x _)).trans (δₗ_associativity F x y m).symm

end Linear

section Character

variable {H G : Type} [Monoid H] [CommMonoid G]

/-- A function from `H` to `G`, as a comparison on the identity functor of `G`, where `H` acts
trivially. -/
def scalarComparison (χ : H → G) : CategoryTheory.Prod.snd (Discrete H) (SingleObj G) ⋙ 𝟭 _ ⟶
    (𝟭 _).prod (𝟭 _) ⋙ CategoryTheory.Prod.snd (Discrete H) (SingleObj G) where
  app p := χ p.1.as
  naturality p q g := by
    change χ q.1.as * (g.2 : G) = (g.2 : G) * χ p.1.as
    rw [Discrete.eq_of_hom g.1, mul_comm]

/-- Where a monoid `H` acts trivially on a commutative monoid `G`, a function from `H` to `G` makes
the identity functor linear exactly if it is a homomorphism. -/
theorem nerveIsLinear_scalar_iff (χ : H → G) :
    NerveIsLinear (T := tensor (Discrete H)) (U := 𝟙_ (Discrete H)) (cocycleAssoc fun _ _ => 1)
      (cocycleUnit H 1) (cocycleAssoc fun _ _ => 1) (cocycleUnit H 1) (𝟭 (SingleObj G))
        (scalarComparison χ) ↔ (∀ x y, χ (x * y) = χ x * χ y) ∧ χ 1 = 1 := by
  refine (nerveIsLinear_iff ..).trans (and_congr ⟨fun h x y => ?_, fun h x y m => ?_⟩
    ⟨fun h => ?_, fun h m => ?_⟩)
  · have h' : χ y * χ x * (1 : G) = 1 * χ (x * y) := h ⟨x⟩ ⟨y⟩ (SingleObj.star G)
    simpa [mul_comm] using h'.symm
  · change χ y.as * χ x.as * (1 : G) = 1 * χ (x.as * y.as)
    simp [h, mul_comm]
  · have h' : (1 : G) * χ 1 = 1 := h (SingleObj.star G)
    simpa using h'
  · change (1 : G) * χ 1 = 1
    simp [h]

end Character

end AdditionalLemmas.LinearitySanity
