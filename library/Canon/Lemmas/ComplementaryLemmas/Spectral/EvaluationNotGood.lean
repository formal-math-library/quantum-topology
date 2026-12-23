import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscreteGood
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams

/-!
# Evaluation at the integers is not good

Let `X` and `Z` be abelian group objects among the functors from a category `J` to sets, seen as
functors to spaces.  The maps from `X` to `Z` are the maps of the underlying commutative monoids,
but they are not the maps of the underlying functors to spaces: if `X` is a point and `Z` is the
discrete group of the integers, there is one map from `X` to `Z`, and there are many maps of
functors.

## Main definitions

* `ComplementaryLemmas.Spectral.EvaluationNotGood.constantIntegers`: the discrete group of the integers.

## Main results

* `ComplementaryLemmas.Spectral.EvaluationNotGood.exists_app_eq`: if evaluation at an object is a homotopy
  equivalence, all maps of values extend to natural transformations.
* `ComplementaryLemmas.Spectral.EvaluationNotGood.not_isHomotopyEquivalence_constantIntegers`: evaluation
  at the lattice of the integers is not a homotopy equivalence.
-/

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace ComplementaryLemmas.Spectral.EvaluationNotGood

open LatticeFunctors FurtherNotions.YonedaRigid

/-- Let `F` be fully faithful. If evaluation at a vertex is a homotopy equivalence on the maps from
`F ∘ f` to `F ∘ g`, every edge from the value of `f` to that of `g` is homotopic to the component of
a homotopy from `f` to `g`. -/
theorem exists_component_eq {K C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
    (hF : Quasicategory.IsFullyFaithful F) {f g : K ⟶ C} {k : K _⦋0⦌}
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (SSet.evalAt D k)
      (diagramVertex (f ≫ F)) (diagramVertex (g ≫ F))))
    (ε : Edge (f.app _ k) (g.app _ k)) :
    ∃ (H : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g),
      Truncated.HomotopyCategory.homMk (MapEdge.component H h₀ h₁ k).toTruncated =
        Truncated.HomotopyCategory.homMk ε.toTruncated := by
  have e (q : K ⟶ C) : ((ihom K).map F).app _ (diagramVertex q) = diagramVertex (q ≫ F) :=
    ihom_map_app_diagramVertex _ _
  rw [← e, ← e] at h
  have h' := isHomotopyEquivalence_mapSpaceMap_comp (F := D) (g := SSet.evalAt D k)
    (isFullyFaithful_ihom_map hF K (diagramVertex f) (diagramVertex g)) h
  rw [InfinityFoundations.map_comp_evalAt] at h'
  let ε' := ε.ofEq (evalAt_app_diagramVertex f k).symm (evalAt_app_diagramVertex g k).symm
  obtain ⟨m, hm⟩ := (MappingClass.bijective_map_of_isHomotopyEquivalence _ h').2
    (Truncated.HomotopyCategory.homMk (ε'.map F).toTruncated)
  obtain ⟨E, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨H, h₀, h₁, rfl⟩ := exists_homotopyEdge_eq E
  refine ⟨H, h₀, h₁, CoherentNerve.homMk_congr_of_edge_eq (evalAt_app_homotopyEdge H h₀ h₁ k)
    (b := ε') rfl (evalAt_app_diagramVertex f k) (evalAt_app_diagramVertex g k) ?_⟩
  refine (MappingClass.bijective_map_of_isHomotopyEquivalence F (hF _ _)).1 ?_
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  refine Eq.trans ?_ (Truncated.mapHomotopyCategory_homMk _ _).symm
  exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans hm

variable {A J : Type (u + 1)} [Category.{u} A] [Category.{u} J] {X Z : A ⥤ J ⥤ Type u}

/-- The value of a functor of two variables at one object. -/
theorem curry_pairValues_app (a : A) :
    (MonoidalClosed.curry (pairValues X)).app _ (objectVertex a) =
      diagramVertex (nerveMap (X.obj a)) := by
  rw [← diagramVertex_homOfVertex_eq ((MonoidalClosed.curry (pairValues X)).app _ _),
    SSet.homOfVertex_curry_app]
  congr 1
  ext n x
  let y : ComposableArrows J n.unop.len := x
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  exact (congrArg (fun t => NatTrans.app t (y.obj i) ≫ (X.obj a).map (y.map f)) (X.map_id a)).trans
    (Category.id_comp _)

/-- If evaluation at an object `a` is a homotopy equivalence on the maps from `X` to `Z`, every
natural transformation from `X(a)` to `Z(a)` is the component of one from `X` to `Z`. -/
theorem exists_app_eq {a : A}
    {x z : ((ihom (nerve A)).obj ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u})) _⦋0⦌}
    (hx : homOfVertex x = discretePoints X) (hz : homOfVertex z = discretePoints Z)
    (h : InfinityFoundations.IsHomotopyEquivalence (SSet.homSpace.map (SSet.evalAt
      ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u}) (nerveEquiv.symm a)) x z))
    (s : X.obj a ⟶ Z.obj a) :
    ∃ τ : X ⟶ Z, τ.app a = s := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have e (Y : A ⥤ J ⥤ Type u) : discretePoints Y =
      MonoidalClosed.curry (pairValues Y) ≫ (ihom (nerve J)).map discreteMap :=
    MonoidalClosed.curry_natural_right _ _
  rw [← diagramVertex_homOfVertex_eq x, ← diagramVertex_homOfVertex_eq z, hx, hz, e, e] at h
  obtain ⟨H, h₀, h₁, hH⟩ := exists_component_eq (isFullyFaithful_ihom_map
    ((isFullyFaithful_iff (D := infinityCategoryOfSpaces.{u}) (F := discreteMap.{u})).1
      RepresentableTwoPoints.isFullyFaithful_discreteMap) (nerve J)) h
    ((homotopyEdge (nerveHomotopy s) (ι₀_nerveHomotopy s) (ι₁_nerveHomotopy s)).ofEq
      (curry_pairValues_app a).symm (curry_pairValues_app a).symm)
  have e₀ : nerve J ◁ (ι₀ : nerve A ⟶ _) = ι₀ ≫ (α_ (nerve J) (nerve A) Δ[1]).hom := rfl
  have e₁ : nerve J ◁ (ι₁ : nerve A ⟶ _) = ι₁ ≫ (α_ (nerve J) (nerve A) Δ[1]).hom := rfl
  obtain ⟨τ, hτ⟩ := DiscreteGood.exists_pairHomotopy_eq (X := X) (Z := Z)
    (H := (α_ (nerve J) (nerve A) Δ[1]).hom ≫ MonoidalClosed.uncurry H)
    (by
      rw [← Category.assoc, ← e₀, ← MonoidalClosed.uncurry_natural_left, h₀,
        MonoidalClosed.uncurry_curry])
    (by
      rw [← Category.assoc, ← e₁, ← MonoidalClosed.uncurry_natural_left, h₁,
        MonoidalClosed.uncurry_curry])
  refine ⟨τ, NatTrans.ext (funext fun j => ?_)⟩
  have hs : ComposableArrows.mk₁ ((τ.app a).app j) = ComposableArrows.mk₁ (s.app j) := by
    refine (DiscreteGood.component_pairHomotopy τ j a).symm.trans (Eq.trans ?_
      ((app_edge_eq_of_homMk_eq (SSet.evalAt (nerve (Type u)) (objectVertex j)) hH).trans
        ((evalAt_app_homotopyEdge _ (ι₀_nerveHomotopy s) (ι₁_nerveHomotopy s)
          (objectVertex j)).trans (component_nerveHomotopy s j))))
    rw [hτ]
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
    rw [comp_evalAt, MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc]
    rfl
  obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 hs
  simpa using h'

/-- Let `i` be a morphism from `a₀` to `a` that `X` sends to an epimorphism, and let `Z(a₀)` be
final. If there are two different maps from `X(a)` to `Z(a)`, evaluation at `a` is not a homotopy
equivalence on the maps from `X` to `Z`. -/
theorem not_isHomotopyEquivalence_evalAt {a₀ a : A} (i : a₀ ⟶ a) [Epi (X.map i)]
    (hZ : IsTerminal (Z.obj a₀)) {s s' : X.obj a ⟶ Z.obj a} (hs : s ≠ s')
    {x z : ((ihom (nerve A)).obj ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u})) _⦋0⦌}
    (hx : homOfVertex x = discretePoints X) (hz : homOfVertex z = discretePoints Z) :
    ¬ InfinityFoundations.IsHomotopyEquivalence (SSet.homSpace.map (SSet.evalAt
      ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u}) (nerveEquiv.symm a)) x z) := by
  intro h
  obtain ⟨τ, rfl⟩ := exists_app_eq hx hz h s
  obtain ⟨τ', rfl⟩ := exists_app_eq hx hz h s'
  refine hs ((cancel_epi (X.map i)).1 ?_)
  rw [τ.naturality, τ'.naturality, hZ.hom_ext (τ.app a₀) (τ'.app a₀)]

/-- The zero lattice is final in the opposite of the category of lattices. -/
def isTerminalPower : IsTerminal (power.{u} 0) :=
  .ofUniqueHom (fun _ => 0) fun Y m => by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun e => ?_))
    obtain rfl : e = 0 := Subtype.ext (funext fun o => by
      cases o with
      | none => exact AddMonoidHom.mem_ker.1 e.2
      | some i => exact i.elim0)
    exact (map_zero _).trans (map_zero _).symm

/-- The lattice of the integers is not zero. -/
theorem zero_ne_id : (0 : (power.{u} 1).unop ⟶ (power 1).unop) ≠ 𝟙 _ := fun h => by
  let g : AbLattice.pointedIntMaps.{u} 1 := ⟨fun o => o.elim 0 fun _ => ⟨1⟩, rfl⟩
  exact zero_ne_one (congrArg ULift.down (congrArg (fun φ => valueAt g (some 0) φ.op) h))

variable (J) in
/-- The discrete group of the integers, as an abelian group object among the functors from `J` to
sets: a lattice is sent to the constant functor of its maps to the integers. -/
def constantIntegers : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u :=
  yoneda.obj (power.{u} 1).unop ⋙ Functor.const J

instance : PreservesFiniteProducts (constantIntegers J) := by
  unfold constantIntegers
  infer_instance

/-- The constant map with a given value, as a map of functors from `X` to the integers. -/
def constantMap (X : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u) (φ : (power.{u} 1).unop ⟶ (power 1).unop) :
    X.obj (power 1) ⟶ (constantIntegers J).obj (power 1) where
  app _ := ↾fun _ => φ
  naturality _ _ _ := rfl

/-- **Evaluation at the integers is not good.** Let `X` be an abelian group object that is a point
everywhere. The maps from `X` to the discrete group of the integers are not the maps of the
underlying functors to spaces. -/
theorem not_isHomotopyEquivalence_constantIntegers [Nonempty J] {X : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u}
    (hX : ∀ L j, Nonempty (Unique ((X.obj L).obj j)))
    {x z : ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj
      ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u})) _⦋0⦌}
    (hx : homOfVertex x = discretePoints X)
    (hz : homOfVertex z = discretePoints (constantIntegers J)) :
    ¬ InfinityFoundations.IsHomotopyEquivalence (SSet.homSpace.map (SSet.evalAt
      ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u}) (nerveEquiv.symm (power 1))) x z) := by
  have (j : J) : Epi ((X.map (0 : power.{u} 0 ⟶ power 1)).app j) :=
    (epi_iff_surjective _).2 fun y =>
      ⟨(hX _ j).some.default, ((hX _ j).some.uniq _).trans ((hX _ j).some.uniq y).symm⟩
  have : Epi (X.map (0 : power.{u} 0 ⟶ power 1)) := NatTrans.epi_of_epi_app _
  refine not_isHomotopyEquivalence_evalAt (0 : power.{u} 0 ⟶ power 1)
    (isTerminalPower.isTerminalObj (constantIntegers J)) (s := constantMap X 0)
    (s' := constantMap X (𝟙 _)) (fun h => zero_ne_id ?_) hx hz
  obtain ⟨j⟩ := ‹Nonempty J›
  exact congrArg (fun t : X.obj (power 1) ⟶ (constantIntegers J).obj (power 1) =>
    t.app j (hX (power 1) j).some.default) h

end ComplementaryLemmas.Spectral.EvaluationNotGood
