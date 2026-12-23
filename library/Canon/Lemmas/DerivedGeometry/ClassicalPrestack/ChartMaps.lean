import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# Maps of charts

The maps out of a point of a prestack in groupoids form its chart. A map of points gives a map of
charts, and the chart of a coproduct of two points is the fibre product of their charts.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {b b' c : X.obj}

/-- The map of charts of a map of points. -/
def chartMap (g : b ⟶ c) : (elementsPrestack X (coyoneda.obj (op c))).toBasedCategory ⥤ᵇ
    (elementsPrestack X (coyoneda.obj (op b))).toBasedCategory where
  toFunctor := CategoryOfElements.map (coyoneda.map g.op)
  w := rfl

/-- Maps of charts are maps over the prestack. -/
theorem deRhamMap_chartMap_comp (g : b ⟶ c) :
    deRhamMap (chartMap g) ≫ deRhamMap (elementsProj X (coyoneda.obj (op b))) =
      deRhamMap (elementsProj X (coyoneda.obj (op c))) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- Functors to a category of elements are equal if they are on objects and below. -/
theorem functor_ext_elements {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ Type*}
    {S T : D ⥤ F.Elements} (h : ∀ d, S.obj d = T.obj d)
    (h' : S ⋙ CategoryOfElements.π F = T ⋙ CategoryOfElements.π F) : S = T := by
  refine CategoryTheory.Functor.ext h fun i j g => CategoryOfElements.ext F _ _ ?_
  change (CategoryOfElements.π F).map (S.map g) =
    (CategoryOfElements.π F).map (eqToHom (h i) ≫ T.map g ≫ eqToHom (h j).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h' g

/-- Based functors with the same functor give the same map. -/
theorem deRhamMap_congr {Y Z : ClassicalPrestack k} {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : F.toFunctor = G.toFunctor) : deRhamMap F = deRhamMap G := by
  cases F
  cases G
  cases h
  rfl

/-- Maps of charts compose. -/
theorem deRhamMap_chartMap_chartMap (f : b' ⟶ b) (g : b ⟶ c) :
    deRhamMap (chartMap g) ≫ deRhamMap (chartMap f) = deRhamMap (chartMap (f ≫ g)) :=
  Eq.trans (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))
    (deRhamMap_congr (F := BasedFunctor.comp (chartMap g) (chartMap f))
      (functor_ext_elements (fun z => Sigma.ext rfl (heq_of_eq (Category.assoc f g z.2).symm)) rfl))

/-- The identity of a point gives the identity of its chart. -/
theorem deRhamMap_chartMap_id (b : X.obj) : deRhamMap (chartMap (𝟙 b)) = 𝟙 _ := by
  have h : (chartMap (𝟙 b)).toFunctor = 𝟭 _ :=
    functor_ext_elements (F := coyoneda.obj (op b))
      (fun z => Sigma.ext rfl (heq_of_eq (Category.id_comp (X := b) z.2))) rfl
  exact (deRhamMap_congr (G := BasedFunctor.id _) h).trans
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))

/-- The chart of a coproduct of two points is the fibre product of their charts. -/
theorem isPullback_pointsMap_chartMap {m : b ⟶ c} {n : b' ⟶ c}
    (hc : ∀ {y : X.obj} (f : b ⟶ y) (g : b' ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    IsPullback (pointsMap (chartMap m)) (pointsMap (chartMap n))
      (pointsMap (elementsProj X (coyoneda.obj (op b))))
      (pointsMap (elementsProj X (coyoneda.obj (op b')))) := by
  refine SatakeTheory.isPullback_nerveMap_of_existsUnique.{u, u + 1} (L := (chartMap m).toFunctor)
    (M := (chartMap n).toFunctor) (P := CategoryOfElements.π _) (G := CategoryOfElements.π _)
    rfl ?_ ?_
  · rintro ⟨y, f⟩ ⟨_, g⟩ rfl
    obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := hc f g
    refine ⟨⟨y, t⟩, ⟨Sigma.ext rfl (heq_of_eq ht), Sigma.ext rfl (heq_of_eq ht')⟩, ?_⟩
    rintro ⟨z, s⟩ ⟨h₁, h₂⟩
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
    exact Sigma.ext rfl (heq_of_eq (hu s ⟨eq_of_heq h₁, eq_of_heq h₂⟩))
  · intro x y f g h
    have h' : f.1 = g.1 := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    refine ⟨CategoryOfElements.homMk x y f.1 ?_, ⟨rfl, CategoryOfElements.ext _ _ _ h'⟩, ?_⟩
    · obtain ⟨t, -, hu⟩ := hc (m ≫ y.2) (n ≫ y.2)
      refine (hu (x.2 ≫ f.1) ⟨?_, ?_⟩).trans (hu y.2 ⟨rfl, rfl⟩).symm
      · exact (Category.assoc _ _ _).symm.trans f.2
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) h').trans g.2)
    · rintro t ⟨ht, -⟩
      exact CategoryOfElements.ext _ _ _ (congrArg (fun s => s.1) ht)

end DerivedGeometry.ClassicalPrestack
