/-
Cocontinuous linear functors on families of vector spaces are determined at the point families.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Families
import Canon.Lemmas.PrTensor.EilenbergWatts

/-!
# Point families

The family `FamilyDual.point k s` is the ground field in degree `s` and zero elsewhere. These
families generate freely: a natural transformation between cocontinuous linear functors on
families is a family of arbitrary morphisms between their values at the points.

* `FamilyDual.natTrans_ext_point`, `FamilyDual.exists_natTrans_point`: this, for functors of one
  variable.
* `FamilyDual.natTrans_ext_point₂`, `FamilyDual.exists_natTrans_point₂`: the same for functors
  of two variables.
* `FamilyDual.exists_point_value`: any family of objects is the family of values at the points
  of a cocontinuous linear functor, given functors on vector spaces with these values at `k`.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas

universe u

variable {k : Type u} [Field k] {S T : Type u}

attribute [local instance] famPreadditive famLinear

variable (k) in
/-- The ground field in degree `s`, zero in every other degree. -/
noncomputable def point (s : S) : Fam k S :=
  (toFunctors k S).inverse.obj ((familySingle s).obj (ModuleCat.of k k))

/-- A point family is zero away from its degree. -/
theorem isZero_point {s t : S} (h : s ≠ t) : IsZero (point k s t) :=
  isZero_familySingle_obj_obj h _

/-- A point family is the ground field in its degree. -/
noncomputable def pointIso (s : S) : point k s s ≅ ModuleCat.of k k :=
  (asIso (familySingleη s (ModuleCat.of k k))).symm

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A cocontinuous linear functor on families, restricted to one degree. -/
theorem isCocontinuousLinear_single {G : Fam k S ⥤ L} (hG : IsCocontinuousLinear k G) (s : S) :
    IsCocontinuousLinear k (familySingle s ⋙ (toFunctors k S).inverse ⋙ G) :=
  IsCocontinuousLinear.comp k ⟨inferInstance, inferInstance, inferInstance⟩
    (IsCocontinuousLinear.comp k ⟨inferInstance, inferInstance, inferInstance⟩ hG)

/-- A natural transformation out of a cocontinuous linear functor on families is determined by
its components at the points. -/
theorem natTrans_ext_point {G G' : Fam k S ⥤ L} (hG : IsCocontinuousLinear k G) {α β : G ⟶ G'}
    (h : ∀ s : S, α.app (point k s) = β.app (point k s)) : α = β := by
  have := hG.2.2
  refine ((Functor.whiskeringLeft _ _ L).obj (toFunctors k S).inverse).map_injective
    (natTrans_ext_of_app_familySingle (G := (toFunctors k S).inverse ⋙ G) fun s V => ?_)
  have := (isCocontinuousLinear_single hG s).2.2
  exact congrArg (fun t => NatTrans.app t V) (natTrans_ext_of_app_unit
    (α := Functor.whiskerLeft (familySingle s ⋙ (toFunctors k S).inverse) α)
    (β := Functor.whiskerLeft (familySingle s ⋙ (toFunctors k S).inverse) β) (h s))

/-- Any morphisms between the values at the points of two cocontinuous linear functors on
families are the components of a natural transformation. -/
theorem exists_natTrans_point {G G' : Fam k S ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (f : ∀ s : S, G.obj (point k s) ⟶ G'.obj (point k s)) :
    ∃ α : G ⟶ G', ∀ s : S, α.app (point k s) = f s := by
  have := hG.2.2
  have h : ∀ s : S, ∃ β : familySingle s ⋙ (toFunctors k S).inverse ⋙ G ⟶
      familySingle s ⋙ (toFunctors k S).inverse ⋙ G', β.app (ModuleCat.of k k) = f s := by
    intro s
    obtain ⟨_, _, _⟩ := isCocontinuousLinear_single hG s
    obtain ⟨_, _, _⟩ := isCocontinuousLinear_single hG' s
    exact exists_natTrans_app_unit (familySingle s ⋙ (toFunctors k S).inverse ⋙ G)
      (familySingle s ⋙ (toFunctors k S).inverse ⋙ G') (f s)
  choose β hβ using h
  obtain ⟨α, hα⟩ := exists_natTrans_app_familySingle ((toFunctors k S).inverse ⋙ G)
    ((toFunctors k S).inverse ⋙ G') β
  obtain ⟨γ, rfl⟩ :=
    ((Functor.whiskeringLeft _ _ L).obj (toFunctors k S).inverse).map_surjective α
  exact ⟨γ, fun s => (hα s (ModuleCat.of k k)).trans (hβ s)⟩

/-- A natural transformation out of a cocontinuous bilinear functor on families is determined by
its components at the pairs of points. -/
theorem natTrans_ext_point₂ {F F' : Fam k S ⥤ Fam k T ⥤ L} (hF : IsCocontinuousBilinear k F)
    {α β : F ⟶ F'}
    (h : ∀ (s : S) (t : T), (α.app (point k s)).app (point k t) =
      (β.app (point k s)).app (point k t)) : α = β := by
  ext X Y
  have hs : ∀ s : S, α.app (point k s) = β.app (point k s) := fun s =>
    natTrans_ext_point (hF.1 _) fun t => h s t
  exact congrArg (fun t => NatTrans.app t X) (natTrans_ext_point
    (α := ((flipFunctor _ _ L).map α).app Y) (β := ((flipFunctor _ _ L).map β).app Y) (hF.2 Y)
    fun s => congrArg (fun t => NatTrans.app t Y) (hs s))

/-- Any morphisms between the values at pairs of points of two cocontinuous bilinear functors on
families are the components of a natural transformation. -/
theorem exists_natTrans_point₂ {F F' : Fam k S ⥤ Fam k T ⥤ L} (hF : IsCocontinuousBilinear k F)
    (hF' : IsCocontinuousBilinear k F')
    (f : ∀ (s : S) (t : T),
      (F.obj (point k s)).obj (point k t) ⟶ (F'.obj (point k s)).obj (point k t)) :
    ∃ α : F ⟶ F', ∀ (s : S) (t : T), (α.app (point k s)).app (point k t) = f s t := by
  choose a ha using fun s => exists_natTrans_point (hF.1 (point k s)) (hF'.1 (point k s)) (f s)
  choose b hb using fun Y => exists_natTrans_point (hF.2 Y) (hF'.2 Y) (fun s => (a s).app Y)
  refine ⟨{ app := fun X =>
              { app := fun Y => (b Y).app X
                naturality := fun Y Y' g => ?_ }
            naturality := fun X X' g => NatTrans.ext (funext fun Y => (b Y).naturality g) },
    fun s t => (hb (point k t) s).trans (ha s t)⟩
  exact congrArg (fun t => NatTrans.app t X) (natTrans_ext_point
    (α := F.flip.map g ≫ b Y') (β := b Y ≫ F'.flip.map g) (hF.2 Y) fun s => by
    rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
    exact (a s).naturality g)

/-- Given functors on vector spaces, some cocontinuous linear functor on families has their
values at `k` as values at the points. -/
theorem exists_point_value [IsLocallyPresentable.{u} L] (H : S → ModuleCat.{u} k ⥤ L)
    (hH : ∀ s, IsCocontinuousLinear k (H s)) :
    ∃ G : Fam k S ⥤ L, IsCocontinuousLinear k G ∧
      ∀ s : S, Nonempty (G.obj (point k s) ≅ (H s).obj (ModuleCat.of k k)) := by
  have : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{u} L
    infer_instance
  have h₁ := fun s => (hH s).1
  have h₂ := fun s => (hH s).2.1
  have h₃ := fun s => (hH s).2.2
  refine ⟨(toFunctors k S).functor ⋙ familyDesc H, IsCocontinuousLinear.comp k
    ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, ⟨fun {J} _ => inferInstance⟩⟩, fun s => ?_⟩
  obtain ⟨i⟩ := nonempty_familySingle_comp_familyDesc_iso H s
  exact ⟨(familyDesc H).mapIso ((toFunctors k S).counitIso.app _) ≪≫
    i.app (ModuleCat.of k k)⟩

end BraidedDualizability.FamilyDual
