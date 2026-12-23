import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ChangeProperty
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.BaseChange
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre

/-!
# Derived categories of quasi-coherent sheaves on fewer schemes

The family of derived categories of quasi-coherent sheaves over a class of schemes is restricted to
a smaller class, by base change.  The restriction is the family over the smaller class.

## Main results

* `MainEquivalence.DerivedTransport.isDerivedQCohFamily_restrict`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.RelativeLocalization
  AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace MainEquivalence.DerivedTransport

variable {S : Scheme.{u}} {P Q : ObjectProperty (Over S)} (h : P ≤ Q)

/-- The schemes with a property and the pointed finite sets, among those with a weaker property. -/
abbrev baseOfLE : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} ⥤ Q.FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
  (ObjectProperty.ιOfLE h).op.prod (𝟭 _)

/-- Tuples on the schemes with a property, in the pullback of those on schemes with a weaker
one. -/
def toStrict : KFlatTuple P ⥤
    (strictPullback (KFlatTuple.proj.{u} (P := Q)) (baseOfLE h)).FullSubcategory :=
  ObjectProperty.lift _
    { obj A := ⟨(KFlatTuple.ofLE h).obj A, (KFlatTuple.proj.{u} (P := P)).obj A, 𝟙 _⟩
      map f :=
        { left := (KFlatTuple.ofLE h).map f
          right := (KFlatTuple.proj.{u} (P := P)).map f
          w := (Category.comp_id _).trans (Category.id_comp _).symm } } fun _ => ⟨rfl, rfl⟩

/-- The tuples of the pullback are tuples on the schemes with the stronger property. -/
def ofStrict : (strictPullback (KFlatTuple.proj.{u} (P := Q)) (baseOfLE h)).FullSubcategory ⥤
    KFlatTuple P where
  obj x := ⟨⟨x.obj.left.base.obj, by
    obtain ⟨e, -⟩ := x.property
    exact (congrArg (fun t : Q.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => t.1.unop.obj) e).symm ▸
      x.obj.right.1.unop.property⟩, x.obj.left.arity, x.obj.left.complex⟩
  map θ := ⟨θ.hom.left.base, θ.hom.left.index, θ.hom.left.map⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every tuple of the pullback comes from a tuple on a scheme with the stronger property. -/
theorem toStrict_surjective
    (x : (strictPullback (KFlatTuple.proj.{u} (P := Q)) (baseOfLE h)).FullSubcategory) :
    ∃ A, (toStrict h).obj A = x := by
  obtain ⟨⟨⟨X, n, K⟩, ⟨⟨⟨Y, hY⟩⟩, ⟨m⟩⟩, φ⟩, e, hφ⟩ := x
  obtain rfl : X = ⟨Y, h Y hY⟩ :=
    congrArg (fun t : Q.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => t.1.unop) e
  obtain rfl : n = m := congrArg (fun t : Q.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => t.2.card) e
  obtain rfl : φ = 𝟙 _ := hφ
  exact ⟨⟨⟨Y, hY⟩, n, K⟩, rfl⟩

/-- A morphism of the pullback is determined by its morphism of tuples. -/
theorem toStrict_map_ofStrict_map {A B : KFlatTuple P}
    (θ : (toStrict h).obj A ⟶ (toStrict h).obj B) : (toStrict h).map ((ofStrict h).map θ) = θ := by
  refine ObjectProperty.hom_ext _ (CommaMorphism.ext rfl ?_)
  have w : (baseOfLE h).map ((KFlatTuple.proj.{u} (P := P)).map ((ofStrict h).map θ)) =
      (baseOfLE h).map θ.hom.right :=
    (Category.comp_id _).symm.trans (θ.hom.w.trans (Category.id_comp _))
  have w₂ := congrArg Prod.snd w
  exact Prod.ext ((ObjectProperty.ιOfLE h).op.map_injective (congrArg Prod.fst w)) w₂

/-- The two categories of tuples have isomorphic nerves. -/
def nerveStrict : nerve (KFlatTuple P) ≅
    nerve (strictPullback (KFlatTuple.proj.{u} (P := Q)) (baseOfLE h)).FullSubcategory where
  hom := nerveMap (toStrict h)
  inv := nerveMap (ofStrict h)
  hom_inv_id := rfl
  inv_hom_id := by
    refine congrArg nerveMap (CategoryTheory.Functor.ext (fun x => ?_) fun x y θ => ?_ :
      ofStrict h ⋙ toStrict h = 𝟭 _)
    · obtain ⟨A, rfl⟩ := toStrict_surjective h x
      rfl
    · obtain ⟨A, rfl⟩ := toStrict_surjective h x
      obtain ⟨B, rfl⟩ := toStrict_surjective h y
      exact (toStrict_map_ofStrict_map h θ).trans
        ((Category.comp_id θ).symm.trans (Category.id_comp _).symm)

/-- The tuples of quasi-isomorphisms on the schemes with the stronger property are those of the
pullback. -/
theorem strictClass_toStrict_iff {A B : KFlatTuple P} (f : A ⟶ B) :
    strictClass (baseOfLE h) (KFlatTuple.verticalQuasiIso Q) ((toStrict h).map f) ↔
      KFlatTuple.verticalQuasiIso P f := by
  refine ⟨fun ⟨⟨hr, hθ⟩, hv⟩ => ?_, fun hf => ?_⟩
  · obtain ⟨X, n, K⟩ := A
    obtain ⟨X', n', L⟩ := B
    obtain rfl : X = X' :=
      congrArg (fun t : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => t.1.unop) hr
    obtain rfl : n = n' := congrArg (fun t : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => t.2.card) hr
    obtain ⟨φ, rfl⟩ := KFlatTuple.exists_ofHoms_eq f
      (congrArg (fun t : _ × _ => t.1.unop.hom) hθ) (congrArg Prod.snd hθ)
    exact (KFlatTuple.verticalQuasiIso_ofHoms_iff φ).2
      ((KFlatTuple.verticalQuasiIso_ofHoms_iff (P := Q) (X := ⟨X.obj, h _ X.property⟩) φ).1 hv)
  · obtain ⟨X, n, K, L, φ, hφ⟩ := hf
    exact ⟨⟨rfl, rfl⟩, .of_quasiIso ⟨X.obj, h _ X.property⟩ n K L φ hφ⟩

/-- **The restriction of the family of derived categories of quasi-coherent sheaves** to the
schemes with a stronger property is the family over these schemes. -/
theorem isDerivedQCohFamily_restrict {E E' : SSet.{u + 1}} {L : nerve (KFlatTuple Q) ⟶ E}
    {q : E ⟶ operatorBase Q} (hq : IsDerivedQCohFamily Q L q) {π : E' ⟶ E}
    {q' : E' ⟶ operatorBase P} (sq : IsPullback π q' q (nerveMap (baseOfLE h)))
    {L' : nerve (KFlatTuple P) ⟶ E'} (hπ : L' ≫ π = nerveMap (KFlatTuple.ofLE h) ≫ L)
    (hq' : L' ≫ q' = nerveMap (KFlatTuple.proj.{u} (P := P))) : IsDerivedQCohFamily P L' q' := by
  have : Quasicategory E := hq.isLocalization.1
  have := hq.isCoCartesianFibration.1
  have : InnerFibration q' := Straightening.innerFibration_of_isPullback sq inferInstance
  have : Quasicategory E' := quasicategory_of_innerFibration q'
  refine ⟨hq', (KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L').1 ?_⟩
  have key := isLocalizationAt_baseChange
    (fun A {_} f => KFlatTuple.exists_isStronglyCocartesian A f)
    KFlatTuple.isStableVertical_verticalQuasiIso hq.comp_proj
    ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff Q L).2 hq.isLocalization) (baseOfLE h) sq
    (L' := (nerveStrict h).inv ≫ L')
    ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 hπ))
    ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 hq'))
  have h' := isLocalizationAt_iso_comp (nerveStrict h)
    (fun e => strictClass_toStrict_iff h (e : ComposableArrows _ 1).hom) key
  rwa [Iso.hom_inv_id_assoc] at h'

end MainEquivalence.DerivedTransport
