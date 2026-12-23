import Canon.Lemmas.FactorizationHomology.Particles.Functor
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Configurations of particles on surfaces, as spaces

An embedding of surfaces moves the particles on its source, and so their configurations. The
functor of configurations from families of surfaces is this functor on the families with one member.

## Main definitions and results

* `FactorizationHomology.ParticleKind.configKan`: the configurations of particles, as a functor from
  surfaces to Kan complexes.
* `FactorizationHomology.ParticleKind.nerveMap_single_comp_toSpaces`
-/

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat CoherentNerve
open OperadicNerve.Fam (homEquiv'_eq simplexMap)

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {M N P : Surface.{0} s} {d : SimplexCategoryᵒᵖ}

/-- The image of a simplex of particles under an embedding. -/
def push (f : M ⟶ N) (σ : K.Simplex M d) : K.Simplex N d :=
  (TopCat.toSSet.map (TopCat.ofHom ⟨K.act f, (K.isEmbedding_act f).continuous⟩)).app d σ

theorem push_apply (f : M ⟶ N) (σ : K.Simplex M d) (p) :
    TopCat.toSSetObjEquiv _ d (K.push f σ) p = K.act f (TopCat.toSSetObjEquiv _ d σ p) :=
  rfl

theorem push_injective (f : M ⟶ N) :
    Function.Injective (K.push f : K.Simplex M d → K.Simplex N d) := fun _ _ h =>
  (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun p =>
    (K.isEmbedding_act f).injective
      (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv _ d) h) p))

theorem push_id (σ : K.Simplex M d) : K.push (𝟙 M) σ = σ :=
  (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun _ => K.act_id _)

theorem push_comp (f : M ⟶ N) (g : N ⟶ P) (σ : K.Simplex M d) :
    K.push (f ≫ g) σ = K.push g (K.push f σ) :=
  (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun _ => K.act_comp f g _)

/-- The action of an embedding on configurations. -/
def configHom (f : M ⟶ N) : K.config M ⟶ K.config N where
  app d := ↾fun S => ⟨K.push f '' S.1, S.2.1.image _, by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h p
    rw [push_apply, push_apply, K.body_act, K.body_act]
    exact Set.disjoint_image_of_injective (Surface.Hom.isEmbedding f).1
      (S.2.2 hσ hτ (fun e => h (congrArg _ e)) p)⟩
  naturality c d θ := ConcreteCategory.hom_ext _ _ fun S => Subtype.ext (by
    change K.push f '' ((TopCat.toSSet.obj (K.space M)).map θ '' S.1) =
      (TopCat.toSSet.obj (K.space N)).map θ '' (K.push f '' S.1)
    rw [Set.image_image, Set.image_image]
    rfl)

/-- The configurations of particles on surfaces, as a functor to Kan complexes. -/
def configKan : Surface.{0} s ⥤ Kan.{0} where
  obj M := ⟨K.config M, inferInstanceAs (SSet.KanComplex (K.config M))⟩
  map f := ObjectProperty.homMk (K.configHom f)
  map_id _ := ObjectProperty.hom_ext _ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext ((Set.image_congr fun σ _ => K.push_id σ).trans (Set.image_id' _)))
  map_comp f g := ObjectProperty.hom_ext _ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun _ => Subtype.ext ((Set.image_congr fun σ _ => K.push_comp f g σ).trans
      (Set.image_image _ _ _).symm))

/-! ### Families with one member -/

/-- A surface as a family with one member. -/
abbrev single : Surface.{0} s ⥤ Families s :=
  OperadicNerve.Fam.single fun _ _ f => (Surface.Hom.isEmbedding f).1

/-- An embedding, as a morphism of families, carries a simplex of particles to its image. -/
theorem carriesSimplex_single_iff (f : M ⟶ N) {F : (sHom (single.obj M) (single.obj N)).obj d}
    (hF : ∀ p, simplexMap F p = single.map f) (i j : Fin 1) (σ : K.Simplex M d)
    (τ : K.Simplex N d) :
    K.CarriesSimplex (X := single.obj M) (Y := single.obj N) F i j σ τ ↔ K.push f σ = τ := by
  obtain rfl : j = i := Subsingleton.elim _ _
  have key : K.CarriesSimplex (X := single.obj M) (Y := single.obj N) F j j σ (K.push f σ) :=
    fun p => ⟨f, congrArg (fun g : single.obj M ⟶ single.obj N => g.1 j) (hF p), rfl⟩
  exact ⟨fun h => key.unique h, fun h => h ▸ key⟩

open FurtherNotions (ObjectTuple) in
/-- On families with one member the functor from families is the configurations. -/
theorem single_comp_underlying_ofFamilies :
    single ⋙ underlying K.ofFamilies =
      K.configKan ⋙ underlying (ObjectTuple.ofObject.comp SSet (SpaceFamily.fam 1)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun M N f => heq_of_eq ?_
  refine (underlying_map K.ofFamilies _).trans (Eq.trans (congrArg _ ?_)
    (underlying_map (ObjectTuple.ofObject.comp SSet (SpaceFamily.fam 1)) (K.configKan.map f)).symm)
  refine CatFamily.mapObj_ext rfl fun j c φ x => Subtype.ext (Set.ext fun τ => ?_)
  have h (p) : simplexMap ((sHom (single.obj M) (single.obj N)).map φ
      (homEquiv' _ _ (single.map f))) p = single.map f := by
    rw [homEquiv'_eq]
    rfl
  constructor
  · rintro ⟨⟨i, hi⟩, σ, hσ, h'⟩
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨σ, hσ, (K.carriesSimplex_single_iff f h _ _ _ _).1 h'⟩
  · rintro ⟨σ, hσ, h'⟩
    exact ⟨⟨j, rfl⟩, σ, hσ, (K.carriesSimplex_single_iff f h j j σ τ).2 h'⟩

/-- On surfaces the functor to spaces is the configurations. -/
theorem nerveMap_single_comp_toSpaces :
    nerveMap (single (s := s)) ≫ ofNerve (Families s) ≫ K.toSpaces =
      nerveMap K.configKan ≫ ofNerve Kan.{0} ≫ SpacesTimes.underlyingIso.hom ≫
        (underlying SpacesTimes.proj.{0}).ι := by
  rw [SpacesTimes.underlyingIso_hom_ι, toSpaces, ofNerve_comp_mapOfEnriched,
    ofNerve_comp_mapOfEnriched]
  exact congrArg (fun F => nerveMap F ≫ ofNerve SpaceFamily.{0}) K.single_comp_underlying_ofFamilies

end FactorizationHomology.ParticleKind

end
