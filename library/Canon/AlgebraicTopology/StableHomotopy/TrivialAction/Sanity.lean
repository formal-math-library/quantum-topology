import Canon.AlgebraicTopology.StableHomotopy.TrivialAction
import Canon.AlgebraicTopology.StableHomotopy.TrivialAction.HomotopyFixedPointFunctor.Sanity
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.Truncation
import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for the trivial action on the homotopy categories

The examples are the sphere spectrum, the point spectrum and the truncations of the sphere
spectrum, with the trivial action of a group `G`; the groups are arbitrary, the circle group and
the group with one element.

* Values: the functor sends the class of a spectrum to the class of the spectrum with the trivial
  action and the class of a map to the class of the same map; its composite with the universal
  functor `S ⥤ ho S` determines it.
* The underlying spectrum: forgetting the action after giving the trivial one is the identity of
  `ho S`, so the functor is injective on objects and on homotopy classes of maps, and the homotopy
  groups of the underlying spectrum of the image of the sphere spectrum are those of the sphere
  spectrum: trivial in negative degrees, not trivial in degree `0`.
* Isomorphisms: a class of maps becomes invertible exactly when it is invertible in `ho S`; the
  inclusions of the truncations of the sphere spectrum become invertible, the collapse of the
  sphere spectrum to the point does not, and the images of the sphere and of the point are not
  isomorphic.
* The point spectrum goes to a terminal object of `ho Sh_G`.
* For the group with one element the functor is an equivalence of categories; for the group of
  order two it is not.
* For a compact group that is a Euclidean neighbourhood retract, as every compact Lie group is,
  it has the homotopy fixed point functor as right adjoint.
-/

namespace GSpectrumTrivialSanity

universe u

open CategoryTheory SequentialSpectrum GSpectrum

open Action (trivialHomotopyFunctor)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Values -/

/-- The functor of the trivial action on the homotopy categories is compatible with the universal
homotopy functors: on the class of a spectrum and on the class of a map of spectra it is the
trivial-action functor `S ⥤ Sh_G`. -/
theorem toHomotopyCategory_comp_trivialHomotopyFunctor :
    toHomotopyCategory ⋙ trivialHomotopyFunctor G = trivial G ⋙ toBorelHomotopyCategory G :=
  Localization.Construction.fac _ _

/-- The functor of the trivial action on the homotopy categories is the only functor
`ho S ⥤ ho Sh_G` that is compatible with the universal homotopy functors. -/
theorem eq_trivialHomotopyFunctor_of_comp_eq
    (L : HomotopyCategory.{u} ⥤ BorelHomotopyCategory.{u} G)
    (h : toHomotopyCategory ⋙ L = trivial G ⋙ toBorelHomotopyCategory G) :
    L = trivialHomotopyFunctor G :=
  Localization.Construction.uniq _ _ (h.trans toHomotopyCategory_comp_trivialHomotopyFunctor.symm)

/-- The class of a spectrum goes to the class of the spectrum with the trivial action. -/
theorem trivialHomotopyFunctor_obj (X : SequentialSpectrum.{u}) :
    (trivialHomotopyFunctor G).obj (toHomotopyCategory.obj X) =
      (toBorelHomotopyCategory G).obj ((trivial G).obj X) :=
  rfl

/-- The class of a map of spectra goes to the class of the same map, regarded as an equivariant
map of the spectra with the trivial action. -/
theorem trivialHomotopyFunctor_map {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) :
    (trivialHomotopyFunctor G).map (toHomotopyCategory.map f) =
      (toBorelHomotopyCategory G).map ((trivial G).map f) :=
  rfl

/-- Every element of `G` acts by the identity on every space of the `G`-spectrum that represents
the image of an object of `ho S`. -/
theorem trivialHomotopyFunctor_obj_act (A : HomotopyCategory.{u}) (n : ℕ) (g : G)
    (x : ((trivialHomotopyFunctor G).obj A).as.obj.space n) :
    ((trivialHomotopyFunctor G).obj A).as.obj.act n g x = x :=
  rfl

/-! ### The underlying spectrum -/

/-- The functor forgetting the action, on the homotopy categories: it exists because the Borel
weak equivalences are weak equivalences of the underlying spectra. -/
noncomputable def hoForget (G : Type u) [Group G] [TopologicalSpace G] :
    BorelHomotopyCategory.{u} G ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (forget G ⋙ toHomotopyCategory)
    fun _ _ f hf => MorphismProperty.Q_inverts weakEquivalences ((forget G).map f) hf

/-- It is the functor forgetting the action of the tests of the homotopy fixed point functor. -/
theorem hoForget_eq_hoUnderlying :
    hoForget G = FoundationalLemmas.FixedPoints.hoUnderlying G :=
  rfl

/-- On the homotopy categories, giving the trivial action and then forgetting it is the identity:
the homotopy category of spectra is a retract of `ho Sh_G`. -/
theorem trivialHomotopyFunctor_comp_hoForget :
    trivialHomotopyFunctor G ⋙ hoForget G = 𝟭 HomotopyCategory.{u} :=
  Localization.Construction.uniq _ _ rfl

/-- The functor of the trivial action is faithful. -/
theorem faithful_trivialHomotopyFunctor : (trivialHomotopyFunctor G).Faithful :=
  Functor.Faithful.of_comp_eq (trivialHomotopyFunctor_comp_hoForget (G := G))

/-- Giving the trivial action is injective on homotopy classes of maps, `[A, B] → [A, B]^{hG}`:
forgetting the action is a retraction. -/
theorem trivialHomotopyFunctor_map_injective (A B : HomotopyCategory.{u}) :
    Function.Injective
      ((trivialHomotopyFunctor G).map :
        (A ⟶ B) → ((trivialHomotopyFunctor G).obj A ⟶ (trivialHomotopyFunctor G).obj B)) :=
  haveI : (trivialHomotopyFunctor G).Faithful := faithful_trivialHomotopyFunctor
  (trivialHomotopyFunctor G).map_injective

/-- Giving the trivial action is injective on the objects of the homotopy category. -/
theorem trivialHomotopyFunctor_obj_injective :
    Function.Injective (trivialHomotopyFunctor G).obj := fun A B h => by
  have e := congrArg (hoForget G).obj h
  have hA := Functor.congr_obj (trivialHomotopyFunctor_comp_hoForget (G := G)) A
  have hB := Functor.congr_obj (trivialHomotopyFunctor_comp_hoForget (G := G)) B
  exact hA.symm.trans (e.trans hB)

/-- The homotopy groups of the underlying spectrum of the image are those of the given object of
`ho S`. -/
theorem trivialHomotopyFunctor_comp_hoForget_comp_hoHomotopyGroup (n : ℤ) :
    trivialHomotopyFunctor G ⋙ hoForget G ⋙ hoHomotopyGroup n = hoHomotopyGroup.{u} n := by
  rw [← Functor.assoc, trivialHomotopyFunctor_comp_hoForget, Functor.id_comp]

/-- The group `π_0` of the underlying spectrum of the sphere spectrum with the trivial action, as
an object of `ho Sh_G`, is not trivial. -/
theorem not_subsingleton_homotopyGroup_trivialHomotopyFunctor_sphereSpectrum :
    ¬ Subsingleton ((hoHomotopyGroup 0).obj ((hoForget G).obj
      ((trivialHomotopyFunctor G).obj (toHomotopyCategory.obj sphereSpectrum.{u})))) :=
  not_subsingleton (sphereSpectrum.{u}.homotopyGroup 0)

/-- The groups `π_n`, `n < 0`, of the underlying spectrum of the sphere spectrum with the trivial
action, as an object of `ho Sh_G`, are trivial. -/
theorem subsingleton_homotopyGroup_trivialHomotopyFunctor_sphereSpectrum_of_neg (n : ℤ)
    (hn : n < 0) :
    Subsingleton ((hoHomotopyGroup n).obj ((hoForget G).obj
      ((trivialHomotopyFunctor G).obj (toHomotopyCategory.obj sphereSpectrum.{u})))) :=
  subsingleton_homotopyGroup_sphereSpectrum_of_neg n hn

/-- The set `[S, S]^{hG}` of morphisms of `ho Sh_G` between the images of the sphere spectrum has
more than one element: it contains the set `[S, S] ≃ π_0 S`, which is not trivial. -/
theorem nontrivial_hom_trivialHomotopyFunctor_sphereSpectrum :
    Nontrivial ((trivialHomotopyFunctor G).obj (toHomotopyCategory.obj sphereSpectrum.{u}) ⟶
      (trivialHomotopyFunctor G).obj (toHomotopyCategory.obj sphereSpectrum.{u})) := by
  have h : Nontrivial (HomotopyClasses sphereSpectrum.{u} sphereSpectrum.{u}) :=
    (sphereHomotopyClassesEquiv sphereSpectrum.{u}).nontrivial
  obtain ⟨φ, ψ, hφψ⟩ := h
  exact ⟨(trivialHomotopyFunctor G).map φ, (trivialHomotopyFunctor G).map ψ, fun e =>
    hφψ (trivialHomotopyFunctor_map_injective _ _ e)⟩

/-! ### Isomorphisms -/

/-- A morphism of `ho S` becomes invertible in `ho Sh_G` exactly when it is invertible. -/
theorem isIso_trivialHomotopyFunctor_map_iff {A B : HomotopyCategory.{u}} (φ : A ⟶ B) :
    IsIso ((trivialHomotopyFunctor G).map φ) ↔ IsIso φ := by
  constructor
  · intro h
    have h' : IsIso ((trivialHomotopyFunctor G ⋙ hoForget G).map φ) :=
      inferInstanceAs (IsIso ((hoForget G).map ((trivialHomotopyFunctor G).map φ)))
    rw [Functor.congr_hom (trivialHomotopyFunctor_comp_hoForget (G := G)) φ] at h'
    simpa using h'
  · intro h
    infer_instance

/-- The class of a map of spectra becomes invertible in `ho Sh_G` exactly when the map is a weak
equivalence. -/
theorem isIso_trivialHomotopyFunctor_map_toHomotopyCategory_map_iff {X Y : SequentialSpectrum.{u}}
    (f : X ⟶ Y) :
    IsIso ((trivialHomotopyFunctor G).map (toHomotopyCategory.map f)) ↔ weakEquivalences f :=
  (isIso_trivialHomotopyFunctor_map_iff _).trans (weakEquivalences_iff_isIso f).symm

/-- The inclusion of the truncation of the sphere spectrum below the level `m`, which replaces the
first `m` spheres by points, becomes invertible in `ho Sh_G`. -/
theorem isIso_trivialHomotopyFunctor_map_truncationι (m : ℕ) :
    IsIso ((trivialHomotopyFunctor G).map
      (toHomotopyCategory.map (sphereSpectrum.{u}.truncationι m))) :=
  (isIso_trivialHomotopyFunctor_map_toHomotopyCategory_map_iff _).2
    (weakEquivalences_truncationι _ m)

/-- The collapse of the sphere spectrum to the point spectrum does not become invertible in
`ho Sh_G`. -/
theorem not_isIso_trivialHomotopyFunctor_map_toPointSpectrum :
    ¬ IsIso ((trivialHomotopyFunctor G).map
      (toHomotopyCategory.map (toPointSpectrum sphereSpectrum.{u}))) := fun h =>
  not_weakEquivalences_sphereSpectrum_pointSpectrum _
    ((isIso_trivialHomotopyFunctor_map_toHomotopyCategory_map_iff _).1 h)

/-- The same for the circle group, a compact Lie group: the collapse of the sphere spectrum to the
point spectrum does not become invertible in the homotopy category of naive spectra with an
action of the circle. -/
theorem not_isIso_trivialHomotopyFunctor_circle_map_toPointSpectrum :
    ¬ IsIso ((trivialHomotopyFunctor Circle).map
      (toHomotopyCategory.map (toPointSpectrum sphereSpectrum.{0}))) :=
  not_isIso_trivialHomotopyFunctor_map_toPointSpectrum

/-- The images of the sphere spectrum and of the point spectrum are not isomorphic in
`ho Sh_G`. -/
theorem isEmpty_iso_trivialHomotopyFunctor_sphereSpectrum_pointSpectrum :
    IsEmpty ((trivialHomotopyFunctor G).obj (toHomotopyCategory.obj sphereSpectrum.{u}) ≅
      (trivialHomotopyFunctor G).obj (toHomotopyCategory.obj pointSpectrum.{u})) :=
  ⟨fun e => isEmpty_iso_sphereSpectrum_pointSpectrum.false ((hoForget G).mapIso e)⟩

/-- The image of the point spectrum is a terminal object of `ho Sh_G`. -/
theorem nonempty_isTerminal_trivialHomotopyFunctor_point :
    Nonempty (Limits.IsTerminal
      ((trivialHomotopyFunctor G).obj (toHomotopyCategory.obj point.{u}))) :=
  ⟨GSpectrum.pointIsTerminalHo G⟩

/-- For a compact group that is a Euclidean neighbourhood retract the homotopy fixed point functor
is right adjoint to the functor of the trivial action, as in Freed–Hopkins §6.2.1. -/
theorem nonempty_adjunction_homotopyFixedPointFunctor [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hG : Topology.IsEuclideanNeighborhoodRetract G) :
    Nonempty (trivialHomotopyFunctor G ⊣ Action.homotopyFixedPointFunctor G hG) :=
  FoundationalLemmas.HomotopyFixedPointFunctorSanity.nonempty_trivialHomotopyFunctor_adjunction hG

open FoundationalLemmas.FixedPoints (hoUnderlying trivial_comp_hoUnderlying) in
/-- For the group of order two the functor of the trivial action is not an equivalence: an inverse
would have to be forgetting the action, which would then be isomorphic to the homotopy fixed
points. -/
theorem not_isEquivalence_trivialHomotopyFunctor_units :
    ¬ (trivialHomotopyFunctor ℤˣ).IsEquivalence := fun _ => by
  let e := (trivialHomotopyFunctor ℤˣ).asEquivalence
  obtain ⟨adj⟩ := nonempty_adjunction_homotopyFixedPointFunctor
    (FoundationalLemmas.HomotopyFixedPointFunctorSanity.isEuclideanNeighborhoodRetract_of_finite ℤˣ)
  have i : e.inverse ≅ hoUnderlying ℤˣ :=
    (e.inverse.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft e.inverse (eqToIso (trivial_comp_hoUnderlying ℤˣ).symm)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.counitIso (hoUnderlying ℤˣ) ≪≫ (hoUnderlying ℤˣ).leftUnitor
  exact FoundationalLemmas.HomotopyFixedPointFunctorSanity.isEmpty_iso_forget_units.false
    ((adj.rightAdjointUniq e.toAdjunction) ≪≫ i)

/-! ### The group with one element -/

/-- A naive spectrum with an action of the group with one element is its underlying spectrum with
the trivial action. -/
theorem trivial_obj_forget_obj (X : GSpectrum.{u} PUnit.{u + 1}) :
    (trivial PUnit.{u + 1}).obj ((forget PUnit.{u + 1}).obj X) = X := by
  obtain ⟨X, act, h₁, h₂, h₃, h₄, h₅⟩ := X
  have : act = fun _ _ x => x := by
    funext n g x
    exact h₁ n x
  subst this
  rfl

/-- The underlying map of spectra of the identification of two equal naive `G`-spectra is the
identification of the underlying spectra. -/
theorem hom_eqToHom {X Y : GSpectrum.{u} G} (h : X = Y) :
    GSpectrum.Hom.hom (eqToHom h) = eqToHom (congrArg GSpectrum.toSequentialSpectrum h) := by
  subst h
  rfl

/-- For the group with one element, forgetting the action and then giving the trivial one is the
identity of the category of naive spectra with an action. -/
theorem forget_comp_trivial_punit :
    forget PUnit.{u + 1} ⋙ trivial PUnit.{u + 1} = 𝟭 (GSpectrum.{u} PUnit.{u + 1}) :=
  CategoryTheory.Functor.ext trivial_obj_forget_obj fun X Y f => by
    apply GSpectrum.hom_ext
    have e : ∀ {A B C D : GSpectrum.{u} PUnit.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D),
        GSpectrum.Hom.hom (a ≫ b ≫ c) =
          GSpectrum.Hom.hom a ≫ GSpectrum.Hom.hom b ≫ GSpectrum.Hom.hom c := fun _ _ _ => rfl
    rw [e, hom_eqToHom, hom_eqToHom]
    rfl

/-- For the group with one element, forgetting the action and then giving the trivial one is the
identity of `ho Sh_G`. -/
theorem hoForget_comp_trivialHomotopyFunctor_punit :
    hoForget PUnit.{u + 1} ⋙ trivialHomotopyFunctor PUnit.{u + 1} =
      𝟭 (BorelHomotopyCategory.{u} PUnit.{u + 1}) :=
  Localization.Construction.uniq _ _ (by
    change (forget PUnit.{u + 1} ⋙ trivial PUnit.{u + 1}) ⋙
      toBorelHomotopyCategory PUnit.{u + 1} = _
    rw [forget_comp_trivial_punit]
    rfl)

/-- For the group with one element the functor of the trivial action is an equivalence of
categories from `ho S` to `ho Sh_G`; the functor forgetting the action is an inverse. -/
theorem isEquivalence_trivialHomotopyFunctor_punit :
    (trivialHomotopyFunctor PUnit.{u + 1}).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (trivialHomotopyFunctor PUnit.{u + 1}) (hoForget PUnit.{u + 1})
    (eqToIso trivialHomotopyFunctor_comp_hoForget.symm)
    (eqToIso hoForget_comp_trivialHomotopyFunctor_punit)).isEquivalence_functor

end GSpectrumTrivialSanity
