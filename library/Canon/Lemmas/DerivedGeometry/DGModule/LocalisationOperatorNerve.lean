import Canon.Lemmas.DerivedGeometry.DG.TupleFibration
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationTuples
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# The modules over one algebra, with all tuples, as a coherent nerve

The coherent nerve of the simplicial category of tuples of semifree modules over `R` is the fibre
of the family of modules over `R`; under this identification a map of tuples goes to its base
changes to the forms.  Over a `ℚ`-algebra its mapping objects are Kan complexes.

## Main definitions and results

* `DerivedGeometry.toMod R`: the isomorphism from the coherent nerve.
* `DerivedGeometry.nerveMap_operatorFunctor_toMod`: it gives the comparison by constant forms.
* `DerivedGeometry.kanComplex_operatorSpaces`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The inclusion in the simplicial category of all tuples. -/
noncomputable def operatorSpacesIncl :
    EnrichedFunctor SSet.{u} (operatorSpaces R).Obj (moduleTuples k).Obj where
  obj X := SemifreeOperators.toTuple (R := R) X
  map X Y := SSet.Subcomplex.lift ((operatorSpaces R).hom X Y).ι (by
    rintro d _ ⟨⟨F, hF⟩, rfl⟩ n θ
    show (formsIncl R.1).app n ≫ (F.app n θ).algHom = (formsIncl R.1).app n
    rw [hF n θ]
    exact Category.comp_id _)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The coherent nerve of the tuples over `R`, in the family of modules. -/
noncomputable def operatorNerveMap :
    SimplicialNerve (operatorSpaces R).Obj ⟶ moduleFamily k :=
  CoherentNerve.mapOfEnriched (operatorSpacesIncl R)

/-- The image lies in the modules over `R`. -/
theorem operatorNerveMap_mem {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (operatorSpaces R).Obj).obj d) :
    (operatorNerveMap R).app d T ∈ (Mod (algebraVertex R)).obj d := by
  refine (mem_ofSimplex_vertex_iff _ _).2 ?_
  refine CoherentNerve.functor_ext_values (fun _ => rfl) fun a b e s => ?_
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (operatorSpaces R).Obj from T).map ⟨a⟩ ⟨b⟩).app e s).2 n θ

/-- Every simplex of the modules over `R` comes from the coherent nerve. -/
theorem exists_of_mem_mod {d : SimplexCategoryᵒᵖ}
    (x : (Mod (algebraVertex R) : SSet.{u + 1}).obj d) :
    ∃ T, (operatorNerveMap R).app d T = x.1 := by
  obtain ⟨S, hA⟩ := x
  have hA' := (mem_ofSimplex_vertex_iff _ _).1 hA
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := S
  have hobjA : ∀ a, (S'.obj ⟨a⟩).alg = R := fun a =>
    congrArg (fun F : (DGAlgebra k).obj d => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
        from F).obj ⟨a⟩) hA'
  have hex : ∀ a, ∃ M : SemifreeOperators R.1,
      S'.obj ⟨a⟩ = SemifreeOperators.toTuple (R := R) M := by
    intro a
    have h₁ := hobjA a
    generalize S'.obj ⟨a⟩ = X at h₁
    obtain ⟨alg, m, obj⟩ := X
    subst h₁
    exact ⟨⟨m, obj⟩, rfl⟩
  choose M hM using hex
  refine CoherentNerve.exists_comp_eq (G := operatorSpacesIncl R)
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :)) S' M hM fun a b e s => ?_
  have hval : (⟨(S'.obj ⟨a⟩).alg, (S'.obj ⟨b⟩).alg,
      ((moduleTuplesToAlgebras k).map _ _).app e ((S'.map ⟨a⟩ ⟨b⟩).app e s)⟩ :
      Σ X Y : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom X Y).obj e) =
      ⟨R, R, ((show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
          from constAlgebra R d).map ⟨a⟩ ⟨b⟩).app e s⟩ :=
    congrArg (fun F : (DGAlgebra k).obj d => CoherentNerve.chainValue (show EnrichedFunctor
      SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
        from F) e ⟨a, b, s⟩) hA'
  have hid : ∀ (n : SimplexCategoryᵒᵖ) (θ : e ⟶ n),
      HEq ((((S'.map ⟨a⟩ ⟨b⟩).app e s).1.app n θ).algHom) (𝟙 ((tensorForms R.1).obj n)) := by
    intro n θ
    let P : (Σ X Y : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom X Y).obj e) → Prop :=
      fun t => HEq (t.2.2.1.app n θ) (𝟙 ((tensorForms R.1).obj n))
    have hP : P
          ⟨R, R, ((show EnrichedFunctor SSet.{u}
            (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
              from constAlgebra R d).map ⟨a⟩ ⟨b⟩).app e s⟩ :=
      heq_of_eq (constAlgebra_app R a b s n θ)
    exact (congrArg P hval).mpr hP
  have key : ∀ {X Y : (moduleTuples k).Obj}
      (hX : X = SemifreeOperators.toTuple (R := R) (M a))
      (hY : Y = SemifreeOperators.toTuple (R := R) (M b))
      (x : (SimplicialCategory.sHom X Y).obj e),
      (∀ n θ, HEq (x.1.app n θ).algHom (𝟙 ((tensorForms R.1).obj n))) →
      ∃ w, ((operatorSpacesIncl R).map (M a) (M b)).app e w = CoherentNerve.sCast hX hY x := by
    intro X Y hX hY x hx
    subst hX hY
    exact ⟨⟨x.1, fun n θ => eq_of_heq (hx n θ)⟩, Subtype.ext rfl⟩
  exact key (hM a) (hM b) _ hid

/-- The map of the coherent nerve to the family is injective. -/
theorem operatorNerveMap_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((operatorNerveMap R).app d) :=
  CoherentNerve.comp_injective (G := operatorSpacesIncl R)
    (fun M N h => by
      obtain ⟨m, M⟩ := M
      obtain ⟨n, N⟩ := N
      have h' := SemifreeTuple.mk.inj h
      obtain rfl : m = n := h'.2.1
      exact congrArg _ (eq_of_heq h'.2.2))
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :))

/-- The coherent nerve of the tuples over `R`, as a map to the modules over `R`. -/
noncomputable def toMod :
    SimplicialNerve (operatorSpaces R).Obj ⟶ (Mod (algebraVertex R) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (operatorNerveMap R) (by
    rintro d _ ⟨T, rfl⟩
    exact operatorNerveMap_mem R T)

instance : IsIso (toMod R) := by
  have : ∀ d, IsIso ((toMod R).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => operatorNerveMap_injective R d (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨T, hT⟩ := exists_of_mem_mod R x
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- On maps of tuples the comparison is the one by constant forms. -/
theorem nerveMap_operatorFunctor_toMod :
    nerveMap (operatorFunctor R) ≫ CoherentNerve.ofNerve (operatorSpaces R).Obj ≫ toMod R =
      constantForms R := by
  refine (cancel_mono (Mod (algebraVertex R)).ι).1 ?_
  have h := congrArg (fun g => nerveMap (operatorFunctor R) ≫ g)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (G := operatorSpacesIncl R))
  refine h.trans ?_
  have hu : operatorFunctor R ⋙ CoherentNerve.underlying (operatorSpacesIncl R) =
      constantFormsFunctor R := CategoryTheory.Functor.ext (fun _ => rfl) fun X Y F => by
    refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
    exact (CoherentNerve.underlying_map _ _).trans ((Equiv.symm_apply_eq _).2 rfl)
  exact congrArg (fun G => nerveMap G ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) hu

variable [Algebra ℚ k]

/-- The mapping objects of tuples over `R` are Kan complexes. -/
theorem kanComplex_operatorSpaces (X Y : (operatorSpaces R).Obj) :
    SSet.KanComplex (SimplicialCategory.sHom X Y) := by
  have hfib := fibration_moduleTuplesToAlgebras_map (k := k) ((operatorSpacesIncl R).obj X)
    ((operatorSpacesIncl R).obj Y)
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let ι' := (operatorSpacesIncl R).map X Y
  have hf' : SSet.horn.IsCompatible fun j hj => f j hj ≫ ι' := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j l hj hl hjl
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι') (hf j l hj hl hjl)).trans
        (Category.assoc _ _ _))
  let p := (moduleTuplesToAlgebras k).map ((operatorSpacesIncl R).obj X)
    ((operatorSpacesIncl R).obj Y)
  let v : (SimplicialCategory.sHom (C := (semifreeAlgebras k).Obj) R R) _⦋0⦌ :=
    SimplicialCategory.homEquiv' (C := (semifreeAlgebras k).Obj) R R (𝟙 _)
  have hp : ι' ≫ p = SSet.const v := by
    ext d F
    exact Subtype.ext (Functor.functorHom_ext fun m θ => F.2 m θ)
  obtain ⟨φ, hφ, hφp⟩ := hf'.exists_lift p (SSet.const v) fun j hj => by
    rw [Category.assoc, hp]
    rfl
  have hmem : ∀ d (x : (Δ[n + 1] : SSet.{u}).obj d), (φ.app d x).1 ∈
      ((operatorSpaces R).hom X Y).obj d := by
    intro d x m θ
    exact congrArg (fun z : (SimplicialCategory.sHom (C := (semifreeAlgebras k).Obj) R R).obj d =>
      z.1.app m θ) (ConcreteCategory.congr_hom (NatTrans.congr_app hφp d) x)
  refine ⟨{ app := fun d => ↾fun x => ⟨(φ.app d x).1, hmem d x⟩
            naturality := fun d d' g => ?_ }, fun j hj => ?_⟩
  · ext x
    exact Subtype.ext (congrArg Subtype.val (NatTrans.naturality_apply φ g x) :)
  · ext d x
    exact Subtype.ext (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hφ j hj) d) x) :)

/-- The coherent nerve of the tuples over `R` is a quasicategory. -/
theorem quasicategory_operatorSpaces :
    SSet.Quasicategory (SimplicialNerve (operatorSpaces R).Obj) :=
  have : ∀ X Y : (operatorSpaces R).Obj, SSet.KanComplex (SimplicialCategory.sHom X Y) :=
    kanComplex_operatorSpaces R
  CoherentNerve.quasicategory_simplicialNerve

end DerivedGeometry
