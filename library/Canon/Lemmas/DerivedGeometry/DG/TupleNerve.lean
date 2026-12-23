import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve

/-!
# Tuples of modules over one algebra as a coherent nerve

The tuples of `n` semifree modules over a semifree algebra `R`, with the families of maps that
fix the algebra and the positions, form a simplicial category.  Its coherent nerve is the fibre
of the modules over `R` at the pointed set with `n` points.

## Main definitions and results

* `DerivedGeometry.tuplesOver R n`: the simplicial category.
* `DerivedGeometry.tupleNerveIso R n`: the isomorphism of its coherent nerve with the fibre.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : ℕ)

/-- A tuple of `n` modules over `R`. -/
abbrev tupleOn (M : Fin n → SemifreeModule R.1.obj) : SemifreeTuple k :=
  ⟨R, FinPtd.of n, M⟩

/-- The simplicial category of tuples of `n` semifree modules over one algebra. -/
noncomputable def tuplesOver : SimplicialSubcategory
    (SimplicialObject (ModuleTuple.{u} k)) (Fin n → SemifreeModule R.1.obj) where
  obj M := (tupleOn R n M).forms
  hom M N :=
    { obj := fun d => Set.ofPred fun F : (SimplicialCategory.sHom (tupleOn R n M).forms
        (tupleOn R n N).forms).obj d => ∀ (e : SimplexCategoryᵒᵖ) (θ : d ⟶ e),
          (F.app e θ).algHom = 𝟙 ((tensorForms R.1).obj e) ∧
            (F.app e θ).indexHom = 𝟙 (FinPtd.of.{u} n)
      map := fun f _ hF e θ => hF e (f ≫ θ) }
  id_mem _ e _ := ⟨rfl, rfl⟩
  comp_mem {_ _ _ d a b} ha hb e θ := by
    refine ⟨?_, ?_⟩
    · show (a.app e θ).algHom ≫ (b.app e θ).algHom = _
      rw [(ha e θ).1, (hb e θ).1]
      exact Category.id_comp _
    · show (a.app e θ).indexHom ≫ (b.app e θ).indexHom = _
      rw [(ha e θ).2, (hb e θ).2]
      exact Category.id_comp _

/-- The inclusion in the simplicial category of all tuples. -/
noncomputable def tuplesOverIncl :
    EnrichedFunctor SSet.{u} (tuplesOver R n).Obj (moduleTuples k).Obj where
  obj M := tupleOn R n M
  map M N := SSet.Subcomplex.lift ((tuplesOver R n).hom M N).ι (by
    rintro d _ ⟨⟨F, hF⟩, rfl⟩ e θ
    show (formsIncl R.1).app e ≫ (F.app e θ).algHom = (formsIncl R.1).app e
    rw [(hF e θ).1]
    exact Category.comp_id _)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The coherent nerve of the tuples over `R`, in the family of modules. -/
noncomputable def tupleNerveMap :
    SimplicialNerve (tuplesOver R n).Obj ⟶ moduleFamily k :=
  CoherentNerve.mapOfEnriched (tuplesOverIncl R n)

/-- The fibre of the modules over `R` at the pointed set with `n` points, in the family. -/
noncomputable abbrev tupleFibreIncl :
    (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) ⟶ moduleFamily k :=
  (fibre (modProj (algebraVertex R)) (NFin.pt n)).ι ≫ (Mod (algebraVertex R)).ι

/-- The map of coherent nerves is injective. -/
theorem tupleNerveMap_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((tupleNerveMap R n).app d) :=
  CoherentNerve.comp_injective (G := tuplesOverIncl R n)
    (fun _ _ h => eq_of_heq (SemifreeTuple.mk.inj h).2.2)
    (fun _ _ _ _ _ h => Subtype.ext (congrArg Subtype.val h :))

/-- The image of the coherent nerve lies in the fibre at `n` points. -/
theorem tupleNerveMap_mem {d : SimplexCategoryᵒᵖ}
    (T : (SimplicialNerve (tuplesOver R n).Obj).obj d) :
    ∃ h : (tupleNerveMap R n).app d T ∈ (Mod (algebraVertex R)).obj d,
      (⟨(tupleNerveMap R n).app d T, h⟩ : (Mod (algebraVertex R) : SSet.{u + 1}).obj d) ∈
        (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n)).obj d := by
  refine ⟨(mem_ofSimplex_vertex_iff _ _).2 ?_, (mem_ofSimplex_vertex_iff _ _).2 ?_⟩
  · refine CoherentNerve.functor_ext_values (fun _ => rfl) fun a b e s => ?_
    refine Subtype.ext (Functor.functorHom_ext fun m θ => ?_)
    exact (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (tuplesOver R n).Obj from T).map ⟨a⟩ ⟨b⟩).app e s).2 m θ |>.1
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
    change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (moduleTuples k).Obj from (tupleNerveMap R n).app d T)).map
      (CoherentNerve.edgePath _ _
        (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
    rw [CoherentNerve.underlying_map]
    exact ((((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (tuplesOver R n).Obj from T).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
        (SimplicialCategory.homEquiv' _ _ (CoherentNerve.edgePath _ _
          (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f))))).2 (op ⦋0⦌)
            _).2

/-- Every simplex of the fibre at `n` points comes from the coherent nerve. -/
theorem exists_of_mem_tupleFibre {d : SimplexCategoryᵒᵖ}
    (x : (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}).obj d) :
    ∃ T, (tupleNerveMap R n).app d T = (tupleFibreIncl R n).app d x := by
  obtain ⟨⟨S, hA⟩, hN⟩ := x
  have hA' := (mem_ofSimplex_vertex_iff _ _).1 hA
  have hN' := (mem_ofSimplex_vertex_iff _ _).1 hN
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := S
  have hex : ∀ a, ∃ M, S'.obj ⟨a⟩ = tupleOn R n M := by
    intro a
    have h₁ : (S'.obj ⟨a⟩).alg = R :=
      congrArg (fun F : (DGAlgebra k).obj d => (show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj
          from F).obj ⟨a⟩) hA'
    have h₂ : (S'.obj ⟨a⟩).index.card = n :=
      congrArg (fun F : ComposableArrows FinPtd.{u + 1} d.unop.len => (F.obj a.down).card) hN'
    generalize S'.obj ⟨a⟩ = X at h₁ h₂
    obtain ⟨alg, ⟨m⟩, obj⟩ := X
    subst h₁
    obtain rfl : m = n := h₂
    exact ⟨obj, rfl⟩
  choose M hM using hex
  refine CoherentNerve.exists_comp_eq (G := tuplesOverIncl R n)
    (fun _ _ _ x y h => Subtype.ext (congrArg Subtype.val h :)) S' M hM fun a b e s => ?_
  have key : ∀ {X Y : (moduleTuples k).Obj} (hX : X = tupleOn R n (M a))
      (hY : Y = tupleOn R n (M b)) (x : (SimplicialCategory.sHom X Y).obj e),
      (∀ m θ, HEq (x.1.app m θ).algHom (𝟙 ((tensorForms R.1).obj m)) ∧
        HEq (x.1.app m θ).indexHom (𝟙 (FinPtd.of.{u} n))) →
      ∃ w, ((tuplesOverIncl R n).map (M a) (M b)).app e w = CoherentNerve.sCast hX hY x := by
    intro X Y hX hY x hx
    subst hX hY
    exact ⟨⟨x.1, fun m θ => ⟨eq_of_heq (hx m θ).1, eq_of_heq (hx m θ).2⟩⟩, Subtype.ext rfl⟩
  refine key (hM a) (hM b) _ fun m θ => ⟨?_, ?_⟩
  · let P : (Σ X Y : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom X Y).obj e) → Prop :=
      fun t => HEq (t.2.2.1.app m θ) (𝟙 ((tensorForms R.1).obj m))
    exact (congrArg P (congrArg (fun F : (DGAlgebra k).obj d => CoherentNerve.chainValue
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (semifreeAlgebras k).Obj from F) e ⟨a, b, s⟩) hA')).mpr
          (heq_of_eq (constAlgebra_app R a b s m θ))
  · rw [indexHom_eq_edgePath S' a b s m θ]
    refine (heq_of_eq (Functor.congr_hom hN'
      (homOfLE (show a.down ≤ b.down from (s.obj 0).left_le b (s.obj 0).right)))).trans ?_
    have key : ∀ {X Y : FinPtd.{u + 1}} (hX : X = FinPtd.of n) (hY : FinPtd.of n = Y),
        HEq (eqToHom hX ≫ 𝟙 (FinPtd.of.{u + 1} n) ≫ eqToHom hY) (𝟙 (FinPtd.of.{u} n)) := by
      intro X Y hX hY
      subst hX hY
      simp only [eqToHom_refl, Category.id_comp]
      exact HEq.rfl
    exact key _ _

/-- The coherent nerve of the tuples over `R`, as a map to the fibre at `n` points. -/
noncomputable def toTupleFibre :
    SimplicialNerve (tuplesOver R n).Obj ⟶
      (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.Subcomplex.lift (tupleNerveMap R n) (by
    rintro d _ ⟨T, rfl⟩
    exact (tupleNerveMap_mem R n T).1)) (by
    rintro d _ ⟨T, rfl⟩
    exact (tupleNerveMap_mem R n T).2)

instance : IsIso (toTupleFibre R n) := by
  have : ∀ d, IsIso ((toTupleFibre R n).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => tupleNerveMap_injective R n d
      (congrArg (fun y => (tupleFibreIncl R n).app d y) h), fun x => ?_⟩
    obtain ⟨T, hT⟩ := exists_of_mem_tupleFibre R n x
    exact ⟨T, Subtype.ext (Subtype.ext hT)⟩
  exact NatIso.isIso_of_isIso_app _

/-- The fibre at `n` points is the coherent nerve of the tuples of `n` modules. -/
noncomputable def tupleNerveIso :
    SimplicialNerve (tuplesOver R n).Obj ≅
      (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) :=
  asIso (toTupleFibre R n)

end DerivedGeometry
