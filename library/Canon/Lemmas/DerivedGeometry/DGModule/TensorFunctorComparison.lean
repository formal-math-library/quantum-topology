import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.TensorSlot
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The tensor functors of modules are the strict tensor products

Tuples of modules with fixed positions are given by their members, so simplicial functors `P a`
to the modules give a functor to the fibre of the modules at `n` points with members the `P a`.
The universal multilinear maps give a coCartesian transformation over the fold map from it to
the tensor product of the `P a`.  So a tensor functor in one variable is naturally equivalent
to the coherent nerve of the simplicial functor that tensors with the fixed modules.

## Main results

* `DerivedGeometry.familyTuples`: the tuples of the values, with fixed positions.
* `DerivedGeometry.exists_areNaturallyEquivalent_tensorSpaces`: a tensor functor is a strict one.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] {n : ℕ}
  (P : Fin n → EnrichedFunctor SSet.{u} A (semifreeModules R).Obj)

/-- The simplices of values keep the positions at all levels. -/
theorem familySimplex_indexHom {X Y : A} {d e : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    (θ : d ⟶ e) : ((familySimplex P F).1.app e θ).indexHom = 𝟙 (FinPtd.of.{u} n) := by
  have h := indexHom_restrict k (familySimplex P F).1 (𝟙 d) θ
  rw [Category.id_comp] at h
  exact h.trans ((spaceCoefficients_indexHom _).symm.trans
    (spaceCoefficients_familySimplex_indexHom P F))

/-- The tuples of the values, with fixed positions. -/
noncomputable def familyTuples : EnrichedFunctor SSet.{u} A (tuplesOver R n).Obj where
  obj X := fun a => (P a).obj X
  map X Y :=
    { app := fun _ => ↾fun F => ⟨(familySimplex P F).1, fun m θ =>
        ⟨(familySimplex P F).2 m θ, familySimplex_indexHom P F θ⟩⟩
      naturality := fun d e θ => by
        ext F
        exact Subtype.ext (congrArg Subtype.val (familySimplex_map P θ F) :) }
  map_id X := by
    ext d ⟨⟩
    exact Subtype.ext (congrArg Subtype.val
      (congrArg (fun φ => φ.app d PUnit.unit) ((familySpaces P).map_id X)) :)
  map_comp X Y Z := by
    ext d ⟨F, G⟩
    exact Subtype.ext (congrArg Subtype.val
      (CoherentNerve.map_app_sComp (familySpaces P) F G) :)

/-- The projection to a member is that of the tuple. -/
theorem constantFormsFunctor_map_tupleProjection (M : Fin n → SemifreeModule R.1.obj) (a : Fin n) :
    (constantFormsFunctor R).map (tupleProjection (R := R) ⟨FinPtd.of n, M⟩ a) =
      memberHom R n a M := by
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  refine ModuleTuple.Hom.ext (levelExtension_algHom _ d) (levelExtension_indexHom _ d)
    fun j x => ?_
  refine Eq.trans ?_ ((comp_memberLevel_maps R n a M (𝟙 _) j x).symm.trans
    (congrArg (fun f => (f.maps j).toFun x) (Category.id_comp (memberLevel R n a M d))))
  exact (congrArg (fun f => (f.maps j).toFun x)
    (Category.id_comp (levelExtension (tupleProjection (R := R) ⟨FinPtd.of n, M⟩ a) d))).symm.trans
      (levelExtension_tupleProjection_maps (X := ⟨FinPtd.of n, M⟩) (𝟙 _) j x)

/-- The members of the tuples of values are the values. -/
theorem familyTuples_comp_memberFunctor (a : Fin n) :
    (familyTuples P).comp SSet (memberFunctor R n a) = P a := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  ext d F
  refine memberApp_eq R n a ?_
  have h := congrArg (((operatorSpacesIncl R).map (familyTuple P X).space
    (oneOperators R ((P a).obj Y)).space).app d) (familySimplex_projection P F a).symm
  have h' := ((CoherentNerve.map_app_sComp (operatorSpacesIncl R) _ _).symm.trans h).trans
    (CoherentNerve.map_app_sComp (operatorSpacesIncl R) _ _)
  unfold IsMember
  rw [← constantFormsFunctor_map_tupleProjection, ← constantFormsFunctor_map_tupleProjection]
  exact h'

/-- The map to the fibre at `n` points whose members are the values. -/
noncomputable def familyFibreMap :
    SimplicialNerve A ⟶
      (InfinityCat.fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) :=
  CoherentNerve.mapOfEnriched (familyTuples P) ≫ (tupleNerveIso R n).hom

/-- The members of the map to the fibre are the values. -/
theorem familyFibreMap_memberMap (a : Fin n) :
    familyFibreMap P ≫ memberMap R n a =
      CoherentNerve.mapOfEnriched (P a) ≫ (moduleNerveIso R).hom := by
  rw [familyFibreMap, memberMap, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (congrArg CoherentNerve.mapOfEnriched
    (familyTuples_comp_memberFunctor P a))

/-- The homotopy from the tuples of values to their tensor products. -/
noncomputable def tensorTransformation :
    SimplicialNerve A ⊗ Δ[1] ⟶ (Mod (algebraVertex R) : SSet.{u + 1}) :=
  CoherentNerve.transformation _ (isNatural_tensorUniversal P) ≫ toMod R

/-- The homotopy starts at the map to the fibre. -/
theorem ι₀_comp_tensorTransformation :
    ι₀ ≫ tensorTransformation P = familyFibreMap P ≫
      (InfinityCat.fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n)).ι := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toMod R)
    (CoherentNerve.ι₀_comp_transformation _ (isNatural_tensorUniversal P)))).trans ?_
  rw [← cancel_mono (Mod (algebraVertex R)).ι]
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The homotopy ends at the tensor products. -/
theorem ι₁_comp_tensorTransformation :
    ι₁ ≫ tensorTransformation P =
      (CoherentNerve.mapOfEnriched (tensorSpaces P) ≫ (moduleNerveIso R).hom) ≫
        (InfinityCat.fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} 1)).ι := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toMod R)
    (CoherentNerve.ι₁_comp_transformation _ (isNatural_tensorUniversal P)))).trans ?_
  rw [← cancel_mono (Mod (algebraVertex R)).ι]
  ext d S
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The ends of the homotopy lie over the fold map. -/
theorem map_endApp_tensorUniversal {X Y : A} (s t : Fin 2) (h : s ≤ t)
    (x : (sHom X Y).obj (op ⦋0⦌)) :
    ∀ (hs : (moduleTuplesToFinPtd k).obj ((operatorSpacesIncl R).obj (CoherentNerve.endValue (familySpaces P)
          ((tensorSpaces P).comp SSet (singleSpaces R)) s X)) =
        (ComposableArrows.mk₁ (FinPtd.fold.{u + 1} n)).obj s)
      (ht : (ComposableArrows.mk₁ (FinPtd.fold.{u + 1} n)).obj t =
        (moduleTuplesToFinPtd k).obj ((operatorSpacesIncl R).obj (CoherentNerve.endValue (familySpaces P)
          ((tensorSpaces P).comp SSet (singleSpaces R)) t Y))),
      (moduleTuplesToFinPtd k).map ((homEquiv' _ _).symm
        (((operatorSpacesIncl R).map _ _).app (op ⦋0⦌) (CoherentNerve.endApp
          (F₀ := familySpaces P) (F₁ := (tensorSpaces P).comp SSet (singleSpaces R))
          (fun X => (operatorFunctor R).map (tensorUniversal P X)) s t h x))) =
        eqToHom hs ≫ (ComposableArrows.mk₁ (FinPtd.fold.{u + 1} n)).map (homOfLE h) ≫
          eqToHom ht := by
  fin_cases s <;> fin_cases t
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact familySimplex_indexHom P x _
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg₂ (fun α β => α ≫ β) (familySimplex_indexHom P x _)
      (levelExtension_indexHom (tensorUniversal P Y) _)).trans ?_
    exact Category.id_comp _
  · exact absurd h (by decide)
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact ((((tensorSpaces P).map X Y).app _ x).2 (op ⦋0⦌) _).2

/-- The homotopy lies over the fold map. -/
theorem tensorTransformation_comp_modProj :
    tensorTransformation P ≫ modProj (algebraVertex R) =
      snd _ _ ≫ yonedaEquiv.symm (NFin.fold.{u + 1} n).edge := by
  ext d q
  have hobj : ∀ (s : Fin 2) (X : A),
      (moduleTuplesToFinPtd k).obj ((operatorSpacesIncl R).obj (CoherentNerve.endValue (familySpaces P)
          ((tensorSpaces P).comp SSet (singleSpaces R)) s X)) =
        (ComposableArrows.mk₁ (FinPtd.fold.{u + 1} n)).obj s := by
    intro s X
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.ext (fun a => hobj _ _) fun a b f => ?_
  let τ := stdSimplex.asOrderHom q.2
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from ((tensorTransformation P).app d q).1)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} a ≤ ULift.up b from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  exact map_endApp_tensorUniversal P (τ a) (τ b) (τ.monotone (leOfHom f)) _ (hobj _ _)
    (hobj _ _).symm

variable [Algebra ℚ k]

/-- The homotopy is coCartesian over the fold map. -/
theorem isCoCartesianTransformation_tensorTransformation :
    IsCoCartesianTransformation (modProj (algebraVertex R)) (NFin.fold.{u + 1} n).edge
      (tensorTransformation P) := by
  refine ⟨tensorTransformation_comp_modProj P, fun x => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (algebraVertex R)) ?_
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) A := x
  have e : (Mod (algebraVertex R)).ι.app _
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ tensorTransformation P)) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((constantFormsFunctor R).map
          (tensorUniversal P (T.obj ⟨⟨0⟩⟩)))) := by
    rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
    change (operatorNerveMap R).app _ ((CoherentNerve.transformation _
      (isNatural_tensorUniversal P)).app _
        ((SimplicialNerve A).σ 0 x, stdSimplex.objMk₁ 1)) = _
    refine (congrArg ((operatorNerveMap R).app _) (CoherentNerve.transformation_app_edge _
      (isNatural_tensorUniversal P) T)).trans ?_
    refine (ConcreteCategory.congr_hom (congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched (G := operatorSpacesIncl R)) (op ⦋1⦌)) _).trans ?_
    refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (CoherentNerve.underlying_map _ _).trans ((Equiv.symm_apply_eq _).2 rfl)
  rw [e]
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_tensorUniversal P _)

/-- **A tensor functor of modules in one variable is naturally equivalent to tensoring with
fixed modules.** -/
theorem exists_areNaturallyEquivalent_tensorSpaces {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (moduleCategory R) _⦋0⦌}
    {G : moduleCategory R ⟶ moduleCategory R}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (modProj (algebraVertex R))
      (NFin.rho.{u + 1} n) (NFin.fold.{u + 1} n) i V G) :
    ∃ M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj,
      AreNaturallyEquivalent G ((moduleNerveIso R).inv ≫
        CoherentNerve.mapOfEnriched (tensorSpaces (slotFunctors R i M)) ≫
          (moduleNerveIso R).hom) := by
  obtain ⟨F, T, L, hF, hT, rfl, hLi, hLj⟩ := hG
  have hp := (isSymmetricMonoidal_modProj R).isCoCartesianFibration
  have := hp.1
  let v (j : {j : Fin n // j ≠ i}) := (moduleNerveIso R).inv.app _ (V j)
  choose M hM using fun j => CoherentNerve.exists_eq_vertexOf (v j)
  refine ⟨M, ?_⟩
  let S := slotFunctors R i M
  let L₀ := (moduleNerveIso R).inv ≫ familyFibreMap S
  -- the coordinates
  have hmem : ∀ j, AreNaturallyEquivalent (L ≫ memberMap R n j) (L₀ ≫ memberMap R n j) := by
    intro j
    refine (((isAssociatedFunctor_memberMap R n j).areNaturallyEquivalent hp rfl
      (hF j)).comp_left L).trans ?_
    rw [show L₀ ≫ memberMap R n j = (moduleNerveIso R).inv ≫
      CoherentNerve.mapOfEnriched (S j) ≫ (moduleNerveIso R).hom by
      rw [Category.assoc, familyFibreMap_memberMap]]
    by_cases hj : j = i
    · subst hj
      rw [show S j = EnrichedFunctor.id SSet _ from slotFunctors_self j M,
        show CoherentNerve.mapOfEnriched (EnrichedFunctor.id SSet (semifreeModules R).Obj) =
          𝟙 _ from rfl, Category.id_comp, Iso.inv_hom_id]
      exact hLi
    · rw [show S j = constantModule _ (M ⟨j, hj⟩) from slotFunctors_ne i M ⟨j, hj⟩]
      have hc : CoherentNerve.mapOfEnriched (constantModule (semifreeModules R).Obj (M ⟨j, hj⟩)) =
          SSet.const (CoherentNerve.vertexOf (M ⟨j, hj⟩)) := by
        ext d X
        exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans rfl
      rw [hc, const_comp, comp_const, ← hM ⟨j, hj⟩]
      simpa [v] using hLj ⟨j, hj⟩
  have := isIso_pi_lift_memberMap R n
  have hL : AreNaturallyEquivalent L L₀ := by
    have h := (AreNaturallyEquivalent.pi_lift hmem).comp_right (inv (Limits.Pi.lift (memberMap R n)))
    have e : ∀ f : moduleCategory R ⟶
        (InfinityCat.fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}),
        Limits.Pi.lift (fun j => f ≫ memberMap R n j) ≫ inv (Limits.Pi.lift (memberMap R n)) =
          f := fun f => by
      rw [show Limits.Pi.lift (fun j => f ≫ memberMap R n j) =
        f ≫ Limits.Pi.lift (memberMap R n) from Limits.Pi.hom_ext _ _ fun j => by simp,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rwa [e, e] at h
  refine (hL.comp_right T).trans ?_
  -- both are transports of `L₀` over the fold map
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hT
  obtain ⟨hw, hwc⟩ := isCoCartesianTransformation_tensorTransformation S
  refine hp.areNaturallyEquivalent_transport (NFin.fold.{u + 1} n) (h := L₀ ▷ Δ[1] ≫ h)
    (h' := (moduleNerveIso R).inv ▷ Δ[1] ≫ tensorTransformation S)
    ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans
      (whiskerRight_snd_assoc _ _ _)), fun x => ?_⟩
    ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
      (whiskerRight_snd_assoc _ _ _)), fun x => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hhc _
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hwc _
  · rw [ι₀_comp_assoc, h₀, ι₀_comp_assoc, ι₀_comp_tensorTransformation]
    exact Category.assoc _ _ _
  · rw [ι₁_comp_assoc, h₁]
    exact (Category.assoc _ _ _).symm
  · rw [ι₁_comp_assoc, ι₁_comp_tensorTransformation]
    exact (Category.assoc _ _ _).symm

end DerivedGeometry
