import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.DerivedGeometry.DG.TupleProjection
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The modules form a coCartesian family of symmetric monoidal infinity-categories

Over a `ℚ`-algebra the projections of tuples of modules to their members give coCartesian
transformations over the edges `ρ^i`, and a tuple is the family of its members, so the Segal
condition holds over every semifree algebra.

## Main results

* `DerivedGeometry.segal_modProj`, `DerivedGeometry.isSymmetricMonoidal_modProj`.
* `DerivedGeometry.isCoCartesianFamily_moduleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : ℕ)
  (i : Fin n)

/-- The homotopy from the tuples to their members at `i`. -/
noncomputable abbrev memberHomotopy :
    SimplicialNerve (tuplesOver R n).Obj ⊗ Δ[1] ⟶ moduleFamily k :=
  CoherentNerve.transformation _ (isNatural_memberHom R n i)

/-- The ends of the homotopy lie over `ρ^i`. -/
lemma map_endApp_memberHom {M M' : (tuplesOver R n).Obj} (s t : Fin 2) (h : s ≤ t)
    (x : (sHom M M').obj (op ⦋0⦌)) :
    ∀ (hs : (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue (tuplesOverIncl R n)
        ((memberFunctor R n i).comp SSet (semifreeModulesIncl R)) s M) =
          (ComposableArrows.mk₁ (FinPtd.rho.{u + 1} n i)).obj s)
      (ht : (ComposableArrows.mk₁ (FinPtd.rho.{u + 1} n i)).obj t =
        (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue (tuplesOverIncl R n)
          ((memberFunctor R n i).comp SSet (semifreeModulesIncl R)) t M')),
      (moduleTuplesToFinPtd k).map ((homEquiv' _ _).symm (CoherentNerve.endApp
          (F₀ := tuplesOverIncl R n)
          (F₁ := (memberFunctor R n i).comp SSet (semifreeModulesIncl R))
          (fun M => memberHom R n i M) s t h x)) =
        eqToHom hs ≫ (ComposableArrows.mk₁ (FinPtd.rho.{u + 1} n i)).map (homOfLE h) ≫
          eqToHom ht := by
  fin_cases s <;> fin_cases t
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact (x.2 (op ⦋0⦌) _).2
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (· ≫ FinPtd.rho.{u} n i) (x.2 (op ⦋0⦌) _).2).trans (Category.id_comp _)
  · exact absurd h (by decide)
  · intro hs ht
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
    exact ((memberApp R n i x).2 (op ⦋0⦌) _).2

/-- The homotopy to the members lies over `ρ^i`. -/
lemma memberHomotopy_comp_toNFin :
    memberHomotopy R n i ≫ moduleFamilyToNFin k =
      snd _ _ ≫ yonedaEquiv.symm (NFin.rho.{u + 1} n i).edge := by
  ext d q
  have hobj : ∀ (s : Fin 2) (X : (tuplesOver R n).Obj),
      (moduleTuplesToFinPtd k).obj (CoherentNerve.endValue (tuplesOverIncl R n)
        ((memberFunctor R n i).comp SSet (semifreeModulesIncl R)) s X) =
          (ComposableArrows.mk₁ (FinPtd.rho.{u + 1} n i)).obj s := by
    intro s X
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.ext (fun a => hobj _ _) fun a b f => ?_
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (tuplesOver R n).Obj := q.1
  let τ := stdSimplex.asOrderHom q.2
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (memberHomotopy R n i).app d q)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} a ≤ ULift.up b from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  exact map_endApp_memberHom R n i (τ a) (τ b) (τ.monotone (leOfHom f)) _ (hobj _ _) (hobj _ _).symm

/-- The homotopy to the members lies over the algebra. -/
lemma memberHomotopy_comp_toAlgebra :
    memberHomotopy R n i ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) := by
  ext d q
  let τ := stdSimplex.asOrderHom q.2
  have hobj : ∀ (s : Fin 2) (X : (tuplesOver R n).Obj),
      (moduleTuplesToAlgebras k).obj (CoherentNerve.endValue (tuplesOverIncl R n)
        ((memberFunctor R n i).comp SSet (semifreeModulesIncl R)) s X) = R := by
    intro s X
    fin_cases s <;> rfl
  refine CoherentNerve.functor_ext_values (fun a => hobj _ _) fun a b e s => ?_
  have key : ∀ (s t : Fin 2) (h : s ≤ t) {M M' : (tuplesOver R n).Obj}
      (x : (sHom M M').obj e) (hs ht),
      CoherentNerve.sCast (C := (semifreeAlgebras k).Obj) hs ht
        (((moduleTuplesToAlgebras k).map _ _).app e (CoherentNerve.endApp
          (F₀ := tuplesOverIncl R n)
          (F₁ := (memberFunctor R n i).comp SSet (semifreeModulesIncl R))
          (fun M => memberHom R n i M) s t h x)) =
        CoherentNerve.sId (C := (semifreeAlgebras k).Obj) R e := by
    intro s t h M M' x
    fin_cases s <;> fin_cases t
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ => (x.2 m θ).1)
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ =>
        (congrArg (· ≫ 𝟙 _) (x.2 m θ).1).trans (Category.id_comp _))
    · exact absurd h (by decide)
    · intro hs ht
      exact Subtype.ext (Functor.functorHom_ext fun m θ => ((memberApp R n i x).2 m θ).1)
  refine (key (τ a.down) (τ b.down) (τ.monotone (CoherentNerve.Chains.le_of_chain s : a ≤ b))
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (tuplesOver R n).Obj from q.1).map ⟨a⟩ ⟨b⟩).app e s) (hobj _ _) (hobj _ _)).trans ?_
  exact Subtype.ext (Functor.functorHom_ext fun m θ => (constAlgebra_app R a b s m θ).symm)

/-- The members at `i` of the fibre at `n` points, as a map to the modules over `R`. -/
noncomputable def memberMap :
    (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) ⟶ moduleCategory R :=
  (tupleNerveIso R n).inv ≫ CoherentNerve.mapOfEnriched (memberFunctor R n i) ≫
    (moduleNerveIso R).hom

/-- The homotopy from the fibre at `n` points to its members at `i`. -/
noncomputable def memberTransformation :
    (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      Mod (algebraVertex R) :=
  SSet.Subcomplex.lift ((tupleNerveIso R n).inv ▷ Δ[1] ≫ memberHomotopy R n i)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, memberHomotopy_comp_toAlgebra, comp_const]))

/-- The inclusion of the fibre at `n` points, through the coherent nerve. -/
lemma tupleNerveIso_inv_map :
    (tupleNerveIso R n).inv ≫ tupleNerveMap R n = tupleFibreIncl R n :=
  (congrArg ((tupleNerveIso R n).inv ≫ ·)
    (rfl : tupleNerveMap R n = toTupleFibre R n ≫ tupleFibreIncl R n)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tupleFibreIncl R n)
        (tupleNerveIso R n).inv_hom_id).trans (Category.id_comp _)))

variable [Algebra ℚ k]

/-- Taking members is associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_memberMap :
    IsAssociatedFunctor (modProj (algebraVertex R)) (NFin.rho.{u + 1} n i) (memberMap R n i) := by
  refine ⟨memberTransformation R n i, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · change memberTransformation R n i ≫ (Mod (algebraVertex R)).ι ≫ moduleFamilyToNFin k = _
    rw [← Category.assoc, show memberTransformation R n i ≫ (Mod (algebraVertex R)).ι =
      (tupleNerveIso R n).inv ▷ Δ[1] ≫ memberHomotopy R n i from SSet.Subcomplex.lift_ι _ _,
      Category.assoc, memberHomotopy_comp_toNFin, whiskerRight_snd_assoc]
  · refine IsCoCartesianEdge.of_isPullback
      (Prestack.isPullback_mod (algebraVertex R)) ?_
    let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (tuplesOver R n).Obj := (tupleNerveIso R n).inv.app _ x
    have e : (Mod (algebraVertex R)).ι.app _
        (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ memberTransformation R n i)) =
        (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (memberHom R n i (T.obj ⟨⟨0⟩⟩))) := by
      refine Eq.trans ?_ (CoherentNerve.transformation_app_edge _ (isNatural_memberHom R n i) T)
      rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
      change (memberHomotopy R n i).app _
        ((tupleNerveIso R n).inv.app _ (((fibre (modProj (algebraVertex R))
          (NFin.pt.{u + 1} n) : SSet.{u + 1})).σ 0 x), stdSimplex.objMk₁ 1) = _
      rw [SSet.σ_naturality_apply]
      rfl
    rw [e]
    exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
      (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
      (isStrictlyCoCartesianPair_memberHom R n i _)
  · rw [← cancel_mono (Mod (algebraVertex R)).ι, Category.assoc,
      show memberTransformation R n i ≫ (Mod (algebraVertex R)).ι =
        (tupleNerveIso R n).inv ▷ Δ[1] ≫ memberHomotopy R n i from SSet.Subcomplex.lift_ι _ _,
      SSet.ι₀_comp_assoc]
    exact (congrArg ((tupleNerveIso R n).inv ≫ ·)
      (CoherentNerve.ι₀_comp_transformation _ (isNatural_memberHom R n i))).trans
        (tupleNerveIso_inv_map R n)
  · rw [← cancel_mono (Mod (algebraVertex R)).ι, Category.assoc,
      show memberTransformation R n i ≫ (Mod (algebraVertex R)).ι =
        (tupleNerveIso R n).inv ▷ Δ[1] ≫ memberHomotopy R n i from SSet.Subcomplex.lift_ι _ _,
      SSet.ι₁_comp_assoc]
    exact (congrArg ((tupleNerveIso R n).inv ≫ ·)
      (CoherentNerve.ι₁_comp_transformation _ (isNatural_memberHom R n i))).trans
        (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

omit i

omit [Algebra ℚ k] in
/-- The fibre at `n` points is the product of the modules at each position. -/
theorem isIso_pi_lift_memberMap : IsIso (Limits.Pi.lift (memberMap R n)) := by
  have hobj : ∀ M M' : (tuplesOver R n).Obj,
      (∀ i, (memberFunctor R n i).obj M = (memberFunctor R n i).obj M') → M = M' :=
    fun M M' h => funext h
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
  · have e : (tupleNerveIso R n).inv.app d x = (tupleNerveIso R n).inv.app d y :=
      CoherentNerve.comp_jointly_injective (G := memberFunctor R n) hobj
        (memberFunctor_jointly_injective R n) fun i =>
          ((isIso_iff_bijective ((moduleNerveIso R).hom.app d)).1 inferInstance).1 (h i)
    exact ((isIso_iff_bijective ((tupleNerveIso R n).inv.app d)).1 inferInstance).1 e
  · let T (i : Fin n) := (moduleNerveIso R).inv.app d (z i)
    obtain ⟨S, hS⟩ := CoherentNerve.exists_comp_eq_family (G := memberFunctor R n)
      (fun Z => ⟨Z, fun i => rfl⟩) (memberFunctor_jointly_injective R n)
      (exists_memberFunctor_eq R n) T
    refine ⟨(tupleNerveIso R n).hom.app d S, fun i => ?_⟩
    change (moduleNerveIso R).hom.app d ((CoherentNerve.mapOfEnriched (memberFunctor R n i)).app d
      ((tupleNerveIso R n).inv.app d ((tupleNerveIso R n).hom.app d S))) = z i
    rw [show (tupleNerveIso R n).inv.app d ((tupleNerveIso R n).hom.app d S) = S from
      ConcreteCategory.congr_hom ((tupleNerveIso R n).hom_inv_id_app d) S]
    exact (congrArg ((moduleNerveIso R).hom.app d) (hS i)).trans
      (ConcreteCategory.congr_hom ((moduleNerveIso R).inv_hom_id_app d) (z i))

/-- The Segal condition for the modules over a semifree algebra. -/
theorem segal_modProj :
    ∃ F : Fin n → ((fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} n) : SSet.{u + 1}) ⟶
        fibre (modProj (algebraVertex R)) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (modProj (algebraVertex R)) (NFin.rho n i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have := isIso_pi_lift_memberMap R n
  have : InnerFibration (modProj (algebraVertex R)) :=
    (IsCoCartesianFibration.of_isPullback (Prestack.isPullback_mod (algebraVertex R))
      (isCoCartesianFibration_moduleFamilyProj k)).1
  exact ⟨memberMap R n, fun i => isAssociatedFunctor_memberMap R n i, isEquivalence_of_isIso _⟩

omit n

/-- The modules over a semifree algebra are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_modProj : IsSymmetricMonoidal (modProj (algebraVertex R)) where
  isCoCartesianFibration := IsCoCartesianFibration.of_isPullback
    (Prestack.isPullback_mod (algebraVertex R)) (isCoCartesianFibration_moduleFamilyProj k)
  segal n := segal_modProj R n

variable (k)

/-- Modules and base change form a coCartesian family of symmetric monoidal
infinity-categories. -/
theorem isCoCartesianFamily_moduleFamilyProj : IsCoCartesianFamily (moduleFamilyProj k) := by
  refine ⟨isCoCartesianFibration_moduleFamilyProj k, fun s => ?_⟩
  obtain ⟨R, rfl⟩ := CoherentNerve.exists_eq_vertexOf s
  have e : algebraVertex (k := k) R = CoherentNerve.vertexOf R := rfl
  rw [← e]
  exact (isSymmetricMonoidal_of_isPullback_iff (isPullback_fibre_slice _ _)
    (Prestack.isPullback_mod (algebraVertex R))).2 (isSymmetricMonoidal_modProj R)

end DerivedGeometry
