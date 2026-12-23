import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.ShiftedSection
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps

/-!
# CoCartesian edges of shifted tuples

Over a dg algebra whose unit is a boundary all modules are acyclic, so all maps of tuples of modules
to such an algebra give coCartesian edges of the family of modules.  A map of shifted tuples gives
one also if each position has one input.

## Main results

* `DerivedGeometry.SemifreeTuples.isCoCartesianEdge_edge_of_subsingleton`;
* `ComplementaryLemmas.Shifted.isCoCartesianEdge_toModules`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Koszul InfinityCat
open LanglandsSpectral.UnitPower (indexMap)

noncomputable section

namespace DerivedGeometry

/-- Over a dg algebra whose unit is a boundary all maps of dg modules are quasi-isomorphisms. -/
theorem DGModule.quasiIsomorphisms_of_subsingleton {k : Type u} [CommRing k]
    {A : CommDGAlgCat.{u} k} [Subsingleton A.zeroHomology] {M N : DGModule A.obj} (g : M ⟶ N) :
    DGModule.quasiIsomorphisms A.obj g := by
  have key : ∀ (L : DGModule A.obj) (n : ℤ), ∀ z ∈ L.cycles n, z ∈ L.boundaries n := by
    intro L n z hz
    obtain ⟨h, hh, hd⟩ := Ideal.Quotient.eq_zero_iff_mem.1
      (Subsingleton.elim (A.toZeroHomology 1) 0)
    refine ⟨h • z, add_comm (1 : ℤ) n ▸ L.smul_mem hh hz.1, ?_⟩
    refine (L.d_smul z hh).trans ?_
    rw [hd, (hz.2 : L.d z = 0), smul_zero, smul_zero, add_zero]
    exact one_smul _ z
  refine fun n => ⟨fun y hy => ⟨0, zero_mem _, key N n _ (sub_mem ?_ hy)⟩,
    fun x hx _ => key M n x hx⟩
  rw [map_zero]
  exact zero_mem _

/-- A map of semifree tuples to an algebra whose unit is a boundary gives a coCartesian edge. -/
theorem SemifreeTuples.isCoCartesianEdge_edge_of_subsingleton {k : Type u} [Field k] [CharZero k]
    {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}} [Subsingleton S.1.zeroHomology] {n m : ℕ}
    (M : Fin n → SemifreeModule R.1.obj) (N : Fin m → SemifreeModule S.1.obj)
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of m, N⟩) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge F) := by
  choose g hg using fun j => exists_semifreeTensor_liftAlong (F.hom.maps j)
  exact isCoCartesianEdge_edge_of_tensor M N F g
    (fun j => DGModule.quasiIsomorphisms_of_subsingleton (g j)) fun j x => (hg j x).symm

end DerivedGeometry

namespace ComplementaryLemmas.Shifted

section

variable {k : Type u} [CommRing k] (m : ℤ) {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {p q : ℕ} (φ : R.1 ⟶ S.1) (γ : FinPtd.of.{u} p ⟶ FinPtd.of q)

/-- A multilinear map that keeps the generator at a position with one input, and vanishes
otherwise, exists. -/
theorem exists_strictMap (j : Fin q) :
    ∃ g : MultilinearMap φ.hom (fun a => ((tuple m R p).obj a).toDGModule) (fibre γ j)
        ((tuple m S q).obj j).toDGModule,
      ∀ i : Gens (tuple m R p).obj (fibre γ j), g.toFun (genTuple i) =
        if (fibre γ j).card = 1 then (((tuple m S q).obj j).gen PUnit.unit).val else 0 :=
  exists_multilinearMap_single φ.hom (fibre γ j) (fun _ _ => rfl) (fun _ _ => rfl)
    (((tuple m S q).obj j).gen PUnit.unit).mem (SemifreeModule.d_gen _ _)

/-- The map of shifted tuples of a map of algebras and a pointed map. -/
def tupleHom : @Quiver.Hom (SemifreeTuples k) _ (tuple m R p) (tuple m S q) :=
  InducedCategory.homMk
    { algHom := φ
      indexHom := γ
      maps := fun j => Classical.choose (exists_strictMap m φ γ j) }

/-- Its extension to a level of the forms. -/
theorem tupleExtension_tupleHom (n : SimplexCategoryᵒᵖ) :
    tupleExtension (tupleHom m φ γ).hom n = levelHom m (formsMap φ n) γ := by
  let G := tupleExtension (tupleHom m φ γ).hom n
  have hI : ∀ j, fibre G.indexHom j = fibre γ j := fun j =>
    congrArg (fibre · j) (tupleExtension_indexHom (tupleHom m φ γ).hom n)
  refine eq_levelHom m _ _ (tupleExtension_algHom _ n) (tupleExtension_indexHom _ n) fun j i => ?_
  let i' : Gens (tuple m R p).obj (fibre γ j) := fun _ => PUnit.unit
  have e : (G.maps j).toFun (genTuple i) = (G.maps j).toFun
      (baseChangeElements (tuple m R p).obj ((constIncl R.1).app n).hom (genTuple i')) := by
    rw [baseChangeElements_genTuple]
    refine (G.maps j).congr' fun a ha => (genTuple_of_mem i ha).trans ?_
    exact (genTuple_of_mem (M := (tuple m R p).levelModule n) (S := fibre γ j) i'
      ((hI j).subset ha)).symm
  refine Eq.trans ?_ (congrArg (fun U : Finset (Fin p) =>
    if U.card = 1 then (gen m S q n j).val else 0) (hI j)).symm
  refine e.trans ((SemifreeTuple.constants_comp_maps G j _).symm.trans ?_)
  rw [constants_tupleExtension]
  change ((crossing γ _ _).negOnePow : ℤ) • ((tuple m S q).obj j).toBaseChange
    ((constIncl S.1).app n).hom (((tupleHom m φ γ).hom.maps j).toFun (genTuple i')) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    show ((tupleHom m φ γ).hom.maps j).toFun (genTuple i') = _ from
      Classical.choose_spec (exists_strictMap m φ γ j) i']
  · split_ifs
    · exact SemifreeModule.toBaseChange_gen _ _
    · exact map_zero _
  rintro a ha b hb ⟨-, l, l', hl, hl', h⟩
  have key : ∀ c, c ∈ fibre (γ ≫ 𝟙 _ : FinPtd.of.{u} p ⟶ FinPtd.of q) j → γ c = some j :=
    fun c hc => by rwa [Category.comp_id, mem_fibre] at hc
  obtain rfl := Option.some_injective _ (hl.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hl'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- A map of shifted tuples is strictly coCartesian if each position has one input. -/
theorem isStrictlyCoCartesianPair_of_eq_levelHom (hγ : ∀ j, (fibre γ j).card = 1)
    (e : @Quiver.Hom (moduleTuples k).Obj _ (tuple m R p) (tuple m S q))
    (he : ∀ n, ∃ σ, e.1.app n = levelHom m σ γ) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) e := by
  refine isStrictlyCoCartesianPair_of_genTuple e (fun n j =>
    { toFun := fun _ _ => PUnit.unit, invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }) fun n j i => ?_
  obtain ⟨σ, hσ⟩ := he n
  generalize hg : e.1.app n = g
  rw [hσ] at hg
  subst hg
  refine DGModule.Homog.ext ?_ ((toFun_levelHom m σ γ j _).trans (if_pos (hγ j)))
  have hdeg : ∀ a ∈ fibre γ j, (genTuple (M := (tuple m R p).levelModule n) (S := fibre γ j)
      (fun _ => PUnit.unit) a).degree = m := fun a ha =>
    congrArg DGModule.Homog.degree (genTuple_of_mem _ ha)
  refine (Finset.sum_congr rfl hdeg).trans ((Finset.sum_const m).trans ?_)
  rw [hγ, one_smul]
  rfl

end

variable {k : Type u} [Field k] [CharZero k] (m : ℤ)
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The edge of a map of tuples of disjoint sets in the shifted tuples is coCartesian if each set
comes from one, or if the unit of the algebra at its end is a boundary. -/
theorem isCoCartesianEdge_toModules {x y : DisjointSubsets X} (f : x ⟶ y)
    (T₀ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj)
    (h : (∀ j, (fibre f.onIndex j).card = 1) ∨ Subsingleton (T₀.obj ⟨⟨1⟩⟩).1.zeroHomology) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((toModules m X).app (op ⦋1⦌) (ComposableArrows.mk₁ f, T₀)) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := (toModules m X).app (op ⦋1⦌) (ComposableArrows.mk₁ f, T₀)
  let e := (CoherentNerve.underlying T).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  let e₀ := (CoherentNerve.underlying T₀).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have he : ∀ n, e.1.app n = levelHom m (e₀.1.app n) (indexMap f.onIndex) := fun n => by
    change ((CoherentNerve.underlying T).map _).1.app n = levelHom m
      (((CoherentNerve.underlying T₀).map _).1.app n) _
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    rfl
  have hT : T = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ e) := CoherentNerve.eq_ofOrderFunctor_mk₁ T
  change IsCoCartesianEdge (moduleFamilyProj k) T
  rw [hT]
  obtain h | h := h
  · exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
      (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
      (isStrictlyCoCartesianPair_of_eq_levelHom m (indexMap f.onIndex) h e fun n => ⟨_, he n⟩)
  · let F := tupleHom m (underlyingAlgMap e₀) (indexMap f.onIndex)
    have hF : (tupleConstantForms k).map F = e :=
      Subtype.ext <| NatTrans.ext <| funext fun n =>
        (tupleExtension_tupleHom m (underlyingAlgMap e₀) (indexMap f.onIndex) n).trans
          ((congrArg (fun σ => levelHom m σ (indexMap f.onIndex))
            (congrArg (fun θ => θ.app n) (app_eq_tensorFormsHom e₀)).symm).trans (he n).symm)
    have hE : (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ e) = SemifreeTuples.edge F :=
      congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (hF.symm.trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm))
    have : Subsingleton ((CoherentNerve.underlying T₀).obj ⟨⟨1⟩⟩).1.zeroHomology := h
    rw [hE]
    exact SemifreeTuples.isCoCartesianEdge_edge_of_subsingleton _ _ F

end ComplementaryLemmas.Shifted
