import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.Export.Higher.InnerHornRestriction
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.Operators.IndExtension
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The homology of degree zero as an invariant of the tensor category of modules

The homology of degree zero of a semifree algebra is the monoid of endomorphisms of the unit object
of its modules.  So algebras with equivalent symmetric monoidal infinity-categories of modules have
isomorphic monoids of this homology.

## Main results

* `DerivedGeometry.nonempty_zeroHomology_mulEquiv`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The homology of degree zero is the monoid of endomorphisms of the unit object. -/
theorem nonempty_zeroHomology_mulEquiv_end :
    Nonempty (zeroHomology R.1 ≃*
      End (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R))) :=
  let U := SemifreeModule.unit R.1.obj
  let f : zeroHomology R.1 →*
      End (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) :=
    { toFun := fun t => scalarEnd t _
      map_one' := (scalarEnd_moduleObject (P := U) 1).trans
        ((congrArg hoClass (one_smul _ _)).trans hoClass_homId)
      map_mul' := fun r r' => by
        refine (scalarEnd_moduleObject (P := U) (r * r')).trans ?_
        rw [mul_smul, smul_eq_homComp r, hoClass_homComp]
        exact (congrArg₂ (· ≫ ·) (scalarEnd_moduleObject (P := U) r')
          (scalarEnd_moduleObject (P := U) r)).symm }
  ⟨MulEquiv.ofBijective f bijective_scalarEnd_unitObject⟩

/-- Semifree algebras whose modules are the same symmetric monoidal infinity-category have
isomorphic monoids of homology of degree zero. -/
theorem nonempty_zeroHomology_mulEquiv {P : SSet.{u + 1}} {q : P ⟶ NFin.{u + 1}}
    {e : P ⟶ Mod (algebraVertex R)} {e' : P ⟶ Mod (algebraVertex S)} (he : trivialFibrations e)
    (he' : trivialFibrations e') (h : e ≫ modProj _ = q) (h' : e' ≫ modProj _ = q) :
    Nonempty (zeroHomology R.1 ≃* zeroHomology S.1) := by
  have hR := isSymmetricMonoidal_modProj R
  have hS := isSymmetricMonoidal_modProj S
  -- the edge to the unit object and its lift
  obtain ⟨z, hz, ε, hε⟩ := Operators.exists_edge_of_isUnitObject
    (isUnitObject_unitObject R hR)
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono he (⊥ : (Δ[1] : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to P) (SSet.yonedaEquiv.symm ε.edge)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let η : P _⦋1⦌ := SSet.yonedaEquiv l
  have hη : e.app _ η = ε.edge := by
    rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
  have hq : IsCoCartesianEdge q η :=
    h ▸ (isCoCartesianEdge_comp_iff_of_rlp he (modProj _) η).2 (hη ▸ hε)
  have hη' : IsCoCartesianEdge (modProj (algebraVertex S)) (e'.app _ η) :=
    (isCoCartesianEdge_comp_iff_of_rlp he' _ η).1 (h'.symm ▸ hq)
  have hx : e.app _ (P.δ 0 η) = (unitObject R).1 :=
    (δ_naturality_apply e 0 η).trans ((congrArg _ hη).trans ε.tgt_eq)
  have hz' : e.app _ (P.δ 1 η) = z :=
    (δ_naturality_apply e 1 η).trans ((congrArg _ hη).trans ε.src_eq)
  have hxq : q.app _ (P.δ 0 η) = NFin.pt.{u + 1} 1 := by
    rw [← h]
    exact (congrArg ((modProj (algebraVertex R)).app _) hx).trans
      ((vertex_mem_fibre_iff _ _ _).1 (unitObject R).2)
  have hzq : q.app _ (P.δ 1 η) = NFin.pt.{u + 1} 0 := by
    rw [← h]
    exact (congrArg ((modProj (algebraVertex R)).app _) hz').trans
      ((vertex_mem_fibre_iff _ _ _).1 hz)
  let x : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨P.δ 0 η, (vertex_mem_fibre_iff _ _ _).2 hxq⟩
  let F : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ moduleCategory R := fibreMap e h _
  let F' : (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ moduleCategory S := fibreMap e' h' _
  have hF : trivialFibrations F :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (isPullback_fibreMap_ι e h _) he
  have hF' : trivialFibrations F' :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (isPullback_fibreMap_ι e' h' _) he'
  -- the end of the lift is the unit object on both sides
  have hxR : F.app _ x = unitObject R := Subtype.ext hx
  obtain ⟨z', hz', ε', hε'⟩ := Operators.exists_edge_of_isUnitObject (isUnitObject_unitObject S hS)
  have hzS : e'.app _ (P.δ 1 η) ∈ (fibre (modProj (algebraVertex S)) (NFin.pt.{u + 1} 0)).obj
      (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2 (by
    rw [← NatTrans.comp_app_apply, h', hzq])
  let η' : Edge (e'.app _ (P.δ 1 η)) (F'.app _ x).1 :=
    Edge.mk (e'.app _ η) (δ_naturality_apply e' 1 η).symm (δ_naturality_apply e' 0 η).symm
  obtain ⟨i⟩ := Operators.nonempty_iso_of_isCoCartesianEdge_pt_zero
    (C := ⟨Mod (algebraVertex S), modProj _, hS⟩) hzS hz' η' ε' hη' hε'
  have := hR.isCoCartesianFibration.1
  have := hS.isCoCartesianFibration.1
  have : Quasicategory (moduleCategory R) := quasicategory_fibre (modProj (algebraVertex R)) _
  have : Quasicategory (moduleCategory S) := quasicategory_fibre (modProj (algebraVertex S)) _
  have : Quasicategory (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_of_trivialFibrations hF
  have h₁ := Export.isEquivalence_hoFunctor_map_of_trivialFibrations hF
  have h₂ := Export.isEquivalence_hoFunctor_map_of_trivialFibrations hF'
  obtain ⟨a⟩ := nonempty_zeroHomology_mulEquiv_end R
  obtain ⟨b⟩ := nonempty_zeroHomology_mulEquiv_end S
  let c := (Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map F).toFunctor).mulEquivEnd
    (hoObj x : hoFunctor.obj (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}))
  let d := (Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map F').toFunctor).mulEquivEnd
    (hoObj x : hoFunctor.obj (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}))
  let j : (hoObj (unitObject R) : hoFunctor.obj (moduleCategory R)) ≅
      (hoFunctor.map F).toFunctor.obj (hoObj x) := eqToIso (congrArg hoObj hxR.symm)
  exact ⟨a.trans (j.conj.trans (c.symm.trans (d.trans ((Iso.conj i).trans b.symm))))⟩

end DerivedGeometry
