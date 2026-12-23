import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.Presentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDetection
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The one-dimensional module detects equivalences of connective complexes

An edge over which the slice under the complex of a one-dimensional module has extensions of
sections has them under all the shifts of the unit by natural numbers, these being iterated
suspensions of the unit, hence colimits.  The negative shifts have no classes into connective
modules, so the edge is invertible.  In particular a functor with a universal arrow to its value
at a one-dimensional module is conservative.

See more: Lurie, *Higher algebra*, Proposition 7.1.2.4 and Section 1.2.1.

## Main results

* `DerivedGeometry.exists_solvesBoxes_unitShift`: the slices under the shifts.
* `DerivedGeometry.isConservative_of_isUniversalArrow`: corepresentable functors at a
  one-dimensional module are conservative.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

open SemifreeModule (unit)

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Modules without differential with generators in the same degrees are equivalent. -/
theorem nonempty_hoIso_of_degree_eq {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {L M : SemifreeModule R.1.obj} (hL : ∀ i, L.differential i = 0)
    (hM : ∀ i, M.differential i = 0) (σ : L.basis ≃ M.basis)
    (hσ : ∀ i, M.degree (σ i) = L.degree i) :
    Nonempty (SSet.hoObj (moduleObject R L) ≅ SSet.hoObj (moduleObject R M)) := by
  let f : L.toDGModule ⟶ M.toDGModule :=
    SemifreeModule.mapBasis σ hσ fun i => by rw [hM, hL, Finsupp.mapDomain_zero]
  let g : M.toDGModule ⟶ L.toDGModule := SemifreeModule.mapBasis σ.symm
    (fun i => by rw [← hσ, σ.apply_symm_apply])
    fun i => by rw [hM, hL, Finsupp.mapDomain_zero]
  have hfg : f ≫ g = 𝟙 _ := L.hom_ext fun i => by
    rw [DGModule.comp_apply, SemifreeModule.mapBasis_gen, SemifreeModule.mapBasis_gen,
      σ.symm_apply_apply]
    rfl
  have hgf : g ≫ f = 𝟙 _ := M.hom_ext fun i => by
    rw [DGModule.comp_apply, SemifreeModule.mapBasis_gen, SemifreeModule.mapBasis_gen,
      σ.apply_symm_apply]
    rfl
  exact ⟨⟨moduleClass f, moduleClass g,
    (moduleClass_comp f g).trans ((congrArg moduleClass hfg).trans homMk_chainMapEdge_id),
    (moduleClass_comp g f).trans ((congrArg moduleClass hgf).trans homMk_chainMapEdge_id)⟩⟩

omit [CharZero k] in
/-- The complex of a module among the modules over the ground ring. -/
theorem connectiveToModules_moduleComplexes (W : ModuleCat.{u} k) :
    (connectiveToModules k).app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm W)) =
      moduleObject (groundSemifree k) (moduleComplex W) :=
  Subtype.ext (Subtype.ext ((CoherentNerve.eq_vertexOf_obj _).trans
    (CoherentNerve.eq_vertexOf_obj (moduleObject (groundSemifree k) (moduleComplex W)).1.1).symm))

/-- An edge over which the slice under the complex of a one-dimensional module has extensions of
sections has them under every shift of the unit by a natural number. -/
theorem exists_solvesBoxes_unitShift
    [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
    {x y : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌} (f : Edge x y)
    {W : ModuleCat.{u} k} (hW : W ≃ₗ[k] k)
    (h : SolvesBoxes (altSlice.forget (SSet.const ((moduleComplexes k).app (op ⦋0⦌)
      (nerveEquiv.symm W)) : (Δ[0] : SSet.{u + 1}) ⟶ _)) (SSet.yonedaEquiv.symm f.edge)) (n : ℕ) :
    ∃ c, (connectiveToModules k).app _ c =
        moduleObject (groundSemifree k) ((unit (groundSemifree k).1.obj).shift n) ∧
      SolvesBoxes (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ _))
        (SSet.yonedaEquiv.symm f.edge) := by
  let R := groundSemifree k
  have := quasicategory_moduleCategory R
  let P : (moduleCategory R) _⦋0⦌ → Prop := fun m => ∃ c, (connectiveToModules k).app _ c = m ∧
    SolvesBoxes (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ _))
      (SSet.yonedaEquiv.symm f.edge)
  have hcolim : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ moduleCategory R)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c) := by
    intro K hK p c hv hc
    obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
    let Q : Set ((moduleCategory R) _⦋0⦌) := {x | ∀ a, ∀ n : ℤ, n < 0 →
      ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes n}
    have hpQ : ∀ v, p.app _ v ∈ Q := fun v => by
      obtain ⟨u, hu, -⟩ := hv v
      rw [← hu, ← he]
      exact (vertex_mem_fullSubcomplex_iff _).1 (e.hom.app _ u).2
    have hxQ : coconeApex c ∈ Q :=
      isClosedUnderSmallColimits_connective R K hK p c hpQ hc
    let g := coconeCylinder c
    have hgQ : ∀ v, g.app _ v ∈ Q := by
      rintro ⟨j, t⟩
      obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases b
      · exact Set.mem_of_eq_of_mem
          (congrArg (fun φ => φ.app (op ⦋0⦌) j) (ι₀_coconeCylinder c)) (hpQ j)
      · exact Set.mem_of_eq_of_mem ((congrArg (fun φ => φ.app (op ⦋0⦌) j)
          (ι₁_coconeCylinder c)).trans (SSet.const_app_vertex _ _)) hxQ
    let g' : K ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) :=
      SSet.Subcomplex.lift g (range_le_fullSubcomplex _ hgQ)
    let x' : (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) _⦋0⦌ :=
      ⟨coconeApex c, (vertex_mem_fullSubcomplex_iff _).2 hxQ⟩
    have hg := (isColimitCocone_of_comp_fullSubcomplex_ι g' x'
      (InfinityCat.isColimitCocone_of_sset hc)).comp_iso e.symm
    refine ⟨e.inv.app _ x', ?_, solvesBoxes_of_isColimitCocone hg fun v => ?_⟩
    · rw [← he]
      exact congrArg Subtype.val (Iso.inv_hom_id_app_apply e _ x')
    · obtain ⟨u, hu, hsu⟩ := hv v
      have hval : (ι₀ ≫ g' ≫ e.symm.hom).app _ v = u := by
        refine Eq.trans (congrArg (e.inv.app _) (Subtype.ext ?_)) (Iso.hom_inv_id_app_apply e _ u)
        exact (congrArg (fun φ => φ.app (op ⦋0⦌) v) (ι₀_coconeCylinder c)).trans
          (hu.symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌) u) he.symm))
      rw [hval]
      exact hsu
  have h0 : P (moduleObject R (moduleComplex W)) :=
    ⟨_, connectiveToModules_moduleComplexes W, h⟩
  have : Module.Finite k W := Module.Finite.equiv hW.symm
  let σ : Module.Free.ChooseBasisIndex k W ≃ PUnit.{u + 1} :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hW.finrank_eq, Module.finrank_self,
        Fintype.card_punit])
  have h1 : P (moduleObject R ((unit R.1.obj).shift (0 : ℕ))) := by
    obtain ⟨i⟩ := nonempty_hoIso_of_degree_eq (R := R) (L := moduleComplex W)
      (M := (unit R.1.obj).shift (0 : ℕ)) (fun _ => rfl)
      (fun i => SemifreeModule.d_gen_unitShift i) σ
      (fun _ => SemifreeModule.degree_unitShift _)
    obtain ⟨ε, hε⟩ := exists_isInvertibleEdge_of_iso i
    refine of_isColimitCocone P hcolim (fun d => inferInstance)
      (isColimitCocone_constEdge_point hε) fun v => ?_
    rw [show (ι₀ ≫ constEdge (Δ[0] : SSet.{u + 1}) ε).app _ v = _ from
      congrArg (fun φ => φ.app (op ⦋0⦌) v) (ι₀_constEdge ε)]
    exact (SSet.const_app_vertex _ _).symm ▸ h0
  induction n with
  | zero => exact h1
  | succ m hm =>
    exact of_shifted P hcolim _ _ (fun i => SemifreeModule.d_gen_unitShift i)
      (fun i => SemifreeModule.d_gen_unitShift i) (Equiv.refl PUnit.{u + 1})
      (fun i => (SemifreeModule.degree_unitShift _).trans ((Nat.cast_succ m).trans
        (congrArg (· + 1) (SemifreeModule.degree_unitShift i).symm))) hm

/-- **A functor with a universal arrow to its value at a one-dimensional module is
conservative.** -/
theorem isConservative_of_isUniversalArrow {S : SSet.{u + 1}} [Quasicategory S]
    {g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶ S} {s : S _⦋0⦌}
    {W : ModuleCat.{u} k} (hW : W ≃ₗ[k] k)
    {η : Edge s (g.app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm W)))}
    (hη : IsUniversalArrow g η) : IsConservative g := by
  have := quasicategory_connectiveComplexes k
  intro x y f hf
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  have hinv : IsInvertibleEdge (f.map e.hom) := by
    refine detectsInvertible_connective_unitShifts k (f.map e.hom) ?_
    rintro s ⟨n, hn⟩
    obtain ⟨c, hc, hbox⟩ := exists_solvesBoxes_unitShift f hW (hη.solvesBoxes f hf) n
    obtain rfl : e.hom.app _ c = s :=
      Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) c) he).trans (hc.trans hn.symm))
    have h := hbox.comp_isIso e.hom
    rw [SSet.yonedaEquiv_symm_comp] at h
    exact h
  exact isInvertibleEdge_of_edge_eq (Iso.hom_inv_id_app_apply e _ f.edge) (hinv.map e.inv)

end DerivedGeometry

end
