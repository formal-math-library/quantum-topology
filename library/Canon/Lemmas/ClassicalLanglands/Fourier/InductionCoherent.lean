import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionAffine

/-!
# Induced D-modules of finitely generated modules are coherent

If a quasi-coherent module has finitely generated sections on an affine open then so does the
induced D-module, the classes of `1 ⊗ m` for generators `m` generating it over the operators.

## Main results

* `ClassicalLanglands.isCoherentDModule_induceAction`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra inductionSectionsModule

omit [CharZero k] [Smooth X.hom] in
/-- The operator one, found at once. -/
@[implicit_reducible]
def inductionOperatorOne (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    One (differentialOperatorsOn X U) :=
  (inferInstance : Semiring (differentialOperatorsOn X U)).toOne

attribute [local instance 2000] inductionOperatorOne

omit [CharZero k] [Smooth X.hom] in
/-- A pair is a multiple of the pair with the operator one. -/
theorem inductionTmul_eq_smul (M : X.left.Modules) {U : X.left.Opens}
    (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionTmul M P m =
      HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op U)) P (inductionTmul M 1 m) :=
  ((congrArg (fun Q => inductionTmul M Q m) (mul_one P).symm).trans
    ((operatorBimodule X).smul_tmul (M := M.val) (idNhds U) P
      (1 : differentialOperatorsOn X U) m).symm)

/-- The induced D-module of a quasi-coherent module finitely generated near every point is
coherent. -/
theorem isCoherentDModule_induceAction (M : X.left.Modules) [M.IsQuasicoherent]
    (h : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Module.Finite Γ(X.left, U) Γ(M, U)) :
    IsCoherentDModule ((induceAction X).obj M) := by
  refine ⟨isQuasicoherentDModule_induceAction M, fun x => ?_⟩
  obtain ⟨U, hxU, hU, hfin⟩ := h x
  refine ⟨U, hxU, hU, ?_⟩
  classical
  obtain ⟨S, hS⟩ := hfin.fg_top
  let g (m : Γ(M, U)) : dSections ((induceAction X).obj M) U :=
    inductionSection M U (inductionTmul M 1 m)
  let N := Submodule.span (differentialOperatorsOn X U) (g '' S)
  refine ⟨⟨S.image g, eq_top_iff.2 fun z _ => ?_⟩⟩
  rw [Finset.coe_image]
  have hlin (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
      inductionSection M U (inductionTmul M P m) = P • g m :=
    (congrArg (inductionSection M U) (inductionTmul_eq_smul M P m)).trans
      ((((PresheafOfModules.sheafificationAdjunction
        (𝟙 (differentialOperatorSheaf X).obj)).unit.app
          ((operatorBimodule X).tensorObj M.val)).app (op U)).hom.map_smul P _)
  have hmem (m : Γ(M, U)) : ∀ P : differentialOperatorsOn X U,
      (inductionSection M U (inductionTmul M P m) : dSections ((induceAction X).obj M) U) ∈ N := by
    have hm : m ∈ Submodule.span Γ(X.left, U) (S : Set Γ(M, U)) := hS ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact fun P => hlin P m ▸ N.smul_mem P (Submodule.subset_span ⟨m, hm, rfl⟩)
    | zero => exact fun P => by rw [map_zero, map_zero]; exact zero_mem N
    | add a b _ _ ha hb =>
      exact fun P => by rw [map_add, map_add]; exact add_mem (ha P) (hb P)
    | smul r a _ ha => exact fun P => inductionTmul_mul M r P a ▸ ha (P * mulOn X U r)
  obtain ⟨y, rfl⟩ := (bijective_inductionSection M hU).2 z
  have hzero : (QuotientAddGroup.mk' N.toAddSubgroup).comp (inductionSection M U) = 0 :=
    induction_ext M fun P m => (QuotientAddGroup.eq_zero_iff _).2 (hmem m P)
  exact (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun hzero y)

omit [CharZero k] [Smooth X.hom] in
/-- A map of quasi-coherent D-modules that is surjective on the sections over affine opens
covering the scheme is an epimorphism. -/
theorem epi_of_forall_surjective {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    {ι : Type*} (U : ι → X.left.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, Function.Surjective (f.val.app (op (U i)))) : Epi f := by
  let q := cokernel.π f
  let C := cokernel f
  have hC : isQuasicoherentDModule X C := isQuasicoherentDModule_cokernel f hM hN
  have : ((forgetAction X).obj C).IsQuasicoherent := hC
  have hz : IsZero ((forgetAction X).obj C) := by
    refine Scheme.Modules.isZero_of_forall_isZeroAt fun x => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (show x ∈ (⊤ : X.left.Opens) from trivial))
    rw [Scheme.Modules.isZeroAt_iff_notMem_support (hU i) hi, Module.notMem_support_iff']
    intro z
    obtain ⟨y, hy⟩ := app_surjective_of_epi (hU i) q hN hC z
    obtain ⟨w, rfl⟩ := h i y
    refine ⟨1, fun hp => (hU i).primeIdealOf ⟨x, hi⟩ |>.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hp isUnit_one), ?_⟩
    rw [one_smul, ← hy]
    exact congr(($(cokernel.condition f)).val.app (op (U i)) w)
  refine Preadditive.epi_of_isZero_cokernel f ?_
  have : (forgetAction X).Faithful :=
    have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  apply (forgetAction X).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact hz

end ClassicalLanglands

end
