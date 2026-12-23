/-
Composites of symplectic Hamiltonian algebras over a reductive group.
-/
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Existence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite

/-!
# Composites of symplectic Hamiltonian algebras

The symplectic Hamiltonian algebras of two groups with finitely many symplectic leaves are the
correspondences between the groups, and those that share a reductive group can be composed.

## Main results

* `ComplementaryLemmas.Hamiltonian.exists_toVariety`: every such algebra comes from a correspondence.
* `ComplementaryLemmas.Hamiltonian.exists_isSymplecticComposite`: two that share a reductive group have a
  composite.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianAlgebra FurtherNotions.Hamiltonian
open FurtherTheorems.MooreTachikawa Correspondence
open GarsideBaxter.MooreTachikawa (IsHolonomic)

namespace ComplementaryLemmas.Hamiltonian

variable {G H K : ComplexAlgebraicGroup}

/-- Every symplectic Hamiltonian algebra of two groups with finitely many symplectic leaves comes from
a correspondence. -/
theorem exists_toVariety
    (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True)
    (hP : IsHolonomic V.poisson) : ∃ X : Correspondence G H, X.toVariety = V := by
  obtain ⟨A, P, act, hc, hm, hV, s, ha, hw⟩ := V
  obtain ⟨a, b, rfl⟩ : ∃ (a : HamiltonianAction P G) (b : HamiltonianAction P H),
      act = fun | .inl _ => a | .inr _ => b :=
    ⟨act (.inl ()), act (.inr ()), funext fun | .inl _ => rfl | .inr _ => rfl⟩
  exact ⟨{
    carrier := A
    poisson := P
    isSymplectic := hV ⟨⟩
    isHolonomic := hP
    source := a
    target := b
    act_comm := hc (.inl ()) (.inr ()) Sum.inl_ne_inr
    source_comoment := hm (.inl ()) (.inr ()) Sum.inl_ne_inr
    target_comoment := hm (.inr ()) (.inl ()) Sum.inr_ne_inl
    scaling := s ⟨⟩
    scale_source := ha ⟨⟩ (.inl ())
    scale_target := ha ⟨⟩ (.inr ())
    scale_source_comoment := hw ⟨⟩ (.inl ())
    scale_target_comoment := hw ⟨⟩ (.inr ()) }, rfl⟩

/-- Over a reductive group the composite of two correspondences is the composite of their symplectic
Hamiltonian algebras. -/
theorem isSymplecticComposite {X : Correspondence G H} {Y : Correspondence H K}
    {Z : Correspondence G K} {π : invariants X Y →ₐ[ℂ] Z.carrier}
    (hH : IsReductive ℂ H.functions) (h : IsReduction X Y Z π) :
    IsSymplecticComposite X.toVariety Y.toVariety Z.toVariety := by
  have := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
  have hI : (momentIdeal X.toAlgebra Y.toAlgebra).radical = zeroLocusIdeal X Y := by
    refine congrArg (fun s ↦ (Ideal.span s).radical) (Set.ext fun z ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨_, η⟩, rfl⟩
      exact ⟨η, rfl⟩
    · rintro ⟨η, rfl⟩
      exact ⟨⟨(), η⟩, rfl⟩
  refine (Supplements.Hamiltonian.isSymplecticComposite_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ)
    fun z ↦ Algebra.mem_iInf.trans ⟨fun h _ ↦ h, fun h ↦ h ()⟩).2 ⟨π, isSubquotient_outer_iff.2
      ⟨fun x ↦ (h.surjective x).imp fun z hz ↦ ⟨z.2, hz⟩,
        fun z ↦ (h.eq_zero_iff z).trans (iff_of_eq (congrArg (z.1 ∈ ·) hI.symm)),
        fun z w _ _ ↦ h.bracket z w, fun _ ↦ h.source_act, fun _ ↦ h.target_act,
        fun _ ↦ h.source_comoment, fun _ ↦ h.target_comoment⟩, fun _ ↦ h.scaling_act⟩

/-- **Symplectic Hamiltonian algebras compose**: two with finitely many symplectic leaves that share a
reductive group have a composite, which is again one. -/
theorem exists_isSymplecticComposite (hH : IsReductive ℂ H.functions)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True)
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ K) True)
    (hX : IsHolonomic X.poisson) (hY : IsHolonomic Y.poisson) :
    ∃ Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ K) True,
      IsHolonomic Z.poisson ∧ IsSymplecticComposite X Y Z := by
  obtain ⟨X, rfl⟩ := exists_toVariety X hX
  obtain ⟨Y, rfl⟩ := exists_toVariety Y hY
  obtain ⟨Z, π, h⟩ := exists_isComposite X Y hH
  exact ⟨Z.toVariety, Z.isHolonomic, isSymplecticComposite hH h⟩

end ComplementaryLemmas.Hamiltonian
