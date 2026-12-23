/-
The knot closed from the chain and bands, and its Alexander module.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Burau.BandModule
import Canon.Lemmas.Burau.Transposed

/-!
# The Alexander module of a chain closed with bands

For intervals `[lo a, hi a)` with form `V = Burau.bandForm lo hi` such that `det (V - Vᵀ) = ± 1`
the reverse of the braid of the chain and the negative bands closes to a knot, whose Alexander
module is presented by `T V - Vᵀ`.

## Main results

* `Burau.transpose_rep_val`: transposition reverses braids and exchanges the parameters.
* `Alexander.exists_knot_presentation_bandForm`: the knot.
-/

open scoped Manifold Matrix
open LaurentPolynomial Metric

namespace Burau

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The transposed Burau matrix of a braid is the matrix of the reversed braid with the
parameters exchanged. -/
theorem transpose_rep_val (x y : Rˣ) (β : Braid.BraidGroup n) :
    ((rep x y n β).val)ᵀ = (rep y x n (Braid.BraidGroup.reverse n β).unop).val := by
  induction β using braid_induction with
  | one => simp
  | σ i =>
    rw [Braid.BraidGroup.reverse_σ, MulOpposite.unop_op, rep_σ, rep_σ, gen_val, gen_val]
    ext k l
    have hne : lo i ≠ hi i := lo_ne_hi i
    by_cases hk1 : k = lo i <;> by_cases hk2 : k = hi i <;>
      by_cases hl1 : l = lo i <;> by_cases hl2 : l = hi i <;>
      simp_all [blockMat, block, Matrix.transpose_apply, mul_comm, eq_comm]
  | inv β h =>
    rw [map_inv, map_inv, MulOpposite.unop_inv, map_inv]
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [← h, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  | mul β γ h₁ h₂ =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, Units.val_mul, Units.val_mul,
      Matrix.transpose_mul, h₁, h₂]

variable {N m : ℕ}

/-- The form of the surface at the parameter `1` presents the trivial module only if the
permutation of the chain and the bands is one cycle. -/
theorem sameCycle_of_isUnit_det_bandForm {lo' hi' : Fin m → Fin (N + 1)}
    (h : ∀ a, (lo' a).val < (hi' a).val)
    (hV : IsUnit ((bandForm lo' hi') - (bandForm lo' hi')ᵀ).det) (t : Rˣ) (f : R →+* ℤ)
    (ht : f t = 1) {γ : Braid.BraidGroup (N + 1)}
    (hγ : (rep 1 t (N + 1) γ).val = chainBandMatrix t lo' hi') (i j : Fin (N + 1)) :
    (Braid.BraidGroup.toPerm (N + 1) γ).SameCycle i j := by
  have htop : LinearMap.range (chainBandMatrix (1 : ℤˣ) lo' hi' - 1).mulVecLin ⊔
      Submodule.span ℤ {Pi.single (0 : Fin (N + 1)) (1 : ℤ)} = ⊤ := by
    obtain ⟨e⟩ := nonempty_quotient_chainBandMatrix_equiv (1 : ℤˣ) lo' hi' h
    rw [← Submodule.Quotient.subsingleton_iff]
    have : Subsingleton ((Fin m → ℤ) ⧸ LinearMap.range (((1 : ℤˣ) : ℤ) •
        (bandForm lo' hi').map (Int.cast : ℤ → ℤ) -
          (bandForm lo' hi')ᵀ.map (Int.cast : ℤ → ℤ)).mulVecLin) := by
      rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
      intro y
      refine ⟨((bandForm lo' hi') - (bandForm lo' hi')ᵀ)⁻¹ *ᵥ y, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      conv_rhs => rw [← Matrix.one_mulVec y, ← Matrix.mul_nonsing_inv _ hV]
      congr 2
      ext a b
      simp
    exact e.toEquiv.subsingleton
  have hone : (rep (1 : ℤˣ) 1 (N + 1) γ).val = chainBandMatrix (1 : ℤˣ) lo' hi' := by
    have h1 := rep_map f 1 t γ
    rw [map_one, show Units.map (f : R →* ℤ) t = 1 from Units.ext ht, hγ] at h1
    rw [h1]
    simp only [chainBandMatrix, Matrix.rankOneProduct, ← RingHom.mapMatrix_apply, map_list_prod,
      List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun l => ?_))
    induction l using Fin.addCases with
    | left k =>
      ext a b
      by_cases hab : a = b <;> simp [Matrix.vecMulVec_apply, stepU, stepF, Pi.single_apply,
        apply_ite f, hab, ht]
    | right c =>
      have hti : f ((t⁻¹ : Rˣ) : R) = 1 := by
        have := congrArg f (Units.inv_mul t)
        rwa [map_mul, ht, mul_one, map_one] at this
      ext a b
      by_cases hab : a = b <;> simp [Matrix.vecMulVec_apply, bandU, bandF, stepF, Pi.single_apply,
        apply_ite f, hab, ht, hti]
  suffices hall : ∀ k, (Braid.BraidGroup.toPerm (N + 1) γ).SameCycle 0 k from
    (hall i).symm.trans (hall j)
  intro k
  by_contra hk
  classical
  set p := Braid.BraidGroup.toPerm (N + 1) γ with hp
  let ψ : (Fin (N + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v => ∑ l, if p.SameCycle k l then v l else 0
      map_add' := fun v w => by simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.mul_sum] }
  have hψ : ∀ v, v ∈ (⊤ : Submodule ℤ (Fin (N + 1) → ℤ)) → ψ v = 0 := by
    rw [← htop]
    intro v hv
    obtain ⟨a, ⟨x, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have h0 : ψ (Pi.single 0 1) = 0 := by
      have : ¬ p.SameCycle k 0 := fun hc => hk hc.symm
      change (∑ l, if p.SameCycle k l then (Pi.single 0 (1 : ℤ) : Fin (N + 1) → ℤ) l else 0) = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = 0 <;> simp [hl, this]
    have hx : ψ ((rep (1 : ℤˣ) 1 (N + 1) γ).val *ᵥ x) = ψ x := by
      rw [rep_one_one_mulVec, ← hp]
      refine Fintype.sum_equiv (p⁻¹ : Equiv.Perm _) _ _ fun l => ?_
      simp [Equiv.Perm.sameCycle_symm_apply_right]
    rw [map_add, map_smul, h0, smul_zero, add_zero, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, map_sub, ← hone, hx, sub_self]
  have h1 := hψ (Pi.single k 1) Submodule.mem_top
  have h2 : ψ (Pi.single k 1) = 1 := by
    change (∑ l, if p.SameCycle k l then (Pi.single k (1 : ℤ) : Fin (N + 1) → ℤ) l else 0) = 1
    rw [Finset.sum_eq_single k] <;> simp +contextual [Equiv.Perm.SameCycle.refl]
  exact one_ne_zero (h2.symm.trans h1)

end Burau

namespace Alexander

/-- **The knot of a chain and bands.**  If `det (V - Vᵀ) = ± 1` for the form `V` of the bands,
then there is a knot whose Alexander module is presented by `T V - Vᵀ`. -/
theorem exists_knot_presentation_bandForm {N m : ℕ} (hN : 0 < N)
    {lo' hi' : Fin m → Fin (N + 1)} (h : ∀ a, (lo' a).val < (hi' a).val)
    (hV : IsUnit ((Burau.bandForm lo' hi') - (Burau.bandForm lo' hi')ᵀ).det) :
    ∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ x : ↥k.toSphere.complement,
        ∃ (φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ)
          (hφ : Function.Surjective φ),
          _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ)
            ((T 1 : ℤ[T;T⁻¹]) • (Burau.bandForm lo' hi').map (Int.cast : ℤ → ℤ[T;T⁻¹]) -
              (Burau.bandForm lo' hi')ᵀ.map (Int.cast : ℤ → ℤ[T;T⁻¹])) := by
  obtain ⟨γ, hγ⟩ := Burau.exists_rep_eq_chainBandMatrix Burau.tUnit lo' hi' h
  set β := (Braid.BraidGroup.reverse (N + 1) γ).unop with hβdef
  have hB : ((Burau.rep Burau.tUnit 1 (N + 1) β).val)ᵀ =
      Burau.chainBandMatrix Burau.tUnit lo' hi' := by
    rw [Burau.transpose_rep_val, hβdef, Braid.BraidGroup.unop_reverse_unop_reverse, hγ]
  -- the closure is a knot
  have hperm : Braid.BraidGroup.toPerm (N + 1) β = (Braid.BraidGroup.toPerm (N + 1) γ)⁻¹ := by
    rw [hβdef]
    clear hγ hB hβdef
    induction γ using Burau.braid_induction with
    | one => simp
    | σ i => simp [Braid.BraidGroup.toPerm_σ, Braid.BraidGroup.adjSwap]
    | inv γ ih => rw [map_inv, MulOpposite.unop_inv, map_inv, ih, map_inv]
    | mul γ δ ih₁ ih₂ =>
      rw [map_mul, MulOpposite.unop_mul, map_mul, ih₁, ih₂, map_mul, mul_inv_rev]
  have hcyc : ∀ i j, (Braid.BraidGroup.toPerm (N + 1) β).SameCycle i j := fun i j => by
    rw [hperm, Equiv.Perm.sameCycle_inv]
    exact Burau.sameCycle_of_isUnit_det_bandForm h hV Burau.tUnit
      (eval₂ (RingHom.id ℤ) 1) (by simp [Burau.tUnit_val]) hγ i j
  obtain ⟨k, hk⟩ := Braid.exists_isClosure_of_sameCycle (by omega) hcyc
  refine ⟨k, fun x => ?_⟩
  obtain ⟨w, L, hw, hL, hiso⟩ := hk
  have hw0 : w ≠ [] := by
    rintro rfl
    have hs := hcyc ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [← hw, ← FreeGroup.one_eq_mk, map_one, map_one, Equiv.Perm.sameCycle_one] at hs
    simpa using congrArg Fin.val hs
  obtain ⟨e⟩ := hL.nonempty_mulEquiv_presentedGroup_complement hw0
    (Knot.Link.isotopic_toSphere_iff.2 hiso).symm x
  set ψ : FreeGroup (Fin (N + 1)) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ) with hψ
  have hrel : ∀ r ∈ Set.range (Braid.artinRelator w), ψ r = 1 := by
    rintro _ ⟨i, rfl⟩
    rw [Braid.artinRelator, map_mul, map_inv, Braid.lift_const_artinWordEquiv, inv_mul_cancel]
  set φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ :=
    (PresentedGroup.toGroup hrel).comp e.symm.toMonoidHom with hφdef
  set π : FreeGroup (Fin (N + 1)) →* FundamentalGroup ↥k.toSphere.complement x :=
    e.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w))) with hπdef
  have hcomp : φ.comp π = ψ := FreeGroup.ext_hom _ _ fun a => by
    change PresentedGroup.toGroup hrel (e.symm (e (PresentedGroup.of a))) = _
    rw [e.symm_apply_apply, PresentedGroup.toGroup.of, hψ, FreeGroup.lift_apply_of]
  have h0 : φ (π (FreeGroup.of 0)) = Multiplicative.ofAdd 1 := by
    rw [← MonoidHom.comp_apply, hcomp, hψ, FreeGroup.lift_apply_of]
  have hφ : Function.Surjective φ := fun y => by
    refine ⟨π (FreeGroup.of 0) ^ Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, h0, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  refine ⟨φ, hφ, ?_⟩
  have hM : laurentMatrix (Braid.artinRelator w) ψ =
      (-T (-1) : ℤ[T;T⁻¹]) • (1 - (Burau.rep Burau.tUnit 1 (N + 1) β).val) := by
    rw [hψ, Burau.laurentMatrix_artinRelator, zpow_one, hw]
  have hsub : relSubmodule (Braid.artinRelator w) π φ (FreeGroup.of 0) =
      LinearMap.range (Burau.chainBandMatrix Burau.tUnit lo' hi' - 1).mulVecLin ⊔
        Submodule.span ℤ[T;T⁻¹] {Pi.single (0 : Fin (N + 1)) (1 : ℤ[T;T⁻¹])} := by
    have hrow : ∀ i, laurentMatrix (Braid.artinRelator w) ψ i =
        (T (-1) : ℤ[T;T⁻¹]) • (Burau.chainBandMatrix Burau.tUnit lo' hi' - 1).col i := by
      intro i
      funext j
      rw [hM, ← hB]
      simp [Matrix.one_apply, eq_comm]
      ring
    rw [relSubmodule, hcomp, Matrix.range_mulVecLin, ← Submodule.span_union]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨o, rfl⟩
      cases o with
      | none =>
        refine Submodule.subset_span (Or.inr ?_)
        simp [Matrix.withRow_none, laurentRow_of]
      | some i =>
        have hi := hrow i
        change laurentMatrix (Braid.artinRelator w) ψ i ∈ _
        rw [hi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    · rintro _ (⟨i, rfl⟩ | rfl)
      · have : (Burau.chainBandMatrix Burau.tUnit lo' hi' - 1).col i =
            (T 1 : ℤ[T;T⁻¹]) • laurentMatrix (Braid.artinRelator w) ψ i := by
          rw [hrow, smul_smul, ← T_add]
          simp
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
      · exact Submodule.subset_span ⟨none, by simp [Matrix.withRow_none, laurentRow_of]⟩
  obtain ⟨E⟩ := Burau.nonempty_quotient_chainBandMatrix_equiv Burau.tUnit lo' hi' h
  rw [Burau.tUnit_val] at E
  let F := ((Alexander.Module.presentationEquiv (Braid.artinRelator w) π φ (FreeGroup.of 0)
    (surjective_comp_presentedGroup_mk _ e) (ker_comp_presentedGroup_mk _ e) hφ h0).trans
      (Submodule.quotEquivOfEq _ _ hsub)).trans E
  exact ⟨F.symm.toLinearMap ∘ₗ Submodule.mkQ _,
    F.symm.surjective.comp (Submodule.mkQ_surjective _),
    by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩

end Alexander
