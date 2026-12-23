/-
The homology of a complex through the reduced cycles of a cancellation.
-/
import Canon.Lemmas.Homology.MatchingSplitting
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reduced cycles

In a complex with a cancellation (`MatchingSplitting.IsCancellation`) every cycle is homologous to
a cycle of the form `w - ψ (d w)`, with `w` in the third part of the complex
(`Checks.ReducedCycles.eq_incl_add`).  A map between the third parts of two such complexes that
identifies what the cancellations leave therefore gives an isomorphism of the homologies, with the
value `w' - ψ' (d' w')`, for the image `w'` of `w`, on the class of `w - ψ (d w)`
(`Checks.ReducedCycles.exists_homologyEquiv`).  A chain map that respects the parts of the complex
respects these cycles (`Checks.ReducedCycles.map_incl`).
-/

namespace Checks.ReducedCycles

open MatchingSplitting

universe u

/-- **Homologies related by a linear relation.**  Let a linear relation between the cycles of two
endomorphisms contain a representative of every class on either side, and let a cycle bound exactly
when the cycles related to it do.  Then some linear equivalence of the homologies sends the class of
a cycle to the class of every cycle related to it. -/
theorem exists_linearEquiv_of_relation {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'}
    (P : Submodule R (LinearMap.ker d × LinearMap.ker d'))
    (h₁ : ∀ z : LinearMap.ker d, ∃ p ∈ P, ∃ t, (z : M) = p.1 + d t)
    (h₂ : ∀ z : LinearMap.ker d', ∃ p ∈ P, ∃ t, (z : M') = p.2 + d' t)
    (h₃ : ∀ p ∈ P, (∃ t, (p.1 : M) = d t) ↔ ∃ t, (p.2 : M') = d' t) :
    ∃ Ψ : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
      ∀ p ∈ P, Ψ (Submodule.Quotient.mk p.1) = Submodule.Quotient.mk p.2 := by
  let f : P →ₗ[R] (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
    (Submodule.mkQ ((LinearMap.range d).submoduleOf (LinearMap.ker d))).comp
      ((LinearMap.fst R (LinearMap.ker d) (LinearMap.ker d')).domRestrict P)
  let g : P →ₗ[R] (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')) :=
    (Submodule.mkQ ((LinearMap.range d').submoduleOf (LinearMap.ker d'))).comp
      ((LinearMap.snd R (LinearMap.ker d) (LinearMap.ker d')).domRestrict P)
  have hf : Function.Surjective f := fun v => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨p, hp, t, ht⟩ := h₁ z
    refine ⟨⟨p, hp⟩, (Submodule.Quotient.eq _).2 ⟨-t, ?_⟩⟩
    show d (-t) = (p.1 : M) - z
    rw [ht, map_neg]
    abel
  have hg : Function.Surjective g := fun v => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨p, hp, t, ht⟩ := h₂ z
    refine ⟨⟨p, hp⟩, (Submodule.Quotient.eq _).2 ⟨-t, ?_⟩⟩
    show d' (-t) = (p.2 : M') - z
    rw [ht, map_neg]
    abel
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine ((Submodule.Quotient.mk_eq_zero _).trans ?_).trans
      (Submodule.Quotient.mk_eq_zero _).symm
    exact ⟨fun ⟨t, ht⟩ => ((h₃ p p.2).1 ⟨t, ht.symm⟩).imp fun _ h => h.symm,
      fun ⟨t, ht⟩ => ((h₃ p p.2).2 ⟨t, ht.symm⟩).imp fun _ h => h.symm⟩
  refine ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg)), fun p hp => ?_⟩
  have h4 : (f.quotKerEquivOfSurjective hf).symm (Submodule.Quotient.mk p.1) =
      Submodule.Quotient.mk ⟨p, hp⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearEquiv.trans_apply, h4]
  rfl

variable {R : Type u} [CommRing R] {C C' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C']
  [Module R C'] {d pU pV ψ : C →ₗ[R] C} {d' pU' pV' ψ' : C' →ₗ[R] C'}

/-- An element without component in the part `V` whose differential has no component there either is
of the form `w - ψ (d w)`. -/
theorem eq_incl (h : IsCancellation d pU pV ψ) {y : C} (hV : pV y = 0) (hd : pV (d y) = 0) :
    y = incl d pU pV ψ y := by
  have h1 : y = pU y + pW pU pV y := by rw [pW_apply, hV]; abel
  have h2 : ψ (d (pU y)) + ψ (d (pW pU pV y)) = 0 := by
    rw [← map_add, ← map_add, ← h1, ← h.ψ_pV, hd, map_zero]
  rw [h.ψ_d] at h2
  rw [incl_apply]
  nth_rewrite 1 [h1]
  rw [eq_neg_of_add_eq_zero_left h2]
  abel

/-- **Every class contains a reduced cycle.**  A cycle is a cycle of the form `w - ψ (d w)` plus a
boundary. -/
theorem eq_incl_add (h : IsCancellation d pU pV ψ) {z : C} (hz : d z = 0) :
    d (incl d pU pV ψ (z - d (ψ z))) = 0 ∧ z = incl d pU pV ψ (z - d (ψ z)) + d (ψ z) := by
  have h1 : d (z - d (ψ z)) = 0 := by rw [map_sub, hz, h.sq, sub_self]
  rw [← eq_incl h (by rw [map_sub, h.d_ψ, sub_self]) (by rw [h1, map_zero])]
  exact ⟨h1, (sub_add_cancel _ _).symm⟩

/-- The same, on classes. -/
theorem exists_mk_incl (h : IsCancellation d pU pV ψ)
    (q : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    ∃ (v : C) (hv : incl d pU pV ψ v ∈ LinearMap.ker d), Submodule.Quotient.mk ⟨_, hv⟩ = q := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨h1, h2⟩ := eq_incl_add h (LinearMap.mem_ker.1 z.2)
  refine ⟨_, h1, (Submodule.Quotient.eq _).2 ⟨-ψ z, ?_⟩⟩
  show d (-ψ z) = incl d pU pV ψ (z - d (ψ z)) - z
  rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_iff_eq_add, add_comm]
  exact h2

/-- If a reduced cycle bounds, it is the boundary of an element of the same form. -/
theorem exists_incl_of_eq (h : IsCancellation d pU pV ψ) {v t : C} (ht : incl d pU pV ψ v = d t) :
    ∃ s, incl d pU pV ψ v = d (incl d pU pV ψ s) := by
  have h1 : d (t - d (ψ t)) = incl d pU pV ψ v := by rw [map_sub, h.sq, sub_zero, ht]
  refine ⟨t - d (ψ t), ?_⟩
  rw [← eq_incl h (y := t - d (ψ t)) (by rw [map_sub, h.d_ψ, sub_self]) (by rw [h1, h.pV_incl]),
    h1]

/-- **The isomorphism of the homologies.**  Let `J` identify the third parts of two complexes with
cancellations and what the cancellations leave of the differentials on them.  Some linear
equivalence of the homologies sends the class of every cycle `w - ψ (d w)` to that of
`w' - ψ' (d' w')`, where `w' = J w`. -/
theorem exists_homologyEquiv (h : IsCancellation d pU pV ψ) (h' : IsCancellation d' pU' pV' ψ')
    (J : C →ₗ[R] C') (hJ : ∀ v, J (pW pU pV v) = J v) (hJW : ∀ v, pW pU' pV' (J v) = J v)
    (hinj : ∀ v, pW pU pV v = v → J v = 0 → v = 0)
    (hsurj : ∀ w, pW pU' pV' w = w → ∃ v, J v = w)
    (hcomm : ∀ v, J (pW pU pV (d (incl d pU pV ψ v))) =
      pW pU' pV' (d' (incl d' pU' pV' ψ' (J v)))) :
    ∃ Ψ : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[R]
      (LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')),
      ∀ (v : C) (hv : incl d pU pV ψ v ∈ LinearMap.ker d),
        ∃ hv' : incl d' pU' pV' ψ' (J v) ∈ LinearMap.ker d',
          Ψ (Submodule.Quotient.mk ⟨_, hv⟩) = Submodule.Quotient.mk ⟨_, hv'⟩ := by
  obtain ⟨h1, -, h3, h4⟩ := h.map_X₁ h' J hJ hJW hinj hsurj hcomm
  have h5 : ∀ v, incl d' pU' pV' ψ' (J (d (incl d pU pV ψ v))) =
      d' (incl d' pU' pV' ψ' (J v)) := fun v => by rw [h4 _ ⟨v, rfl⟩, h1]
  have h6 : ∀ v, incl d pU pV ψ v ∈ LinearMap.ker d →
      incl d' pU' pV' ψ' (J v) ∈ LinearMap.ker d' := fun v hv => by
    rw [LinearMap.mem_ker, ← h5, LinearMap.mem_ker.1 hv, map_zero, map_zero]
  have h7 : ∀ w, ∃ v, incl d' pU' pV' ψ' (J v) = incl d' pU' pV' ψ' w := fun w => by
    obtain ⟨v, hv⟩ := hsurj _ (h'.pW_pW w)
    exact ⟨v, by rw [hv, h'.incl_pW]⟩
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_of_relation
    { carrier := {p : LinearMap.ker d × LinearMap.ker d' |
        ∃ v, (p.1 : C) = incl d pU pV ψ v ∧ (p.2 : C') = incl d' pU' pV' ψ' (J v)}
      add_mem' := fun {p q} ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ =>
        ⟨v + w, by simp [hv, hw], by simp [hv', hw']⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun c p ⟨v, hv, hv'⟩ => ⟨c • v, by simp [hv], by simp [hv']⟩ }
    (fun z => by
      obtain ⟨hz, hzt⟩ := eq_incl_add h (LinearMap.mem_ker.1 z.2)
      exact ⟨(⟨_, hz⟩, ⟨_, h6 _ hz⟩), ⟨_, rfl, rfl⟩, _, hzt⟩)
    (fun z => by
      obtain ⟨hz, hzt⟩ := eq_incl_add h' (LinearMap.mem_ker.1 z.2)
      obtain ⟨v, hv⟩ := h7 (z - d' (ψ' z))
      refine ⟨(⟨incl d pU pV ψ v, ?_⟩, ⟨_, hz⟩), ⟨v, rfl, hv.symm⟩, _, hzt⟩
      exact h3 _ (h.d_mem_X₁ ⟨v, rfl⟩) (by rw [h5, hv, hz]))
    (by
      rintro ⟨⟨_, hp⟩, ⟨_, hp'⟩⟩ ⟨v, rfl, rfl⟩
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨s, hs⟩ := exists_incl_of_eq h ht
        exact ⟨_, by rw [← h5, ← hs, h1]⟩
      · rintro ⟨t, ht⟩
        obtain ⟨s, hs⟩ := exists_incl_of_eq h' ht
        obtain ⟨w, hw⟩ := h7 s
        refine ⟨incl d pU pV ψ w, sub_eq_zero.1 (h3 _
          (Submodule.sub_mem _ ⟨v, rfl⟩ (h.d_mem_X₁ ⟨w, rfl⟩)) ?_)⟩
        rw [map_sub, map_sub, h1, h5, hw, ← hs, sub_self])
  exact ⟨Ψ, fun v hv => ⟨h6 v hv, hΨ (⟨_, hv⟩, ⟨_, h6 v hv⟩) ⟨v, rfl, rfl⟩⟩⟩

/-- A chain map that respects the parts of the complex respects the elements `w - ψ (d w)`. -/
theorem map_incl (h : IsCancellation d pU pV ψ) {F : C →ₗ[R] C} (hd : ∀ v, F (d v) = d (F v))
    (hU : ∀ v, F (pU v) = pU (F v)) (hV : ∀ v, F (pV v) = pV (F v)) (v : C) :
    F (incl d pU pV ψ v) = incl d pU pV ψ (F v) := by
  have hψ : ∀ x, F (ψ x) = ψ (F x) := fun x => by
    rw [← h.ψ_pV (F x), ← hV, ← h.d_ψ, hV, hd, h.ψ_pV, ← h.ψ_mem, hU, h.ψ_d]
  have hW : F (pW pU pV v) = pW pU pV (F v) := by
    rw [pW_apply, pW_apply, map_sub, map_sub, hU, hV]
  rw [incl_apply, incl_apply, map_sub, hψ, hd, hW]

end Checks.ReducedCycles
