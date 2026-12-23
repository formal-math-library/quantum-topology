/-
The automorphisms trivial modulo the third term and the twists of blocks.
-/
import Canon.Casson.Morita.Proofs.Core.ThirdTermElement
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPart
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.SecondTrace

/-!
# The quotient by the twists of blocks and the inner automorphisms

The kernel is studied in the quotient of the stabiliser of the surface word by the twists of
blocks and the automorphisms inner modulo the word.  An automorphism trivial modulo the third
term that dies there is a product of twists of blocks, by the inner part of the kernel.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.cappedKernel_le_ker_homologyHom`: what dies in the quotient
  acts trivially on the classes;
* `FiniteTypeFoundations.JohnsonKernel.mem_normalClosure_of_cappedQuotient`: back from the
  quotient;
* `FiniteTypeFoundations.JohnsonKernel.blockTwists_subset_of_handleTwist`: the twists of blocks
  in a normal subgroup with the twists of the first handles.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Aut blockTwist blockTwists secondTrivial handleTwist)

variable {g n : ℕ}

variable (g) in
/-- What dies in the quotient: products of twists of blocks and of inner automorphisms. -/
def cappedKernel : Subgroup (wordStabilizer g) :=
  Subgroup.normalClosure (blockTwists g) ⊔ innerGroup g

instance : (cappedKernel g).Normal := by
  unfold cappedKernel
  infer_instance

variable (g) in
/-- The quotient by the twists of blocks and the inner automorphisms. -/
abbrev cappedQuotient : wordStabilizer g →* wordStabilizer g ⧸ cappedKernel g :=
  QuotientGroup.mk' (cappedKernel g)

/-- The twists of blocks die. -/
theorem cappedQuotient_blockTwist (p h : ℕ) (hph : p + h ≤ g) :
    cappedQuotient g (blockTwist p h hph) = 1 :=
  (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_left (Subgroup.subset_normalClosure ⟨p, h, hph, rfl⟩))

/-- The inner automorphisms die. -/
theorem cappedQuotient_realises {θ : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : Realises θ w) : cappedQuotient g θ = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right ⟨w, hw⟩)

/-- The products of twists of blocks are trivial modulo the third term. -/
theorem normalClosure_blockTwists_le_secondTrivial :
    Subgroup.normalClosure (blockTwists g) ≤ secondTrivial g :=
  Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨p, h, hph, rfl⟩
    exact MoritaCore.blockTwist_mem_secondTrivial hph

/-- What dies in the quotient acts trivially on the classes. -/
theorem cappedKernel_le_ker_homologyHom : cappedKernel g ≤ (homologyHom g).ker := by
  have h : ∀ θ : wordStabilizer g,
      MoritaCore.classMatrix (θ : Aut g) = 1 → θ ∈ (homologyHom g).ker := fun θ hθ =>
    LinearEquiv.ext fun v => by rw [homologyHom_apply, hθ, Matrix.one_mulVec]; rfl
  refine sup_le (fun θ hθ => h θ (MoritaCore.crossed_of_mem_secondTrivial
    (normalClosure_blockTwists_le_secondTrivial hθ)).1) ?_
  rintro θ ⟨w, hw⟩
  refine h θ ?_
  ext p a
  have hle : wordClosure g ≤
      (FreeGroup.lift fun a => Multiplicative.ofAdd (Pi.single a (1 : ℤ) : MoritaCore.Vec g)).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
      (congrArg Multiplicative.ofAdd MoritaCore.cl_surfaceRelator))
  have e : MoritaCore.cl ((w * FreeGroup.of a * w⁻¹)⁻¹ * (θ : Aut g) (FreeGroup.of a)) = 0 :=
    congrArg Multiplicative.toAdd (hle (hw (FreeGroup.of a)))
  simp only [MoritaCore.cl_mul, MoritaCore.cl_inv, MoritaCore.cl_of] at e
  have e' := congrFun e p
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.single_apply] at e'
  simp only [MoritaCore.classMatrix, Matrix.one_apply]
  split_ifs at e' ⊢ <;> linarith

/-- A normal subgroup with the twists of the first handles holds the twists of all blocks. -/
theorem blockTwists_subset_of_handleTwist (N : Subgroup (wordStabilizer g)) [N.Normal]
    (hN : ∀ h m (e : h + m = g), (e ▸ handleTwist h m) ∈ N) : blockTwists g ⊆ N := by
  rintro _ ⟨p, h, hph, rfl⟩
  induction p with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, g = h + m := ⟨g - h, by omega⟩
    exact MoritaCore.handleTwist_eq_blockTwist h m ▸ hN h m rfl
  | succ p ih =>
    obtain ⟨γ, hγ⟩ := MoritaCore.isConj_blockTwist hph
    have h' := Subgroup.Normal.conj_mem ‹N.Normal› _ (ih (by omega)) γ⁻¹
    rwa [← hγ, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h'

/-- The twists of the first handles are twists of blocks. -/
theorem handleTwist_mem_normalClosure {h m : ℕ} (e : h + m = g) :
    (e ▸ handleTwist h m) ∈ Subgroup.normalClosure (blockTwists g) := by
  subst e
  exact MoritaCore.handleTwist_eq_blockTwist h m ▸
    Subgroup.subset_normalClosure ⟨0, h, by omega, rfl⟩

/-- **Back from the quotient.**  An automorphism trivial modulo the third term that dies in the
quotient is a product of twists of blocks. -/
theorem mem_normalClosure_of_cappedQuotient {θ : wordStabilizer (n + 2)}
    (hθ : θ ∈ secondTrivial (n + 2)) (h : cappedQuotient (n + 2) θ = 1) :
    θ ∈ Subgroup.normalClosure (blockTwists (n + 2)) := by
  obtain ⟨ν, hν, p, ⟨w, hw⟩, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.1 ((QuotientGroup.eq_one_iff θ).1 h)
  refine mul_mem hν (mem_of_realises _ (fun _ _ e => handleTwist_mem_normalClosure e) hw ?_)
  have := mul_mem (inv_mem (normalClosure_blockTwists_le_secondTrivial hν)) hθ
  rwa [inv_mul_cancel_left] at this

end FiniteTypeFoundations.JohnsonKernel

end
