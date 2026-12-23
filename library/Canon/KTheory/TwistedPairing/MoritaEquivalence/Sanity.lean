/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.PushForward.MoritaPullback
import Canon.Lemmas.KTheory.PushForward.MoritaRelation
import Canon.Lemmas.KTheory.TensorBasis
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pauli
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# Tests for `Canon.KTheory.TwistedPairing.MoritaEquivalence`

Isomorphic bundles are Morita equivalent, and Morita equivalence is reflexive, symmetric and
transitive.  Matrix algebras and algebras of compact operators, with the conjugation by a
representation, are stabilisations of the complex numbers, and Morita equivalent to them, though not
isomorphic to those with trivial action.  The twisting of a point by the Pauli matrices is not
Morita equivalent to a trivial one.
-/

noncomputable section

open Topology

namespace KTheory.MoritaEquivalenceTests

open CompactOperatorBundle

variable {G X H P Q : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]

/-- Two bundles with continuous families of frames, one over each point, that the group permutes, are
isomorphic. -/
theorem exists_isBundleMap_of_frames (ρ : CompactOperatorBundle G X H P)
    (τ : CompactOperatorBundle G X H Q) {s : X → P} {t : X → Q} (hs : Continuous s)
    (ht : Continuous t) (hsp : ∀ x, ρ.proj (s x) = x) (htp : ∀ x, τ.proj (t x) = x)
    (hsg : ∀ (g : G) x, g • s x = s (g • x)) (htg : ∀ (g : G) x, g • t x = t (g • x)) :
    ∃ F, IsBundleMap ρ τ id F :=
  IsFramedBy.exists_isBundleMap (π := 1) ⟨hs, hsp, fun g x => (hsg g x).trans (ρ.act_one _).symm⟩
    ⟨ht, htp, fun g x => (htg g x).trans (τ.act_one _).symm⟩

section equivalence

variable [IsTopologicalGroup G] [CompactSpace G] {σ : CompactOperatorBundle G X H Q}
  {τ : CompactOperatorBundle G X H P} {H' H'' P' P'' : Type} [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H'] [NormedAddCommGroup H'']
  [InnerProductSpace ℂ H''] [CompleteSpace H''] [Nontrivial H''] [TopologicalSpace P']
  [MulAction G P'] [TopologicalSpace P''] [MulAction G P''] {τ' : CompactOperatorBundle G X H' P'}
  {τ'' : CompactOperatorBundle G X H'' P''}

/-- Isomorphic bundles are Morita equivalent. -/
theorem nonempty_moritaEquivalence_of_isBundleMap {F : Q → P} (hF : IsBundleMap σ τ id F) :
    Nonempty (MoritaEquivalence σ τ) :=
  ⟨.ofIsBundleMap hF⟩

variable (τ) in
/-- A bundle is a stabilisation of itself. -/
theorem nonempty_stabilization_self : Nonempty (Stabilization τ τ) :=
  ⟨.refl τ⟩

variable (τ) in
/-- Morita equivalence is reflexive. -/
theorem nonempty_moritaEquivalence_self : Nonempty (MoritaEquivalence τ τ) :=
  nonempty_moritaEquivalence_of_isBundleMap (F := id)
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Morita equivalence is symmetric. -/
theorem nonempty_moritaEquivalence_symm (h : Nonempty (MoritaEquivalence σ τ)) :
    Nonempty (MoritaEquivalence τ σ) :=
  h.map .symm

/-- Morita equivalence is transitive. -/
theorem nonempty_moritaEquivalence_trans (h : Nonempty (MoritaEquivalence τ τ'))
    (h' : Nonempty (MoritaEquivalence τ' τ'')) : Nonempty (MoritaEquivalence τ τ'') :=
  h.elim fun e => h'.elim e.nonempty_trans

/-- For a finite group a bundle is Morita equivalent to its stabilisations. -/
theorem nonempty_moritaEquivalence_of_stabilization [Finite G] [DiscreteTopology G]
    (h : Nonempty (Stabilization τ τ')) : Nonempty (MoritaEquivalence τ τ') :=
  h.elim fun s => s.nonempty_moritaEquivalence

end equivalence

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]

/-- The tensor product of trivial bundles with trivial fibres is trivial. -/
theorem nonempty_pairing_trivialTwisting {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    Nonempty (Pairing (trivialTwisting G X H₁)
      (trivialTwisting G (WithTrivialAction G PUnit.{1}) H₂) (trivialTwisting G X H)
      EquivariantMap.fst) := by
  obtain ⟨P, _, _, ρ, ⟨μ⟩⟩ := exists_pairing_of_tensor (trivialTwisting G X H₁)
    (trivialTwisting G (WithTrivialAction G PUnit.{1}) H₂) hT hd EquivariantMap.fst
    isHomeomorph_fst_punit
  let r₁ : X → (trivialProjectiveRep G H₁).Frames X := fun x => (x, Frame.one)
  let r₂ : (trivialProjectiveRep G H₂).Frames (WithTrivialAction G PUnit.{1}) :=
    (default, Frame.one)
  have hr₂ : ∀ g : G, g • r₂ = r₂ := fun g =>
    (smul_trivialTwisting g r₂).trans (Prod.ext (Subsingleton.elim _ _) rfl)
  obtain ⟨F, hF⟩ := exists_isBundleMap_of_frames ρ (trivialTwisting G X H)
    (s := fun x => μ.frame (r₁ x) r₂) (t := fun x => (x, Frame.one))
    (μ.continuous_frame.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
    (continuous_id.prodMk continuous_const) (fun x => μ.proj_frame _ _) (fun _ => rfl)
    (fun g x => (μ.frame_smul g (r₁ x) r₂).symm.trans
      (congrArg₂ μ.frame (smul_trivialTwisting g (r₁ x)) (hr₂ g)))
    fun g x => smul_trivialTwisting (H := H) g (x, Frame.one)
  exact ⟨μ.mapTarget hF fun _ => rfl⟩

/-- A trivial bundle is the tensor product with the complex numbers. -/
theorem nonempty_pairing_trivialTwisting_self : Nonempty (Pairing (trivialTwisting G X ℂ)
    (trivialTwisting G (WithTrivialAction G PUnit.{1}) H) (trivialTwisting G X H)
    EquivariantMap.fst) :=
  nonempty_pairing_trivialTwisting (T := LinearMap.lsmul ℂ H) (fun v v' w w' => by
    simp only [LinearMap.lsmul_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring) (top_unique fun v _ => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨(1, v), by simp⟩))

variable [IsTopologicalGroup G] [CompactSpace G]

variable (G X H) in
/-- **Example.**  A trivial bundle of algebras of compact operators is a stabilisation of the complex
numbers. -/
theorem nonempty_stabilization_trivialTwisting :
    Nonempty (Stabilization (trivialTwisting G X ℂ) (trivialTwisting G X H)) :=
  nonempty_pairing_trivialTwisting_self.map .ofTrivial

variable (G X H) in
/-- **Example.**  A trivial bundle of matrix algebras, or of algebras of compact operators, is Morita
equivalent to the complex numbers. -/
theorem nonempty_moritaEquivalence_trivialTwisting :
    Nonempty (MoritaEquivalence (trivialTwisting G X ℂ) (trivialTwisting G X H)) := by
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensor_absorbing H
  obtain ⟨μ⟩ := nonempty_pairing_trivialTwisting (G := G) (X := X) hT hd
  obtain ⟨ν⟩ := nonempty_pairing_trivialTwisting_self (G := G) (X := X) (H := K)
  exact ⟨{ Fibre := K
           Frames := _
           stable := trivialTwisting G X K
           left := .ofTrivial ν
           pairing := μ }⟩

variable (X) in
/-- **Example.**  The bundle of the compact operators of a representation, with the action of the
group by conjugation, is a stabilisation of the complex numbers. -/
theorem nonempty_stabilization_ofRep {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) :
    Nonempty (Stabilization (trivialTwisting G X ℂ) (ofRep X hπ)) := by
  have hA := isFramedBy_ofRep (X := WithTrivialAction G PUnit.{1}) hπ
  obtain ⟨μ⟩ := isFramedBy_trivialTwisting.nonempty_pairing hA (isFramedBy_ofRep (X := X) hπ)
    (T := LinearMap.lsmul ℂ H) (fun v v' w w' => by
      simp only [LinearMap.lsmul_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
      ring) (top_unique fun v _ => Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨(1, v), by simp⟩)) fun g z w => by simp
  obtain ⟨c, hc⟩ := hA.exists_isSplitRepresentationClass hπ
  exact (exists_stabilization_of_pairing (τ := trivialTwisting G X ℂ) hc μ).1

/-- **Isomorphism is not enough.**  The matrices with rows and columns indexed by a finite group,
not the trivial one, with the action of the group by permutations, are Morita equivalent to those
with the trivial action, but not isomorphic to them. -/
theorem exists_moritaEquivalence_not_isBundleMap (G : Type) [Group G] [Fintype G] [Nontrivial G]
    [TopologicalSpace G] [DiscreteTopology G] :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) (PiLp 2 fun _ : G => ℂ) P),
      Nonempty (MoritaEquivalence (trivialTwisting G _ (PiLp 2 fun _ : G => ℂ)) τ) ∧
        ∀ F, ¬ IsBundleMap (trivialTwisting G _ (PiLp 2 fun _ : G => ℂ)) τ id F := by
  have hc : ∀ v : PiLp 2 fun _ : G => ℂ, Continuous fun g =>
      (translation G ℂ g : (PiLp 2 fun _ : G => ℂ) →L[ℂ] PiLp 2 fun _ : G => ℂ) v := fun _ =>
    continuous_of_discreteTopology
  let τ := ofRep (WithTrivialAction G PUnit.{1}) hc
  have hτ := nonempty_moritaEquivalence_of_stabilization
    (nonempty_stabilization_ofRep (WithTrivialAction G PUnit.{1}) hc)
  have h := nonempty_moritaEquivalence_trivialTwisting G (WithTrivialAction G PUnit.{1})
    (PiLp 2 fun _ : G => ℂ)
  refine ⟨_, _, _, τ, nonempty_moritaEquivalence_trans (h.map .symm) hτ, fun F hF => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let p : (trivialProjectiveRep G (PiLp 2 fun _ : G => ℂ)).Frames (WithTrivialAction G PUnit.{1}) :=
    (default, Frame.one)
  have hp : g • p = p := (smul_trivialTwisting g p).trans (Prod.ext (Subsingleton.elim _ _) rfl)
  obtain ⟨z, hz⟩ := (isFramedBy_ofRep hc).exists_eq_smul_one (g := g) (q := F p)
    ((hF.map_smul g p).symm.trans (congrArg F hp))
  exact translation_ne_smul_one hg z hz

/-- **Non-example.**  The twisting of a point by the Pauli matrices is not a stabilisation of a trivial
one. -/
theorem isEmpty_stabilization_pauli :
    IsEmpty (Stabilization (trivialTwisting (ℤˣ × ℤˣ) (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}) H)
      (pauliTwisting (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}))) :=
  ⟨fun s => (FurtherNotions.TwistedDegree.isEmpty_pauli_addEquiv_untwisted _ H).false s.equiv.symm⟩

/-- **Non-example.**  The twisting of a point by the Pauli matrices is not Morita equivalent to a
trivial one. -/
theorem isEmpty_moritaEquivalence_pauli :
    IsEmpty (MoritaEquivalence (pauliTwisting (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}))
      (trivialTwisting (ℤˣ × ℤˣ) (WithTrivialAction (ℤˣ × ℤˣ) PUnit.{1}) H)) :=
  ⟨fun e => (FurtherNotions.TwistedDegree.isEmpty_pauli_addEquiv_untwisted _ H).false e.equiv⟩

end KTheory.MoritaEquivalenceTests

namespace Supplements.MoritaEquivalence

open KTheory KTheory.CompactOperatorBundle

variable {G X Y H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- Morita equivalent bundles have isomorphic twisted `K`-groups. -/
theorem nonempty_addEquiv_twistedK (h : Nonempty (MoritaEquivalence σ τ)) :
    Nonempty (σ.twistedK ≃+ τ.twistedK) :=
  h.map (·.equiv)

/-- The pull-backs of Morita equivalent bundles are Morita equivalent. -/
theorem nonempty_moritaEquivalence_pullback (f : EquivariantMap G Y X)
    (h : Nonempty (MoritaEquivalence σ τ)) :
    Nonempty (MoritaEquivalence (σ.pullback f) (τ.pullback f)) :=
  h.map fun e => e.pullbackAlong (σ.isBundleMap_pullback f) (τ.isBundleMap_pullback f)

end Supplements.MoritaEquivalence

end
