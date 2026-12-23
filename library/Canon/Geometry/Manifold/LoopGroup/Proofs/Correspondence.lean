/-
Proof of the equivalence of quasi-Hamiltonian spaces and Hamiltonian loop group spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.Statements
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceObjects
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceParts
import Canon.Lemmas.StatementNotions.LoopGroup.LoopGroupAction
import Canon.Lemmas.StatementNotions.LoopGroup.LoopManifold
import Canon.Lemmas.StatementNotions.LoopGroup.PartFibreProduct

/-!
# The equivalence theorem of Alekseev, Malkin and Meinrenken

The gauge action and the two-form are read in a faithful unitary representation; the based loops
form a gauge cover of the holonomy, so the quotient of a loop group space and the fibre product
over the group are manifolds, and the forms descend and lift along the submersion.  A space of
several models is first regrouped by the dimension of its holonomy manifold.
-/

open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- **Quasi-Hamiltonian spaces and Hamiltonian loop group spaces.**

Route: the published proof cites a proposition on the two-form on connections and, for
nondegeneracy, Lemma 1 of the Appendix too.  The parts of the proposition are the invariance
`StatementNotions.LoopGroup.loopConnectionForm_gaugeAction`, the differential
`StatementNotions.LoopGroup.extDeriv_loopConnectionForm_apply` and the contraction with a gauge
direction `LieGroup.loopConnectionForm_generatingVector`, all three read in a representation
(`LieGroup.exists_loopRepresentation`).  The quotient by the based loops is
`IsHamiltonianLoopSpace.exists_holonomyManifold` with `HolonomyParts.exists_of_isProperMap`, and
over it the space is the fibre product
(`StatementNotions.LoopGroup.isFibreProduct_of_isHolonomyManifold`); the loop group space of a
quasi-Hamiltonian space is `IsQuasiHamiltonian.exists_loopSpace`, one in each dimension
(`StatementNotions.LoopGroup.exists_loopManifold_of_compactSpace`).

Departures: the cross-sections of Meinrenken and Woodward, from which the source has the orthogonal
complement of the kernel of the differential of the moment map, and Lemma 1 are not used for
nondegeneracy, since it is enough that no kernel vector of the form below is killed by that
differential (`Manifold.IsGaugeQuotient.eq_zero_of_kernel`).  Components of several dimensions and
models, which the source does not discuss, are handled by the index of the differential of the
moment map, which determines the dimension below and so the model space
(`StatementNotions.LoopGroup.exists_regrouping`); isomorphisms respect that dimension and descend and
lift along the submersion (`StatementNotions.LoopGroup.isIsomorphic_of_sigma`,
`IsHolonomyManifold.exists_diffeomorph_iff`). -/
theorem quasiHamiltonian_loopSpace_correspondence_proved
    (m : OrthogonalStructure 𝓘(ℝ, E) G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    ((((∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (N : Type) [TopologicalSpace N]
        [ChartedSpace P N] (φ : N → SobolevLoop E G s),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
          ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
            ContMDiff (M' := LoopAlgebra (Fin n → ℝ) s) 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra (Fin n → ℝ) s) ∞
              fun p => (φ p).comp f hf) ∧
      Function.Surjective (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ))) ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞
        (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ)))) ∧
      (∀ (γ δ : SobolevLoop E G s) (A : LoopConnection E s),
        (1 : SobolevLoop E G s).gaugeAction A = A ∧
        (γ * δ).gaugeAction A = γ.gaugeAction (δ.gaugeAction A) ∧
        (loopHolonomy (γ.gaugeAction A) 1 : G) =
          γ (0 : AddCircle (1 : ℝ)) * loopHolonomy A 1 * (γ (0 : AddCircle (1 : ℝ)))⁻¹)) ∧
    (Manifold.IsSmoothForm 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) ∧
      (∀ (γ : SobolevLoop E G s) (A : LoopConnection E s) (v : Fin 2 → LoopConnection E s),
        loopConnectionForm m (γ.gaugeAction A) (fun i =>
          mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction A (v i)) =
          loopConnectionForm m A v) ∧
      ∀ (A : LoopConnection E s) (v : Fin 3 → LoopConnection E s),
        Manifold.extDeriv 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) A v =
          -m.cartanThreeForm (loopHolonomy A 1) (fun i => mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
            (fun A : LoopConnection E s => (loopHolonomy A 1 : G)) A (v i)))) ∧
    ((∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d),
      CompactSpace M.carrier ↔ IsProperMap M.momentMap) ∧
    (∀ N : HamiltonianLoopSpace.{v} m s, IsProperMap N.momentMap →
      ((∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N.carrier, γ • x = x → γ = 1) ∧
        ProperSMul (SobolevLoop.basedSubgroup E G s) N.carrier) ∧
      (CompactSpace (HolonomyQuotient E G s N.carrier) ∧
        T2Space (HolonomyQuotient E G s N.carrier)) ∧
      (∃ (P : HolonomyParts N) (e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, P.part d),
        ∀ d, (∀ x hx, e (Quotient.mk _ x) = ⟨d, P.proj d ⟨x, hx⟩⟩) ∧
          CompactSpace (P.part d) ∧
          ∃ τ, P.IsInducedForm d τ ∧ (∀ τ', P.IsInducedForm d τ' → τ' = τ) ∧
            IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) ∧
      ∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d) (q : N.carrier → M.carrier),
        M.IsHolonomyManifoldOf N q → N.IsFibreProduct M q) ∧
    (∀ N : HamiltonianLoopManifold.{v} m s, IsProperMap N.momentMap →
      ((∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N.carrier, γ • x = x → γ = 1) ∧
        ProperSMul (SobolevLoop.basedSubgroup E G s) N.carrier) ∧
      (CompactSpace (HolonomyQuotient E G s N.carrier) ∧
        T2Space (HolonomyQuotient E G s N.carrier)) ∧
      ∃ M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d, N.IsHolonomyManifold M ∧
        (∀ d, CompactSpace (M d).carrier) ∧ {d | Nonempty (M d).carrier}.Finite ∧
        Nonempty (HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier))) ∧
    ((∀ (d : ℕ) (M : QuasiHamiltonianSpace.{v} m d), CompactSpace M.carrier →
      ∃ (N : HamiltonianLoopSpace.{v} m s) (q : N.carrier → M.carrier),
        N.IsFibreProduct M q ∧
        (∀ (γ : SobolevLoop E G s) x, q (γ • x) = γ (0 : AddCircle (1 : ℝ)) • q x ∧
          N.momentMap (γ • x) = γ.gaugeAction (N.momentMap x)) ∧
        (∀ x v, N.form x v = M.form (q x) (fun i => mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x (v i)) -
          loopConnectionForm m (N.momentMap x)
            (fun i => mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x (v i))) ∧
        M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap) ∧
    (∀ M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d, (∀ d, CompactSpace (M d).carrier) →
      {d | Nonempty (M d).carrier}.Finite →
      ∃ N : HamiltonianLoopManifold.{v} m s,
        IsProperMap N.momentMap ∧ N.IsHolonomyManifold M)) ∧
    ∀ (N N' : HamiltonianLoopManifold.{v} m s) (M M' : (d : ℕ) → QuasiHamiltonianSpace.{v} m d),
      IsProperMap N.momentMap → IsProperMap N'.momentMap →
      N.IsHolonomyManifold M → N'.IsHolonomyManifold M' →
        (N.IsIsomorphic N' ↔ ∀ d, (M d).IsIsomorphic (M' d)) := by
  refine ⟨⟨⟨StatementNotions.LoopGroup.isLoopGroup,
      StatementNotions.LoopGroup.gaugeAction_and_holonomy⟩, isSmoothForm_loopConnectionForm m,
      StatementNotions.LoopGroup.loopConnectionForm_gaugeAction m,
      StatementNotions.LoopGroup.extDeriv_loopConnectionForm_apply m⟩,
    ⟨fun d M => ⟨fun _ => ?_, fun hΦ => ⟨?_⟩⟩, fun N hproper => ?_, fun N hproper => ?_⟩,
    ⟨fun d M hM => ?_, fun M hc hfin =>
      StatementNotions.LoopGroup.exists_loopManifold_of_compactSpace _hm M hc hfin⟩,
    fun N N' M M' hN hN' h h' =>
      StatementNotions.LoopGroup.isIsomorphic_iff_of_isHolonomyManifold hN hN' h h'⟩
  · exact M.isQuasiHamiltonian.contMDiff_momentMap.continuous.isProperMap
  · simpa using hΦ.isCompact_preimage isCompact_univ
  · obtain ⟨hfree, hsmul, hcpt, hT2, -⟩ := N.isHamiltonian.exists_holonomyManifold _hm hproper
    exact ⟨⟨hfree, hsmul⟩, ⟨hcpt, hT2⟩, HolonomyParts.exists_of_isProperMap _hm N hproper,
      fun d M q hq =>
        StatementNotions.LoopGroup.isFibreProduct_of_isHolonomyManifold N M hq.1 hproper⟩
  · have heq : ∀ (γ : SobolevLoop E G s) (x : N.carrier),
        N.momentMap (γ • x) = γ.gaugeAction (N.momentMap x) :=
      fun γ x => (N.part x.1).isHamiltonian.momentMap_smul γ x.2
    obtain ⟨M, hc, hfin, hM⟩ :=
      StatementNotions.LoopGroup.exists_isHolonomyManifold_of_isProperMap _hm N hproper
    obtain ⟨e⟩ := StatementNotions.LoopGroup.nonempty_homeomorph_of_isHolonomyManifold hproper hM
    exact ⟨⟨fun γ hγ x hx => StatementNotions.LoopGroup.eq_one_of_smul_eq heq hγ hx,
        StatementNotions.LoopGroup.properSMul_basedSubgroup
          (StatementNotions.LoopGroup.continuous_smul_sigma N.part) hproper.continuous heq⟩,
      ⟨StatementNotions.LoopGroup.compactSpace_holonomyQuotient hproper heq, e.symm.t2Space⟩,
      M, hM, hc, hfin, ⟨e⟩⟩
  · obtain ⟨N, q, hF, hH, hp⟩ := M.exists_isFibreProduct (s := s) _hm
    refine ⟨N, q, hF, fun γ x => ⟨hH.1.map_smul γ x, N.isHamiltonian.momentMap_smul γ x⟩,
      fun x v => eq_sub_of_add_eq ?_, hH, hp⟩
    exact (congrArg (fun α : (z : N.carrier) → TangentSpace 𝓘(ℝ, N.Model) z [⋀^Fin 2]→L[ℝ] ℝ =>
      α x v) hH.2).symm

end LieGroup
