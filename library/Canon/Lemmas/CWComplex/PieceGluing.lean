/-
A based complex computing the chains of a union of two pieces, with its torsion.
-/
import Canon.Lemmas.CWComplex.CoverGluing
import Canon.Lemmas.FiniteGauge.BaseChange

/-!
# Models of a union of two pieces

The gluing formula of `Canon.Lemmas.CWComplex.CoverGluing` is for the whole of a finite CW
complex.  Here the union is itself a piece: based free complexes computing the equivariant chains
of two pieces and of their intersection give one computing those of the union, whose torsion
after any homomorphism to a field is up to sign the product of the two divided by the third.

## Main results

* `Topology.RelCWComplex.exists_model_of_union`: for equivariant embeddings.
* `IsQuotientCoveringMap.exists_model_of_union`: for a covering and two subsets of its base.
-/

open CategoryTheory Set ChainComplex

universe u

namespace Topology.RelCWComplex

variable {E A B W G : Type u} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace W] [CommGroup G] [MulAction G E] [MulAction G A] [MulAction G B]
  [MulAction G W] [ContinuousConstSMul G E] [ContinuousConstSMul G A] [ContinuousConstSMul G B]
  [ContinuousConstSMul G W] {jA : C(A, E)} {jB : C(B, E)} {iA : C(W, A)} {iB : C(W, B)}

/-- **The model of a union**: based free complexes computing the chains of two pieces with
interiors covering `E` and of their intersection give one computing those of `E`. -/
theorem exists_model_of_union (hA : IsEmbedding jA) (hB : IsEmbedding jB)
    (hW : IsEmbedding (jA.comp iA)) (hcomm : jA.comp iA = jB.comp iB)
    (hWrange : range jA ∩ range jB ⊆ range (jA.comp iA))
    (hcov : interior (range jA) ∪ interior (range jB) = univ)
    (gA : ∀ (g : G) (x : A), jA (g • x) = g • jA x) (gB : ∀ (g : G) (x : B), jB (g • x) = g • jB x)
    (giA : ∀ (g : G) (x : W), iA (g • x) = g • iA x)
    (giB : ∀ (g : G) (x : W), iB (g • x) = g • iB x)
    {P Q Q' : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    {g₀ : P ⟶ equivariantSingularComplex ℤ W G} (hi₀ : InjectiveOnHomology g₀)
    (hs₀ : SurjectiveOnHomology g₀) {g₁ : Q ⟶ equivariantSingularComplex ℤ A G}
    (hi₁ : InjectiveOnHomology g₁) (hs₁ : SurjectiveOnHomology g₁)
    {g₂ : Q' ⟶ equivariantSingularComplex ℤ B G} (hi₂ : InjectiveOnHomology g₂)
    (hs₂ : SurjectiveOnHomology g₂) {N₀ N₁ N₂ : ℕ → ℕ}
    (c : ∀ n, Module.Basis (Fin (N₀ n)) (MonoidAlgebra ℤ G) (P.X n))
    (b : ∀ n, Module.Basis (Fin (N₁ n)) (MonoidAlgebra ℤ G) (Q.X n))
    (b' : ∀ n, Module.Basis (Fin (N₂ n)) (MonoidAlgebra ℤ G) (Q'.X n))
    (m : ℕ) (hm₀ : ∀ i, m < i → N₀ i = 0) (hm₁ : ∀ i, m < i → N₁ i = 0)
    (hm₂ : ∀ i, m < i → N₂ i = 0) :
    ∃ (N : ℕ → ℕ) (U : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
      (d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (U.X n))
      (g : U ⟶ equivariantSingularComplex ℤ E G),
      InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∀ i, m + 1 < i → N i = 0) ∧
      ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
        Torsion.acyclicTorsion (ExtendScalars.complex φ P)
            (fun n => ExtendScalars.basis φ (c n)) ≠ 0 →
        ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ U)
            (fun n => ExtendScalars.basis φ (d n)) = ((ε : ℤ) : K) *
          (Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
              (fun n => ExtendScalars.basis φ (b n)) *
            Torsion.acyclicTorsion (ExtendScalars.complex φ Q')
              (fun n => ExtendScalars.basis φ (b' n)) *
            (Torsion.acyclicTorsion (ExtendScalars.complex φ P)
              (fun n => ExtendScalars.basis φ (c n)))⁻¹) := by
  obtain ⟨f, hf, Φ, hΦi, hΦs⟩ := Torsion.exists_coneMatrix_quasiIso c (Torsion.prodBasis b b')
    (prodLift (equivariantChainMap ℤ iA giA) (-equivariantChainMap ℤ iB giB))
    (toRange (prodDesc (equivariantChainMap ℤ jA gA) (equivariantChainMap ℤ jB gB)))
    (injective_prodLift_neg ℤ hW giA giB) (surjective_toRange _)
    (range_prodLift_neg_eq_ker ℤ hA hB hcomm hW hWrange gA gB giA giB) hi₀ hs₀
    (hi₁.prodMap hi₂) (hs₁.prodMap hs₂)
  have hmQ : ∀ i, m < i → N₁ i + N₂ i = 0 := fun i hi => by rw [hm₁ i hi, hm₂ i hi]
  refine ⟨_, _, Torsion.coordBasis _ _, Φ ≫ rangeι _,
    hΦi.comp (injectiveOnHomology_rangeι ℤ hA hB gA gB hcov),
    hΦs.comp (surjectiveOnHomology_rangeι ℤ hA hB gA gB hcov), ?_, fun {K} _ φ hP => ?_⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      show N₁ (i + 1) + N₂ (i + 1) + N₀ i = 0
      rw [hmQ (i + 1) (by omega), hm₀ i (by omega)]
  · obtain ⟨ν, hν⟩ := Torsion.exists_acyclicTorsion_extendScalars_cone_eq φ c
      (Torsion.prodBasis b b') f hf m hmQ hm₀ hP
    obtain ⟨δ, hδ⟩ := Torsion.exists_acyclicTorsion_extendScalars_prod_eq φ b b' m hm₁ hm₂
    refine ⟨(-1) ^ ν * δ, hν.trans ?_⟩
    rw [hδ]
    push_cast
    ring

end Topology.RelCWComplex

namespace IsQuotientCoveringMap

variable {F X G : Type u} [TopologicalSpace F] [TopologicalSpace X] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {q : F → X}

omit [ContinuousConstSMul G F] in
theorem continuousConstSMul_preimage (hq : IsQuotientCoveringMap q G) (s : Set X) :
    @ContinuousConstSMul G (q ⁻¹' s) _ (hq.mulActionPreimage s).toSMul :=
  let _ := hq.mulActionPreimage s
  (hq.restrictPreimage s).toContinuousConstSMul

/-- **The model of a union of two parts of the base** of a covering. -/
theorem exists_model_of_union (hq : IsQuotientCoveringMap q G) {S T : Set X}
    (hST : interior S ∪ interior T = univ) :
    letI := hq.mulActionPreimage (S ∩ T)
    letI := hq.mulActionPreimage S
    letI := hq.mulActionPreimage T
    haveI := hq.continuousConstSMul_preimage (S ∩ T)
    haveI := hq.continuousConstSMul_preimage S
    haveI := hq.continuousConstSMul_preimage T
    ∀ {P Q Q' : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      {g₀ : P ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ ↥(q ⁻¹' (S ∩ T)) G}
      (_ : InjectiveOnHomology g₀) (_ : SurjectiveOnHomology g₀)
      {g₁ : Q ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ ↥(q ⁻¹' S) G}
      (_ : InjectiveOnHomology g₁) (_ : SurjectiveOnHomology g₁)
      {g₂ : Q' ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ ↥(q ⁻¹' T) G}
      (_ : InjectiveOnHomology g₂) (_ : SurjectiveOnHomology g₂) {N₀ N₁ N₂ : ℕ → ℕ}
      (c : ∀ n, Module.Basis (Fin (N₀ n)) (MonoidAlgebra ℤ G) (P.X n))
      (b : ∀ n, Module.Basis (Fin (N₁ n)) (MonoidAlgebra ℤ G) (Q.X n))
      (b' : ∀ n, Module.Basis (Fin (N₂ n)) (MonoidAlgebra ℤ G) (Q'.X n))
      (m : ℕ) (_ : ∀ i, m < i → N₀ i = 0) (_ : ∀ i, m < i → N₁ i = 0)
      (_ : ∀ i, m < i → N₂ i = 0),
    ∃ (N : ℕ → ℕ) (U : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
      (d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (U.X n))
      (g : U ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ F G),
      InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∀ i, m + 1 < i → N i = 0) ∧
      ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
        Torsion.acyclicTorsion (ExtendScalars.complex φ P)
            (fun n => ExtendScalars.basis φ (c n)) ≠ 0 →
        ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ U)
            (fun n => ExtendScalars.basis φ (d n)) = ((ε : ℤ) : K) *
          (Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
              (fun n => ExtendScalars.basis φ (b n)) *
            Torsion.acyclicTorsion (ExtendScalars.complex φ Q')
              (fun n => ExtendScalars.basis φ (b' n)) *
            (Torsion.acyclicTorsion (ExtendScalars.complex φ P)
              (fun n => ExtendScalars.basis φ (c n)))⁻¹) := by
  let _ := hq.mulActionPreimage (S ∩ T)
  let _ := hq.mulActionPreimage S
  let _ := hq.mulActionPreimage T
  have := hq.continuousConstSMul_preimage (S ∩ T)
  have := hq.continuousConstSMul_preimage S
  have := hq.continuousConstSMul_preimage T
  intro P Q Q' g₀ hi₀ hs₀ g₁ hi₁ hs₁ g₂ hi₂ hs₂ N₀ N₁ N₂ c b b' m hm₀ hm₁ hm₂
  let jA : C(↥(q ⁻¹' S), F) := ⟨Subtype.val, continuous_subtype_val⟩
  let jB : C(↥(q ⁻¹' T), F) := ⟨Subtype.val, continuous_subtype_val⟩
  let iA : C(↥(q ⁻¹' (S ∩ T)), ↥(q ⁻¹' S)) :=
    ⟨fun x => ⟨x, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let iB : C(↥(q ⁻¹' (S ∩ T)), ↥(q ⁻¹' T)) :=
    ⟨fun x => ⟨x, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hjA : range jA = q ⁻¹' S := Subtype.range_val
  have hjB : range jB = q ⁻¹' T := Subtype.range_val
  refine Topology.RelCWComplex.exists_model_of_union (jA := jA) (jB := jB) (iA := iA) (iB := iB)
    Topology.IsEmbedding.subtypeVal Topology.IsEmbedding.subtypeVal
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      (Subtype.val : ↥(q ⁻¹' (S ∩ T)) → F)) rfl ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hi₀ hs₀ hi₁ hs₁ hi₂ hs₂
    c b b' m hm₀ hm₁ hm₂
  · rw [hjA, hjB]
    exact fun x hx => ⟨⟨x, hx⟩, rfl⟩
  · rw [hjA, hjB, ← hq.isCoveringMap.isOpenMap.preimage_interior_eq_interior_preimage
        hq.isCoveringMap.continuous,
      ← hq.isCoveringMap.isOpenMap.preimage_interior_eq_interior_preimage
        hq.isCoveringMap.continuous, ← preimage_union, hST, preimage_univ]

end IsQuotientCoveringMap
