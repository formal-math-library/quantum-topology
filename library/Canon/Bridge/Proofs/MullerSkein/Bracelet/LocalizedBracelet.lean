/-
The quantum bracelets of a localized skein algebra and the quantum theta functions.
-/
import Canon.Bridge.Proofs.Cluster.ThetaRelabelled
import Canon.Bridge.Proofs.Cluster.ThetaScattering.ThetaFunction
import Canon.Bridge.Proofs.MullerSkein.Assembly
import Canon.Bridge.Proofs.MullerSkein.Bracelet.FrozenProduct
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Embedding
import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility
import Canon.Cluster.QuantumSeedTorus
import Canon.Skein.Muller.LocalizedBracelet

/-!
# Bracelets and theta functions along a comparison isomorphism

When the skein algebra of a triangulated marked surface is isomorphic to the Muller algebra of a
surface with links, edge classes to edge links and bracelet classes to bracelets of laminations,
the quantum bracelets of the localized skein algebra are the quantum theta functions of every
scattering diagram of the seed of the triangulation.

## Main results

* `Canon.QuantumSeed.isNormalizedMonomial_iff`;
* `Canon.IdealTriangulation.exists_isQuantumClusterDiagram`;
* `Canon.IdealTriangulation.finite_support_and_setOf_isLocalizedBracelet_eq`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumSeed

open _root_.Skein.MullerSkein

/-- A product of monomials and the product in the reverse order are the monomial of the sum times
opposite powers of the parameter. -/
theorem exists_prod_map_M_eq {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
    [Algebra k F] {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    (S : QuantumSeed v F ex) (l : List (ι → ℤ)) :
    ∃ a : ℤ, (l.map S.M).prod = ((v ^ a : kˣ) : k) • S.M l.sum ∧
      (l.reverse.map S.M).prod = ((v ^ (-a) : kˣ) : k) • S.M l.sum := by
  induction l with
  | nil => exact ⟨0, by simp [show S.M 0 = 1 from S.toricFrame.M_zero],
      by simp [show S.M 0 = 1 from S.toricFrame.M_zero]⟩
  | cons x l ih =>
    obtain ⟨a, h₁, h₂⟩ := ih
    refine ⟨a + S.pairing x l.sum, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, List.sum_cons, h₁, mul_smul_comm, S.M_mul_M,
        units_zpow_smul_smul]
    · rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, List.sum_cons, h₂, smul_mul_assoc, S.M_mul_M, units_zpow_smul_smul,
        add_comm l.sum, S.pairing_comm l.sum x, neg_add]

/-- In the variables of a seed the normalised monomial is the monomial of the seed. -/
theorem isNormalizedMonomial_iff {v : ℤ[T;T⁻¹]ˣ} (hv : Function.Injective fun n : ℤ => v ^ n)
    {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K] {E : Type*} [Fintype E] [DecidableEq E]
    {ex : Finset E} (S : QuantumSeed v K ex) {c : E → K} {n : E → ℤ}
    (hc : ∀ e, n e ≠ 0 → c e = S.M (Pi.single e 1)) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v c n m ↔ m = S.M n := by
  classical
  have hpow : ∀ e, c e ^ n e = S.M (Pi.single e (n e)) := fun e => by
    rcases eq_or_ne (n e) 0 with h | h
    · rw [h, zpow_zero, Pi.single_zero]
      exact S.toricFrame.M_zero.symm
    · rw [hc e h, ← M_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  have key : ∀ l : List E, l.Nodup → (∀ e, e ∈ l) → ∃ a : ℤ,
      (l.map fun e => c e ^ n e).prod = ((v ^ a : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • S.M n ∧
      (l.reverse.map fun e => c e ^ n e).prod =
        ((v ^ (-a) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • S.M n := fun l hl hall => by
    obtain ⟨a, h₁, h₂⟩ := S.exists_prod_map_M_eq (l.map fun e => Pi.single e (n e))
    have hsum : (l.map fun e => Pi.single e (n e)).sum = n := by
      rw [← List.sum_toFinset _ hl, (Finset.eq_univ_iff_forall.2 fun e => List.mem_toFinset.2
        (hall e) : l.toFinset = Finset.univ)]
      exact Finset.univ_sum_single n
    refine ⟨a, ?_, ?_⟩
    · simpa only [List.map_map, Function.comp_def, ← hpow, hsum] using h₁
    · simpa only [← List.map_reverse, List.map_map, Function.comp_def, ← hpow, hsum] using h₂
  constructor
  · rintro ⟨l, i, hl, hall, h₁, h₂⟩
    obtain ⟨a, ha₁, ha₂⟩ := key l hl hall
    rw [ha₁, units_zpow_smul_smul] at h₁
    rw [ha₂, units_zpow_smul_smul] at h₂
    have := S.zpow_smul_cancel hv (S.toricFrame.M_ne_zero n) (h₁.symm.trans h₂)
    rw [h₁, show i + a = 0 by omega, units_zpow_zero_smul]
  · rintro rfl
    obtain ⟨a, ha₁, ha₂⟩ := key _ Finset.univ.nodup_toList fun e => Finset.mem_toList.2
      (Finset.mem_univ e)
    refine ⟨_, -a, Finset.univ.nodup_toList, fun e => Finset.mem_toList.2 (Finset.mem_univ e),
      ?_, ?_⟩
    · rw [ha₁, units_zpow_smul_smul, neg_add_cancel, units_zpow_zero_smul]
    · rw [ha₂, units_zpow_smul_smul, neg_neg, add_neg_cancel, units_zpow_zero_smul]

end Canon.QuantumSeed

namespace Canon.IdealTriangulation

open Canon.MarkedSurface QuantumSeed _root_.Skein.MullerSkein

variable {M : MarkedSurface} {T₂ : IdealTriangulation M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {T : Surface.IdealTriangulation U F E} {eE : Fin T₂.numEdges ≃ E}
  {eF : Fin T₂.numFaces ≃ F} {R : Type*} [CommRing R] {v : Rˣ} {D : Type*} [DivisionRing D]
  [Algebra R D] {ι₀ : MullerAlgebra M R v →ₐ[R] D}
  {Q₀ : QuantumSeed v D T₂.gluing.interiorEdges} {K : Type*} [DivisionRing K] [Algebra R K]
  {ex : Finset E} {Sd : Cluster.QuantumSeed v K ex} {y : E → K}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The seed of a triangulation has the matrices of the seed of the triangulation of the marked
surface with the same labels. -/
theorem haveRelabelledMatrices_of_isSeedOf
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k) (hQ : T₂.IsTriangulationSeed ι₀ Q₀)
    (hSd : IsTriangulationSeed.IsSeedOf Sd T y) :
    HaveRelabelledMatrices eE Q₀
      (Cluster.QuantumSeed.toOther (Equiv.refl E) (fun _ => Iff.rfl) Sd) := by
  classical
  have hint : ∀ i, i ∈ T₂.gluing.interiorEdges ↔ ¬T.IsBoundaryEdge (eE i) :=
    T₂.gluing.mem_interiorEdges_iff eE eF hside
  refine ⟨fun i => by rw [hSd.1, hint], fun i j hj => ?_, fun i j => ?_⟩
  · show Sd.B (eE i) ⟨eE j, hj⟩ = Q₀.B i j
    rw [hSd.2.1 (eE i) (eE j) ((hint j).1 j.2) hj, hQ.2.1]
    show T.skewAdjacency (eE i) (eE j) = -T₂.gluing.skewAdjacency i j
    rw [T₂.gluing.skewAdjacency_eq_neg_of_labelling eE eF hside, neg_neg]
    rfl
  · show Sd.Λ (eE i) (eE j) = Q₀.Λ i j
    rw [hSd.2.2.1, hQ.2.2.1, T₂.gluing.orientationMatrix_eq_of_labelling eE eF hside]
    rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The matrices of the seed of a triangulation have `Λ * B = 4 • (inclusion)`. -/
theorem isScalarCompatible_of_isSeedOf (hb : M.BoundaryMarked)
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k) (hQ : T₂.IsTriangulationSeed ι₀ Q₀)
    (hSd : IsTriangulationSeed.IsSeedOf Sd T y) :
    Cluster.IsScalarCompatible Sd.B Sd.Λ ((4 : ℕ) : ℤ) := by
  classical
  have h := haveRelabelledMatrices_of_isSeedOf hside hQ hSd
  refine ⟨by norm_num, Sd.Λ_skew, fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := eE.surjective a
  obtain ⟨b, hb'⟩ := b
  obtain ⟨j, rfl⟩ := eE.surjective b
  have hj : j ∈ T₂.gluing.interiorEdges := (h.mem_iff j).1 hb'
  have e := T₂.gluing.orientationMatrix_mul_clusterExchangeMatrix (T₂.not_transGen_nextCorner hb)
    i ⟨j, hj⟩
  rw [← hQ.2.1, ← hQ.2.2.1, Matrix.mul_apply] at e
  rw [Matrix.mul_apply, ← eE.sum_comp]
  have hl : ∀ l, Sd.Λ (eE i) (eE l) * Sd.B (eE l) ⟨eE j, hb'⟩ = Q₀.Λ i l * Q₀.B l ⟨j, hj⟩ :=
    fun l => congrArg₂ (· * ·) (h.compatibilityMatrix_eq i l)
      (h.exchangeMatrix_eq l ⟨j, hj⟩ hb')
  simp only [hl, eE.apply_eq_iff_eq]
  exact_mod_cast e

end Canon.IdealTriangulation

namespace Canon.IdealTriangulation

open Canon.MarkedSurface QuantumSeed _root_.Skein.MullerSkein

variable {M : MarkedSurface} {T₂ : IdealTriangulation M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {T : Surface.IdealTriangulation U F E} {eE : Fin T₂.numEdges ≃ E}
  {eF : Fin T₂.numFaces ≃ F} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {v : ℤ[T;T⁻¹]ˣ}
  {φ : _root_.Skein.MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
  {ex : Finset E} {Sd : Cluster.QuantumSeed v K ex} {L : Subalgebra ℤ[T;T⁻¹] K}

/-- The seed of a triangulation has a quantum scattering diagram. -/
theorem exists_isQuantumClusterDiagram (hb : M.BoundaryMarked)
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k)
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hSd : _root_.Skein.MullerSkein.IsTriangulationSeed o v T φ Sd) :
    ∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) := by
  obtain rfl : v = halfVariable := Units.ext hv
  obtain ⟨D, _, _, ι₀, Q₀, -, hQ₀⟩ := exists_fractionDivisionRing_seed hb T₂ halfVariable
  choose x hx using hSd.2.2.1
  exact (isScalarCompatible_of_isSeedOf hb hside hQ₀
    (hSd.2.2.2 x hx)).exists_isQuantumClusterDiagram Cluster.laurentHom_injective
    (Cluster.map_laurentHom_pow hv 4)

/-- **The quantum bracelets of the localized skein algebra are the quantum theta functions**,
along an isomorphism with the Muller algebra of links that sends edge links to edge classes and
bracelets of laminations to bracelet classes. -/
theorem finite_support_and_setOf_isLocalizedBracelet_eq (hb : M.BoundaryMarked)
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k)
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (ψ : MullerAlgebra M ℤ[T;T⁻¹] v →ₐ[ℤ[T;T⁻¹]]
      _root_.Skein.MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2))
    (hψ : Function.Bijective ψ)
    (hedge : ∀ i l x, T₂.IsEdgeLink i l →
      (IsEdgeClass o v T (eE i) x ↔ x = ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v l)))
    (hclass : ∀ μ b, IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b →
      ∃ X : IntegerLamination M, b = ψ (X.quantumBracelet ℤ[T;T⁻¹] v))
    (hbracelet : ∀ X : IntegerLamination M, ∃ μ,
      IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ (ψ (X.quantumBracelet ℤ[T;T⁻¹] v)))
    (hSd : _root_.Skein.MullerSkein.IsTriangulationSeed o v T φ Sd)
    (hL : IsLocalizedAlgebra o v T φ L)
    {𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹]} (h𝔇 : 𝔇.IsQuantumClusterDiagram (v ^ 4))
    {Q : E → ℝ} (hQ : LinearIndependent ℚ Q)
    (hQpos : Q ∈ interior (Cluster.positiveChamber ex)) :
    (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
      {z : Sd.quantumTorus | IsLocalizedBracelet o v T φ L (z : K)} =
        {z : Sd.quantumTorus | ∃ m : E → ℤ,
          (z : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} := by
  classical
  obtain rfl : v = halfVariable := Units.ext hv
  obtain ⟨D, _, _, ι₀, Q₀, hι₀, hQ₀⟩ := exists_fractionDivisionRing_seed hb T₂ halfVariable
  have hT := hSd.1
  have hφ := hSd.2.1
  have hseed := hSd.2.2.2
  choose x₀ hx₀ using hSd.2.2.1
  have hS₀ := hseed x₀ hx₀
  set Qc := Cluster.QuantumSeed.toOther (Equiv.refl E) (fun _ => Iff.rfl) Sd with hQc
  have hrel : HaveRelabelledMatrices eE Q₀ Qc := haveRelabelledMatrices_of_isSeedOf hside hQ₀ hS₀
  -- the comparison of the skew fields
  have hι : IsFractionDivisionRing (φ.comp ψ) := by
    refine hι₀.of_isSkewFieldOfFractions ⟨hφ.1.comp hψ.1, fun z => ?_⟩
    obtain ⟨a, b, hb', rfl⟩ := hφ.2 z
    obtain ⟨a, rfl⟩ := hψ.2 a
    obtain ⟨b, rfl⟩ := hψ.2 b
    exact ⟨a, b, fun h => hb' (by rw [h, map_zero]), rfl⟩
  obtain ⟨g, hg⟩ := hι₀.exists_algEquiv hι
  have hgι : ∀ z, g (ι₀ z) = φ (ψ z) := AlgHom.congr_fun hg
  have hM : ∀ i, Qc.M (Pi.single (eE i) 1) = g (Q₀.M (Pi.single i 1)) := fun i => by
    obtain ⟨l, hl⟩ := T₂.exists_isEdgeLink hb i
    rw [(hQ₀.2.2.2 i).2 l hl, hgι, ← (hedge i l _ hl).1 (hx₀ (eE i))]
    exact hS₀.2.2.2 (eE i)
  have hmon : ∀ n, g (Q₀.M n) = Qc.M (n ∘ eE.symm) := hrel.map_M g.toAlgHom hM
  -- the theta functions of the diagram
  have hd := isScalarCompatible_of_isSeedOf hb hside hQ₀ hS₀
  have hgen := Cluster.isGenericOn_zero_of_linearIndependent hQ
  have hpos : ∀ j ∈ ex, 0 < Q j := fun j hj =>
    lt_of_le_of_ne (interior_subset hQpos j hj) (hQ.ne_zero j).symm
  obtain ⟨hθ, hset⟩ :=
    IsTriangulationSeed.setOf_isThetaFunction_eq hb hι₀ hQ₀
  have hsum : ∀ {m : Fin T₂.numEdges → ℤ} {θ : D}, Q₀.IsThetaFunction m θ →
      (Function.support (𝔇.quantumTheta (halfVariable ^ 4) Q (m ∘ eE.symm))).Finite ∧
      g θ = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (halfVariable ^ 4) Q (m ∘ eE.symm) a • Sd.M a :=
    fun hm => Sd.finite_support_and_eq_of_isThetaFunction hv hd h𝔇 hgen hpos
      (hrel.isThetaFunction g.toAlgHom hM hm)
  have hcomp : ∀ m : E → ℤ, (m ∘ eE) ∘ eE.symm = m := fun m => by
    rw [Function.comp_assoc, eE.self_comp_symm, Function.comp_id]
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨θ, hm⟩ := hθ (m ∘ eE)
    simpa only [hcomp] using (hsum hm).1
  have hchar : ∀ z : K, (∃ m : E → ℤ,
      z = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (halfVariable ^ 4) Q m a • Sd.M a) ↔
      ∃ θ, IsTriangulationSeed.IsFrozenProduct ι₀ Q₀ θ ∧ g θ = z := fun z => by
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨θ, hm⟩ := hθ (m ∘ eE)
      exact ⟨θ, (Set.ext_iff.1 hset θ).1 ⟨_, hm⟩, by simpa only [hcomp] using (hsum hm).2⟩
    · rintro ⟨θ, hp, rfl⟩
      obtain ⟨m, hm⟩ := (Set.ext_iff.1 hset θ).2 hp
      exact ⟨_, (hsum hm).2⟩
  refine Set.ext fun w => ?_
  obtain ⟨z, -⟩ := w
  show IsLocalizedBracelet o halfVariable T φ L z ↔ ∃ m : E → ℤ,
    z = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (halfVariable ^ 4) Q m a • Sd.M a
  rw [hchar]
  constructor
  · rintro ⟨-, -, -, μ, b, n, x, mo, hμ, hn, hx, hmo, j, hj₁, hj₂⟩
    obtain ⟨X, rfl⟩ := hclass μ b hμ
    have hx' : ∀ e, IsEdgeClass o halfVariable T e
        (if T.IsBoundaryEdge e then x e else x₀ e) := fun e => by
      split_ifs with he
      exacts [hx e he, hx₀ e]
    have hS₁ := (hseed _ hx').2.2.2
    obtain rfl : mo = Qc.M n := by
      refine (Qc.isNormalizedMonomial_iff halfVariable_zpow_injective (fun e he => ?_) mo).1 hmo
      have hbd : T.IsBoundaryEdge e := by_contra fun h => he (hn e h)
      have h1 := hS₁ e
      simp only [if_pos hbd] at h1
      exact h1.symm
    have hMn : g (Q₀.M (n ∘ eE)) = Qc.M n := by rw [hmon, hcomp]
    refine ⟨((halfVariable ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      (ι₀ (X.quantumBracelet _ halfVariable) * Q₀.M (n ∘ eE)),
      ⟨X, n ∘ eE, j, fun i hi => hn _ ((hS₀.1 _).1 ((hrel.mem_iff i).2 hi)), rfl,
        g.injective ?_⟩, ?_⟩
    · simp only [map_smul, map_mul, hgι, hMn]
      exact hj₁.symm.trans hj₂
    · simp only [map_smul, map_mul, hgι, hMn]
      exact hj₁.symm
  · rintro ⟨θ, ⟨X, n, j, hn, h₁, h₂⟩, rfl⟩
    obtain ⟨μ, hμ⟩ := hbracelet X
    have hn' : ∀ e, ¬T.IsBoundaryEdge e → (n ∘ eE.symm) e = 0 := fun e he =>
      hn _ ((hrel.mem_iff _).1 (by rw [eE.apply_symm_apply]; exact (hS₀.1 e).2 he))
    have hvar : ∀ e, Qc.M (Pi.single e 1) = φ (x₀ e) := hS₀.2.2.2
    have hmem : g θ ∈ L := by
      have hr : ∀ a, φ a ∈ L := fun a => by
        rw [hL.2.2]
        exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
      rw [h₁, map_smul, map_mul, hgι, hmon]
      refine L.smul_mem (L.mul_mem (hr _) (Qc.M_mem_of_single L (fun e => ?_) (fun e he => ?_)
        fun e he => (hn' e ((hS₀.1 e).1 he)).ge)) _
      · rw [hvar]
        exact hr _
      · rw [hvar, hL.2.2]
        exact Algebra.subset_adjoin (Or.inr
          ⟨_, ⟨e, by_contra fun h => he ((hS₀.1 e).2 h), hx₀ e⟩, rfl⟩)
    refine ⟨hv, hL, hmem, μ, _, n ∘ eE.symm, x₀, Qc.M (n ∘ eE.symm), hμ, hn', fun e _ => hx₀ e,
      (Qc.isNormalizedMonomial_iff halfVariable_zpow_injective (fun e _ => (hvar e).symm) _).2 rfl,
      j, ?_, ?_⟩
    · rw [h₁, map_smul, map_mul, hgι, hmon]
    · rw [h₂, map_smul, map_mul, hgι, hmon]

end Canon.IdealTriangulation

end
