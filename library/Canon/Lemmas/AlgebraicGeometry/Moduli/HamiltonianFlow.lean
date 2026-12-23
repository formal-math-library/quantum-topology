/-
The action of an `R`-matrix as the flow of a quadratic Hamiltonian.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.GraphFlow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The action of an `R`-matrix as the flow of a quadratic Hamiltonian

Teleman lets an `R`-matrix `E` act on families of classes on the Deligne–Mumford spaces as the
element `E(z)·exp W_E(z₁, z₂)` of the group `Sp⁺` (*The structure of 2D semi-simple field theories*,
pp. 24–28): the quadratic Hamiltonian `W_E` acts infinitesimally by push-forwards from the boundary
divisors, and `E` transforms the `i`-th argument by `E⁻¹(ψ_i)`.  This is Givental's sum over stable
graphs.

Route: the graphs with `N` edges have the weight `t^N` along the flow.

## Main results

* `RMatrix.eq_neg_edgeCoeff_iff`: the Hamiltonian `W_E` is minus the edge series.
* `ModuliIntersectionData.IsDeligneMumford.isRMatrixAction_iff_exists_flow`: the two actions agree.
-/

open Finset TensorProduct AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

/-- **The quadratic Hamiltonian is minus the edge series.**  The series `W(z₁, z₂)` with
`(z₁ + z₂)W(z₁, z₂) = E⁻¹(z₂)E(-z₁) - 1` is minus the edge series of the `R`-matrix `E`.  Here an
endomorphism `T` is read as the bivector `(1 ⊗ T)η⁻¹`. -/
theorem RMatrix.eq_neg_edgeCoeff_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (hs : η.IsSymm)
    (R : RMatrix η) (W : ℕ → ℕ → V ⊗[ℂ] V) :
    (∀ p q, W p q = -R.edgeCoeff hη p q) ↔
      ∀ p q, (if p = 0 then 0 else W (p - 1) q) + (if q = 0 then 0 else W p (q - 1)) =
        TensorProduct.map .id ((-1 : ℂ) ^ p • (R.invCoeff q * R.series.coeff p) -
          if p = 0 ∧ q = 0 then 1 else 0) (η.copairing hη) := by
  have h : ∀ p q, TensorProduct.map .id ((-1 : ℂ) ^ p • (R.invCoeff q * R.series.coeff p) -
      if p = 0 ∧ q = 0 then 1 else 0) (η.copairing hη) = -R.defectCoeff hη p q := fun p q => by
    have h1 : TensorProduct.map LinearMap.id
        ((-1 : ℂ) ^ p • (R.invCoeff q * PowerSeries.coeff p R.series)) (η.copairing hη) =
        TensorProduct.map (R.invCoeff p) (R.invCoeff q) (η.copairing hη) := by
      have h2 := congrArg (TensorProduct.comm ℂ V V) (map_invCoeff_copairing hη hs R q p)
      rw [← TensorProduct.map_comm, comm_copairing hη hs, map_smul, ← TensorProduct.map_comm,
        comm_copairing hη hs] at h2
      rw [h2, TensorProduct.map_smul_right, LinearMap.smul_apply]
    have h3 : TensorProduct.map LinearMap.id (if p = 0 ∧ q = 0 then (1 : Module.End ℂ V) else 0)
        (η.copairing hη) = if p = 0 ∧ q = 0 then η.copairing hη else 0 := by
      split_ifs <;> simp [Module.End.one_eq_id]
    have h4 := (TensorProduct.mapBilinear (RingHom.id ℂ) V V V V LinearMap.id).map_sub
      ((-1 : ℂ) ^ p • (R.invCoeff q * PowerSeries.coeff p R.series))
      (if p = 0 ∧ q = 0 then 1 else 0)
    simp only [TensorProduct.mapBilinear_apply] at h4
    rw [h4, LinearMap.sub_apply, h1, h3, defectCoeff, neg_sub]
  simp only [h]
  constructor
  · intro hW p q
    rw [← edgeCoeff_mul_add hη hs]
    split_ifs <;> simp [hW, add_comm]
  · intro hW p q
    refine neg_eq_iff_eq_neg.1 (eq_edgeCoeff hη hs R (fun p q => -W p q) (fun p q => ?_) p q)
    rw [← neg_neg (R.defectCoeff hη p q), ← hW p q]
    split_ifs <;> simp [add_comm]

namespace ModuliIntersectionData.IsDeligneMumford

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} {Θ Ω : M.ClassFamily V} {r : ℕ}

/-- **Givental's sum over stable graphs is Teleman's action** of the `R`-matrix `E = R` on the
Deligne–Mumford spaces.  The quadratic Hamiltonian `W` of `E` is given by
`(z₁ + z₂)W(z₁, z₂) = E⁻¹(z₂)E(-z₁) - 1`.  The family `Θ` moves for the time one along the curve `Z`
in `A^DM` whose derivative is the variation by `W`, and then `E⁻¹(ψ_i)` is applied to the `i`-th
argument.

The variation by `v'z^p ⊗ v''z^q + v''z^q ⊗ v'z^p` is minus the push-forwards of the classes
`Z(x', v')ψ'^p × Z(x'', v'')ψ''^q` from the separating nodes, one for every ordered way `s` to share
the genus and the points between two sides, and minus that of `Z(x, v', v'')ψ'^pψ''^q` from the
non-separating node.  Teleman writes them as products with the Thom classes of the divisors.  The
variation by `W` is half the sum over pairs of basis vectors with the coefficients of `W`.

The classes have even degree, as those of a semisimple theory do: for odd ones the formula depends
on the order of the two sides.  Powers of `ψ` above the dimension `3g - 3 + n` vanish. -/
theorem isRMatrixAction_iff_exists_flow (hM : M.IsDeligneMumford) (hη : η.Nondegenerate)
    (hs : η.IsSymm) (R : RMatrix η) (hΘ : Θ ∈ M.naturalFamilies V)
    (heven : ∀ g n, 2 < 2 * g + n → ∀ x, IsEvenClass (Θ g n x)) {W : ℕ → ℕ → V ⊗[ℂ] V}
    (hW : ∀ p q, (if p = 0 then 0 else W (p - 1) q) + (if q = 0 then 0 else W p (q - 1)) =
      TensorProduct.map .id ((-1 : ℂ) ^ p • (R.invCoeff q * R.series.coeff p) -
        if p = 0 ∧ q = 0 then 1 else 0) (η.copairing hη)) (b : Module.Basis (Fin r) ℂ V) :
    M.IsRMatrixAction hη R Θ Ω ↔ ∃ Z : ℝ → M.ClassFamily V, (∀ t, Z t ∈ M.naturalFamilies V) ∧
      ∀ g n, 2 < 2 * g + n → ∀ x, Z 0 g n x = Θ g n x ∧
        (∀ t (φ : Module.Dual ℂ (ComplexCohomology (M.space g n))), HasDerivAt
          (fun u => φ (Z u g n x)) (φ (∑ p ∈ range (3 * g + n - 2), ∑ q ∈ range (3 * g + n - 2),
            ∑ i, ∑ l, ((b.tensorProduct b).repr (W p q) (i, l) / 2) •
              (-∑ s : Split g n, splitPush M s (pairClass
                  (Z t _ _ (Fin.snoc (x ∘ s.label ∘ .inl) (b i)) * M.psiClass (Fin.last _) ^ p)
                  (Z t _ _ (Fin.snoc (x ∘ s.label ∘ .inr) (b l)) * M.psiClass (Fin.last _) ^ q)) -
                ∑ h : {g' : Fin g // (g' : ℕ) + 1 = g}, loopPush M h.2
                  (Z t _ _ (Fin.snoc (Fin.snoc x (b i)) (b l)) *
                    (M.psiClass (Fin.last n).castSucc ^ p * M.psiClass (Fin.last _) ^ q))))) t) ∧
        Ω g n x = ∑ k : Fin n → Fin (3 * g + n - 2), Z 1 g n (fun i => R.invCoeff (k i) (x i)) *
          (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod := by
  classical
  have H := intersectionFacts_of_isDeligneMumford hM
  have C := gluingCalculus_of_isDeligneMumford hM
  let F : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
    fun g n => if h : 2 < 2 * g + n then (hΘ g n h).1.choose else 0
  have hF : ∀ g n, 2 < 2 * g + n → ∀ x, Θ g n x = F g n x := fun g n h x => by
    simpa only [F, dif_pos h] using (hΘ g n h).1.choose_spec x
  have hFeven : ∀ g n, 2 < 2 * g + n → ∀ x, IsEvenClass (F g n x) := fun g n h x =>
    hF g n h x ▸ heven g n h x
  have hFrel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) x,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (F g n x) = F g n (x ∘ σ) :=
    fun g n h σ x => by rw [← hF g n h, ← hF g n h, (hΘ g n h).2]
  have hc := isVertexClass_vertexCoeff C.toPsiGluingFacts F hFeven hFrel b
  have hE := edgeMatrix_symm hη R b hs
  have hWE : ∀ p q i l, (b.tensorProduct b).repr (W p q) (i, l) =
      -edgeMatrix hη R b (p, i) (q, l) := fun p q i l => by
    rw [(R.eq_neg_edgeCoeff_iff hη hs W).2 hW, map_neg, Finsupp.neg_apply]
    rfl
  simp only [hWE]
  have h0 : ∀ g n, 2 < 2 * g + n → ∀ x, flowFamily (edgeMatrix hη R b) (vertexCoeff M F b) b
      (0 : ℝ) g n x = Θ g n x := fun g n h x => by
    rw [Complex.ofReal_zero, flowFamily_zero _ b F h, hF g n h]
  have h1 : ∀ g n, 2 < 2 * g + n → ∀ x, actionSum F R b hη g n x =
      ∑ k : Fin n → Fin (3 * g + n - 2),
        flowFamily (edgeMatrix hη R b) (vertexCoeff M F b) b (1 : ℝ) g n
          (fun i => R.invCoeff (k i) (x i)) * (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod :=
    fun g n h x => by
      rw [Complex.ofReal_one]
      exact (sum_flowFamily_invCoeff b C H hc hE R h x).symm
  rw [isRMatrixAction_iff F hF R H (graphGlueFacts_of_isDeligneMumford hM) C.toPsiGluingFacts
    hFeven hFrel b Ω]
  refine ⟨fun hΩ => ⟨fun t g n x => flowFamily _ _ b t g n x,
    fun t => flowFamily_mem_naturalFamilies b C H hc hE t, fun g n h x => ⟨h0 g n h x,
      fun t φ => hasDerivAt_flowFamily b C H hc hE h x φ t, (hΩ g n h x).trans (h1 g n h x)⟩⟩, ?_⟩
  rintro ⟨Z, -, hZ⟩ g n h x
  have huniq : ∀ m g n, 3 * g + n = m → 2 < 2 * g + n → ∀ x (t : ℝ), Z t g n x =
      flowFamily (edgeMatrix hη R b) (vertexCoeff M F b) b t g n x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    rintro g n rfl h x t
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have hder : ∀ t : ℝ, HasDerivAt (fun u => φ (Z u g n x) - φ (flowFamily
        (edgeMatrix hη R b) (vertexCoeff M F b) b u g n x)) 0 t := fun t => by
      have hfst (s : Split g n) := ih (3 * s.genusFst + (s.legs.card + 1)) (by
        have := s.genus_eq; have := s.card_add_card_compl; have := s.stable_snd; omega) _ _ rfl
        s.stable_fst
      have hsnd (s : Split g n) := ih (3 * s.genusSnd + (s.legsᶜ.card + 1)) (by
        have := s.genus_eq; have := s.card_add_card_compl; have := s.stable_fst; omega) _ _ rfl
        s.stable_snd
      have hloop (h : {g' : Fin g // (g' : ℕ) + 1 = g}) := ih (3 * h.1 + (n + 2)) (by
        have := h.2; omega) _ _ rfl (by have := h.2; omega)
      have h2 := ((hZ g n h x).2.1 t φ).fun_sub (hasDerivAt_flowFamily b C H hc hE h x φ t)
      simpa only [hfst, hsnd, hloop, sub_self] using h2
    rw [map_sub, is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0, (hZ g n h x).1, h0 g n h, sub_self]
  rw [(hZ g n h x).2.2, h1 g n h x]
  exact sum_congr rfl fun k _ => by rw [huniq _ g n rfl h]

end ModuliIntersectionData.IsDeligneMumford
