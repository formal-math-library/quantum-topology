/-
The invariant of the link of a Brieskorn singularity at a root of unity.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksGroup
import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.Presented
import Canon.Bridge.Proofs.WRT.StarSurgery.Brieskorn
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks

/-!
# The invariant of the link of a Brieskorn singularity

The Seifert blocks of the link make it an integral homology sphere presented by the star of
Euler number `1 / (p₀ p₁ p₂)`, so the surgery formula gives its invariant.

## Main results

* `Manifold3.isIntegralHomologySphere_of_seifertBlocks`
* `Manifold3.exists_diffeomorph_isPresentedBy_of_chains`
* `WRT.isHomologySphereValue_brieskorn_iff`
-/

open Set Filter Function Finset
open Canon (chainMatrix SpatialFramedLink seifertStrands)
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- Blocks of pairwise coprime multiplicities with slopes of sum `-1` over their product make an
integral homology sphere. -/
theorem isIntegralHomologySphere_of_seifertBlocks [T2Space M] [CompactSpace M] {p : Fin 3 → ℕ}
    {u : Fin 3 → ℤ} (hu : ∑ i, u i * brieskornWeight p i = 1) (hp : ∀ i, 0 < p i)
    (B : SeifertBlocks o (fun i => -u i) (fun i => (p i : ℤ)) a b) :
    IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨hpc, x₀, h, x, P⟩ := B.exists_isPresentation (multiplicity_pos hp)
  refine ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine Canon.forall_subsingleton_abelianized_iff.1 fun y => ?_
  suffices h0 : Subsingleton (Canon.AbelianizedFundamentalGroup M x₀) from
    ((Canon.abelianizedHomologyEquiv y).trans
      (Canon.abelianizedHomologyEquiv x₀).symm).toEquiv.subsingleton
  let φ : FundamentalGroup M x₀ →* Abelianization (FundamentalGroup M x₀) := Abelianization.of
  set H : Additive (Abelianization (FundamentalGroup M x₀)) := Additive.ofMul (φ h)
  set X : Fin 3 → Additive (Abelianization (FundamentalGroup M x₀)) := fun i =>
    Additive.ofMul (φ (x i))
  have hrel : ∀ i, (p i : ℤ) • X i + (-u i) • H = 0 := fun i => by
    have := congrArg (fun g => Additive.ofMul (φ g)) (P.relation i).2
    simp only [map_mul, map_zpow, map_one, ofMul_mul, ofMul_zpow, ofMul_one] at this
    exact this
  have hsum : X 0 + X 1 + X 2 = 0 := by
    have := congrArg (fun g => Additive.ofMul (φ g)) P.prod_eq_one
    simp only [map_mul, map_one, ofMul_mul, ofMul_one] at this
    exact this
  have hH : H = 0 := by
    have hP : ∀ i, (brieskornWeight p i : ℤ) * p i = (∏ j, p j : ℕ) := fun i => by
      exact_mod_cast brieskornWeight_mul p i
    have e : ∀ i, (u i * brieskornWeight p i) • H = ((∏ j, p j : ℕ) : ℤ) • X i := fun i => by
      rw [← hP, mul_smul (brieskornWeight p i : ℤ), mul_comm, mul_smul,
        eq_neg_of_add_eq_zero_left (hrel i), neg_smul, neg_neg]
    calc H = (∑ i, u i * brieskornWeight p i : ℤ) • H := by rw [hu, one_smul]
      _ = 0 := by
        rw [sum_smul, sum_congr rfl fun i _ => e i, ← smul_sum, Fin.sum_univ_three, hsum, smul_zero]
  have hp' : ∀ i, (p i : ℤ) • X i = 0 := fun i => by simpa [hH] using hrel i
  have hother : ∀ k j, k ≠ j → (brieskornWeight p k : ℤ) • X j = 0 := fun k j hkj => by
    obtain ⟨c, hc⟩ : p j ∣ brieskornWeight p k := by
      have : j = k + 1 ∨ j = k + 2 := by clear! x h; revert hkj; revert j k; decide
      rcases this with rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    rw [hc, Nat.cast_mul, mul_comm, mul_smul, hp', smul_zero]
  have hX : ∀ k, X k = 0 := fun k => by
    have hW : (brieskornWeight p k : ℤ) • X k = 0 := by
      have hs : ∑ j, (brieskornWeight p k : ℤ) • X j = 0 := by
        rw [← smul_sum, Fin.sum_univ_three, hsum, smul_zero]
      rwa [sum_eq_single k (fun j _ hj => hother k j hj.symm) (by simp)] at hs
    have hn := endExponent_mul hu k k
    rw [if_pos rfl] at hn
    rw [← one_zsmul (X k), show (1 : ℤ) = endExponent p u k k * p k + u k * brieskornWeight p k by
      linarith, add_zsmul, mul_smul, mul_smul, hp', hW]
    simp
  have hall : ∀ g, φ g = 1 := fun g => by
    have hle : Subgroup.closure (insert h (range x)) ≤ φ.ker :=
      (Subgroup.closure_le _).2 fun z hz =>
      hz.elim (fun e => e ▸ Additive.ofMul.injective hH) fun ⟨i, e⟩ =>
        e ▸ Additive.ofMul.injective (hX i)
    rw [P.closure_eq_top] at hle
    exact hle trivial
  refine ⟨fun c d => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.toMul
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective d.toMul
  exact Additive.toMul.injective (hg.symm.trans ((hall g).trans ((hall g').symm.trans hg')))

/-- A manifold with Seifert blocks is diffeomorphic, preserving orientations, to one presented by
the star of any three chains that expand the slopes of the blocks. -/
theorem exists_diffeomorph_isPresentedBy_of_chains [T2Space M] [CompactSpace M]
    (B : SeifertBlocks o α β a b) (cs : Fin 3 → List ℤ)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0 = β i ∧ chainMatrix (cs i) 1 0 = -α i) ∨
      (chainMatrix (cs i) 0 0 = -β i ∧ chainMatrix (cs i) 1 0 = -(-α i))) :
    ∃ (T : Canon.ClosedOrientedManifold 3) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ T.carrier) (L : SpatialFramedLink)
      (e : Fin (seifertStrands (List.ofFn cs) 0) ≃ Fin L.numComponents),
      o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ ∧
        L.IsSeifertModel (List.ofFn cs) 0 e ∧ T.IsPresentedBy L := by
  obtain ⟨T₀, ⟨ψ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    ψ.symm.isLocalDiffeomorph ψ.symm.surjective fun x y h =>
      ⟨id, ψ.symm.injective h, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        o.preservesAt_id x⟩
  obtain ⟨y, ρ, hy, L, e, hL, ϖ, hϖ⟩ := Canon.exists_isSeifertModel_pieces (List.ofFn cs) 0
  refine ⟨{ T₀ with orientation := o'.toOther }, ψ.symm, L, e, ho', hL, ?_⟩
  refine SeifertBlocks.isPresentedBy_of_placing (M := { T₀ with orientation := o'.toOther })
    (B.map ψ.symm ho') (cs := List.ofFn cs) List.length_ofFn (fun i => ?_) hy L ϖ hϖ
  rw [List.get_ofFn]
  simpa using hcol i

end Manifold3

namespace WRT

open Manifold3

/-- **The invariant of the link of a Brieskorn singularity.** For pairwise coprime `p i ≥ 2` with
`∑ 1 / p i < 1` there is a rational `c` such that, at `exp (2 π i / N)`, the link has one value
`τ`, the one with `(ζ - 1) τ` the half of the radial value at `1/N` times `exp (2 π i c / N)`. -/
theorem isHomologySphereValue_brieskorn_iff (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hhyp : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2) :
    ∃ c : ℚ, ∀ N : ℕ, 2 ≤ N →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
        IsBrieskornManifold p M o →
          ∀ τ : ℂ, IsHomologySphereValue (Complex.exp (2 * π * Complex.I / N)) M o τ ↔
            (Complex.exp (2 * π * Complex.I / N) - 1) * τ =
              1 / 2 * Complex.exp (2 * π * Complex.I * c / N) *
                brieskornRadialSum (p 0) (p 1) (p 2) N := by
  obtain ⟨u, hu⟩ := exists_sum_mul_brieskornWeight hcop
  have hp0 : ∀ i, 0 < p i := fun i => by linarith [hp i]
  have hco : ∀ i, IsCoprime (p i : ℤ) (u i) := fun i => by
    have hn := endExponent_mul hu i i
    rw [if_pos rfl] at hn
    exact ⟨endExponent p u i i, brieskornWeight p i, by linarith⟩
  choose cs hcol _ _ ht using fun i => Canon.exists_chainMatrix_col (multiplicity_pos hp0 i) (hco i)
  refine ⟨1 / 2 + starPhase cs / 4, fun N hN M _ _ _ o hM τ => ?_⟩
  have := hM.t2Space
  have := hM.compactSpace
  obtain ⟨-, F, hF, hrange, hor⟩ := id hM
  have : Nonempty M := by
    obtain ⟨α, a, b, ⟨B⟩, -⟩ := exists_seifertBlocks_of_isBrieskornManifold hM hp hcop
    exact ⟨B.torus 0 (0, 0)⟩
  obtain ⟨B⟩ := nonempty_seifertBlocks hu hp hrange hF hor
  obtain ⟨T, Φ, L, e, hΦ, hL, hTL⟩ := exists_diffeomorph_isPresentedBy_of_chains B cs fun i => by
    simpa using hcol i
  have hpcs : p = fun i => (chainMatrix (cs i) 0 0).natAbs := funext fun i => by
    rcases hcol i with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hH : starEuler (List.ofFn cs) = 1 / (∏ i, p i : ℕ) := by
    have hr : ∀ i, (chainMatrix (cs i) 1 0 : ℚ) / chainMatrix (cs i) 0 0 = u i / p i := fun i => by
      rcases hcol i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    have h0 : ∀ i, (p i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp0 i).ne'
    have hu' := congrArg (Int.cast : ℤ → ℚ) hu
    have := h0 0; have := h0 1; have := h0 2
    simp [Fin.sum_univ_three, brieskornWeight] at hu'
    simp only [starEuler, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hr, add_zero, Fin.prod_univ_three]
    push_cast
    field_simp
    linear_combination hu'
  have key : ∀ {s : ℂ}, IsHomologySphereValue (Complex.exp (2 * π * Complex.I / N)) M o s →
      (Complex.exp (2 * π * Complex.I / N) - 1) * s =
        1 / 2 * Complex.exp (2 * π * Complex.I * ((1 / 2 + starPhase cs / 4 : ℚ) : ℂ) / N) *
          brieskornRadialSum (p 0) (p 1) (p 2) N := fun hs =>
    hs.sub_one_mul_eq_brieskornValue hN hΦ hTL hL ht p hpcs hcop hH hhyp
  refine ⟨key, fun hτ => ?_⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N (by omega)
  have hfin : IsOfFinOrder (Complex.exp (2 * π * Complex.I / N)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨N, by omega, hζ.pow_eq_one⟩
  have hsphere := isIntegralHomologySphere_of_seifertBlocks hu hp0 B
  obtain ⟨J, hJ⟩ := exists_isUnifiedSurgeryValue M o hsphere
  obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hfin
  have hv := isHomologySphereValue_of_isValue hsphere (r := orderOf _)
    (by rw [← hζ.eq_orderOf]; exact hN) hprim ((hJ.isValue_iff _ hfin A hA hprim _).2 rfl)
  rw [hA] at hv
  rwa [mul_left_cancel₀ (sub_ne_zero.2 (hζ.ne_one (by omega))) ((key hv).trans hτ.symm)] at hv

end WRT
