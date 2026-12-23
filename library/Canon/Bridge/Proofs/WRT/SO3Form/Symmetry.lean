/-
The positive Hermitian form on the state space of the standard handlebody.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.BunchSymmetry
import Canon.Bridge.Proofs.WRT.SO3Form.EvenBasis
import Canon.Bridge.Proofs.WRT.SO3Form.GapSectors

/-!
# The positive form of the standard handlebody

On the basis of even colours the positive values of the probes give a positive Hermitian form.
An operator is self-adjoint for it when its entries against the probes are real and symmetric,
and so are the operators with the sectors of one bundle or of the two bundles between two holes.

## Main results

* `WRT.exists_mem_apply_eq_of_sectors`: the symmetry against the probes of the basis;
* `WRT.weightedForm_apply_eq`: symmetric entries give self-adjointness.
-/

noncomputable section

open CategoryTheory Module Finset Canon
open Canon.PlanarMatching (petalSize)
open Canon.BHMVPlanar (ColouredPath petalVector HasBunchSectors)
open Canon.Skein.Encircling (loopEigen)
open Canon.StrandShift (bundleEnd)

namespace WRT

variable {m g : ℕ}

section Gram

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- The form with given positive values on a basis. -/
def weightedForm (B : Basis ι ℂ V) (w : ι → ℝ) : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun v u => ∑ i, (w i : ℂ) * B.repr v i * starRingEnd ℂ (B.repr u i))
    (fun v v' u => by simp [mul_add, add_mul, sum_add_distrib])
    (fun c v u => by simp [mul_sum]; exact sum_congr rfl fun i _ => by ring)
    (fun v u u' => by simp [mul_add, sum_add_distrib])
    (fun c v u => by simp [mul_sum]; exact sum_congr rfl fun i _ => by ring)

variable {B : Basis ι ℂ V} {w : ι → ℝ}

/-- The form is Hermitian. -/
theorem weightedForm_conj (v u : V) :
    weightedForm B w u v = starRingEnd ℂ (weightedForm B w v u) := by
  simp [weightedForm, mul_comm, mul_assoc]

/-- The form is positive. -/
theorem weightedForm_pos (hw : ∀ i, 0 < w i) {v : V} (hv : v ≠ 0) :
    0 < (weightedForm B w v v).re := by
  obtain ⟨j, hj⟩ : ∃ j, B.repr v j ≠ 0 := by
    by_contra! h
    exact hv (B.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  simp only [weightedForm, LinearMap.mk₂'ₛₗ_apply, Complex.re_sum]
  refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩ <;>
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  · exact mul_nonneg (hw i).le (Complex.normSq_nonneg _)
  · exact mul_pos (hw j) (Complex.normSq_pos.2 hj)

/-- An operator is self-adjoint when its entries against the probes of the basis are real and
symmetric. -/
theorem weightedForm_apply_eq [DecidableEq ι] {ψ : ι → V →ₗ[ℂ] ℂ}
    (hψ : ∀ x z, ψ x (B z) = if z = x then (w x : ℂ) else 0) {T : Module.End ℂ V}
    (hT : ∀ x z, ∃ t ∈ Complex.ofRealHom.range, ψ z (T (B x)) = t ∧ ψ x (T (B z)) = t)
    (v u : V) : weightedForm B w (T v) u = weightedForm B w v (T u) := by
  have hrow : ∀ v z, weightedForm B w v (B z) = ψ z v := fun v z => by
    conv_rhs => rw [← B.sum_repr v, map_sum]
    simp [weightedForm, hψ, Finsupp.single_apply, mul_comm]
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (weightedForm B w).comp T) (g := (weightedForm B w).compl₂ T)
    (B.ext fun x => B.ext fun z => ?_) v) u
  show weightedForm B w (T (B x)) (B z) = weightedForm B w (B x) (T (B z))
  obtain ⟨_, ⟨t, rfl⟩, h1, h2⟩ := hT x z
  rw [hrow, h1, weightedForm_conj (T (B z)) (B x), hrow, h2, Complex.ofRealHom_eq_coe,
    Complex.conj_ofReal]

end Gram

section Root

variable {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
  (hδc : δ = ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ))
include hm hord hδA hδc

/-- An operator with the sectors of some bundles is symmetric against the probes of the basis,
given an integral idempotent of the bunch that is turned over to itself. -/
theorem exists_mem_apply_eq_of_sectors
    {Φ : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ] (TLCat.of δ k ⟶ TLCat.of δ n)}
    (hΦ : ∀ n k (D : PlanarMatching n k), Φ n k (TL.diagram δ D) = TL.diagram δ D.reflect)
    {f : ∀ x : EvenPath m g, TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (evenPetals x))}
    {ψ : EvenPath m g → bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ}
    {B : Basis (EvenPath m g) ℂ (bhmvStateSpace ℂ A [g])}
    (hf : ∀ x, f x ∈ TL.integralHoms Complex.ofRealHom.range δ 0 (petalSize (evenPetals x)))
    (hfix : ∀ x, ∀ t < 2 * g, (TL.stableStrands δ).sh (∑ s ∈ range t, x.1.bundles s)
      ((TL.stableStrands δ).projection (A ^ 2) (x.1.bundles t)) * TL.stableOf (f x) =
        TL.stableOf (f x))
    (hψ : ∀ x (b : Fin g → ℕ), (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ x (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b (evenPetals x) ≫ TL.petalIdem δ (evenPetals x) ≫ Φ _ _ (f x)))
    (hB : ∀ x, B x = Submodule.mkQ _ (petalVector A δ (evenPetals x) (f x)))
    {T : Module.End ℂ (bhmvStateSpace ℂ A [g])} {s s' : ℕ} (hs' : s' ≤ 2 * g)
    (hT : ∀ x : EvenPath m g, ∃ k n, ∑ t ∈ range s, x.1.bundles t = k ∧
      ∑ t ∈ range s', x.1.bundles t = k + n ∧ HasBunchSectors δ T (evenPetals x) k n ∧
      ∃ P ∈ TL.integralHoms Complex.ofRealHom.range δ n n,
        TL.stableOf (Φ n n P) = TL.stableOf P ∧
        (∀ t, s ≤ t → t < s' → (TL.stableStrands δ).sh (∑ u ∈ range t, x.1.bundles u)
          ((TL.stableStrands δ).projection (A ^ 2) (x.1.bundles t)) *
            (TL.stableStrands δ).sh k (TL.stableOf P) =
              (TL.stableStrands δ).sh k (TL.stableOf P)) ∧
        ∀ u : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (evenPetals x)),
          (∀ t < 2 * g, (TL.stableStrands δ).sh (∑ s ∈ range t, x.1.bundles s)
            ((TL.stableStrands δ).projection (A ^ 2) (x.1.bundles t)) * TL.stableOf u =
              TL.stableOf u) →
          (TL.stableStrands δ).sh k (TL.stableOf P) * TL.stableOf u = TL.stableOf u)
    (x z : EvenPath m g) :
    ∃ t ∈ Complex.ofRealHom.range, ψ z (T (B x)) = t ∧ ψ x (T (B z)) = t := by
  classical
  set R := Complex.ofRealHom.range
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (BHMVPlanar.neg_qInt_sq_two A)
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m + 1 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_lt hδA hδc h1 h2
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have hu : ∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 →
      (Polynomial.Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj => by
    rw [eval_chebyshevS_eq_ofReal hδc]
    exact Complex.ofReal_ne_zero.2 (eval_chebyshevS_two_cos_pos (by omega)).ne'
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := (hord.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  have hG : ∀ n ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδA ▸ BHMVPlanar.isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  have hspec := fun (y : EvenPath m g) j => evenPetals_spec hm y j
  have hval : ∀ y y' : EvenPath m g, ∀ u, u ≫ TL.petalIdem δ (evenPetals y) = u →
      ψ y' (Submodule.mkQ _ (petalVector A δ (evenPetals y) u)) =
        TL.closureTrace (u ≫ (if h : evenPetals y = evenPetals y' then
          (∏ j, (TL.closureTrace (TL.jonesWenzl δ (evenPetals y j)).asHom)⁻¹) •
            TL.petalIdem δ (evenPetals y) ≫ eqToHom (by rw [h])
        else 0) ≫ Φ _ _ (f y')) := fun y y' u hu' => by
    rw [hψ y' _ (fun j => ⟨(hspec y j).1, by have := (hspec y j).2; omega⟩)]
    conv_lhs => rw [← hu']
    rw [Category.assoc, show TL.petalIdem δ (evenPetals y) ≫
        TL.petalBand δ (evenPetals y) (evenPetals y') ≫ TL.petalIdem δ (evenPetals y') ≫
          Φ _ _ (f y') = (TL.petalIdem δ (evenPetals y) ≫
        TL.petalBand δ (evenPetals y) (evenPetals y') ≫ TL.petalIdem δ (evenPetals y')) ≫
          Φ _ _ (f y') by simp only [Category.assoc],
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := (hspec y j).2; omega)
        (fun j => by have := (hspec y' j).2; omega) hG]
  have hc : ∏ j, (TL.closureTrace (TL.jonesWenzl δ (evenPetals x j)).asHom)⁻¹ ∈ R :=
    prod_mem fun j _ => by
      obtain ⟨t, -, ht⟩ := exists_closureTrace_jonesWenzl_pos hδc
        (a := evenPetals x j) (by have := (hspec x j).2; omega)
      exact ⟨t⁻¹, by simp [ht]⟩
  have hsame : ∀ (c : ℂ) (a : Fin g → ℕ) (u F : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)),
      u ≫ TL.petalIdem δ a = u →
      TL.closureTrace (u ≫ (c • TL.petalIdem δ a ≫ eqToHom rfl) ≫ Φ _ _ F) =
        c * TL.closureTrace (u ≫ Φ _ _ F) := fun c a u F hu' => by
    rw [eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul,
      ← Category.assoc, hu']
  by_cases h : evenPetals x = evenPetals z
  · obtain ⟨⟨⟨b, p⟩, hp⟩, he⟩ := x
    obtain ⟨⟨⟨b', p'⟩, hp'⟩, he'⟩ := z
    obtain rfl : b = b' := funext fun j => Fin.ext (congrFun h j)
    set x : EvenPath m g := ⟨⟨(b, p), hp⟩, he⟩
    set z : EvenPath m g := ⟨⟨(b, p'), hp'⟩, he'⟩
    obtain ⟨k, n, hk, hn, hsec, P, hP, hPΦ, hPb, hPfix⟩ := hT x
    obtain ⟨t, ht, h1, h2⟩ := BHMVPlanar.exists_mem_apply_eq_of_hasBunchSectors (R := R)
      (a := evenPetals x)
      (r := 2 * m + 1) hδ0 (loop_mem_real hδc) hδq hq (fun d _ => qInt_mem_real hδA hδc)
      (loopEigen_mem_real (by omega) hord) (n₀ := 2 * m) (by omega) hΦ
      (petalVector_projection_eq_zero hm hord hδA hδ0 _) x.1.bundles_two_mul hs' hk hn hsec hP
      hPΦ hPb (f' := f z) (hf x) (hf z) (hfix x) (hfix z) (hPfix _ (hfix x))
      (hPfix (f z) (hfix z)) (ψ := ψ z) (ψ' := ψ x) hc
      (fun u hu' => by
        rw [hval x z u hu', dif_pos (show evenPetals x = evenPetals z from rfl)]
        exact hsame _ (evenPetals x) u (f z) hu')
      (fun u hu' => by
        rw [hval x x u hu', dif_pos rfl]
        exact hsame _ (evenPetals x) u (f x) hu')
    exact ⟨t, ht, by rw [hB]; exact h1, by rw [hB]; exact h2⟩
  · have hside : ∀ y y' : EvenPath m g, evenPetals y ≠ evenPetals y' →
        ψ y' (T (B y)) = 0 := fun y y' hne => by
      obtain ⟨k, n, hk, hn, hsec, P, hP, hPΦ, hPb, hPfix⟩ := hT y
      obtain ⟨t, -, h1, h2⟩ := BHMVPlanar.exists_mem_apply_eq_of_hasBunchSectors (R := R)
        (a := evenPetals y)
        (r := 2 * m + 1) hδ0 (loop_mem_real hδc) hδq hq (fun d _ => qInt_mem_real hδA hδc)
        (loopEigen_mem_real (by omega) hord) (n₀ := 2 * m) (by omega) hΦ
        (petalVector_projection_eq_zero hm hord hδA hδ0 _) y.1.bundles_two_mul hs' hk hn hsec hP
        hPΦ hPb (f' := 0) (hf y) (zero_mem _) (hfix y) (fun t _ => by simp) (hPfix _ (hfix y))
        (by simp) (ψ := ψ y') (ψ' := 0) (c := 0) (zero_mem R)
        (fun u hu' => by rw [hval y y' u hu', dif_neg hne]; simp) (fun u _ => by simp)
      rw [hB, h1, ← h2, LinearMap.zero_apply]
    exact ⟨0, zero_mem R, hside x z h, hside z x fun e => h e.symm⟩

end Root

end WRT

end
