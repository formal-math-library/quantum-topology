/-
Lemmas only: the signed degeneration count of a band pair vanishes.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.BandPairLenses
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.EvenHat
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# The signed degeneration count of a band pair

Some system makes the top of a band pair a cycle of the signed hat differential, and nothing
enters the top off the basepoint, so the signed count is zero at the top.  At points that meet
every region the matrix of signed series commutes with its diagonal square and has a non-zero
entry along every lens, so the count is zero everywhere.  The cancellation of the signs of broken
pairs off the full classes is an input here.

## Main results

* `FarFloer.Signs.Degeneration.exists_signedFull_eq_zero_of_isBandPair`
-/

open Set Function Finsupp HeegaardFloer Manifold3
open FloerAnalysis
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- An odd number of signs does not add up to zero. -/
theorem finsum_ne_zero_of_odd {T : Type*} {f : T → ℤ} (hf : ∀ t, f t = 1 ∨ f t = -1)
    (h : Odd (Nat.card T)) : ∑ᶠ t, f t ≠ 0 := by
  have : Finite T := Nat.finite_of_card_ne_zero fun h0 => by simp [h0] at h
  have := Fintype.ofFinite T
  intro h0
  have h1 := congrArg (Int.cast : ℤ → ZMod 2) h0
  rw [finsum_eq_sum_of_fintype, Int.cast_sum, Finset.sum_congr rfl fun t _ =>
    (show (f t : ZMod 2) = 1 by rcases hf t with e | e <;> rw [e] <;> decide)] at h1
  simp only [Finset.sum_const, nsmul_one, Finset.card_univ, Int.cast_zero] at h1
  rw [ZMod.natCast_eq_zero_iff_even] at h1
  exact Nat.not_even_iff_odd.2 h (Nat.card_eq_fintype_card (α := T) ▸ h1)

variable {D : PointedDiagram}

/-- At the one basepoint the signed hat count adds up the discs of exponent zero. -/
theorem finsum_discSign_exponent_zero (hk : D.k = 1) (i : Fin D.k)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : FloerAnalysis.Degeneration.SquareInputs D.lower D.upper (fun _ : Fin 1 => D.w i) J)
    (x y : D.Generator) :
    ∑ᶠ t : {t : FloerAnalysis.Degeneration.Disc D.lower D.upper J x y //
        FloerAnalysis.Degeneration.exponent D.lower D.upper (fun _ : Fin 1 => D.w i) t.1.1 = 0},
      discSign o J t.1 = o.signedCount J x y (Based.IsHatClass (toBasedDiagram D) x y) := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  -- a class with a disc has exponent zero exactly when it avoids the basepoint
  have hfree : ∀ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      (FloerAnalysis.Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      (FloerAnalysis.Degeneration.exponent D.lower D.upper (fun _ : Fin 1 => D.w i) φ = 0 ↔
        ∀ j n, IsClassMultiplicity a b (D.w j) φ n ↔ n = 0) := by
    intro φ hne
    obtain ⟨n, hn, hu⟩ := FloerAnalysis.Degeneration.existsUnique_mult φ (h.off 0)
    have hn0 := h.nonneg x y φ hne 0 n hn
    have he := FloerAnalysis.Degeneration.exponent_apply (i := (0 : Fin 1)) h.off hn
    constructor
    · intro h0 j m
      obtain rfl := Subsingleton.elim j i
      rw [h0, Finsupp.zero_apply] at he
      obtain rfl : n = 0 := by omega
      exact ⟨hu m, fun hm => hm ▸ hn⟩
    · intro hw
      obtain rfl : n = 0 := (hw i n).1 hn
      exact Finsupp.ext fun j => by rw [Subsingleton.elim j 0, he]; rfl
  let T := {t : FloerAnalysis.Degeneration.Disc D.lower D.upper J x y //
    FloerAnalysis.Degeneration.exponent D.lower D.upper (fun _ : Fin 1 => D.w i) t.1.1 = 0}
  have : Finite T := h.finite x y 0
  have := Fintype.ofFinite T
  unfold CoherentOrientation.signedCount
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (g := fun t : T => t.1.1.1)
    fun t ht => Finset.mem_image_of_mem (fun t : T => t.1.1.1) ht]
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun t : T => t.1.1.1) ?_).symm
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    have hhat : Based.IsHatClass (toBasedDiagram D) x y t.1.1.1 :=
      ⟨fun μ => ⟨fun hμ => (TR.existsUnique_isMaslovIndex t.1.1.1).unique hμ t.1.1.2,
        fun hμ => hμ ▸ t.1.1.2⟩, (hfree _ ⟨_, t.1.2.2⟩).1 t.2⟩
    rw [if_pos hhat, ← finsum_set_coe_eq_finsum_mem, Finset.sum_subtype (p := fun s : T =>
      s.1.1.1 = t.1.1.1) _ (fun s => by simp), ← finsum_eq_sum_of_fintype]
    exact finsum_eq_of_bijective
      (fun s => ⟨s.1.1.2.1, by
        obtain ⟨⟨⟨⟨ψ, hψ⟩, O⟩, hs⟩, e⟩ := s
        obtain rfl : ψ = t.1.1.1 := e
        exact O.2⟩)
      ⟨by
        rintro ⟨⟨⟨⟨ψ, hψ⟩, O⟩, hs⟩, e⟩ ⟨⟨⟨⟨ψ', hψ'⟩, O'⟩, hs'⟩, e'⟩ he
        obtain rfl : ψ = t.1.1.1 := e
        obtain rfl : ψ' = t.1.1.1 := e'
        obtain rfl : O = O' := Subtype.ext (congrArg Subtype.val he :)
        rfl,
      fun O => ⟨⟨⟨⟨t.1.1, O⟩, t.2⟩, rfl⟩, rfl⟩⟩
      (by rintro ⟨⟨⟨⟨ψ, hψ⟩, O⟩, hs⟩, e⟩; obtain rfl : ψ = t.1.1.1 := e; rfl)
  · intro φ hφ
    obtain ⟨hP, hne⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
    exact Finset.mem_image.2 ⟨⟨⟨⟨φ, (hP.1 1).2 rfl⟩, ⟨O, hO⟩⟩, (hfree φ ⟨O, hO⟩).2 hP.2⟩,
      Finset.mem_univ _, rfl⟩

/-- **The signed count of a band pair vanishes** for some system at some regular path, where the
signs of the broken pairs off the full classes cancel. -/
theorem exists_signedFull_eq_zero_of_isBandPair [Fact (1 ≤ (3 : ℝ≥0∞))]
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : FloerAnalysis.Isotopy.IsBandPair D G) (hk : D.k = 1)
    (A : AnalyticData D)
    (hpairs : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper))),
      A.IsPath J → D.IsMinusRegular 3 J → HasSignedPairs D.lower D.upper o J) :
    ∃ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper))),
      A.IsPath J ∧ D.IsMinusRegular 3 J ∧ ∀ x, signedFull D.lower D.upper o J x = 0 := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite (FloerAnalysis.Degeneration.Gen D.lower D.upper)
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  have hnice := R.isNiceDiagram
  let i₀ : Fin D.k := ⟨0, by omega⟩
  set θ := R.generator fun _ => true with hθ
  obtain ⟨o, ho⟩ := Based.Isotopy.IsBandPair.exists_system_cycle (D := toBasedDiagram D)
    (G := G) ⟨h.bands, h.positive, h.lower, h.upper⟩ (toBasedData A) ⟨θ, mem_univ _⟩
    (congrArg SymmetricProductSpace.mk (funext fun k =>
      (hR (k, true)).1.trans (by simp [FloerAnalysis.Isotopy.cornerAngle])))
  have hand : ∀ {P Q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) → Prop}, A.HoldsForGenericPath P →
      A.HoldsForGenericPath Q → A.HoldsForGenericPath fun J => P J ∧ Q J := fun {P Q} hP hQ => by
    obtain ⟨U, hU, hd, hUP⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
      (ι := Bool) (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩
  obtain ⟨J, -, hJ, ⟨⟨-, hreg⟩, hsign, hcount⟩, hcyc⟩ := ho _
    (hand (D.holdsForGenericPath_isMinusRegular hk A)
      (hand (holdsForGenericPath_diskSign_eq_one_or A)
        (counts_in_nice_diagrams_polygonDomain D A hnice))) univ Filter.univ_mem
  refine ⟨J, o, hJ, hreg, fun x => ?_⟩
  have hsq : ∀ {l : ℕ} {w : Fin l → D.Surface},
      FloerAnalysis.Degeneration.SquareInputs D.lower D.upper w J →
      signedMatrix D.lower D.upper o J w * signedMatrix D.lower D.upper o J w =
        Matrix.diagonal fun x => MvPowerSeries.monomial (FloerAnalysis.Degeneration.ones l)
          (signedFull D.lower D.upper o J x) := fun hS =>
    signedMatrix_mul_self D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hS
      (hpairs J o hJ hreg)
  have hnn : ∀ {x y : D.Generator} {φ : FloerAnalysis.Degeneration.Cls D.lower D.upper x y},
      (FloerAnalysis.Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → 0 ≤ n := by
    rintro x y φ ⟨-, u, hu, rfl⟩ q hq n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hq hn
  -- zero at the top
  have htop : signedFull D.lower D.upper o J θ = 0 := by
    have hS := R.squareInputs hk i₀ A hJ hreg
    have key := congrArg (MvPowerSeries.coeff (FloerAnalysis.Degeneration.ones 1))
      (congrFun₂ (hsq hS) θ θ)
    rw [Matrix.diagonal_apply_eq, MvPowerSeries.coeff_monomial, if_pos rfl, Matrix.mul_apply,
      map_sum] at key
    rw [← key]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp0 : p.1 = 0 ∨ p.2 = 0 := by
      have h1 := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) 0
      simp only [Finsupp.add_apply, FloerAnalysis.Degeneration.ones,
        Finsupp.coe_equivFunOnFinite_symm] at h1
      rcases Nat.eq_zero_or_pos (p.1 0) with h0 | h0
      · exact .inl (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
      · exact .inr (Finsupp.ext fun i => by
          rw [Subsingleton.elim i 0]
          show p.2 0 = 0
          omega)
    rcases hp0 with hp0 | hp0 <;> rw [hp0] <;> simp only [signedMatrix, Matrix.of_apply,
      coeff_signedSeries]
    · have h0 := DFunLike.congr_fun hcyc ⟨y, mem_univ y⟩
      rw [Based.hatSigned_single_apply, Finsupp.zero_apply] at h0
      exact mul_eq_zero_of_left
        ((finsum_discSign_exponent_zero hk i₀ o hS θ y).trans h0) _
    · refine mul_eq_zero_of_right _ ((finsum_discSign_exponent_zero hk i₀ o hS y θ).trans
        (finsum_eq_zero_of_forall_eq_zero fun φ => ?_))
      split_ifs with hφ
      · refine finsum_mem_eq_zero_of_forall_eq_zero fun O hO => ?_
        obtain ⟨f, hf⟩ := exists_isDomain φ
        obtain ⟨q, hq, hneg⟩ := not_nonneg_into_top R hf ((hφ.1 1).2 rfl) hφ.2
        exact absurd (hnn ⟨O, hO⟩ q hq _ ((hf q hq _).2 rfl)) (not_le.2 hneg)
      · rfl
  -- one value along the lenses
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hS := A.squareInputs (p := 3) (by norm_num) ENNReal.ofNat_ne_top hJ hreg hk hw
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective x
  refine (eq_top_of_edges (c := fun b => signedFull D.lower D.upper o J (R.generator b))
    (fun b i hb => ?_) b).trans htop
  obtain ⟨k, hodd⟩ := exists_odd_lens_discs h hR
    (fun x y φ hfree hμ f hf hpos => ((hcount x y φ hfree hμ).1 f hf
      (Cells.isEmptyPolygon_of_index_one hnice hf hpos ((hf.isWFree_iff D.w_notMem).1 hfree)
        (D.maslovIndex_eq_measures _ _ hμ hf))).2)
    (hw ▸ A.meetsEveryRegion) hS hnn hb
  have hne : signedMatrix D.lower D.upper o J w (R.generator b)
      (R.generator (update b i false)) ≠ 0 := fun h0 =>
    finsum_ne_zero_of_odd (fun t => hsign o _ _ _ t.1.1.2 _ t.1.2.2) hodd
      ((coeff_signedSeries (fun t : FloerAnalysis.Degeneration.Disc D.lower D.upper J
          (R.generator b) (R.generator (update b i false)) =>
          FloerAnalysis.Degeneration.exponent D.lower D.upper w t.1.1) (discSign o J) k).symm.trans
        (by rw [signedMatrix, Matrix.of_apply] at h0; rw [h0, map_zero]))
  have hinj : Injective fun r : ℤ => MvPowerSeries.monomial
      (FloerAnalysis.Degeneration.ones l) r := fun r r' hr => by
    simpa using congrArg (MvPowerSeries.coeff (FloerAnalysis.Degeneration.ones l)) hr
  exact hinj (FloerAnalysis.Degeneration.eq_of_intertwine (hsq hS) (hsq hS) rfl hne)

end FarFloer.Signs.Degeneration

end
