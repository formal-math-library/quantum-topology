/-
The cohomology of weighted coordinates with a splitting.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SplitFinite
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Exact

/-!
# The cohomology of weighted coordinates with a splitting

Let `H` be a set of coordinates, and let the characteristic variety of a module be so small that on
it the symbols of the operators in `H` depend on the others, and the symbols of all partners vanish
where those of the operators and of the partners in `H` do. Then the Koszul complex of the operators
has cohomology only in the degree `-|H|`.

## Main result

* `WeightedCoordinates.exactAt_koszulComplex_iff`
-/

noncomputable section


namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [IsNoetherianRing A] [Algebra ℚ A] [CommRing R]
  [IsNoetherianRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {W : Φ.WeightedCoordinates A} {M : Type*} [AddCommGroup M] [Module D M] [Module A M]
  [IsScalarTower A D M] [Module ℚ M] {H : Finset (Fin n)}

section Exact

variable {Z : Set (PrimeSpectrum (MvPolynomial (Fin n) R))}
  {e : Fin n → Fin n → MvPolynomial (Fin n) R}
  (he : ∀ i ∈ H, ∀ j ∈ H, W.drop j ≤ W.drop i → e i j ∈ Ideal.span (Set.range W.symbol))
  (hη : ∀ P ∈ Z, ∀ i ∈ H, W.symbol i + ∑ j, W.symbol j * e i j ∈ P.asIdeal)
  (hθ : ∀ P ∈ Z, (∀ i, W.symbol i ∈ P.asIdeal) → (∀ i ∈ H, W.partnerSymbol i ∈ P.asIdeal) →
    ∀ i, W.partnerSymbol i ∈ P.asIdeal)
  (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) (hM : Φ.characteristicPrimes M ⊆ Z)
include he hη hθ hE hM

/-- The Koszul complex of a finitely generated module is exact away from one degree, and has a
finitely generated cohomology there. -/
theorem isExactAt_iff_of_finite [Module.Finite D M] :
    (∀ p, Koszul.IsExactAt (W.toEnd M) Finset.univ p ↔
      p ≠ Hᶜ.card ∨ ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal) ∧
        Koszul.IsFiniteAt (fun (r : A) x => r • x) (W.toEnd M) Finset.univ Hᶜ.card := by
  obtain ⟨G, π, hG, h⟩ := W.exists_isWeightProjection hE
  obtain ⟨σ, hσ⟩ := h.exists_symbolMap
  obtain ⟨q, hq⟩ := h.exists_lower_mem_range hG
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have hq' (m : ℤ) (hm : m ≤ q) (z : Finset (Fin n) → G.Gr) (hz : Koszul.smulDeriv W.lead z = 0) :
      h.lower m z ∈ LinearMap.range (Koszul.smulDeriv (G := G.Gr) W.lead) := by
    obtain ⟨y, hy⟩ := hq z hz
    refine ⟨h.lower m y, ?_⟩
    rw [← h.lower_smulDeriv, hy]
    refine funext fun t => (h.gr_inter _ _ _).trans ?_
    rw [Set.inter_eq_left.2 (Set.Iic_subset_Iic.2 (add_le_add_left hm _))]
    rfl
  have hZ (P : Ideal (MvPolynomial (Fin n) R)) (hP : P.IsPrime)
      (hGP : Module.annihilator _ G.Gr ≤ P) : (⟨P, hP⟩ : PrimeSpectrum _) ∈ Z :=
    hM (hG.characteristicPrimes_eq ▸ hGP)
  obtain ⟨h1, h2, h4⟩ := (h.isSymbol hσ).isExactAt (W.commute_toEnd M)
    (w := fun i => Algebra.lsmul A A M (W.partner i))
    (fun i j => (W.commute_partner i j).map (Algebra.lsmul A A M)) (fun i j a => by
      change W.operator i • W.partner j • a = W.partner j • W.operator i • a + _
      rw [← mul_smul, W.operator_mul_partner, add_smul, mul_smul, ite_smul, one_smul, zero_smul])
    (h.isPartner hσ) (Ideal.exists_span_pow_le e he fun i hi => by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      exact fun P hP => hη _ (hZ P hP.2 hP.1) i hi)
    (h.finite_adjoin hG fun i => by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hP, hP'⟩
      refine hθ _ (hZ P hP' (le_sup_right.trans hP)) (fun j => hP (Ideal.mem_sup_left
        (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)))) (fun j hj => ?_) i
      have h1 := hP (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩)))
      rw [signedPartnerSymbol] at h1
      split_ifs at h1
      · exact h1
      · exact neg_mem_iff.1 h1)
    ⟨q, fun m hm => h.exists_deriv_eq_of_shift (hq' m hm)⟩
  rw [← symbolSpan_eq_top_iff hG]
  refine ⟨fun p => ⟨fun h3 => or_iff_not_imp_left.2 fun hp => h2 (not_not.1 hp ▸ h3), fun h3 => ?_⟩,
    h4⟩
  obtain h3 | h3 := h3
  · exact h1 p h3
  · intro a _ h0
    obtain ⟨c, hc⟩ := (h.isSymbol hσ).exists_deriv_eq_of_smul_top_eq (W.commute_toEnd M) h3
      (fun a ha h0 => (h.exists_deriv_eq_of_shift hq a ha h0).imp fun _ hc => hc.2)
      (funext fun t => h0 t (Finset.subset_univ t))
    exact ⟨c, fun t _ => congrFun hc t⟩

theorem isExactAt {p : ℕ} (hp : p ≠ Hᶜ.card ∨
      ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal) :
    Koszul.IsExactAt (W.toEnd M) Finset.univ p := by
  intro a ha h0
  let N := Submodule.span D (Set.range a)
  have : Module.Finite D N := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range a))
  let _ : Module ℚ N := Module.compHom N ((algebraMap A D).comp (algebraMap ℚ A))
  have h1 := characteristicPrimes_subset_of_injective (Φ := Φ) N.subtype N.injective_subtype
  obtain ⟨c, hc⟩ := ((isExactAt_iff_of_finite he hη hθ (iSup_eigenspace_submodule N hE)
    (h1.trans hM)).1 p).2 (hp.imp_right fun h P hP => h P (h1 hP))
      (fun t => ⟨a t, Submodule.subset_span ⟨t, rfl⟩⟩) (fun t ht h => Subtype.ext (ha t ht h))
      fun t ht => Subtype.ext ((congrFun (deriv_comp N.subtype _) t).symm.trans (h0 t ht))
  exact ⟨fun t => c t, fun t ht =>
    (congrFun (deriv_comp N.subtype c) t).trans (congrArg Subtype.val (hc t ht))⟩

theorem isExactAt_iff (p : ℕ) : Koszul.IsExactAt (W.toEnd M) Finset.univ p ↔
    p ≠ Hᶜ.card ∨ ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hp => ?_, isExactAt he hη hθ hE hM⟩
  rintro P ⟨N, G, hG, hP⟩
  have := hG.finite
  let _ : Module ℚ N := Module.compHom N ((algebraMap A D).comp (algebraMap ℚ A))
  let _ : Module ℚ (M ⧸ N) := Module.compHom (M ⧸ N) ((algebraMap A D).comp (algebraMap ℚ A))
  have h1 := characteristicPrimes_subset_of_injective (Φ := Φ) N.subtype N.injective_subtype
  have h2 := characteristicPrimes_subset_of_surjective (Φ := Φ) N.mkQ N.mkQ_surjective
  refine (((isExactAt_iff_of_finite he hη hθ (iSup_eigenspace_submodule N hE) (h1.trans hM)).1 p).1
    fun a ha h0 => ?_).resolve_left hp P (hG.characteristicPrimes_eq ▸ hP)
  obtain ⟨b, hb⟩ := h (fun t => a t) (fun t ht h => congrArg Subtype.val (ha t ht h)) fun t ht =>
    (congrFun (deriv_comp N.subtype a) t).trans (congrArg Subtype.val (h0 t ht))
  have hb (t : Finset (Fin n)) : Koszul.deriv (W.toEnd M) b t = a t := hb t (Finset.subset_univ t)
  obtain ⟨b', hb', hbb⟩ := Koszul.exists_deriv_eq_of_card (f := W.toEnd M) (b := b) (p := p - 1)
    fun t ht => by
      rw [hb, ha t (Finset.subset_univ t) (by simpa using ht)]
      rfl
  obtain ⟨c, hc⟩ : ∃ c, Koszul.deriv (W.toEnd (M ⧸ N)) c = fun t => N.mkQ (b' t) := by
    rcases p with _ | p
    · refine ⟨0, (map_zero _).trans (funext fun t => ?_)⟩
      rw [hb' t (by simp), map_zero]
      rfl
    · obtain ⟨c, hc⟩ := isExactAt he hη hθ (iSup_eigenspace_quotient N hE) (h2.trans hM)
        (p := p) (.inl (by omega)) (fun t => N.mkQ (b' t))
        (fun t _ ht => by rw [hb' t (by simpa using ht), map_zero]) fun t _ => by
          refine (congrFun (deriv_comp N.mkQ b') t).trans ?_
          rw [hbb, hb]
          exact (Submodule.Quotient.mk_eq_zero N).2 (a t).2
      exact ⟨c, funext fun t => hc t (Finset.subset_univ t)⟩
  choose c' hc' using fun t => N.mkQ_surjective (c t)
  obtain rfl : (fun t => N.mkQ (c' t)) = c := funext hc'
  rw [deriv_comp] at hc
  have h3 (t : Finset (Fin n)) : b' t - Koszul.deriv (W.toEnd M) c' t ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (congrFun hc t).symm
  refine ⟨fun t => ⟨_, h3 t⟩, fun t _ => Subtype.ext ?_⟩
  refine (congrFun (deriv_comp N.subtype _) t).symm.trans ?_
  change Koszul.deriv (W.toEnd M) (b' - Koszul.deriv (W.toEnd M) c') t = a t
  rw [map_sub, Koszul.deriv_deriv (W.commute_toEnd M), sub_zero, hbb, hb]

end Exact

/-- **The Koszul complex of weighted coordinates with a splitting** is exact away from one degree,
and exact in this degree if and only if the symbols of the operators have no common zeros on the
characteristic variety. -/
theorem exactAt_koszulComplex_iff (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (e : Fin n → Fin n → MvPolynomial (Fin n) R)
    (he : ∀ i ∈ H, ∀ j ∈ H, W.drop j ≤ W.drop i → e i j ∈ Ideal.span (Set.range W.symbol))
    (hη : ∀ P ∈ Φ.characteristicPrimes M, ∀ i ∈ H,
      W.symbol i + ∑ j, W.symbol j * e i j ∈ P.asIdeal)
    (hθ : ∀ P ∈ Φ.characteristicPrimes M, (∀ i, W.symbol i ∈ P.asIdeal) →
      (∀ i ∈ H, W.partnerSymbol i ∈ P.asIdeal) → ∀ i, W.partnerSymbol i ∈ P.asIdeal) (m : ℤ) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).ExactAt m ↔
        m ≠ -H.card ∨ ∀ P ∈ Φ.characteristicPrimes M, ∃ i, W.symbol i ∉ P.asIdeal := by
  have hH : H.card + Hᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [Koszul.exactAt_koszulComplex_iff]
  obtain hm | hm := lt_or_ge (m + n) 0
  · refine iff_of_true (fun c hc _ => ⟨0, (map_zero _).trans (funext fun t => ?_)⟩)
      (.inl (by omega))
    exact (hc t (by omega)).symm
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hm
    have h1 : m ≠ -H.card ↔ p ≠ Hᶜ.card := by omega
    rw [h1, ← isExactAt_iff he hη hθ hE subset_rfl p]
    refine ⟨fun h a ha h0 => ?_, fun h c hc h0 => ?_⟩
    · obtain ⟨b, hb⟩ := h a (fun t ht => ha t (Finset.subset_univ t) (by omega))
        (funext fun t => h0 t (Finset.subset_univ t))
      exact ⟨b, fun t _ => congrFun hb t⟩
    · obtain ⟨b, hb⟩ := h c (fun t _ ht => hc t (by omega)) fun t _ => congrFun h0 t
      exact ⟨b, funext fun t => hb t (Finset.subset_univ t)⟩

end DifferentialFrame.WeightedCoordinates

end
