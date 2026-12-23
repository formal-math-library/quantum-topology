import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualCharacters
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.LinearConstituents
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.RootsOfUnity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The characters of the finite multiplicative group

For the multiplicative group over an algebraic closure of the field with `p` elements and the Frobenius
endomorphism `x ↦ x^q` every Lusztig series consists of one linear character, the Jordan decomposition
exists, and so do its data for each element of order prime to `ℓ`.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.GmFrobenius

/-- The Deligne–Lusztig datum of the multiplicative group over an algebraic closure of the field with
`p` elements exists, with the complex numbers as coefficients. -/
theorem exists_datum (k : Type) [Field k] [IsAlgClosed k] (p f : ℕ) [Fact p.Prime] [CharP k p]
    (hf : 1 ≤ f) (hk : ∀ a : k, a ≠ 0 → IsOfFinOrder a) :
    ∃ D : DeligneLusztigDatum (withFrobenius k p f hf) (withFrobenius k p f hf) ℂ,
      D.dualTori = dualTori k p f := by
  obtain ⟨root, emb, hroot, hemb⟩ := RootsOfUnity.exists_root_embedding (k := k) p hk
  exact ⟨⟨dualTori k p f, root, by rwa [ringChar.eq k p], emb, fun a _ => hemb a⟩, rfl⟩

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [hp : Fact p.Prime] [CharP k p] {hf : 1 ≤ f}
  {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  (D : DeligneLusztigDatum (withFrobenius k p f hf) (withFrobenius k p f hf) K)

theorem isPrimitiveRoot_root :
    IsPrimitiveRoot (D.root (.ofAdd ((p ^ f - 1 : ℕ) : ℚ)⁻¹)) (p ^ f - 1) := by
  have hq : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.out.one_lt
  have h0 : ((p ^ f - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ f - 1 ≠ 0)
  have hroot := D.root_eq_one_iff
  rw [ringChar.eq k p] at hroot
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ h0, hroot]
    exact ⟨0, 1, by norm_num⟩
  · rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, hroot] at hl
    obtain ⟨n, m, h⟩ := hl
    rw [← div_eq_mul_inv, mul_div_assoc', div_eq_iff h0] at h
    have h1 : ((p ^ f - 1 : ℕ) : ℤ) ∣ ((p ^ n * l : ℕ) : ℤ) := ⟨m, by
      rw [mul_comm ((p ^ f - 1 : ℕ) : ℤ)]
      exact_mod_cast h⟩
    refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right n ?_) (Int.natCast_dvd_natCast.1 h1)
    refine ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h2 => hp.out.one_lt.ne' ?_).symm
    have h3 := Nat.dvd_sub (dvd_pow_self p (by omega : f ≠ 0)) h2
    rwa [Nat.sub_sub_self (by omega), Nat.dvd_one] at h3

/-- Every element of the finite group corresponds to a character of it. -/
theorem exists_isDualAt {s : Points k (AddMonoidAlgebra k ℤ) k}
    (hs : pointsEnd (frobenius k p f) k s = s) :
    ∃ θ : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _) →* Kˣ,
      ∀ M : Subgroup (Points k (AddMonoidAlgebra k ℤ) k),
        D.IsDualAt (dualTori k p f) (M := M) (θ.comp (Subgroup.subtype _)) s := by
  have hq : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.out.one_lt
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  have h0 : ((p ^ f - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ f - 1 ≠ 0)
  obtain ⟨n, -, hn⟩ := (isPrimitiveRoot_root D).eq_pow_of_pow_eq_one
    (congrArg Units.val (coord_pow_eq_one hs))
  refine ⟨((Units.map (D.embedding : k →* K)).comp ((coord k).comp (Subgroup.subtype _))) ^ n,
    fun M => ⟨(n : ℤ), AddMonoidHom.mulRight ((n : ℚ) / (p ^ f - 1 : ℕ)) |>.comp
      (Int.castAddHom ℚ), fun y => ?_, fun g t hg => ?_, ?_⟩⟩
  · change (((((p ^ f : ℕ) : ℤ) * y : ℤ) : ℚ)) * (n / (p ^ f - 1 : ℕ)) - (y : ℚ) * (n / (p ^ f - 1 : ℕ)) =
      (((n : ℤ) * y : ℤ) : ℚ)
    rw [← sub_mul, mul_div_assoc', div_eq_iff h0]
    push_cast [Nat.cast_sub hq.le]
    ring
  · have h1 : (coord k g.1.1 : k) = t (.ofAdd 1) :=
      (congrArg (fun x => (coord k x : k)) hg.symm).trans (coord_point t)
    change D.embedding (coord k g.1.1) ^ n = _
    rw [h1, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  · refine coord_injective (Units.ext (hn.symm.trans ((coord_point (p := p) (f := f) _).trans ?_).symm))
    change D.root (.ofAdd (((1 : ℤ) : ℚ) * (n / (p ^ f - 1 : ℕ)))) = _
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Int.cast_one, one_mul, div_eq_mul_inv]

/-- Only the element `1` corresponds to the trivial character of the finite group. -/
theorem eq_one_of_isDualAt {s : Points k (AddMonoidAlgebra k ℤ) k}
    {θ : (⊤ : Subgroup (Points k (AddMonoidAlgebra k ℤ) k)).subgroupOf
      ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)) →* Kˣ}
    (h : D.IsDualAt (dualTori k p f) θ s) (hθ : θ = 1) : s = 1 := by
  have hq : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.out.one_lt
  have h0 : ((p ^ f - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ f - 1 ≠ 0)
  have hζ := isPrimitiveRoot_root D
  obtain ⟨x, v, hv, hx, rfl⟩ := h
  subst hθ
  obtain ⟨g, hg⟩ := coord_surjective (hζ.isUnit (by omega)).unit
  have hg' : coord k g ^ (p ^ f - 1) = 1 := by
    rw [hg]
    exact Units.ext hζ.pow_eq_one
  have hF : pointsEnd (frobenius k p f) k g = g := coord_injective (by
    rw [coord_pointsEnd, ← pow_sub_one_mul (by omega), hg', one_mul])
  have h1 := hx ⟨⟨g, hF⟩, trivial⟩ ((Units.coeHom k).comp (zpowersHom kˣ (coord k g)))
    (coord_injective (Units.ext ((coord_point _).trans (by simp))))
  have h2 : (((coord k g) ^ x : kˣ) : k) = 1 := by
    refine D.eq_one_of_embedding _ (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ f - 1, by omega, ?_⟩) h1.symm
    change (((coord k g) ^ x : kˣ) : k) ^ (p ^ f - 1) = 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast, hg', one_zpow,
      Units.val_one]
  rw [hg, Units.val_zpow_eq_zpow_val] at h2
  obtain ⟨m, rfl⟩ := (hζ.zpow_eq_one_iff_dvd x).1 h2
  have h3 : v 1 = m := by
    have h4 : v (((p ^ f : ℕ) : ℤ) * 1) - v 1 = ((((p ^ f - 1 : ℕ) : ℤ) * m * 1 : ℤ) : ℚ) := hv 1
    have h5 : v (((p ^ f : ℕ) : ℤ) * 1) = ((p ^ f : ℕ) : ℚ) * v 1 := by
      rw [← smul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    refine mul_left_cancel₀ h0 ?_
    rw [h5] at h4
    push_cast [Nat.cast_sub hq.le] at h4 ⊢
    linear_combination h4
  refine coord_injective (Units.ext ((coord_point (p := p) (f := f) _).trans ?_))
  change D.root (.ofAdd (v 1)) = _
  rw [h3, (D.root_eq_one_iff m).2 ⟨0, m, by rw [pow_zero, one_mul]⟩, map_one, Units.val_one]

theorem isDualAt_of_isConj {P : DualTori (frobenius k p f) (frobenius k p f) Empty ℤ ℤ}
    (hP : (dualTori k p f).IsConj P ⊤ ⊤) {M : Subgroup (Points k (AddMonoidAlgebra k ℤ) k)}
    {θ : M.subgroupOf ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)) →* Kˣ}
    {s : Points k (AddMonoidAlgebra k ℤ) k} (h : D.IsDualAt P θ s) :
    D.IsDualAt (dualTori k p f) θ s := by
  obtain ⟨h0, ⟨g, -, hg⟩, ⟨g', -, hg'⟩⟩ := hP
  have hc (a b : Points k (AddMonoidAlgebra k ℤ) k) : a * b * a⁻¹ = b := by
    rw [points_mul_comm a, mul_inv_cancel_right]
  exact h.congr h0.symm (fun t => ((hg t).trans (hc _ _)).symm) fun t => ((hg' t).trans (hc _ _)).symm

variable [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))]

theorem induction_eq_of_isDual (hD : D.dualTori = dualTori k p f)
    {T T' : FrobeniusTorus (frobenius k p f)} {η : T.fixed →* Kˣ}
    {s : Points k (AddMonoidAlgebra k ℤ) k} (h : D.IsDual T η T' s)
    {θ : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _) →* Kˣ}
    (hθ : ∀ M : Subgroup (Points k (AddMonoidAlgebra k ℤ) k),
      D.IsDualAt (dualTori k p f) (M := M) (θ.comp (Subgroup.subtype _)) s) :
    T.induction K (fun g => (η g : K)) = fun g => (θ g : K) := by
  obtain ⟨P, hP, -, -, hη⟩ := h
  funext g
  rw [T.induction_apply]
  obtain ⟨r, hr⟩ := exists_point_eq p f g.1
  exact congrArg Units.val
    ((isDualAt_of_isConj D (hD ▸ hP) hη).apply_eq (hθ T.torus) (g := ⟨g, _⟩) hr)

omit [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))] in
theorem isDual_torus (hD : D.dualTori = dualTori k p f)
    {θ : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _) →* Kˣ}
    {s : Points k (AddMonoidAlgebra k ℤ) k}
    (hθ : ∀ M : Subgroup (Points k (AddMonoidAlgebra k ℤ) k),
      D.IsDualAt (dualTori k p f) (M := M) (θ.comp (Subgroup.subtype _)) s) :
    D.IsDual (torus k p f) (θ.comp (Subgroup.subtype _)) (torus k p f) s := by
  have hr : Set.range (dualTori k p f).point = (torus k p f).torus :=
    Set.eq_of_subset_of_subset (fun g _ => (torus k p f).mem_torus g) fun g _ => exists_point_eq _ _ g
  refine ⟨dualTori k p f, ?_, hr, hr, hθ _⟩
  rw [hD]
  exact ⟨rfl, ⟨1, trivial, fun t => by simp⟩, ⟨1, trivial, fun t => by simp⟩⟩

/-- Every Lusztig series of the multiplicative group consists of one linear character. -/
theorem exists_lusztigSeries_eq (hD : D.dualTori = dualTori k p f)
    (s : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)) :
    ∃ θ : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _) →* Kˣ,
      (∀ M : Subgroup (Points k (AddMonoidAlgebra k ℤ) k),
        D.IsDualAt (dualTori k p f) (M := M) (θ.comp (Subgroup.subtype _)) s) ∧
      D.lusztigSeries (ConjClasses.mk s) = {fun g => (θ g : K)} := by
  obtain ⟨θ, hθ⟩ := exists_isDualAt D s.2
  have h1 := irreducibleConstituents_linear θ
  refine ⟨θ, hθ, ?_⟩
  ext χ
  constructor
  · rintro ⟨T, η, T', t, h, ht, hχ⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 ht)
    obtain rfl : t = s := by
      refine Subtype.ext ?_
      have h := congrArg Subtype.val hc
      change c.1 * t.1 * c.1⁻¹ = s.1 at h
      rwa [points_mul_comm c.1, mul_inv_cancel_right] at h
    rwa [induction_eq_of_isDual D hD h hθ, h1] at hχ
  · rintro rfl
    refine ⟨torus k p f, θ.comp (Subgroup.subtype _), torus k p f, s, isDual_torus D hD hθ, rfl, ?_⟩
    rw [induction_eq_of_isDual D hD (isDual_torus D hD hθ) hθ, h1]
    rfl

/-- The series of different elements of the multiplicative group are disjoint. -/
theorem disjoint_lusztigSeries (hD : D.dualTori = dualTori k p f)
    {s t : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)} (hst : s ≠ t) :
    Disjoint (D.lusztigSeries (ConjClasses.mk s)) (D.lusztigSeries (ConjClasses.mk t)) := by
  obtain ⟨θ, hθ, hs⟩ := exists_lusztigSeries_eq D hD s
  obtain ⟨η, hη, ht⟩ := exists_lusztigSeries_eq D hD t
  rw [hs, ht, Set.disjoint_singleton]
  intro h
  obtain rfl : θ = η := MonoidHom.ext fun g => Units.ext (congrFun h g)
  exact hst (Subtype.ext (mul_inv_eq_one.1
    (eq_one_of_isDualAt D ((hθ ⊤).mul (hη ⊤).inv) (MonoidHom.ext fun _ => mul_inv_cancel _))))

omit [IsAlgClosed K] in
theorem inner_linear {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* Kˣ) :
    MonoidAlgebra.classFunctionInner (fun g => (θ g : K)) (fun g => (θ g : K)) = 1 := by
  have h (g : Γ) : (θ g : K) * (θ g⁻¹ : K) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  simp only [MonoidAlgebra.classFunctionInner, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The multiplicative group has exactly one Jordan decomposition. -/
theorem nonempty_unique_jordanDecomposition (hD : D.dualTori = dualTori k p f)
    (s : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))
    [Finite (((pointsEnd (frobenius k p f) k).centralizerRestrict s).eqLocus (MonoidHom.id _))] :
    Nonempty (Unique (D.JordanDecomposition s)) := by
  obtain ⟨θ, hθ, hs⟩ := exists_lusztigSeries_eq D hD s
  have h1 (T : FrobeniusTorus (frobenius k p f)) :
      centralizerInduction (frobenius k p f) s K T = fun _ => 1 :=
    funext fun g => deligneLusztigInduction_of_comm
      (fun a b => Subtype.ext (points_mul_comm a.1 b.1)) _
      (by rw [FrobeniusTorus.radical, dynamicRadical_eq_bot, Subgroup.bot_subgroupOf])
      (by rw [FrobeniusTorus.torus, dynamicLevi_eq_top, Subgroup.top_subgroupOf]) _ g
  have h2 : centralizerUnipotentCharacters (frobenius k p f) s K = {fun _ => 1} := by
    have h3 := irreducibleConstituents_linear (K := K)
      (1 : ((pointsEnd (frobenius k p f) k).centralizerRestrict s).eqLocus (MonoidHom.id _) →* Kˣ)
    simp only [MonoidHom.one_apply, Units.val_one] at h3
    ext χ
    simp only [centralizerUnipotentCharacters, h1, h3]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨torus k p f, (torus k p f).mem_torus _, h⟩⟩
  have he (χ : D.lusztigSeries (ConjClasses.mk s)) : χ.1 = fun g => (θ g : K) := hs.subset χ.2
  have hχ (χ : centralizerUnipotentCharacters (frobenius k p f) s K) : χ.1 = fun _ => 1 :=
    h2.subset χ.2
  let _ := Fintype.ofFinite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))
  let _ := Fintype.ofFinite
    (((pointsEnd (frobenius k p f) k).centralizerRestrict s).eqLocus (MonoidHom.id _))
  have h4 := inner_linear (K := K)
    (1 : ((pointsEnd (frobenius k p f) k).centralizerRestrict s).eqLocus (MonoidHom.id _) →* Kˣ)
  simp only [MonoidHom.one_apply, Units.val_one] at h4
  have hu (J : D.JordanDecomposition s) : J.sign = 1 := by
    have h := J.multiplicity _ _ _ (isDual_torus D hD hθ) ⟨_, h2.superset rfl⟩
    rw [he, induction_eq_of_isDual D hD (isDual_torus D hD hθ) hθ, h1, h4, inner_linear, mul_one] at h
    exact Units.ext (Int.cast_injective (α := K) (h.symm.trans Int.cast_one.symm))
  refine ⟨⟨⟨(Equiv.setCongr h2).trans ((Equiv.ofUnique _ _).trans (Equiv.setCongr hs.symm)), 1,
    fun T η T' h χ => ?_⟩, fun J => ?_⟩⟩
  · rw [he, hχ, induction_eq_of_isDual D hD h hθ, h1, h4, inner_linear]
    simp
  · have h5 := hu J
    obtain ⟨e, ε, h⟩ := J
    obtain rfl : ε = 1 := h5
    congr 1
    exact Equiv.ext fun χ => Subtype.ext ((he _).trans (he _).symm)

omit [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))] in
/-- The data of the Jordan decomposition for an element of order prime to `ℓ`. -/
theorem nonempty_jordanDecompositionData (hD : D.dualTori = dualTori k p f) {ℓ : ℕ}
    (s : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)) (hℓ : IsPRegular ℓ s) :
    Nonempty (JordanDecompositionData D ℓ s) := by
  obtain ⟨θ, hθ⟩ := exists_isDualAt D s.2
  have hC : Subgroup.centralizer {s.1} = (⊤ : Subgroup (Points k (AddMonoidAlgebra k ℤ) k)) :=
    top_unique fun g _ => Subgroup.mem_centralizer_singleton_iff.2 (points_mul_comm _ _)
  refine ⟨⟨hℓ, ⊤, θ.comp (Subgroup.subtype _), fun g ⟨n, hn⟩ => ?_, dualTori k p f, 0, 0, ?_, ?_, ?_,
    fun i => i.elim, fun Q hQ => ?_⟩⟩
  · have h1 : (coord k g.1.1 : k) ^ (p ^ n * 1) = 1 := by
      have h := congrArg ((coord k).comp ((Subgroup.subtype _).comp (Subgroup.subtype _))) hn
      rw [map_pow, map_one, ringChar.eq k p] at h
      rw [mul_one]
      exact congrArg Units.val h
    rw [ExpChar.pow_prime_pow_mul_eq_one_iff, pow_one] at h1
    have h2 : g.1 = 1 := Subtype.ext (coord_injective (Units.ext (h1.trans (by simp))))
    exact (congrArg θ h2).trans (map_one θ)
  · rw [hD]
    exact ⟨rfl, ⟨1, trivial, fun t => by simp⟩, ⟨1, trivial, fun t => by simp⟩⟩
  · exact (dynamicLevi_eq_top _ _).symm
  · exact hC.trans (dynamicLevi_eq_top _ _).symm
  · obtain ⟨h0, ⟨g, -, hg⟩, ⟨g', -, hg'⟩⟩ := hQ
    have hc (a b : Points k (AddMonoidAlgebra k ℤ) k) : a * b * a⁻¹ = b := by
      rw [points_mul_comm a, mul_inv_cancel_right]
    exact (hθ ⊤).congr h0 (fun t => (hg t).trans (hc _ _)) fun t => (hg' t).trans (hc _ _)

omit [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))] in
/-- The linear character of such data is trivial only for the element `1`. -/
theorem linearCharacter_eq_one_iff (hD : D.dualTori = dualTori k p f) {ℓ : ℕ}
    {s : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)} (J : JordanDecompositionData D ℓ s) :
    J.linearCharacter = 1 ↔ s = 1 := by
  obtain ⟨-, L, χ, -, P, y, x, hP, hL, -, -, hχ⟩ := J
  obtain rfl : L = ⊤ := hL.trans (dynamicLevi_eq_top _ _)
  have h := isDualAt_of_isConj D (hD ▸ hP)
    (hχ P ⟨rfl, ⟨1, one_mem _, fun t => by simp⟩, ⟨1, one_mem _, fun t => by simp⟩⟩)
  constructor
  · exact fun h1 => Subtype.ext (eq_one_of_isDualAt D h h1)
  · rintro rfl
    refine MonoidHom.ext fun g => ?_
    obtain ⟨t, ht⟩ := exists_point_eq p f g.1.1
    exact h.apply_eq_one ht

end ComplementaryLemmas.GmFrobenius

end
