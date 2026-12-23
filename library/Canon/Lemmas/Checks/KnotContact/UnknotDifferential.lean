/-
The differential of a thin unknot.
-/
import Canon.Lemmas.Checks.KnotContact.UnknotScalars
import Canon.Lemmas.GroupRing.TrivialUnits
import Canon.Lemmas.KnotContact.OfficialDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LongSigns

/-!
# The differential of a thin unknot

A thin knot on one strand has chords of the degrees one and two only.  Each chord `e` of degree two
has one strip to each of its two neighbours, so that `∂ e` has two letters with unit monomials in
front.  Hence the scalars of all chords of degree one are the same up to unit monomials, and they
are `U + λ + μ + λ μ`, which generates the ideal of all of them.

* `Checks.ConormalDGA.exists_unknotDifferential`: the differential of a thin unknot.
-/

open Filter Set Topology

noncomputable section

namespace Checks.ConormalDGA

open ComplementaryLemmas KnotContact NgDGA Thin Supplements ContactCurves.ConormalDGA

/-- The units of the coefficients are the monomials with the coefficients `1` and `-1`. -/
theorem exists_unitMonomial_eq (u : Coefficientˣ) : ∃ v, (u : Coefficient) = unitMonomial v := by
  let e := AddMonoidAlgebra.toMultiplicative ℤ (Fin 3 →₀ ℤ)
  obtain ⟨σ, g, h⟩ := MonoidAlgebra.exists_eq_single_of_units (Units.map e.toMonoidHom u)
  refine ⟨(σ, Finsupp.equivFunOnFinite g.toAdd), e.injective ?_⟩
  rw [unitMonomial, Equiv.symm_apply_apply]
  exact h.trans (by simp [e])

/-- The monomial with the coefficient `-1`. -/
theorem unitMonomial_neg (v : Fin 3 → ℤ) : unitMonomial (-1, v) = -unitMonomial (1, v) := by
  rw [unitMonomial, unitMonomial, Units.val_neg, AddMonoidAlgebra.single_neg]

/-- A long chord of one strand has its two neighbours as flat words. -/
private theorem exists_eq_long {m q : ℕ} {β : Blocks 1} {length : SlicedChord 1 m → ℝ}
    {s : ZMod (2 * m)} {i j : Fin 1} {w : List (SlicedChord 1 m)}
    (h : β.FlatWord q length (.e s i j) w) (hw : (w.map SlicedChord.degree).sum + 1 = 2) :
    ∃ v, w = [β.long q s i j v] := by
  cases h with
  | refl => simp [SlicedChord.degree] at hw
  | long mem =>
    rcases mem with rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · simp [SlicedChord.degree] at hw
    · exact ⟨true, rfl⟩
  | @finish _ g => exact g.1.elim0
  | @start _ g => exact g.1.elim0

/-- **The strips of a thin unknot.** -/
private theorem exists_strips : ∃ (m : ℕ) (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) (N : SlicedChord 1 m → ReebChord K)
    (x y : ZMod (2 * m) → Coefficientˣ), 0 < m ∧ K.IsotopicB Knot.unknot ∧
    IsFramedDifferential K J d ∧ Function.Bijective N ∧ (∀ a, (N a).degree = a.degree) ∧
    ∀ s, d (N (.e s 0 0)) = (x s : Coefficient) • FreeAlgebra.ι Coefficient (N (.c s 0 0)) +
      (y s : Coefficient) • FreeAlgebra.ι Coefficient (N (.c (s + 1) 0 0)) := by
  let β : Blocks 1 := [none]
  have h0 : β.IsClosed 1 := ⟨rfl, rfl, rfl, fun i j => Subsingleton.elim i j ▸ .rfl⟩
  obtain ⟨δ, hδ, hg⟩ := Blocks.exists_isGeneralAt 1
  obtain ⟨b₀, hb₀⟩ := KnotFamily.exists_isThin one_pos one_pos ⟨_, h0⟩ hδ hg
  obtain ⟨b₁, hb₁⟩ := KnotFamily.exists_longSigns 1 one_pos hδ
  obtain ⟨cap, hcap⟩ := Thin.exists_isUniformCapping
  obtain ⟨q, ⟨h1, h2⟩, h3, hq⟩ := (((hb₀ _ (le_max_left b₀ b₁)).and
    (hb₁ _ (le_max_right b₀ b₁))).and ((KnotFamily.eventually_hasFamilyWords 1 one_pos hδ
      (max b₀ b₁)).and (eventually_gt_atTop 0))).exists
  obtain ⟨ε, ⟨T, hT, hcl⟩, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨J, flat, half, hJ, h4⟩ := h2 T hT (fun β hβ => (hcl β hβ).2) cap hcap
  obtain ⟨j, ⟨hu, -⟩, hlist, hw⟩ := (h4.and (h3 T hT
    (fun β hβ s => ((hcl β hβ).2.2.2 s).le.trans (by norm_num)) hJ)).exists
  obtain ⟨d, hd, hname⟩ := (hJ.isDifferential j).exists_eq_rename hT h0
    fun D x y hx hy _ => hlist _ h0 D x y hx hy
  let f (s : ZMod (2 * (1 * q))) (v : Bool) : List (SlicedChord 1 (1 * q)) × (Fin 3 → ℤ) :=
    ([β.long q s 0 0 v], β.flatClass (.e s 0 0) [β.long q s 0 0 v])
  let u (v : Bool) (s : ZMod (2 * (1 * q))) : Coefficientˣ :=
    Units.map (Int.castRingHom Coefficient) (hu β h0 s 0 0 v).unit *
      ∏ k, coefficientUnit k ^ (f s v).2 k
  refine ⟨1 * q, _, _, d, T.name β, u false, u true, by omega,
    isotopicB_of_isClosure (hcl _ h0).1 Braid.ClosedBraid.isClosure_one_unknot, hd,
    (hT.isNaming _ h0).bijective, (hT.isNaming _ h0).degree, fun s => ?_⟩
  have hhalf (σ : ℤˣ) : half j β σ (.e s 0 0) = 0 := by
    refine ext_wordCount fun w a => ?_
    rw [map_zero]
    by_contra h5
    obtain ⟨-, h6, h7⟩ := hw.half_word _ h0 σ _ _ _ h5
    rcases w with - | ⟨y, w⟩
    · simp [SlicedChord.degree] at h7
    · obtain ⟨k, -, p, -⟩ | ⟨k, -, p, -⟩ := h6 y (by simp) <;>
        exact p.2 (Subsingleton.elim _ _)
  have hlong (v : Bool) : β.long q s 0 0 v =
      .c (if v then s + 1 else s) (0 : Fin 1) (0 : Fin 1) := by
    cases v
    · rfl
    · exact congrArg₂ (SlicedChord.c (s + 1)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hflat : flat j β (.e s 0 0) =
      ∑ v, (u v s : Coefficient) • FreeAlgebra.ι Coefficient (β.long q s 0 0 v) := by
    refine (eq_sum_of_wordCount (f := f s) (fun v v' h5 => ?_) fun w a h5 => ?_).trans ?_
    · have : Fact (1 < 2 * (1 * q)) := ⟨by omega⟩
      have h6 : [β.long q s 0 0 v] = [β.long q s 0 0 v'] := congrArg Prod.fst h5
      rw [hlong, hlong, List.cons.injEq, SlicedChord.c.injEq] at h6
      cases v <;> cases v' <;> simp at h6 ⊢
    · obtain ⟨length, hl⟩ := hw.flat_word _ h0
      obtain ⟨h6, h7, h8⟩ := hl _ _ _ h5
      obtain ⟨v, rfl⟩ := exists_eq_long h6 h8
      exact ⟨v, Prod.ext rfl h7.symm⟩
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [u, f, smul_smul]
  rw [hname, hhalf, hhalf, add_zero, add_zero, hflat, Fintype.sum_bool, hlong, hlong, add_comm]
  simp

/-- The sign of a unit monomial is its value where all variables are `1`. -/
private theorem signValue_unitMonomial (v : ℤˣ × (Fin 3 → ℤ)) :
    signValue 1 (unitMonomial v) = v.1 := by
  simp [unitMonomial, signValue_single]

section Signs

variable {K : SpaceKnot}

/-- A map that multiplies the elements with two letters and the multiples of `U + λ + μ + λ μ` by
monomials. -/
private def KeepsSigns
    (F : FreeAlgebra Coefficient (ReebChord K) → FreeAlgebra Coefficient (ReebChord K)) : Prop :=
  (∀ v, ∃ v', F (algebraMap _ _ (unitMonomial v * unknotScalar)) =
    algebraMap _ _ (unitMonomial (v.1, v') * unknotScalar)) ∧
  ∀ v w a b, ∃ v' w', F (unitMonomial v • FreeAlgebra.ι Coefficient a +
      unitMonomial w • FreeAlgebra.ι Coefficient b) =
    unitMonomial (v.1, v') • FreeAlgebra.ι Coefficient a +
      unitMonomial (w.1, w') • FreeAlgebra.ι Coefficient b

private theorem KeepsSigns.comp
    {F G : FreeAlgebra Coefficient (ReebChord K) → FreeAlgebra Coefficient (ReebChord K)}
    (hF : KeepsSigns F) (hG : KeepsSigns G) : KeepsSigns fun p => G (F p) := by
  refine ⟨fun v => ?_, fun v w a b => ?_⟩
  · obtain ⟨v', h⟩ := hF.1 v
    obtain ⟨v'', h'⟩ := hG.1 (v.1, v')
    exact ⟨v'', (congrArg G h).trans h'⟩
  · obtain ⟨v', w', h⟩ := hF.2 v w a b
    obtain ⟨v'', w'', h'⟩ := hG.2 (v.1, v') (w.1, w') a b
    exact ⟨v'', w'', (congrArg G h).trans h'⟩

/-- The change of the variables on monomials. -/
private theorem turnVariables_unitMonomial (v : ℤˣ × (Fin 3 → ℤ)) :
    turnVariables (unitMonomial v) = unitMonomial (v.1, turnExponents v.2) :=
  turnVariables_single v.2 v.1

/-- The change of the variables takes `U + λ + μ + λ μ` to a multiple. -/
private theorem turnVariables_unknotScalar :
    turnVariables unknotScalar = unitMonomial (1, ![-1, -1, 1]) * unknotScalar := by
  have h (v : Fin 3 → ℤ) : monomial v = unitMonomial (1, v) := rfl
  simp only [unknotScalar, h, map_add, turnVariables_unitMonomial, mul_add, unitMonomial_mul]
  simp [turnExponents]
  ring

/-- The change of the variables keeps the signs. -/
private theorem keepsSigns_turnWords : KeepsSigns (K := K) turnWords := by
  refine ⟨fun v => ⟨turnExponents v.2 + ![-1, -1, 1], ?_⟩, fun v w a b =>
    ⟨turnExponents v.2, turnExponents w.2, ?_⟩⟩
  · rw [backwards_algebraMap, map_mul, turnVariables_unitMonomial, turnVariables_unknotScalar,
      ← mul_assoc, unitMonomial_mul, mul_one]
  · rw [map_add, map_smulₛₗ, map_smulₛₗ, turnVariables_unitMonomial, turnVariables_unitMonomial,
      backwards_ι, backwards_ι]

/-- Monomials in front of the generators keep the signs. -/
private theorem keepsSigns_rescale (v : Fin 3 → ℤ) (k : ReebChord K → Fin 3 → ℤ) :
    KeepsSigns fun p => unitMonomial (1, v) •
      ContactCurves.ConormalDGA.rescale (fun a => (1, k a)) p := by
  refine ⟨fun w => ⟨v + w.2, ?_⟩, fun w w' a b => ⟨v + w.2 + k a, v + w'.2 + k b, ?_⟩⟩
  · change unitMonomial (1, v) • _ = _
    rw [AlgHom.commutes, Algebra.smul_def, ← map_mul, ← mul_assoc, unitMonomial_mul, one_mul]
  · simp [ContactCurves.ConormalDGA.rescale, smul_smul, unitMonomial_mul, add_assoc]

end Signs

/-- **The differential of a thin unknot.** -/
theorem exists_unknotDifferential : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)), K.IsotopicB Knot.unknot ∧
    IsConormalDifferential K J d ∧ (∃ c : ReebChord K, c.degree = 2) ∧ ∀ c : ReebChord K,
      (c.degree = 1 ∧ ∃ v, d c = algebraMap _ _ (monomial v * unknotScalar)) ∨
      (c.degree = 2 ∧ ∃ (a b : ReebChord K) (v w : Fin 3 → ℤ), a ≠ b ∧ a.degree = 1 ∧
        b.degree = 1 ∧ d c = monomial v • FreeAlgebra.ι Coefficient a -
          monomial w • FreeAlgebra.ι Coefficient b) := by
  have hm (v : Fin 3 → ℤ) : monomial v = unitMonomial (1, v) := rfl
  simp only [hm]
  obtain ⟨m, K, J, d, N, x, y, hm, hK, hf, hN, hdeg, he⟩ := exists_strips
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hcases {P : SlicedChord 1 m → Prop} (hc : ∀ s, P (.c s 0 0)) (he : ∀ s, P (.e s 0 0)) (a) :
      P a := by
    rcases a with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · exact absurd (Subsingleton.elim _ _) p.2
    · exact absurd (Subsingleton.elim _ _) p.2
    · exact Subsingleton.elim 0 i ▸ Subsingleton.elim 0 j ▸ hc s
    · exact Subsingleton.elim 0 i ▸ Subsingleton.elim 0 j ▸ he s
  have h0 (c : ReebChord K) : c.degree ≠ 0 := by
    obtain ⟨a, rfl⟩ := hN.surjective c
    rw [hdeg]
    exact hcases (P := fun a => a.degree ≠ 0) (fun _ => one_ne_zero) (fun _ => two_ne_zero) a
  -- the scalars of the chords of degree one
  have hr (s : ZMod (2 * m)) : ∃ r, algebraMap Coefficient _ r = d (N (.c s 0 0)) := by
    refine exists_algebraMap_eq h0 ?_
    have h1 := hf.isSemifree.mem_homog (N (.c s 0 0))
    rwa [hdeg] at h1
  choose r hr using hr
  have hinj : Function.Injective (algebraMap Coefficient (FreeAlgebra Coefficient (ReebChord K))) :=
    FreeAlgebra.algebraMap_leftInverse.injective
  have hrel (s : ZMod (2 * m)) : (x s : Coefficient) * r s + y s * r (s + 1) = 0 := by
    have h1 := hf.isSemifree.signedDer_eq_zero (N (.e s 0 0))
    rw [he, map_add, map_smul, map_smul, signedDer_ι, signedDer_ι, ← hr, ← hr, Algebra.smul_def,
      Algebra.smul_def, ← map_mul, ← map_mul, ← map_add] at h1
    exact hinj (h1.trans (map_zero _).symm)
  have hass (s : ZMod (2 * m)) : Associated (r 0) (r s) := by
    have key (k : ℕ) : Associated (r 0) (r k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        refine ih.trans ⟨-(x k * (y k)⁻¹), ?_⟩
        have h1 := hrel k
        have h2 : (y (k : ZMod (2 * m)) : Coefficient) * ((y (k : ZMod (2 * m)))⁻¹ : Coefficientˣ) =
          1 := Units.mul_inv _
        rw [Units.val_neg, Units.val_mul, Nat.cast_succ]
        linear_combination -((y (k : ZMod (2 * m)))⁻¹ : Coefficientˣ) * h1 + r (k + 1) * h2
    rw [← ZMod.natCast_zmod_val s]
    exact key _
  have hspan : Associated (r 0) unknotScalar := by
    rw [← Ideal.span_singleton_eq_span_singleton, ←
      span_scalars_of_isFramedDifferential hf hK h0]
    refine le_antisymm (Ideal.span_mono (Set.singleton_subset_iff.2
      ⟨N (.c 0 0 0), ?_, (hr 0).symm⟩)) (Ideal.span_le.2 ?_)
    · rw [hdeg]
      rfl
    · rintro r' ⟨c, hc, hc'⟩
      obtain ⟨a, rfl⟩ := hN.surjective c
      rw [hdeg] at hc
      revert hc hc'
      refine hcases (P := fun a => a.degree = 1 → d (N a) = algebraMap _ _ r' → _) (fun s _ h => ?_)
        (fun s h => absurd h (by simp [SlicedChord.degree])) a
      rw [← hr, hinj.eq_iff] at h
      exact h ▸ Ideal.mem_span_singleton.2 (hass s).dvd
  have hv (s : ZMod (2 * m)) : ∃ v, r s = unitMonomial v * unknotScalar := by
    obtain ⟨u, hu⟩ := hspan.symm.trans (hass s)
    obtain ⟨v, hv⟩ := exists_unitMonomial_eq u
    exact ⟨v, by rw [← hu, hv, mul_comm]⟩
  choose v hv using hv
  choose X hX using fun s => exists_unitMonomial_eq (x s)
  choose Y hY using fun s => exists_unitMonomial_eq (y s)
  have hsign (s : ZMod (2 * m)) : (X s).1 * (v s).1 = -((Y s).1 * (v (s + 1)).1) := by
    have h1 := congrArg (signValue 1) (hrel s)
    simp only [hX, hY, hv, map_add, map_mul, map_zero, signValue_unitMonomial,
      signValue_unknotScalar, Pi.one_apply, Units.val_one] at h1
    refine Units.ext ?_
    push_cast
    linarith
  -- the differential for a dual field has other monomials with the same signs
  obtain ⟨k, hd⟩ := hf.exists_isConormalDifferential
  have hF (c : ReebChord K) := (keepsSigns_rescale ![0, 0, k c] fun a => ![0, 0, -k a]).comp
    keepsSigns_turnWords
  choose v' hv' using fun s => (hF (N (.c s 0 0))).1 (v s)
  choose X' Y' he' using fun s =>
    (hF (N (.e s 0 0))).2 (X s) (Y s) (N (.c s 0 0)) (N (.c (s + 1) 0 0))
  beta_reduce at hv' he'
  -- change the signs of the chords
  let N' := Equiv.ofBijective N hN
  let t' : SlicedChord 1 m → ℤˣ
    | .c s _ _ => (v s).1
    | .e s _ _ => (v s).1 * (X s).1
    | _ => 1
  let t (c : ReebChord K) : ℤˣ := t' (N'.symm c)
  have ht (a) : t (N a) = t' a := congrArg t' (N'.symm_apply_apply a)
  refine ⟨K, J, _, hK, isConormalDifferential_negate hd t, ⟨N (.e 0 0 0), hdeg _⟩, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hN.surjective c
  revert a
  refine hcases (fun s => .inl ⟨hdeg _, v' s, ?_⟩) fun s => .inr ⟨hdeg _, N (.c s 0 0),
    N (.c (s + 1) 0 0), X' s, Y' s, ?_, hdeg _, hdeg _, ?_⟩
  · rw [← hr, hv, hv', AlgHom.commutes, Algebra.smul_def, ← map_mul, ← mul_assoc, unitMonomial_mul,
      ht]
    simp [t']
  · exact fun h => by simpa using hN.injective h
  · have h1 : (v s).1 * (X s).1 * ((Y s).1 * (v (s + 1)).1) = -1 := by
      rw [mul_comm (v s).1, hsign, neg_mul, Int.units_mul_self]
    have h2 (a : ReebChord K) : ContactCurves.ConormalDGA.rescale (fun a => (t a, 0))
        (FreeAlgebra.ι Coefficient a) = unitMonomial (t a, 0) • FreeAlgebra.ι Coefficient a :=
      FreeAlgebra.lift_ι_apply ..
    rw [he, hX, hY, he', map_add, map_smul, map_smul, h2, h2, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, unitMonomial_mul, unitMonomial_mul, unitMonomial_mul, unitMonomial_mul,
      ht, ht, ht]
    simp only [t', zero_add, add_zero]
    rw [mul_assoc _ (Y s).1, h1, mul_assoc _ (X s).1, mul_comm (X s).1, Int.units_mul_self,
      unitMonomial_neg, neg_smul, ← sub_eq_add_neg]

end Checks.ConormalDGA

end
