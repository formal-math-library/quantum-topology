/-
The homology of a complex with two generators and one arrow.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.FloerAnalysis.Flavours.BlockProduct
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.HeegaardFloer.FoldedInfinity

/-!
# One arrow

Let `s` and `f` be the generators of a complex of levels over the integers whose differential sends
`[s, i]` to `m [f, i]`.  The classes of the pairs `[f, i]` have the order `m`, and those of the
pairs `[s, i]` are there only for `m = 0`.

## Main results

* `FloerAnalysis.OneArrow.IsOneArrow.pieces`: the parts of a degree.
* `FloerAnalysis.OneArrow.IsOneArrow.levelInfinityImage_eq_top`: every class is a value of `π`.
* `FloerAnalysis.OneArrow.IsOneArrow.isLevelTowerBottom_iff`: the bottom of the tower.
* `FloerAnalysis.OneArrow.IsOneArrow.nonempty_equiv`: the modules for `m = 0`.
-/

open scoped Polynomial LaurentPolynomial
open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.GradedTower
open FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerAnalysis.OneArrow

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift {G : Type*} (e : ℤ) (L L' : Set ℤ) : (G × L →₀ ℤ) →ₗ[ℤ] (G × L' →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {G : Type*} {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ ℤ) (x : G)
    (k : L') :
    levelShift e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    {L : Set ℤ} (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L)
    (r : ℤ) (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- If one basis vector `b` has the degree `k`, if it is a cycle and its multiples by the multiples
of `m` alone bound, then the part of degree `k` is cyclic of order `m`. -/
theorem nonempty_piece_equiv {B : Type*} {U δ : Module.End ℤ (B →₀ ℤ)} (h : Commute U δ)
    {gr : B → ℤ} {k m : ℤ} {b : B} (hb : ∀ c, gr c = k ↔ c = b) (hc : δ (Finsupp.single b 1) = 0)
    (hm : ∀ r : ℤ, r • Finsupp.single b 1 ∈ LinearMap.range δ ↔ m ∣ r) :
    Nonempty (homologyPiece U δ gr k ≃+ ZMod m.natAbs) := by
  let f : ℤ →+ polynomialHomology U δ :=
    AddMonoidHom.mk' (fun r => Polynomial.C r • cycleClass h (Finsupp.single b 1) hc) fun r s =>
      (congrArg (· • cycleClass h (Finsupp.single b 1) hc) (map_add _ r s)).trans (add_smul _ _ _)
  have e : ∀ r, f r = cycleClass h (r • Finsupp.single b 1) _ := fun r => C_smul_cycleClass h r _ hc
  have hf : ∀ r, f r ∈ homologyPiece U δ gr k := fun r => by
    rw [e]
    exact cycleClass_mem_piece h (Submodule.smul_mem _ r
      (Finsupp.single_mem_supported ℤ 1 ((hb b).2 rfl)))
  have hs : Function.Surjective (f.codRestrict _ hf) := fun ⟨x, hx⟩ => by
    obtain ⟨v, hv, hsup, rfl⟩ := exists_of_mem_piece h hx
    refine ⟨v b, Subtype.ext ((e _).trans (cycleClass_eq h (hw := hv) ⟨0, ?_⟩))⟩
    rw [map_zero, eq_comm, sub_eq_zero]
    refine Finsupp.ext fun c => ?_
    by_cases h' : c = b
    · simp [h']
    · rw [(Finsupp.mem_supported' ℤ v).1 hsup c fun hk => h' ((hb c).1 hk), Finsupp.smul_apply,
        Finsupp.single_eq_of_ne h', smul_zero]
  refine ⟨((QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq ?_)).trans (Int.quotientZMultiplesEquivZMod m)⟩
  ext r
  rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff, ← hm, ← cycleClass_eq_zero h
    (hv := by rw [map_smul, hc, smul_zero]), ← e]
  exact Subtype.ext_iff

variable {G : Type*} {κ : G → G → ℤ → ℤ} {M : G → ℤ} {s f : G} {m : ℤ}

/-- The generators are `s` and `f`, and the only count is `m` from `s` to `f` at the multiplicity
zero. -/
structure IsOneArrow (κ : G → G → ℤ → ℤ) (s f : G) (m : ℤ) : Prop where
  /-- The generators differ. -/
  ne : s ≠ f
  /-- There are no others. -/
  eq_or_eq : ∀ x, x = s ∨ x = f
  /-- The count. -/
  count_eq : κ s f 0 = m
  /-- Nothing else is counted. -/
  eq_zero : ∀ x y n, ¬ (x = s ∧ y = f ∧ n = 0) → κ x y n = 0

variable (H : IsOneArrow κ s f m)
include H

theorem IsOneArrow.finite : Finite G :=
  Finite.of_surjective (fun b : Bool => cond b s f) fun x => by
    rcases H.eq_or_eq x with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]

theorem IsOneArrow.hasFiniteSupport : HasFiniteSupport κ := by
  refine ⟨fun x y n hn => H.eq_zero x y n (by omega), fun x y => (Set.finite_singleton 0).subset
    fun n hn => ?_⟩
  by_contra h
  exact hn (H.eq_zero x y n fun h' => h h'.2.2)

theorem IsOneArrow.isGradedBy (hM : M s = M f + 1) : IsGradedBy κ M where
  eq_zero_of_neg := H.hasFiniteSupport.1
  degree_eq x y n hne := by
    have h : x = s ∧ y = f ∧ n = 0 := by
      by_contra h
      exact hne (H.eq_zero x y n h)
    obtain ⟨rfl, rfl, rfl⟩ := h
    omega

/-- The coordinates of the differential. -/
theorem IsOneArrow.differential_apply (L : Set ℤ) (v : G × L →₀ ℤ) (k : L) :
    levelDifferential κ L v (s, k) = 0 ∧ levelDifferential κ L v (f, k) = m * v (s, k) := by
  have := H.finite
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hs := levelDifferential_single_apply (c := κ) (L := L)
      fun x y i _ => (Set.finite_singleton i).subset fun k hk => by
        by_contra h
        exact hk.2 (H.eq_zero x y _ fun h' =>
          h (Set.mem_singleton_iff.2 (sub_eq_zero.1 h'.2.2).symm))
    rw [hs, hs, H.eq_zero x s _ fun h => H.ne h.2.1, mul_zero]
    refine ⟨rfl, ?_⟩
    by_cases h : (s, k) = (x, i)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rw [sub_self, H.count_eq, Finsupp.single_eq_same, mul_comm]
    · rw [Finsupp.single_eq_of_ne h, mul_zero, H.eq_zero, mul_zero]
      rintro ⟨rfl, -, hi⟩
      exact h (Prod.ext rfl (Subtype.ext (by dsimp only; omega)))

/-- **Without a disc the homology has two copies of that of one generator.** -/
theorem IsOneArrow.nonempty_equiv (hm : m = 0) :
    Nonempty (levelHomology κ Flavour.plus.levels ≃ₗ[ℤ[X]]
      Fin 2 → ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
    Nonempty (levelHomology κ Flavour.infinity.levels ≃ₗ[ℤ[X]] Fin 2 → ℤ[T;T⁻¹]) := by
  classical
  have := H.finite
  have hz : ∀ x y n, κ x y n = 0 := fun x y n => by
    by_cases h : x = s ∧ y = f ∧ n = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact H.count_eq.trans hm
    · exact H.eq_zero x y n h
  obtain ⟨σ, hs, hf⟩ : ∃ σ : G → Fin 2, σ s = 0 ∧ σ f = 1 :=
    ⟨fun x => if x = s then 0 else 1, if_pos rfl, if_neg H.ne.symm⟩
  have hU : ∀ a, Nonempty (Unique ↥(σ ⁻¹' {a})) := fun a => by
    obtain ⟨x, hx, hu⟩ : ∃ x, σ x = a ∧ ∀ y, σ y = a → y = x := by
      fin_cases a
      exacts [⟨s, hs, fun y hy => (H.eq_or_eq y).resolve_right fun h => by simp [h, hf] at hy⟩,
        ⟨f, hf, fun y hy => (H.eq_or_eq y).resolve_left fun h => by simp [h, hs] at hy⟩]
    exact ⟨⟨⟨⟨x, hx⟩⟩, fun y => Subtype.ext (hu y.1 y.2)⟩⟩
  have hg : ∀ a, IsGradedBy (restrictCoeff κ (σ ⁻¹' {a}) (σ ⁻¹' {a})) fun _ => 0 := fun a =>
    ⟨fun _ _ _ _ => hz _ _ _, fun _ _ _ h => absurd (hz _ _ _) h⟩
  have key := fun F : Flavour => exists_piEquiv (L := F.levels) σ
    (H.hasFiniteSupport.isSummable _) (fun x y n h => absurd (hz x y n) h)
    (IsGradedBy.commute (M := fun _ => 0)
      ⟨fun _ _ _ _ => hz _ _ _, fun _ _ _ h => absurd (hz _ _ _) h⟩ F)
    (fun a => (hg a).commute F)
  have h₁ : ∀ a, Nonempty (levelHomology (restrictCoeff κ (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      Flavour.plus.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹] ⧸ FloerTheory.towerKernel ℤ) := fun a => by
    obtain ⟨u⟩ := hU a
    exact FloerTheory.exists_linearEquiv_tower (hg a)
  have h₂ : ∀ a, Nonempty (levelHomology (restrictCoeff κ (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) := fun a => by
    obtain ⟨u⟩ := hU a
    have h0 : foldedDifferential (restrictCoeff κ (σ ⁻¹' {a}) (σ ⁻¹' {a})) = 0 :=
      Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
        simp [foldedDifferential_single_apply, restrictCoeff, hz]
    refine nonempty_infinity_equiv_laurent (hg a) (p := 0) (v := Finsupp.single default 1)
      (Finsupp.single_mem_supported ℤ 1 (dvd_zero 2)) (by simp [h0]) (fun r hr => by
        simpa [h0] using hr) fun w _ => ⟨w default, by
        rw [h0, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero]
        exact Finsupp.ext fun x => by simp [Subsingleton.elim x default]⟩
  exact ⟨⟨(key Flavour.plus).choose.trans (LinearEquiv.piCongrRight fun a => (h₁ a).some)⟩,
    ⟨(key Flavour.infinity).choose.trans (LinearEquiv.piCongrRight fun a => (h₂ a).some)⟩⟩

/-- **A count that is not zero kills every class.** -/
theorem IsOneArrow.C_smul_eq_zero (hm : m ≠ 0) (F : Flavour)
    (x : levelHomology κ F.levels) : Polynomial.C m • x = 0 := by
  classical
  have := H.finite
  have hc := (H.isGradedBy (M := fun x => if x = s then 1 else 0)
    (by simp [H.ne.symm])).commute F
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hc x
  have hs : ∀ k, v (s, k) = 0 := fun k => by
    have h := (H.differential_apply F.levels v k).2
    rw [hv, Finsupp.zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hm
  refine (C_smul_cycleClass hc m v hv).trans ((cycleClass_eq_zero hc).2
    ⟨Finsupp.equivMapDomain ((Equiv.swap s f).prodCongr (Equiv.refl _)) v, Finsupp.ext ?_⟩)
  rintro ⟨y, k⟩
  have h := H.differential_apply F.levels
    (Finsupp.equivMapDomain ((Equiv.swap s f).prodCongr (Equiv.refl _)) v) k
  rcases H.eq_or_eq y with rfl | rfl
  · rw [h.1, Finsupp.smul_apply, hs, smul_zero]
  · rw [h.2]
    simp [Finsupp.equivMapDomain_apply]

variable (hM : M s = M f + 1)
include hM

/-- The part of a degree of `[f, i]` is cyclic of order `m`. -/
theorem IsOneArrow.nonempty_piece_equiv_finish {F : Flavour} (i : F.levels) :
    Nonempty (homologyPiece (lowerLevel ℤ G F.levels) (levelDifferential κ F.levels)
      (levelDegree M) (M f + 2 * i) ≃+ ZMod m.natAbs) := by
  classical
  have := H.finite
  refine nonempty_piece_equiv ((H.isGradedBy hM).commute F) (b := (f, i)) (fun ⟨x, j⟩ => ?_) ?_
    fun r => ?_
  · rw [Prod.ext_iff, Subtype.ext_iff]
    rcases H.eq_or_eq x with rfl | rfl
    · simp only [levelDegree, H.ne, false_and, iff_false]
      omega
    · simp only [levelDegree, true_and]
      omega
  · refine Finsupp.ext fun ⟨x, j⟩ => ?_
    have h := H.differential_apply F.levels (Finsupp.single (f, i) 1) j
    rcases H.eq_or_eq x with rfl | rfl
    · exact h.1
    · rw [h.2, Finsupp.single_eq_of_ne (fun h' => H.ne (congrArg Prod.fst h')), mul_zero]
      rfl
  · constructor
    · rintro ⟨u, hu⟩
      have h := (H.differential_apply F.levels u i).2
      rw [hu, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      exact ⟨_, h⟩
    · rintro ⟨c, rfl⟩
      refine ⟨Finsupp.single (s, i) c, Finsupp.ext fun ⟨x, j⟩ => ?_⟩
      have h := H.differential_apply F.levels (Finsupp.single (s, i) c) j
      rcases H.eq_or_eq x with rfl | rfl
      · rw [h.1, Finsupp.smul_apply, Finsupp.single_eq_of_ne fun h' => H.ne (congrArg Prod.fst h'),
          smul_zero]
      · rw [h.2, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [Prod.ext_iff, Subtype.ext_iff]

/-- The part of a degree of `[s, i]` is the integers for `m = 0` and zero otherwise. -/
theorem IsOneArrow.piece_start {F : Flavour} (i : F.levels) :
    (m = 0 → Nonempty (homologyPiece (lowerLevel ℤ G F.levels) (levelDifferential κ F.levels)
      (levelDegree M) (M f + 2 * i + 1) ≃+ ℤ)) ∧
    (m ≠ 0 → homologyPiece (lowerLevel ℤ G F.levels) (levelDifferential κ F.levels)
      (levelDegree M) (M f + 2 * i + 1) = ⊥) := by
  have := H.finite
  refine ⟨?_, fun hm => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
  · rintro rfl
    refine nonempty_piece_equiv ((H.isGradedBy hM).commute F) (m := 0) (b := (s, i))
      (fun ⟨x, j⟩ => ?_) ?_ fun r => ?_
    · rw [Prod.ext_iff, Subtype.ext_iff]
      rcases H.eq_or_eq x with rfl | rfl
      · simp only [levelDegree, true_and]
        omega
      · simp only [levelDegree, H.ne.symm, false_and, iff_false]
        omega
    · refine Finsupp.ext fun ⟨x, j⟩ => ?_
      have h := H.differential_apply F.levels (Finsupp.single (s, i) 1) j
      rcases H.eq_or_eq x with rfl | rfl
      · exact h.1
      · rw [h.2, zero_mul]
        rfl
    · rw [zero_dvd_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        have h := (H.differential_apply F.levels u i).1
        rwa [hu, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      · rintro rfl
        exact ⟨0, by rw [map_zero, zero_smul]⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece ((H.isGradedBy hM).commute F) hx
    refine (cycleClass_eq_zero ((H.isGradedBy hM).commute F)).2 ⟨0, ?_⟩
    rw [map_zero, eq_comm]
    refine Finsupp.ext fun ⟨x, j⟩ => ?_
    rcases H.eq_or_eq x with rfl | rfl
    · have h := (H.differential_apply F.levels v j).2
      rw [hv, Finsupp.zero_apply] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hm
    · refine (Finsupp.mem_supported' ℤ v).1 hs _ fun h => ?_
      simp only [levelDegree, Set.mem_ofPred_eq] at h
      omega

/-- **Every class of the plus homology is a value of `π`.** -/
theorem IsOneArrow.levelInfinityImage_eq_top : levelInfinityImage κ = ⊤ := by
  have := H.finite
  have hG := H.isGradedBy hM
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (hG.commute Flavour.plus) x
  let w := levelShift 0 Flavour.plus.levels Flavour.infinity.levels v
  have hw : levelDifferential κ Flavour.infinity.levels w = 0 := Finsupp.ext fun ⟨y, k⟩ => by
    have h := H.differential_apply Flavour.infinity.levels w k
    rcases H.eq_or_eq y with rfl | rfl
    · exact h.1
    · rw [h.2, levelShift_apply]
      split_ifs with hk
      · have := (H.differential_apply Flavour.plus.levels v ⟨_, hk⟩).2
        rw [hv] at this
        exact this.symm
      · exact mul_zero m
  refine (mem_infinityImage_iff hG _).2 ⟨cycleClass (hG.commute Flavour.infinity) w hw,
    (mapsToPlus_iff hG w hw _).2 (cycleClass_eq _ ⟨0, ?_⟩)⟩
  rw [map_zero, eq_comm, sub_eq_zero]
  refine Finsupp.ext fun ⟨y, k⟩ => ?_
  rw [projection_apply, levelShift_apply, dif_pos (show (k : ℤ) - 0 ∈ _ by simp)]
  simp only [sub_zero]

/-- **The parts of a degree.**  Those of the degrees `M f + 2 i` are cyclic of order `m` and those
of the degrees `M f + 2 i + 1` are the integers for `m = 0` and zero otherwise, in the plus homology
for `i ≥ 0` and in the infinity homology for every `i`; below `M f` the plus homology is zero. -/
theorem IsOneArrow.pieces {n : ℕ} (hn : m.natAbs = n) :
    ((∀ i : ℕ, Nonempty (levelPlusPiece κ M (M f + 2 * i) ≃+ ZMod n) ∧
        (n = 0 → Nonempty (levelPlusPiece κ M (M f + 2 * i + 1) ≃+ ℤ)) ∧
        (n ≠ 0 → levelPlusPiece κ M (M f + 2 * i + 1) = ⊥)) ∧
      ∀ k < M f, levelPlusPiece κ M k = ⊥) ∧
    ∀ i : ℤ, Nonempty (levelInfinityPiece κ M (M f + 2 * i) ≃+ ZMod n) ∧
      (n = 0 → Nonempty (levelInfinityPiece κ M (M f + 2 * i + 1) ≃+ ℤ)) ∧
      (n ≠ 0 → levelInfinityPiece κ M (M f + 2 * i + 1) = ⊥) := by
  subst hn
  have := H.finite
  simp only [Int.natAbs_eq_zero, ne_eq]
  refine ⟨⟨fun i => ⟨H.nonempty_piece_equiv_finish hM (F := Flavour.plus) ⟨i, Int.natCast_nonneg i⟩,
      H.piece_start hM (F := Flavour.plus) ⟨i, Int.natCast_nonneg i⟩⟩,
    fun k hk => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
      eq_zero_of_mem_piece ((H.isGradedBy hM).commute Flavour.plus) (fun ⟨y, i, hi⟩ h => ?_) hx⟩,
    fun i => ⟨H.nonempty_piece_equiv_finish hM (F := Flavour.infinity) ⟨i, trivial⟩,
      H.piece_start hM (F := Flavour.infinity) ⟨i, trivial⟩⟩⟩
  have hi' : (0 : ℤ) ≤ i := hi
  simp only [levelDegree] at h
  rcases H.eq_or_eq y with rfl | rfl <;> omega

/-- **The bottom of the tower** is the degree of `[f, 0]` for `m = 0`, and otherwise there is
none. -/
theorem IsOneArrow.isLevelTowerBottom_iff (a d : ℚ) :
    IsLevelTowerBottom κ M a d ↔ m = 0 ∧ d = M f + a := by
  obtain ⟨⟨hplus, hlow⟩, -⟩ := H.pieces hM rfl
  have hC : ∀ (r : ℤ) (x : levelHomology κ plusPairLevels), Polynomial.C r • x = r • x :=
    fun r x => Int.cast_smul_eq_zsmul ℤ[X] r x
  have hlow' : ∀ {k : ℤ} {x : levelHomology κ plusPairLevels}, x ∈ levelPlusPiece κ M k → x ≠ 0 →
      M f ≤ k := fun hx hne => not_lt.1 fun hk =>
    hne ((AddSubgroup.eq_bot_iff_forall _).1 (hlow _ hk) _ hx)
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨e⟩ := (hplus 0).1
    have h : IsLevelTowerBottom κ M a (M f + a) := by
      refine ⟨⟨_, (e.symm 1).1, (e.symm 1).2, H.levelInfinityImage_eq_top hM ▸ Submodule.mem_top,
        fun r hr h => hr ?_, by simp⟩, ?_⟩
      · rw [hC] at h
        have h' := congrArg e (Subtype.ext h : r • e.symm 1 = 0)
        rw [map_zsmul, e.apply_symm_apply, map_zero, zsmul_eq_mul, mul_one] at h'
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd r _).1 h'
      · rintro q ⟨k, x, hx, -, hr, rfl⟩
        exact add_le_add (Int.cast_le.2 (hlow' hx fun h => hr 1 one_ne_zero (by rw [h, smul_zero])))
          le_rfl
    exact ⟨fun hd => ⟨rfl, hd.unique h⟩, fun hd => hd.2 ▸ h⟩
  · refine ⟨?_, fun h => absurd h.1 hm⟩
    rintro ⟨⟨k, x, hx, -, hr, -⟩, -⟩
    have hne : x ≠ 0 := fun h => hr 1 one_ne_zero (by rw [h, smul_zero])
    have hk := hlow' hx hne
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, k = M f + 2 * i ∨ k = M f + 2 * i + 1 :=
      ⟨((k - M f) / 2).toNat, by omega⟩
    · obtain ⟨e⟩ := (hplus i).1
      refine absurd ?_ (hr m hm)
      rw [hC]
      refine congrArg Subtype.val (e.injective ?_ : m • (⟨x, hx⟩ : levelPlusPiece κ M _) = 0)
      rw [map_zsmul, map_zero, zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd m _).2
        (Int.natAbs_dvd.2 dvd_rfl), zero_mul]
    · exact absurd ((AddSubgroup.eq_bot_iff_forall _).1
        ((hplus i).2.2 (Int.natAbs_ne_zero.2 hm)) x hx) hne

omit hM in
/-- **With the count two** the lowest class has order two and is a value of `π`, and there is no
bottom. -/
theorem IsOneArrow.exists_torsion (hf : M f = 0) (hs : M s = 1) (hm : m.natAbs = 2) :
    (∃ g ∈ levelPlusPiece κ M 0, g ≠ 0 ∧ (2 : ℤ) • g = 0 ∧ g ∈ levelInfinityImage κ) ∧
      (∀ k < 0, levelPlusPiece κ M k = ⊥) ∧ ∀ a d, ¬ IsLevelTowerBottom κ M a d := by
  have hM : M s = M f + 1 := by omega
  obtain ⟨⟨h, hlow⟩, -⟩ := H.pieces hM hm
  obtain ⟨e⟩ : Nonempty (levelPlusPiece κ M 0 ≃+ ZMod 2) := by
    have := (h 0).1
    rwa [hf] at this
  refine ⟨⟨(e.symm 1).1, (e.symm 1).2, fun h => ?_,
    congrArg Subtype.val (e.injective ?_ : (2 : ℤ) • e.symm 1 = 0),
    H.levelInfinityImage_eq_top hM ▸ Submodule.mem_top⟩, hf ▸ hlow, fun a d hd => ?_⟩
  · have h' := congrArg e (Subtype.ext h : e.symm 1 = 0)
    rw [e.apply_symm_apply, map_zero] at h'
    exact one_ne_zero h'
  · rw [map_zsmul, e.apply_symm_apply, map_zero]
    rfl
  · have := ((H.isLevelTowerBottom_iff hM a d).1 hd).1
    omega

end FloerAnalysis.OneArrow

end
