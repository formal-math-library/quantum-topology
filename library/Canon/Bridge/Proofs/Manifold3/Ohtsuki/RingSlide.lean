import Canon.Bridge.Proofs.Manifold3.Ohtsuki.LeafKill

/-!
# Sliding a strand over a ring

A strand `e` slides over a strand `R` framed `0`. Written on pure braids, a factor `x` in which
`e` is forgotten becomes a factor in which `e` runs beside `R`, whatever the other factor does,
as long as it forgets `R`. The new strand passes behind a chosen set of strands forgotten in `x`
and in front of the others, so these stay forgotten, and nothing changes when `e` and `R` are
forgotten.

## Main definitions

* `Canon.BraidGroup.IsRingSlide`: the properties of such a slide.

## Main results

* `Canon.BraidGroup.exists_isRingSlide`: every pair of strands and set of others has one.
-/

noncomputable section

namespace Canon.BraidGroup

variable {m n : ℕ}

/-- Conjugation by `g` carries forgetting the strand at `i` to forgetting that at `i'`. -/
def CarriesForget (g : BraidGroup n) (i i' : Fin n) : Prop :=
  ∀ x : pureBraidGroup n, forgetStrand i' (conjPureHom g x) = conjPureHom g (forgetStrand i x)

/-- Conjugation by a product is the composite of the conjugations. -/
theorem conjPure_mul_apply (g h : BraidGroup n) (x : pureBraidGroup n) :
    conjPureHom (g * h) x = conjPureHom g (conjPureHom h x) :=
  Subtype.ext (by simp only [coe_conjPure]; group)

/-- Conjugation by `1` is the identity. -/
@[simp]
theorem conjPure_one_apply (x : pureBraidGroup n) : conjPureHom (1 : BraidGroup n) x = x :=
  Subtype.ext (by simp)

/-- The inverse braid carries forgetting back. -/
theorem CarriesForget.inv {g : BraidGroup n} {i i' : Fin n} (h : CarriesForget g i i') :
    CarriesForget g⁻¹ i' i := fun x => by
  have e := congrArg (conjPureHom g⁻¹) (h (conjPureHom g⁻¹ x))
  rw [← conjPure_mul_apply, ← conjPure_mul_apply g⁻¹ g, inv_mul_cancel, mul_inv_cancel,
    conjPure_one_apply, conjPure_one_apply] at e
  exact e.symm

/-- A braid taking the passage of `i` to the end to that of `i'` carries forgetting `i` to
forgetting `i'`. -/
theorem carriesForget_of_mul_fromLast {g : BraidGroup (n + 1)} {i i' : Fin (n + 1)}
    {g' : BraidGroup n} (h : g * fromLast n i = fromLast n i' * inclusion n.le_succ g') :
    CarriesForget g i i' :=
  forgetStrand_conjPure h

/-- A crossing keeps the strands away from it. -/
theorem carriesForget_natGen_of_ne {j : ℕ} (hj : j < n) {i : Fin (n + 1)} (h₁ : (i : ℕ) ≠ j)
    (h₂ : (i : ℕ) ≠ j + 1) : CarriesForget (natGen (n + 1) j) i i := by
  rcases lt_or_gt_of_ne h₁ with h | h
  · exact carriesForget_of_mul_fromLast (g' := natGen n (j - 1))
      (by rw [natGen_mul_fromLast h hj, inclusion_natGen _ (show j - 1 < n - 1 by omega)])
  · exact carriesForget_of_mul_fromLast (g' := natGen n j) (by
      rw [(commute_natGen_fromLast (show j + 2 ≤ (i : ℕ) by omega)).eq,
        inclusion_natGen _ (show j < n - 1 by have := i.2; omega)])

/-- A crossing carries the right strand, which passes in front. -/
theorem carriesForget_natGen_succ {j : ℕ} (hj : j < n) :
    CarriesForget (natGen (n + 1) j) ⟨j + 1, by omega⟩ ⟨j, by omega⟩ :=
  carriesForget_of_mul_fromLast (g' := 1) (by
    rw [map_one, mul_one, fromLast_eq_natGen_mul hj])

/-- A crossing of two strands that are both forgotten commutes with the rest. -/
theorem conjPure_natGen_eq_self {j : ℕ} (hj : j < n) {x : pureBraidGroup (n + 1)}
    (h₁ : forgetStrand ⟨j, by omega⟩ x = x) (h₂ : forgetStrand ⟨j + 1, by omega⟩ x = x) :
    conjPureHom (natGen (n + 1) j) x = x := by
  set a : Fin (n + 1) := ⟨j, by omega⟩
  set b : Fin (n + 1) := ⟨j + 1, by omega⟩
  suffices key : (conjPureHom (natGen (n + 1) j)).comp ((forgetStrand a).comp (forgetStrand b)) =
      (forgetStrand a).comp (forgetStrand b) by
    simpa [h₁, h₂] using DFunLike.congr_fun key x
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrand_standardBand]
  split_ifs with hb
  · simp
  · rw [forgetStrand_standardBand]
    split_ifs with ha
    · simp
    · simp only [a, b, Fin.ext_iff, not_or] at ha hb
      refine Subtype.ext ?_
      rw [coe_conjPure, mul_inv_eq_iff_eq_mul]
      rw [coe_standardBand]
      rcases le_or_gt ((l : ℕ) + 1) j with h | h
      · exact (inclusion_commute_natGen _ h _).symm.eq
      · have hl : j + 1 < (l : ℕ) := by omega
        have hc := (natGen_commute_lastLoop hl k (Ne.symm ha.2) (Ne.symm hb.2)).map
          (inclusion (show (l : ℕ) + 1 ≤ n + 1 from l.isLt))
        rw [inclusion_natGen _ (show j < (l : ℕ) + 1 - 1 by omega)] at hc
        exact hc.eq

/-- The strands in `U` kill the bands at them. -/
theorem forgetStrands_band {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    {U : Finset (Fin n)} (hU : a ∈ U ∨ b ∈ U) : forgetStrands U g = 1 := by
  obtain ⟨p, hpU, hp⟩ : ∃ p ∈ U, p = a ∨ p = b := by
    rcases hU with ha | hb
    · exact ⟨a, ha, .inl rfl⟩
    · exact ⟨b, hb, .inr rfl⟩
  rw [← Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hpU), forgetStrands_union,
    MonoidHom.comp_apply]
  have : forgetStrands {p} = forgetStrand p := by
    rw [show ({p} : Finset (Fin n)) = insert p ∅ from rfl,
      forgetStrands_insert (Finset.notMem_empty p), forgetStrands_empty, MonoidHom.comp_id]
  rw [this, (forgetStrand_band h p).1 hp, map_one]

/-- Forgetting a set of strands after conjugation sees only what forgetting its preimage
leaves. -/
theorem forgetStrands_conjPure (g : BraidGroup n) (U : Finset (Fin n)) (x : pureBraidGroup n) :
    forgetStrands (U.map (toPerm g).toEmbedding) (conjPureHom g x) =
      forgetStrands (U.map (toPerm g).toEmbedding) (conjPureHom g (forgetStrands U x)) := by
  refine DFunLike.congr_fun (f :=
      (forgetStrands (U.map (toPerm g).toEmbedding)).comp (conjPureHom g))
    (g := ((forgetStrands (U.map (toPerm g).toEmbedding)).comp (conjPureHom g)).comp
      (forgetStrands U)) (pureBraidGroup_hom_ext fun l k => ?_) x
  simp only [MonoidHom.comp_apply, forgetStrands_standardBand]
  split_ifs with h
  · rw [map_one, map_one]
    refine forgetStrands_band (isBand_conjPure g (isBand_standardBand l k)) ?_
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact h.symm
  · rfl

/-- The counts after the strand at `e` has slid over that at `R`. -/
def SlideCounts (e R : Fin n) (x y : pureBraidGroup n) : Prop :=
  ∀ p q, p ≠ q → crossingCount (y : BraidGroup n) id s(p, q) =
    if s(p, q) = s(e, R) then 0
    else crossingCount (x : BraidGroup n) id
      s(Function.update id e R p, Function.update id e R q)

/-- Conjugation moves the counts of a slide to the permuted strands. -/
theorem SlideCounts.conjPureHom {e R : Fin n} {x y : pureBraidGroup n} (h : SlideCounts e R x y)
    (g : BraidGroup n) :
    SlideCounts (toPerm g e) (toPerm g R) (conjPureHom g x) (conjPureHom g y) := by
  intro p q hpq
  obtain ⟨a, rfl⟩ := (toPerm g).surjective p
  obtain ⟨b, rfl⟩ := (toPerm g).surjective q
  have hup : ∀ c, Function.update id (toPerm g e) (toPerm g R) (toPerm g c) =
      toPerm g (Function.update id e R c) := fun c => by
    by_cases hc : c = e
    · subst hc; simp
    · simp [hc]
  have hz : s(toPerm g a, toPerm g b) = s(toPerm g e, toPerm g R) ↔ s(a, b) = s(e, R) :=
    (Sym2.map.injective (toPerm g).injective).eq_iff (a := s(a, b)) (b := s(e, R))
  rw [crossingCount_conj_pure g y _ (coe_conjPure g y),
    crossingCount_conj_pure g x _ (coe_conjPure g x), hup, hup]
  simp only [Sym2.map_mk, Equiv.symm_apply_apply, hz]
  exact h a b fun hab => hpq (by rw [hab])

/-- A slide of the strand at `e` over that at `R`, behind the strands in `S`, for factors in
which `e` and these strands are forgotten. -/
structure IsRingSlide (e R : Fin n) (S : Finset (Fin n))
    (D : pureBraidGroup n →* pureBraidGroup n) : Prop where
  /-- The class is kept, beside any factor that forgets the ring. -/
  closureClass_eq : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
    ∀ (E : pureBraidGroup n) (φ : Fin n → ℤ), φ R = 0 → forgetStrand R E = E →
      closureClass ((E * x : pureBraidGroup n) : BraidGroup n) φ =
        closureClass ((E * D x : pureBraidGroup n) : BraidGroup n) φ
  /-- A factor that forgets the ring is kept. -/
  apply_eq_self : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
    forgetStrand R x = x → D x = x
  /-- The chosen strands stay forgotten. -/
  forget_eq : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
    ∀ v ∈ S, forgetStrand v (D x) = D x
  /-- Without the two strands nothing changes. -/
  forgetStrands_eq : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
    forgetStrands {e, R} (D x) = forgetStrands {e, R} x
  /-- The counts of the strand at `e` become those of the ring. -/
  slideCounts : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
    SlideCounts e R x (D x)

/-- A slide seen after conjugation by a braid that carries the ring and the chosen strands. -/
theorem IsRingSlide.of_conj {e R : Fin n} {S : Finset (Fin n)} (g : BraidGroup n)
    (hR : CarriesForget g R (toPerm g R)) (hS : ∀ v ∈ S, CarriesForget g v (toPerm g v))
    (he : ∀ x, forgetStrand e x = x → (∀ v ∈ S, forgetStrand v x = x) →
      forgetStrand (toPerm g e) (Canon.BraidGroup.conjPureHom g x) =
          Canon.BraidGroup.conjPureHom g x)
    {D : pureBraidGroup n →* pureBraidGroup n}
    (h : IsRingSlide (toPerm g e) (toPerm g R) (S.map (toPerm g).toEmbedding) D) :
    IsRingSlide e R S ((Canon.BraidGroup.conjPureHom g⁻¹).comp
      (D.comp (Canon.BraidGroup.conjPureHom g))) := by
  have hx : ∀ x, (∀ v ∈ S, forgetStrand v x = x) → ∀ v' ∈ S.map (toPerm g).toEmbedding,
      forgetStrand v' (conjPureHom g x) = conjPureHom g x := fun x hx v' hv' => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hv'
    rw [Equiv.toEmbedding_apply, hS v hv, hx v hv]
  have hback : ∀ y, conjPureHom g⁻¹ (conjPureHom g y) = y := fun y => by
    rw [← conjPure_mul_apply, inv_mul_cancel, conjPure_one_apply]
  refine ⟨fun x h₁ h₂ E φ hφ hE => ?_, fun x h₁ h₂ h₃ => ?_, fun x h₁ h₂ v hv => ?_,
    fun x h₁ h₂ => ?_, fun x h₁ h₂ => ?_⟩
  · have hperm : (φ ∘ (toPerm g).symm) ∘ toPerm g = φ := funext fun p => by simp
    have key := h.closureClass_eq _ (he x h₁ h₂) (hx x h₂) (conjPureHom g E) (φ ∘ (toPerm g).symm)
      (by simpa using hφ) (by rw [hR, hE])
    have hcls : ∀ y, closureClass ((E * y : pureBraidGroup n) : BraidGroup n) φ =
        closureClass ((conjPureHom g E * conjPureHom g y : pureBraidGroup n) : BraidGroup n)
          (φ ∘ (toPerm g).symm) := fun y => by
      rw [← closureClass_conj ((conjPureHom g E * conjPureHom g y : pureBraidGroup n) :
          BraidGroup n) g,
        hperm, ← map_mul, coe_conjPure]
      congr 1
      group
    rw [hcls, key, hcls]
    congr 3
    rw [MonoidHom.comp_apply, ← conjPure_mul_apply, mul_inv_cancel, conjPure_one_apply]
    rfl
  · simp only [MonoidHom.comp_apply]
    rw [h.apply_eq_self _ (he x h₁ h₂) (hx x h₂) (by rw [hR, h₃]), hback]
  · simp only [MonoidHom.comp_apply]
    rw [(hS v hv).inv, h.forget_eq _ (he x h₁ h₂) (hx x h₂) _
      (Finset.mem_map.2 ⟨v, hv, Equiv.toEmbedding_apply _ _⟩)]
  · have key := h.forgetStrands_eq _ (he x h₁ h₂) (hx x h₂)
    have hU : ({toPerm g e, toPerm g R} : Finset (Fin n)).map (toPerm g⁻¹).toEmbedding =
        {e, R} := by
      simp [Finset.map_insert, map_inv]
    simp only [MonoidHom.comp_apply]
    rw [← hU, forgetStrands_conjPure g⁻¹, key, ← forgetStrands_conjPure g⁻¹, hback]
  · have key := (h.slideCounts _ (he x h₁ h₂) (hx x h₂)).conjPureHom g⁻¹
    simp only [MonoidHom.comp_apply]
    rwa [hback, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at key

/-! ### Neighbours -/

/-- Two strands in a row carried to the end in front. -/
def neighboursFromLast (m p : ℕ) : BraidGroup (m + 2) :=
  fromLast (m + 1) (p + 1) * inclusion (m + 1).le_succ (fromLast m p)

/-- Two strands in a row carried to the end behind. -/
def neighboursToLast (m p : ℕ) : BraidGroup (m + 2) :=
  inclusion (m + 1).le_succ (toLast m p) * toLast (m + 1) (p + 1)

/-- The positive passage of one strand past that of another. -/
theorem fromLast_mul_fromLast : ∀ {j i : ℕ}, i ≤ j → j ≤ m →
    fromLast (m + 1) (j + 1) * fromLast (m + 1) i =
      fromLast (m + 1) i * inclusion (m + 1).le_succ (fromLast m j) := by
  intro j i hij hj
  induction hd : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    rw [fromLast_of_le le_rfl, fromLast_of_le le_rfl, one_mul, map_one, mul_one]
  | succ d ih =>
    rw [fromLast_eq_natGen_mul (show j + 1 < m + 1 by omega),
      fromLast_eq_natGen_mul (show j < m by omega), mul_assoc,
      ih (show i ≤ j + 1 by omega) (by omega) (by omega), ← mul_assoc,
      natGen_mul_fromLast (show i < j + 1 by omega) (show j + 1 < m + 1 by omega), map_mul,
      inclusion_natGen _ (show j < m + 1 - 1 by omega), mul_assoc, Nat.add_sub_cancel]

/-- The pair passing to the end and back in front is a loop of the pair. -/
theorem exists_neighboursToLast_mul_neighboursFromLast : ∀ {m p : ℕ}, p ≤ m →
    ∃ u : FreeGroup (Fin m), toLast m p * fromLast m p = FreeGroup.lift (lastLoop m) u ∧
      neighboursToLast m p * neighboursFromLast m p = pairLoop m u
  | 0, p, _ => ⟨1, by simp [fromLast, toLast_of_le], by
      simp [neighboursToLast, neighboursFromLast, toLast_of_le, fromLast_of_le]⟩
  | m + 1, p, h => by
    rcases eq_or_lt_of_le h with rfl | h
    · exact ⟨1, by simp [fromLast_of_le, toLast_of_le],
        by simp [neighboursToLast, neighboursFromLast, fromLast_of_le, toLast_of_le]⟩
    have hp : p ≤ m := Nat.le_of_lt_succ h
    obtain ⟨u, hu, hP⟩ := exists_neighboursToLast_mul_neighboursFromLast hp
    refine ⟨FreeGroup.map Fin.castSucc u * FreeGroup.of (Fin.last m), ?_, ?_⟩
    · rw [toLast_succ_left hp, fromLast_succ hp, map_mul (FreeGroup.lift _),
        lift_lastLoop_map_castSucc, FreeGroup.lift_apply_of, lastLoop_last, ← hu, map_mul]
      group
    have hX := fun Y : BraidGroup (m + 1) =>
      inclusion_commute_natGen (show m + 1 ≤ m + 3 by omega) le_rfl Y
    set s := natGen (m + 3) m with hs
    set t := natGen (m + 3) (m + 1) with ht
    have hsucc : pairLoop (m + 1) (FreeGroup.map Fin.castSucc u) =
        s * t * inclusion (m + 2).le_succ (pairLoop m u) * t⁻¹ * s⁻¹ := by
      calc _ = s * (s⁻¹ * pairLoop (m + 1) (FreeGroup.map Fin.castSucc u) * s) * s⁻¹ := by group
        _ = _ := by rw [hs, pairLoop_succ_conj, ← ht]; group
    have hlast : pairLoop (m + 1) (FreeGroup.of (Fin.last m)) = s * t ^ 2 * s := by
      rw [← claspPair, claspPair_eq, (natGen_conj_sq m).1, ← hs, ← ht]
      simp only [pow_two]
      group
    rw [map_mul (pairLoop (m + 1)), hsucc, hlast, ← hP,
      neighboursToLast, neighboursFromLast, neighboursToLast,
      neighboursFromLast, toLast_succ_left hp, toLast_succ_left (show p + 1 ≤ m + 1 by omega),
      fromLast_succ hp, fromLast_succ (show p + 1 ≤ m + 1 by omega)]
    simp only [map_mul, inclusion_inclusion,
      inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega)]
    rw [← hs, ← ht]
    set A := inclusion (show m + 1 ≤ m + 3 by omega) (toLast m p)
    set B := inclusion (show m + 1 ≤ m + 3 by omega) (fromLast m p)
    have hA : A * t = t * A := (hX _).eq
    have hB : t * B = B * t := (hX _).symm.eq
    simp only [pow_two, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc A t, hA, ← mul_assoc t B, hB]
    simp only [mul_assoc]

/-- Deleting the last strand commutes with forgetting another one. -/
theorem deleteLast_forgetStrand (j : Fin n) (y : pureBraidGroup (n + 1)) :
    deleteLast n (forgetStrand j.castSucc y) = forgetStrand j (deleteLast n y) := by
  refine DFunLike.congr_fun (f := (deleteLast n).comp (forgetStrand j.castSucc))
    (g := (forgetStrand j).comp (deleteLast n))
    (pureBraidGroup_succ_hom_ext (fun k => ?_) fun b => ?_) y
  · simp [forgetStrand_pureLoop_of, apply_ite (deleteLast n)]
  · simp [forgetStrand_pureInclusion]

/-- Deleting one strand commutes with forgetting another one. -/
theorem deleteStrand_forgetStrand (i : Fin (n + 1)) (j : Fin n) (x : pureBraidGroup (n + 1)) :
    deleteStrand i (forgetStrand (i.succAbove j) x) = forgetStrand j (deleteStrand i x) := by
  rw [deleteStrand_eq_toLast i (h := conjPureHom (toLast n i) _) (coe_conjPure _ _),
    deleteStrand_eq_toLast i (h := conjPureHom (toLast n i) x) (coe_conjPure _ _),
    ← forgetStrand_conjPure_toLast, deleteLast_forgetStrand]

/-- The strand added before a straight last one is straight. -/
theorem outerInclusion_pureInclusion (b : pureBraidGroup n) :
    outerInclusion n (pureInclusion n b) = pureInclusion (n + 1) (pureInclusion n b) := by
  refine Subtype.ext ?_
  rw [coe_outerInclusion, coe_pureInclusion, coe_pureInclusion, coe_pureInclusion,
    inclusion_inclusion, mul_inv_eq_iff_eq_mul]
  exact (inclusion_commute_natGen _ le_rfl _).symm.eq

/-- Deleting the last strand of a straight strand added before it. -/
theorem deleteLast_outerInclusion (z : pureBraidGroup (n + 1)) :
    deleteLast (n + 1) (outerInclusion n z) = forgetStrand (Fin.last n) z := by
  refine DFunLike.congr_fun (f := (deleteLast (n + 1)).comp (outerInclusion n))
    (g := forgetStrand (Fin.last n)) (pureBraidGroup_succ_hom_ext (fun k => ?_) fun b => ?_) z
  · simp [outerInclusion_pureLoop, forgetStrand_pureLoop_of]
  · rw [forgetStrand_last]
    simp [outerInclusion_pureInclusion]

/-- Doubling slides the counts of the outer strand to both copies. -/
theorem slideCounts_pureDoubleLast (z : pureBraidGroup (m + 1)) :
    SlideCounts (Fin.last m).castSucc (Fin.last (m + 1)) (outerInclusion m z)
      (pureDoubleLast m z) := by
  intro a b hab
  let c := fun w : Sym2 (Fin (m + 2)) => pureCrossingCount id w
  suffices key : (c s(a, b)).comp (pureDoubleLast m) =
      if s(a, b) = s((Fin.last m).castSucc, Fin.last (m + 1)) then 1
      else (c s(Function.update id (Fin.last m).castSucc (Fin.last (m + 1)) a,
        Function.update id (Fin.last m).castSucc (Fin.last (m + 1)) b)).comp
          (outerInclusion m) by
    have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun key z)
    split_ifs at h ⊢ <;> exact h
  have val : ∀ {w : Sym2 (Fin (m + 2))} {i k : Fin (m + 2)} {g : pureBraidGroup (m + 2)},
      IsBand i k g → c w g = Multiplicative.ofAdd (if s(i, k) = w then 2 else 0 : ℤ) :=
    fun h => congrArg Multiplicative.ofAdd (crossingCount_band h _)
  refine pureBraidGroup_succ_hom_ext (fun k => ?_) fun y => DFunLike.congr_fun
    (pureBraidGroup_hom_ext (f := ((c s(a, b)).comp (pureDoubleLast m)).comp (pureInclusion m))
      (g := MonoidHom.comp _ (pureInclusion m)) fun l k => ?_) y
  · have h₁ := (isBand_pureLoop_of k).pureInclusion
    have h₂ := isBand_pureLoop_of k.castSucc
    have hk := k.2
    split_ifs with hz <;>
      simp only [MonoidHom.comp_apply, pureDoubleLast_pureLoop_of, map_mul, val h₁, val h₂,
        MonoidHom.one_apply, outerInclusion_pureLoop, FreeGroup.map.of, ← ofAdd_add,
        ← ofAdd_zero] <;>
      refine congrArg Multiplicative.ofAdd ?_ <;>
      simp only [Function.update_apply, id_eq, Sym2.eq_iff, apply_ite Fin.val, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_last] at hz ⊢ <;>
      simp only [ne_eq, Fin.ext_iff] at hab <;>
      split_ifs <;> omega
  · have h₁ := ((isBand_standardBand l k).pureInclusion).pureInclusion
    have hl := l.2
    have hk := k.2
    split_ifs with hz <;>
      simp only [MonoidHom.comp_apply, pureDoubleLast_pureInclusion, val h₁, MonoidHom.one_apply,
        outerInclusion_pureInclusion, ← ofAdd_zero] <;>
      refine congrArg Multiplicative.ofAdd ?_ <;>
      simp only [Function.update_apply, id_eq, Sym2.eq_iff, apply_ite Fin.val, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_last] at hz ⊢ <;>
      simp only [ne_eq, Fin.ext_iff] at hab <;>
      split_ifs <;> omega

/-- The neighbour of the last strand slides over it. -/
theorem closureClass_outerInclusion_eq_doubleLast (X z : pureBraidGroup (m + 1))
    {φ : Fin (m + 2) → ℤ} (hφ : φ (Fin.last (m + 1)) = 0) :
    closureClass ((pureInclusion (m + 1) X * outerInclusion m z : pureBraidGroup (m + 2)) :
        BraidGroup (m + 2)) φ =
      closureClass ((pureInclusion (m + 1) X * pureDoubleLast m z : pureBraidGroup (m + 2)) :
        BraidGroup (m + 2)) φ := by
  obtain ⟨u, w, rfl⟩ := exists_combed z
  set Y := pureInclusion m w * X
  have hY : toPerm (Y : BraidGroup (m + 1)) (Fin.last m) = Fin.last m := by
    rw [MonoidHom.mem_ker.1 Y.2, Equiv.Perm.one_apply]
  obtain ⟨χ, f, rfl⟩ : ∃ (χ : Fin m → ℤ) (f : ℤ), φ = Fin.snoc (Fin.snoc χ f) 0 := by
    refine ⟨fun p => φ p.castSucc.castSucc, φ (Fin.last m).castSucc, funext fun p => ?_⟩
    induction p using Fin.lastCases with
    | last => simpa using hφ
    | cast p => induction p using Fin.lastCases <;> simp
  have h := closureClass_pairSlide m (Y : BraidGroup (m + 1)) u (Fin.snoc (Fin.snoc χ f) 0)
  rw [hφ, mul_zero, zpow_zero, mul_one, slideFraming_of_fixes_last hY, add_zero] at h
  have hW : toPerm (inclusion (m + 1).le_succ (inclusion m.le_succ (w : BraidGroup m))) = 1 :=
    toPerm_inclusion _ _ (toPerm_inclusion _ _ (MonoidHom.mem_ker.1 w.2))
  have hside : ∀ V : BraidGroup (m + 2),
      closureClass (inclusion (m + 1).le_succ (Y : BraidGroup (m + 1)) * V)
          (Fin.snoc (Fin.snoc χ f) 0) =
        closureClass (inclusion (m + 1).le_succ (X : BraidGroup (m + 1)) *
          (V * inclusion (m + 1).le_succ (inclusion m.le_succ (w : BraidGroup m))))
          (Fin.snoc (Fin.snoc χ f) 0) :=
    fun V => by
      rw [← mul_assoc, closureClass_mul_comm _ hW]
      simp only [Y, Subgroup.coe_mul, coe_pureInclusion, map_mul, mul_assoc]
  rw [hside, hside] at h
  simp only [coe_pureInclusion, map_mul, Subgroup.coe_mul, outerInclusion_pureLoop,
    outerInclusion_pureInclusion, pureDoubleLast_pureLoop,
    pureDoubleLast_pureInclusion, coe_pureLoop, ← outerLoop_eq_lift]
  exact h.symm

/-- A strand slides over its right neighbour. -/
theorem exists_isRingSlide_neighbour (e : Fin (m + 1)) (S : Finset (Fin (m + 2)))
    (heS : e.castSucc ∉ S) (hRS : e.succ ∉ S) :
    ∃ D, IsRingSlide e.castSucc e.succ S D := by
  set T := neighboursToLast m e with hT
  set F := neighboursFromLast m e with hF
  obtain ⟨u, hu, hP⟩ := exists_neighboursToLast_mul_neighboursFromLast (Nat.le_of_lt_succ e.2)
  rw [← hT, ← hF] at hP
  have he₁ : F * fromLast (m + 1) (Fin.last m).castSucc =
      fromLast (m + 1) e.castSucc * inclusion (m + 1).le_succ (fromLast m e) := by
    rw [hF, neighboursFromLast, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last, mul_assoc,
      fromLast_succ (le_refl m), fromLast_of_le le_rfl, map_one, one_mul,
      ← fromLast_succ (Nat.le_of_lt_succ e.2),
      fromLast_mul_fromLast le_rfl (Nat.le_of_lt_succ e.2)]
  have hCe : CarriesForget F (Fin.last m).castSucc e.castSucc := carriesForget_of_mul_fromLast he₁
  have hCR : CarriesForget F (Fin.last (m + 1)) e.succ :=
    carriesForget_of_mul_fromLast (g' := fromLast m e)
      (by rw [fromLast_of_le (Fin.val_last (m + 1)).ge,
        mul_one, hF, neighboursFromLast, Fin.val_succ])
  have hπR : toPerm F (Fin.last (m + 1)) = e.succ := by
    rw [hF, neighboursFromLast, map_mul, Equiv.Perm.mul_apply,
      toPerm_inclusion_last, ← Fin.val_succ,
      toPerm_fromLast]
  have hπe : toPerm F (Fin.last m).castSucc = e.castSucc := by
    rw [hF, neighboursFromLast, map_mul, Equiv.Perm.mul_apply, toPerm_inclusion_castSucc,
      toPerm_fromLast, ← Fin.val_succ, ← toPerm_toLast_inv_eq_fromLast, map_inv,
      Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    nth_rw 2 [← Fin.succAbove_succ_self e]
    exact (toPerm_toLast_succAbove e.succ e).symm
  let Z := (conjPureHom (fromLast m e)⁻¹).comp (deleteStrand e.castSucc)
  let D := (conjPureHom T⁻¹).comp ((pureDoubleLast m).comp
    ((conjPureHom (toLast m e)).comp (deleteStrand e.castSucc)))
  have hD : ∀ x, D x = conjPureHom F (pureDoubleLast m (Z x)) := fun x => by
    have hz : conjPureHom (toLast m e) (deleteStrand e.castSucc x) =
        pureLoop m u * Z x * (pureLoop m u)⁻¹ := by
      refine Subtype.ext ?_
      simp only [Z, MonoidHom.comp_apply, coe_conjPure, Subgroup.coe_mul, Subgroup.coe_inv,
        coe_pureLoop, ← hu, inv_inv]
      group
    refine Subtype.ext ?_
    simp only [D, MonoidHom.comp_apply, hz, map_mul, map_inv, coe_conjPure, Subgroup.coe_mul,
      Subgroup.coe_inv, pureDoubleLast_pureLoop, ← hP, inv_inv]
    group
  have hZ : ∀ x, forgetStrand (Fin.last m).castSucc (conjPureHom F⁻¹ x) =
      outerInclusion m (Z x) := fun x => by
    have hz : deleteStrand (Fin.last m).castSucc (conjPureHom F⁻¹ x) = Z x :=
      deleteStrand_conjPure (g' := (fromLast m e)⁻¹) (by
        rw [map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← he₁, inv_mul_cancel_left]) x
    refine Subtype.ext ?_
    rw [coe_forgetStrand, coe_outerInclusion, hz, Fin.val_castSucc, Fin.val_last,
      fromLast_succ le_rfl, fromLast_of_le le_rfl, map_one, one_mul]
  have hx : ∀ x, forgetStrand e.castSucc x = x → conjPureHom F (outerInclusion m (Z x)) = x :=
    fun x h => by rw [← hZ, hCe.inv, h, ← conjPure_mul_apply, mul_inv_cancel, conjPure_one_apply]
  refine ⟨D, fun x h₁ h₂ E φ hφ hE => ?_, fun x h₁ h₂ h₃ => ?_, fun x h₁ h₂ v hv => ?_,
    fun x h₁ h₂ => ?_, fun x h₁ h₂ => ?_⟩
  · obtain ⟨X, hX⟩ : ∃ X, conjPureHom F⁻¹ E = pureInclusion (m + 1) X := by
      refine ⟨deleteLast (m + 1) (conjPureHom F⁻¹ E), ?_⟩
      have := hCR.inv E
      rwa [hE, forgetStrand_last, MonoidHom.comp_apply, eq_comm] at this
    have key := closureClass_outerInclusion_eq_doubleLast X (Z x) (φ := φ ∘ toPerm F)
      (by rw [Function.comp_apply, hπR, hφ])
    have hcls : ∀ y, closureClass ((E * conjPureHom F y : pureBraidGroup (m + 2)) :
          BraidGroup (m + 2)) φ =
        closureClass ((pureInclusion (m + 1) X * y : pureBraidGroup (m + 2)) : BraidGroup (m + 2))
          (φ ∘ toPerm F) := fun y => by
      rw [← closureClass_conj ((E * conjPureHom F y : pureBraidGroup (m + 2)) :
          BraidGroup (m + 2)) F,
        ← hX]
      simp only [Subgroup.coe_mul, coe_conjPure, inv_inv]
      congr 1
      group
    nth_rw 1 [← hx x h₁]
    rw [hD, hcls, hcls]
    exact key
  · have h := hCR.inv x
    rw [h₃, ← congrArg (conjPureHom F⁻¹) (hx x h₁), ← conjPure_mul_apply, inv_mul_cancel,
      conjPure_one_apply, forgetStrand_last, MonoidHom.comp_apply,
      deleteLast_outerInclusion] at h
    rw [forgetStrand_last, MonoidHom.comp_apply] at h
    have hout : Z x = pureInclusion m (deleteLast m (Z x)) := by
      refine Function.LeftInverse.injective (f := pureInclusion (m + 1))
        (fun b => deleteLast_pureInclusion b) (Subtype.ext ?_)
      have h' := congrArg Subtype.val h
      rw [coe_outerInclusion, coe_pureInclusion, coe_pureInclusion] at h'
      rw [coe_pureInclusion, coe_pureInclusion, coe_pureInclusion]
      calc _ = (natGen (m + 2) m)⁻¹ * (natGen (m + 2) m *
            inclusion (m + 1).le_succ (Z x : BraidGroup (m + 1)) * (natGen (m + 2) m)⁻¹) *
              natGen (m + 2) m := by group
        _ = _ := by
          rw [← h', inclusion_inclusion, mul_assoc,
            (inclusion_commute_natGen _ le_rfl _).eq, inv_mul_cancel_left]
    rw [hD, hout, pureDoubleLast_pureInclusion,
      ← outerInclusion_pureInclusion, ← hout, hx x h₁]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := v) (y := e.castSucc) fun h => heS (h ▸ hv)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := e) fun h => hRS (by
      rw [h, Fin.succAbove_castSucc_self] at hv; exact hv)
    conv_rhs => rw [← h₂ _ hv]
    simp only [D, MonoidHom.comp_apply, deleteStrand_forgetStrand, ← forgetStrand_conjPure_toLast,
      ← forgetStrand_pureDoubleLast]
    have hC : CarriesForget T (e.castSucc.succAbove (e.succAbove i)) i.castSucc.castSucc := by
      intro y
      have hR : e.succ.succAbove (e.succAbove i) = e.castSucc.succAbove (e.succAbove i) := by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        split_ifs <;> simp at * <;> omega
      obtain ⟨g', hg⟩ := exists_toLast_mul_fromLast_succAbove e i
      have hι : CarriesForget (inclusion (m + 1).le_succ (toLast m e))
          (e.succAbove i).castSucc i.castSucc.castSucc := by
        refine carriesForget_of_mul_fromLast (g' := inclusion m.le_succ g') ?_
        rw [Fin.val_castSucc, Fin.val_castSucc, Fin.val_castSucc,
          fromLast_succ (Nat.le_of_lt_succ (e.succAbove i).2),
          fromLast_succ i.2.le, ← mul_assoc, ← map_mul, hg, Fin.val_castSucc, map_mul,
          mul_assoc, mul_assoc, inclusion_inclusion,
          (inclusion_commute_natGen (show m ≤ m + 2 by omega) le_rfl g').eq]
      rw [hT, neighboursToLast, conjPure_mul_apply, hι, ← Fin.val_succ,
        forgetStrand_conjPure_toLast,
        hR, ← conjPure_mul_apply]
    exact hC.inv _
  · have hU : ({(Fin.last m).castSucc, Fin.last (m + 1)} : Finset (Fin (m + 2))).map
        (toPerm F).toEmbedding = {e.castSucc, e.succ} := by
      simp [Finset.map_insert, hπe, hπR]
    conv_rhs => rw [← hx x h₁]
    rw [hD, ← hU, forgetStrands_conjPure F, forgetStrands_conjPure F _ (outerInclusion m (Z x))]
    refine congrArg (fun y => forgetStrands _ (conjPureHom F y)) ?_
    rw [forgetStrands_insert (by simp [Fin.castSucc_ne_last]),
      show ({Fin.last (m + 1)} : Finset (Fin (m + 2))) = insert _ ∅ from rfl,
      forgetStrands_insert (Finset.notMem_empty _), forgetStrands_empty]
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [forgetStrand_last, MonoidHom.comp_apply, MonoidHom.comp_apply, deleteLast_pureDoubleLast,
      MonoidHom.comp_apply, deleteLast_outerInclusion, forgetStrand_pureInclusion,
      forgetStrand_pureInclusion]
    exact congrArg _ (DFunLike.congr_fun (forgetStrand_self _) (Z x)).symm
  · have h := (slideCounts_pureDoubleLast (Z x)).conjPureHom F
    rwa [hπe, hπR, hx x h₁, ← hD] at h

/-! ### Any two strands -/

/-- The step of the moving strand to the right. -/
theorem exists_isRingSlide_step {j : ℕ} (hj : j < n) {R : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (ha : (R : ℕ) ≠ j) (hb : (R : ℕ) ≠ j + 1) (haS : (⟨j, by omega⟩ : Fin (n + 1)) ∉ S)
    (hRS : R ∉ S)
    (ih : ∀ S' : Finset (Fin (n + 1)), (⟨j + 1, by omega⟩ : Fin (n + 1)) ∉ S' → R ∉ S' →
      ∃ D, IsRingSlide ⟨j + 1, by omega⟩ R S' D) :
    ∃ D, IsRingSlide ⟨j, by omega⟩ R S D := by
  set a : Fin (n + 1) := ⟨j, by omega⟩
  set b : Fin (n + 1) := ⟨j + 1, by omega⟩
  have hR : Equiv.swap a b R = R :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne ha) (Fin.ne_of_val_ne hb)
  have hother : ∀ {g}, g = natGen (n + 1) j ∨ g = (natGen (n + 1) j)⁻¹ →
      ∀ v, v ≠ a → v ≠ b → CarriesForget g v (Equiv.swap a b v) := fun hg v h₁ h₂ => by
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have := carriesForget_natGen_of_ne hj (i := v) (fun h => h₁ (Fin.ext h))
      (fun h => h₂ (Fin.ext h))
    rcases hg with rfl | rfl
    exacts [this, this.inv]
  have main : ∀ {g}, (g = natGen (n + 1) j ∨ g = (natGen (n + 1) j)⁻¹) →
      (b ∈ S → CarriesForget g b a) →
      (∀ x, forgetStrand a x = x → (∀ v ∈ S, forgetStrand v x = x) →
        forgetStrand b (conjPureHom g x) = conjPureHom g x) →
      ∃ D, IsRingSlide a R S D := by
    intro g hg hbS he
    have hπ : toPerm g = Equiv.swap a b := by
      rcases hg with rfl | rfl
      · exact toPerm_natGen n hj
      · rw [map_inv, toPerm_natGen n hj, Equiv.swap_inv]
    obtain ⟨D, hD⟩ := ih (S.map (toPerm g).toEmbedding)
      (by simp [hπ, Finset.mem_map_equiv, Equiv.swap_apply_right, haS])
      (by simp [hπ, Finset.mem_map_equiv, Equiv.symm_swap, hR, hRS])
    refine ⟨_, IsRingSlide.of_conj g ?_ (fun v hv => ?_) ?_ (D := D) ?_⟩
    · rw [hπ]
      exact hother hg R (Fin.ne_of_val_ne ha) (Fin.ne_of_val_ne hb)
    · rw [hπ]
      by_cases hvb : v = b
      · subst hvb
        rw [Equiv.swap_apply_right]
        exact hbS hv
      · exact hother hg v (fun h => haS (h ▸ hv)) hvb
    · rw [hπ, Equiv.swap_apply_left]
      exact he
    · rw [hπ, Equiv.swap_apply_left, hR]
      exact hπ ▸ hD
  by_cases hbS : b ∈ S
  · refine main (.inl rfl) (fun _ => carriesForget_natGen_succ hj) fun x h₁ h₂ => ?_
    rw [conjPure_natGen_eq_self hj h₁ (h₂ b hbS), h₂ b hbS]
  · refine main (.inr rfl) (fun h => absurd h hbS) fun x h₁ _ => ?_
    rw [(carriesForget_natGen_succ hj).inv, h₁]

/-- Passing the last strand to the front behind and back in front commutes with the others. -/
theorem commute_toLast_mul_fromLast_zero (w : BraidGroup n) :
    Commute (toLast n 0 * fromLast n 0) (inclusion n.le_succ w) := by
  have key : ∀ i : Fin (n - 1),
      Commute (toLast n 0 * fromLast n 0) (inclusion n.le_succ (σ i)) := fun i => by
    rw [← natGen_of_lt i.2, inclusion_natGen _ i.2]
    refine (Commute.symm ?_)
    show natGen (n + 1) i * (toLast n 0 * fromLast n 0) = _
    rw [← mul_assoc, natGen_mul_toLast n (Nat.zero_le _) (by omega), mul_assoc,
      natGen_mul_fromLast (Nat.succ_pos _) (by omega), Nat.succ_eq_add_one, Nat.add_sub_cancel,
      mul_assoc]
  induction w using induction_on with
  | one => simp
  | σ_mul i b ih => rw [map_mul]; exact (key i).mul_right ih
  | inv_σ_mul i b ih => rw [map_mul, map_inv]; exact (key i).inv_right.mul_right ih

/-- A slide exists when the sliding strand comes before the ring. -/
theorem exists_isRingSlide_of_lt {e R : Fin n} (h : (e : ℕ) < R) (S : Finset (Fin n))
    (heS : e ∉ S) (hRS : R ∉ S) : ∃ D, IsRingSlide e R S D := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := e.2; omega⟩
  induction hd : (R : ℕ) - e generalizing e S with
  | zero => omega
  | succ d ih =>
    rcases (Nat.succ_le_of_lt h).eq_or_lt with he | he
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := R.2; omega⟩
      obtain ⟨e', rfl⟩ : ∃ e' : Fin (m + 1), e'.castSucc = e :=
        ⟨⟨e, by have := R.2; omega⟩, Fin.ext rfl⟩
      obtain rfl : R = e'.succ := Fin.ext (by simpa using he.symm)
      exact exists_isRingSlide_neighbour e' S heS hRS
    · exact exists_isRingSlide_step (j := (e : ℕ)) (by have := R.2; omega) (by omega) (by omega)
        heS hRS fun S' h₁ h₂ => ih (e := ⟨(e : ℕ) + 1, _⟩) he S' h₁ h₂ (by simp; omega)

/-- Every strand slides over every other, behind any of the remaining strands. -/
theorem exists_isRingSlide {e R : Fin n} (heR : e ≠ R) (S : Finset (Fin n)) (heS : e ∉ S)
    (hRS : R ∉ S) : ∃ D, IsRingSlide e R S D := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := e.2; omega⟩
  induction hd : k - (e : ℕ) generalizing e S with
  | zero =>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heR) with h | h
    · exact exists_isRingSlide_of_lt h S heS hRS
    obtain rfl : e = Fin.last k := Fin.ext (by have := e.2; simp; omega)
    set g := (toLast k ((0 : Fin (k + 1)) : ℕ))⁻¹ with hg
    have hπ : ∀ i : Fin k, toPerm g i.castSucc = i.succ := fun i => by
      rw [hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ← Fin.succAbove_zero,
        toPerm_toLast_succAbove]
    have hC : ∀ v, v ≠ Fin.last k → CarriesForget g v (toPerm g v) := fun v hv => by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hv
      rw [hπ, hg, ← Fin.succAbove_zero]
      exact CarriesForget.inv fun x => forgetStrand_conjPure_toLast 0 i x
    have hπlast : toPerm g (Fin.last k) = 0 := by
      rw [hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, toPerm_toLast]
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 heR.symm
    obtain ⟨D, hD⟩ := exists_isRingSlide_of_lt (e := (0 : Fin (k + 1))) (R := i.succ) (by simp)
      (S.map (toPerm g).toEmbedding)
      (by rw [← hπlast]; simpa [Finset.mem_map_equiv] using heS)
      (by rw [← hπ]; simpa [Finset.mem_map_equiv] using hRS)
    refine ⟨_, IsRingSlide.of_conj g (hC _ heR.symm) (fun v hv => hC v fun h => heS (h ▸ hv))
      (fun x h₁ _ => ?_) (D := D) (by rw [hπlast, hπ]; exact hD)⟩
    have hF : CarriesForget (fromLast k 0) (Fin.last k) 0 :=
      carriesForget_of_mul_fromLast (g' := 1)
        (by rw [map_one, mul_one, Fin.val_last, fromLast_of_le le_rfl, mul_one]; simp)
    have hgx : conjPureHom g x = conjPureHom (fromLast k 0) x := by
      refine Subtype.ext ?_
      obtain ⟨w, hw⟩ : ∃ w, (x : BraidGroup (k + 1)) = inclusion k.le_succ w := ⟨_, by
        rw [← h₁, forgetStrand_last, MonoidHom.comp_apply, coe_pureInclusion]⟩
      rw [coe_conjPure, coe_conjPure, hw, hg, Fin.val_zero]
      calc _ = (toLast k 0)⁻¹ * (inclusion k.le_succ w * (toLast k 0 * fromLast k 0)) *
            (fromLast k 0)⁻¹ := by group
        _ = _ := by rw [← (commute_toLast_mul_fromLast_zero w).eq]; group
    rw [hπlast, hgx, hF, h₁]
  | succ d ih =>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heR) with h | h
    · exact exists_isRingSlide_of_lt h S heS hRS
    exact exists_isRingSlide_step (j := (e : ℕ)) (by omega) (by omega) (by omega) heS hRS
      fun S' h₁ h₂ => ih (e := ⟨(e : ℕ) + 1, _⟩) (Fin.ne_of_val_ne (by simp; omega)) S' h₁ h₂
        (by simp; omega)

end Canon.BraidGroup

end
