/-
Two vectors of petals stacked, as one layered link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.JoinTangle
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.PetalBlocks
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.PetalSheets
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.SlantLegs
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.SqueezedUnion

/-!
# Stacked petals as a layered link

Placing the petals of `a` as the outer and those of `a'` as the inner strands of the row of `a + a'`
turns the union of the two squeezed nets into a layered link in the order of the block shuffle,
with the nested matching of the sum above the holes.

## Main results

* `Canon.BHMVPlanar.exists_initial_layering`
* `Canon.BHMVPlanar.mk_of_isBandedNet_petalRow`: the banded nets on the row of the sum.
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize petalNest rowMap outerPlace innerPlace blockShuffle)
open Canon.Skein (IsPlanarTangle)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {δ : R}

/-- A banded net on a row of petals with the nested caps has the vector of its matching. -/
theorem mk_of_isBandedNet_petalRow (hδ : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) {a : Fin g → ℕ}
    {N : ℕ} (h : N = petalSize a) {P : PlanarMatching 0 N} {c : ℕ}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : IsBandedNet (petalRow a ∘ Fin.cast h) P
      ((petalNest a).cast rfl h.symm).reflect c 0 L) :
    SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
      δ ^ c • petalVector A δ a (TL.diagram δ (P.cast rfl h)) := by
  subst h
  obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a P
  obtain ⟨L₁, hiso, hL₁⟩ := exists_banded (D := P) (E := petalNest a) (strictMono_petalRow a)
    (fun r => petalRow_clear a r) contDiff_id (fun t => by simp)
    (fun r t ht => by
      obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
      simp only [id, petalRow_place] at ht
      exact isClearAt_of_mem_uIcc_legX ht)
    (show (inSpace L₀).support = Skein.LineKink.framed (𝓡 3) (slabMap id) ''
      Skein.Encircling.planarLift (rowNet (petalRow a) P (petalNest a)) from hL₀)
  have key := IsBandedNet.pow_smul_mk_eq (A := A) hδ (strictMono_petalRow a).injective hL hL₁
  rw [show 0 + 0 = 0 from rfl, pow_zero, one_smul, add_zero] at key
  rw [key, show P.cast rfl rfl = P from rfl, petalVector_diagram hL₀,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso]

/-- Two tops on the outer and the inner places, apart in levels, join to the top of the sum. -/
theorem isTop_union {a a' : Fin g → ℕ} {V₁ V₂ : Set (ℝ × ℝ)}
    (h₁ : IsPlanarTangle (fun r => petalRow (a + a') (outerPlace a a' r)) Fin.elim0 (101 / 100)
      (8 / 5) V₁ (petalNest a).reflect 0)
    (h₂ : IsPlanarTangle (fun r => petalRow (a + a') (innerPlace a a' r)) Fin.elim0 (101 / 100)
      (8 / 5) V₂ (petalNest a').reflect 0)
    (hd : Disjoint V₁ V₂) (hb : ∀ q ∈ V₁ ∪ V₂, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5) :
    IsTop g (petalRow (a + a') ∘ Fin.cast (PlanarMatching.petalSize_add a a'))
      ((petalNest (a + a')).cast rfl (PlanarMatching.petalSize_add a a').symm).reflect
      (V₁ ∪ V₂) := by
  set h := PlanarMatching.petalSize_add a a'
  set em : Fin (petalSize a) ⊕ Fin (petalSize a') ≃ Fin (petalSize a + petalSize a') :=
    finSumFinEquiv.trans (blockShuffle a a')
  have hl : ∀ r, Fin.cast h (em (Sum.inl r)) = outerPlace a a' r := fun r => by
    simp [em, PlanarMatching.cast_blockShuffle]
  have hr : ∀ r, Fin.cast h (em (Sum.inr r)) = innerPlace a a' r := fun r => by
    simp [em, PlanarMatching.cast_blockShuffle]
  have hmap : ∀ p, rowMap ((petalNest (a + a')).cast rfl h.symm) p =
      Fin.cast h.symm (rowMap (petalNest (a + a')) (Fin.cast h p)) := fun p => by
    apply Sum.inr_injective (α := Fin 0)
    rw [← PlanarMatching.partner_inr_eq,
      show (Sum.inr p : Fin 0 ⊕ _) = Sum.map (Fin.cast rfl) (Fin.cast h.symm)
        (Sum.inr (Fin.cast h p)) from congrArg Sum.inr (Fin.ext rfl),
      PlanarMatching.cast_partner, PlanarMatching.partner_inr_eq]
    rfl
  have hpart : ∀ {k : ℕ} (E : PlanarMatching 0 k) (r : Fin k),
      E.reflect.partner (Sum.inl r) = Sum.inl (rowMap E r) := fun E r => by
    show (E.partner (Sum.inr r)).swap = _
    rw [PlanarMatching.partner_inr_eq]
    rfl
  refine ⟨8 / 5, ?_, hb⟩
  refine IsPlanarTangle.join em (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0))
    (D₁ := (petalNest a).reflect) (D₂ := (petalNest a').reflect) ?_ ?_ hd ?_ ?_
  · convert h₁ using 1
    exact funext fun r => congrArg (petalRow (a + a')) (hl r)
  · convert h₂ using 1
    exact funext fun r => congrArg (petalRow (a + a')) (hr r)
  · rintro (r | r)
    swap
    · exact r.elim0
    rw [Sum.map_inl, hpart, hpart, Sum.map_inl, hmap]
    refine congrArg Sum.inl (Fin.cast_injective h ?_)
    simp [hl, PlanarMatching.rowMap_petalNest_outerPlace]
  · rintro (r | r)
    swap
    · exact r.elim0
    rw [Sum.map_inl, hpart, hpart, Sum.map_inl, hmap]
    refine congrArg Sum.inl (Fin.cast_injective h ?_)
    simp [hr, PlanarMatching.rowMap_petalNest_innerPlace]

/-- **Stacked petals.** The stacking of two vectors of petals on matchings is the class of a layered
link in the order of the block shuffle with nothing but legs at the middle level. -/
theorem exists_initial_layering (a a' : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a))
    (D' : PlanarMatching 0 (petalSize a')) :
    ∃ (V : Set (ℝ × ℝ)) (b : ℝ) (μ : ℝ → ℝ) (T : Set (ℝ × ℝ))
      (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      IsTop g (petalRow (a + a') ∘ Fin.cast (PlanarMatching.petalSize_add a a'))
        ((petalNest (a + a')).cast rfl (PlanarMatching.petalSize_add a a').symm).reflect V ∧
      IsLayering D D' (petalRow (a + a') ∘ Fin.cast (PlanarMatching.petalSize_add a a')) V
        (blockShuffle a a') (petalRow (a + a') ∘ Fin.cast (PlanarMatching.petalSize_add a a')) b μ T
        (PlanarMatching.id _) 0 L ∧
      SkeinModule.union₂ R A (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
          (isOrientationPreserving_upperSqueeze g) (contMDiff_lowerSqueeze g)
          (lowerSqueeze_injective g) (isOrientationPreserving_lowerSqueeze g)
          (disjoint_range_upperSqueeze_lowerSqueeze g)
          (petalVector A δ a (TL.diagram δ D)) (petalVector A δ a' (TL.diagram δ D')) =
        SkeinModule.mk (standardHandlebodyOrientation [g]) R A L := by
  set h := PlanarMatching.petalSize_add a a'
  set y : Fin (petalSize a + petalSize a') → ℝ := petalRow (a + a') ∘ Fin.cast h with hy
  set u : Fin (petalSize a) → ℝ := fun r => petalRow (a + a') (outerPlace a a' r) with hu
  set v : Fin (petalSize a') → ℝ := fun r => petalRow (a + a') (innerPlace a a' r) with hv
  have hym : StrictMono y := (strictMono_petalRow _).comp (Fin.cast_strictMono h)
  have huv : ∀ r r', u r ≠ v r' := fun r r' e => PlanarMatching.outerPlace_ne_innerPlace a a' r r'
    ((strictMono_petalRow _).injective e)
  have huy : (fun r => y (blockShuffle a a' (Fin.castAdd (petalSize a') r))) = u :=
    funext fun r => by simp [hy, hu, PlanarMatching.cast_blockShuffle]
  have hvy : (fun r => y (blockShuffle a a' (Fin.natAdd (petalSize a) r))) = v :=
    funext fun r => by simp [hy, hv, PlanarMatching.cast_blockShuffle]
  have hyr : ∀ p, y p ∈ range u ∪ range v := fun p => by
    obtain ⟨q, rfl⟩ := (blockShuffle a a').surjective p
    induction q using Fin.addCases with
    | left r => exact .inl ⟨r, (congrFun huy r).symm⟩
    | right r => exact .inr ⟨r, (congrFun hvy r).symm⟩
  have hside₁ : ∀ x, ∃ j s, ∃ (i : Fin (a j)) (i' : Fin ((a + a') j)),
      x = PlanarMatching.petalPlace a j s i ∧
        outerPlace a a' x = PlanarMatching.petalPlace (a + a') j s i' := fun x => by
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a x
    exact ⟨j, s, i, _, rfl, PlanarMatching.outerPlace_petalPlace a a' j s i⟩
  have hside₂ : ∀ x, ∃ j s, ∃ (i : Fin (a' j)) (i' : Fin ((a + a') j)),
      x = PlanarMatching.petalPlace a' j s i ∧
        innerPlace a a' x = PlanarMatching.petalPlace (a + a') j s i' := fun x => by
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a' x
    exact ⟨j, s, i, _, rfl, PlanarMatching.innerPlace_petalPlace a a' j s i⟩
  obtain ⟨L₁, U₁, V₁, hv₁, hL₁, hU₁, hV₁, hb₁⟩ := exists_petalSheet (R := R) (A := A) (δ := δ)
    (PlanarMatching.strictMono_outerPlace a a') hside₁ D (lo₁ := 5 / 4) (hi₁ := 3 / 2)
    (by norm_num) (by norm_num) le_rfl
  obtain ⟨L₂, U₂, V₂, hv₂, hL₂, hU₂, hV₂, hb₂⟩ := exists_petalSheet (R := R) (A := A) (δ := δ)
    (PlanarMatching.strictMono_innerPlace a a') hside₂ D' (lo₁ := 11 / 10) (hi₁ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hmemy : ∀ p, y p ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) := fun p =>
    ⟨(petalRow_clear (a + a') (Fin.cast h p)).1, (petalRow_clear (a + a') (Fin.cast h p)).2.1⟩
  set W₁ := legSegments u (101 / 100) (5 / 4) ∪ V₁ with hW₁
  set W₂ := legSegments v (101 / 100) (11 / 10) ∪ V₂ with hW₂
  have hW₁t : IsPlanarTangle u Fin.elim0 (101 / 100) (8 / 5) W₁ (petalNest a).reflect 0 := by
    have := (isPlanarTangle_legSegments (x := u) ((strictMono_petalRow _).comp
      (PlanarMatching.strictMono_outerPlace a a')).injective
      (show (101 / 100 : ℝ) < 5 / 4 by norm_num)).stack (by norm_num) (by norm_num)
        ((strictMono_petalRow _).comp (PlanarMatching.strictMono_outerPlace a a')).injective hV₁
    rwa [PlanarMatching.id_comp, PlanarMatching.loopCount_id_left] at this
  have hW₂t : IsPlanarTangle v Fin.elim0 (101 / 100) (8 / 5) W₂ (petalNest a').reflect 0 := by
    have := (isPlanarTangle_legSegments (x := v) ((strictMono_petalRow _).comp
      (PlanarMatching.strictMono_innerPlace a a')).injective
      (show (101 / 100 : ℝ) < 11 / 10 by norm_num)).stack (by norm_num) (by norm_num)
        ((strictMono_petalRow _).comp (PlanarMatching.strictMono_innerPlace a a')).injective hV₂
    rwa [PlanarMatching.id_comp, PlanarMatching.loopCount_id_left] at this
  have hd : Disjoint W₁ W₂ := Set.disjoint_left.2 fun q hq₁ hq₂ => by
    have hlow : q.2 ≤ 6 / 5 := by
      rcases hq₂ with hq₂ | hq₂
      exacts [by linarith [hq₂.1.2], (hb₂ q hq₂).2.1]
    rcases hq₁ with ⟨-, r, hr⟩ | hq₁
    swap
    · linarith [(hb₁ q hq₁).1]
    rcases hq₂ with ⟨-, r', hr'⟩ | hq₂
    · exact huv r r' (hr.symm.trans hr')
    obtain ⟨-, -, r', hX₁, hX₂⟩ := hb₂ q hq₂
    rw [hr] at hX₁ hX₂
    have hP := strictMono_petalRow (a + a')
    set o := outerPlace a a' r
    have hne : ∀ x', o ≠ innerPlace a a' x' := PlanarMatching.outerPlace_ne_innerPlace a a' r
    rcases le_total (innerPlace a a' r') (innerPlace a a' (rowMap (petalNest a') r')) with e | e
    · rw [min_eq_left (hP.monotone e)] at hX₁
      rw [max_eq_right (hP.monotone e)] at hX₂
      exact PlanarMatching.not_between_innerPlace a a' r r'
        (lt_of_le_of_ne (hP.le_iff_le.1 hX₁) (hne r').symm)
        (lt_of_le_of_ne (hP.le_iff_le.1 hX₂) (hne _))
    · rw [min_eq_right (hP.monotone e)] at hX₁
      rw [max_eq_left (hP.monotone e)] at hX₂
      refine PlanarMatching.not_between_innerPlace a a' r (rowMap (petalNest a') r')
        (lt_of_le_of_ne (hP.le_iff_le.1 hX₁) (hne _).symm) ?_
      rw [PlanarMatching.rowMap_involutive (petalNest a') r']
      exact lt_of_le_of_ne (hP.le_iff_le.1 hX₂) (hne r')
  have hbound : ∀ q ∈ W₁ ∪ W₂, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5 := by
    have hc : ∀ {p p' : Fin (petalSize (a + a'))} {X : ℝ},
        X ∈ uIcc (petalRow (a + a') p) (petalRow (a + a') p') → 0 < X ∧ X < 3 * g + 6 / 5 :=
      fun {p p' X} hX => ⟨(lt_min (petalRow_clear _ p).1 (petalRow_clear _ p').1).trans_le hX.1,
        hX.2.trans_lt (max_lt (petalRow_clear _ p).2.1 (petalRow_clear _ p').2.1)⟩
    rintro q ((⟨⟨l₁, l₂⟩, r, hr⟩ | hq) | (⟨⟨l₁, l₂⟩, r, hr⟩ | hq))
    · rw [hr]
      exact ⟨(hc (p' := outerPlace a a' r) left_mem_uIcc).1, (hc (p' := outerPlace a a' r) left_mem_uIcc).2,
        abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨l₁, l₂, r, hX⟩ := hb₁ q hq
      exact ⟨(hc hX).1, (hc hX).2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rw [hr]
      exact ⟨(hc (p' := innerPlace a a' r) left_mem_uIcc).1, (hc (p' := innerPlace a a' r) left_mem_uIcc).2,
        abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨l₁, l₂, r, hX⟩ := hb₂ q hq
      exact ⟨(hc hX).1, (hc hX).2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨K, hK, hKe⟩ := hL₁.exists_squeezed_union (R := R) (A := A) hL₂
  -- the share
  set μ : ℝ → ℝ := fun t => Real.smoothTransition ((-(1015 / 1000) - t) * 100) with hμdef
  have hμ0 : ∀ t, -(1015 / 1000) ≤ t → μ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hμ1 : ∀ t ≤ -(1025 / 1000), μ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hμc : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hμI : ∀ t, μ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsplit : ∀ {k : ℕ} (x : Fin k → ℝ) (U V : Set (ℝ × ℝ)) {l : ℝ}, 101 / 100 ≤ l →
      U ∪ legSegments x (-(103 / 100)) l ∪ V = (U ∪ legSegments x (-(103 / 100)) (-(1015 / 1000))) ∪
        (legSegments x (-(1015 / 1000)) (101 / 100) ∪ (legSegments x (101 / 100) l ∪ V)) := by
    intro k x U V l hl
    rw [legSegments_split x (by norm_num : -(103 / 100) ≤ -(1015 / 1000 : ℝ)) (by linarith),
      legSegments_split x (lo := -(1015 / 1000)) (b₂ := 101 / 100) (by norm_num) hl]
    simp only [union_assoc]
  rw [hsplit u U₁ V₁ (by norm_num), hsplit v U₂ V₂ (by norm_num)] at hK
  set S₁ := U₁ ∪ legSegments u (-(103 / 100)) (-(1015 / 1000)) with hS₁
  set S₂ := U₂ ∪ legSegments v (-(103 / 100)) (-(1015 / 1000)) with hS₂
  set M₁ := legSegments u (-(1015 / 1000)) (101 / 100) ∪ W₁ with hM₁
  set M₂ := legSegments v (-(1015 / 1000)) (101 / 100) ∪ W₂ with hM₂
  have hhigh : ∀ p, p ∈ M₁ ∨ p ∈ M₂ → μ p.2 = 0 := fun p hp => hμ0 _ (by
    rcases hp with (hp | hp) | (hp | hp)
    exacts [hp.1.1, by linarith [(hW₁t.level_mem hp).1], hp.1.1,
      by linarith [(hW₂t.level_mem hp).1]])
  have hlow : ∀ p, p ∈ S₁ ∨ p ∈ S₂ → p.2 ≤ -(1015 / 1000) := fun p hp => by
    rcases hp with (hp | hp) | (hp | hp)
    exacts [by linarith [(hU₁.level_mem hp).2], hp.1.2, by linarith [(hU₂.level_mem hp).2], hp.1.2]
  obtain ⟨L, hiso, hL⟩ := hK.exists_flattened hμc hμI (by
    rintro p ⟨hp, hp0 : μ (p 1) = 0⟩ q ⟨hq, -⟩ e
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    simp only at e0 e1
    suffices e2 : p 2 = q 2 by
      ext i
      fin_cases i
      exacts [e0, e1, e2]
    simp only [mem_union, mem_lifted] at hp hq
    rw [← e0, ← e1] at hq
    have hb : -(1025 / 1000 : ℝ) < p 1 := by
      by_contra hn
      rw [hμ1 _ (not_lt.1 hn)] at hp0
      exact one_ne_zero hp0
    have hx : ∀ {w : Fin (petalSize a) → ℝ} {U : Set (ℝ × ℝ)} {E : PlanarMatching 0 (petalSize a)},
        IsSheet w E U → (p 0, p 1) ∉ U := fun hU h' => by
      linarith [(hU.level_mem h').2, show ((p 0, p 1) : ℝ × ℝ).2 = p 1 from rfl]
    have hfalse : (p 0, p 1) ∈ S₁ ∪ M₁ → (p 0, p 1) ∈ S₂ ∪ M₂ → False := by
      intro h₁ h₂
      have g₁ : (∃ r, p 0 = u r) ∧ p 1 ≤ 101 / 100 ∨ (p 0, p 1) ∈ W₁ := by
        rcases h₁ with (h' | h') | (h' | h')
        · exact absurd h' (hx hU₁)
        · exact .inl ⟨h'.2, h'.1.2.trans (by norm_num)⟩
        · exact .inl ⟨h'.2, h'.1.2⟩
        · exact .inr h'
      have g₂ : (∃ r, p 0 = v r) ∧ p 1 ≤ 101 / 100 ∨ (p 0, p 1) ∈ W₂ := by
        rcases h₂ with (h' | h') | (h' | h')
        · linarith [(hU₂.level_mem h').2, show ((p 0, p 1) : ℝ × ℝ).2 = p 1 from rfl]
        · exact .inl ⟨h'.2, h'.1.2.trans (by norm_num)⟩
        · exact .inl ⟨h'.2, h'.1.2⟩
        · exact .inr h'
      have end₁ : (p 0, p 1) ∈ W₁ → p 1 ≤ 101 / 100 → ∃ r, p 0 = u r := fun h' h'' => by
        have he : ((p 0, p 1) : ℝ × ℝ).2 = 101 / 100 := le_antisymm h'' (hW₁t.level_mem h').1
        exact (hW₁t.eq_low (by norm_num) h' he).imp fun r e => congrArg Prod.fst e
      have end₂ : (p 0, p 1) ∈ W₂ → p 1 ≤ 101 / 100 → ∃ r, p 0 = v r := fun h' h'' => by
        have he : ((p 0, p 1) : ℝ × ℝ).2 = 101 / 100 := le_antisymm h'' (hW₂t.level_mem h').1
        exact (hW₂t.eq_low (by norm_num) h' he).imp fun r e => congrArg Prod.fst e
      rcases g₁ with ⟨⟨r, hr⟩, hl⟩ | g₁ <;> rcases g₂ with ⟨⟨r', hr'⟩, hl'⟩ | g₂
      · exact huv r r' (hr.symm.trans hr')
      · obtain ⟨r', hr'⟩ := end₂ g₂ hl
        exact huv r r' (hr.symm.trans hr')
      · obtain ⟨r, hr⟩ := end₁ g₁ hl'
        exact huv r r' (hr.symm.trans hr')
      · exact Set.disjoint_left.1 hd g₁ g₂
    rcases hp with ⟨hp, hp2⟩ | ⟨hp, hp2⟩ <;> rcases hq with ⟨hq, hq2⟩ | ⟨hq, hq2⟩ <;> rw [hp2, hq2]
    exacts [(hfalse hp hq).elim, (hfalse hq hp).elim])
  set T := legSegments y (-(1015 / 1000)) (-(101 / 100))
  refine ⟨W₁ ∪ W₂, -(1015 / 1000), μ, T, L, isTop_union hW₁t hW₂t hd hbound,
    { mono := hym
      range_mem := hmemy
      lt_top := by norm_num
      contDiff := hμc
      mem_unit := hμI
      eq_one := ⟨-(1025 / 1000), by norm_num, hμ1⟩
      eq_zero := hμ0
      middle := isPlanarTangle_legSegments hym.injective (by norm_num)
      middle_mem := fun q ⟨_, r, hr⟩ => hr ▸ hmemy r
      sheets := ⟨U₁, U₂, by rw [huy]; exact hU₁, by rw [hvy]; exact hU₂, ?_⟩ },
    by rw [hv₁, hv₂, hKe, SkeinModule.mk_eq_mk_of_isIsotopic hiso]⟩
  rw [huy, hvy]
  refine hL.trans (congrArg _ ?_)
  have hh : ∀ (c : ℝ) (ε : ℝ) (S M : Set (ℝ × ℝ)), c = 1 / 2 + ε / 16 →
      (∀ p ∈ M, μ p.2 = 0) →
      flattenMap μ '' lifted (fun _ => c) (S ∪ M) =
        lifted (sheetHeight ε μ) S ∪ lifted (fun _ => 1 / 2) M := fun c ε S M hc hM => by
    rw [lifted_union, image_union, flattenMap_lifted, flattenMap_lifted]
    congr 1 <;> refine lifted_congr fun p hp => ?_
    · simp [sheetHeight, hc]; ring
    · rw [hM p hp]; ring
  rw [image_union, hh _ 1 _ _ (by norm_num) fun p hp => hhigh p (.inl hp),
    hh _ (-1) _ _ (by norm_num) fun p hp => hhigh p (.inr hp), layeredSet,
    union_union_union_comm, ← lifted_union]
  congr 2
  ext p
  simp only [hM₁, hM₂, hW₁, hW₂, mem_union, T, legSegments, middleLegs, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ((⟨⟨c₁, c₂⟩, r, hr⟩ | hp) | (⟨⟨c₁, c₂⟩, r, hr⟩ | hp))
    · have hmem : ∃ p', p.1 = y p' :=
        ⟨blockShuffle a a' (Fin.castAdd _ r), hr.trans (congrFun huy r).symm⟩
      rcases le_total p.2 (-(101 / 100)) with e | e
      exacts [.inl ⟨⟨c₁, e⟩, hmem⟩, .inr (.inl ⟨hmem, abs_le.2 ⟨e, c₂⟩⟩)]
    · exact .inr (.inr (.inl hp))
    · have hmem : ∃ p', p.1 = y p' :=
        ⟨blockShuffle a a' (Fin.natAdd _ r), hr.trans (congrFun hvy r).symm⟩
      rcases le_total p.2 (-(101 / 100)) with e | e
      exacts [.inl ⟨⟨c₁, e⟩, hmem⟩, .inr (.inl ⟨hmem, abs_le.2 ⟨e, c₂⟩⟩)]
    · exact .inr (.inr (.inr hp))
  · rintro (⟨⟨c₁, c₂⟩, p', hp⟩ | ⟨⟨p', hp⟩, hl⟩ | hp | hp)
    · rcases hyr p' with ⟨r, hr⟩ | ⟨r, hr⟩
      exacts [.inl (.inl ⟨⟨c₁, by linarith⟩, r, hp.trans hr.symm⟩),
        .inr (.inl ⟨⟨c₁, by linarith⟩, r, hp.trans hr.symm⟩)]
    · obtain ⟨l₁, l₂⟩ := abs_le.1 hl
      rcases hyr p' with ⟨r, hr⟩ | ⟨r, hr⟩
      exacts [.inl (.inl ⟨⟨by linarith, l₂⟩, r, hp.trans hr.symm⟩),
        .inr (.inl ⟨⟨by linarith, l₂⟩, r, hp.trans hr.symm⟩)]
    · exact .inl (.inr hp)
    · exact .inr (.inr hp)

end Canon.BHMVPlanar

end
