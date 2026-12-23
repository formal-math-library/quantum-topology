/-
Maps given by coefficients that are chain maps up to a given multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone

/-!
# Chain maps up to a multiplicity

A comparison of diagrams often controls only finitely many multiplicities at a time: the counts
of nearby structures agree for each multiplicity on a neighbourhood that depends on it.  We say
that two differentials are equivalent up to `N` when in both directions there are coefficients
that commute with them in multiplicities up to `N` and are bijective on hat homology.  This
relation is transitive, and over a Noetherian ring, such as the integers or a field, two
differentials that are equivalent up to every `N` have a chain map of all multiplicities that is
bijective on hat homology, so isomorphic `HF⁺`.

## Main definitions

* `FloerAnalysis.FlavourLevels.IsEquivUpTo N c c' f`: the coefficients `f` give an equivalence up
  to `N`.
* `FloerAnalysis.FlavourLevels.AreEquivalentUpTo N c c'`: there are such maps in both directions.

## Main results

* `FloerAnalysis.FlavourLevels.AreEquivalentUpTo.trans`: transitivity.
* `FloerAnalysis.FlavourLevels.AreEquivalentUpTo.of_eq`: counts that agree up to `N`.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_plus`: isomorphic `HF⁺` from all `N`.
-/

open HeegaardFloer Set
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' H : Type*}

/-- The coefficients determine the map on the levels of `+`. -/
theorem eq_of_levelMap_plus_eq [Finite G'] {a b : G → G' → ℤ → R}
    (ha : ∀ x y n, n < 0 → a x y n = 0) (hb : ∀ x y n, n < 0 → b x y n = 0)
    (h : levelMap a Flavour.plus.levels = levelMap b Flavour.plus.levels) : a = b := by
  refine funext₃ fun x y n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [ha _ _ _ hn, hb _ _ _ hn]
  have := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (x, ⟨n, hn⟩) 1))
    (y, ⟨0, le_refl (0 : ℤ)⟩)
  simpa [levelMap_single_apply (isSummable_hat_plus ha).2,
    levelMap_single_apply (isSummable_hat_plus hb).2] using this

/-- A convolution vanishes for negative multiplicities. -/
theorem convolve_of_neg (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (x : G) (z : G'') {n : ℤ}
    (hn : n < 0) : convolve a b x z n = 0 := by
  simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]

/-- A convolution in a multiplicity depends on the coefficients up to it. -/
theorem convolve_congr {a a' : G → G' → ℤ → R} {b b' : G' → G'' → ℤ → R} {n : ℤ}
    (ha : ∀ x y k, k ≤ n → a x y k = a' x y k) (hb : ∀ y z k, k ≤ n → b y z k = b' y z k)
    (x : G) (z : G'') : convolve a b x z n = convolve a' b' x z n :=
  finsum_congr fun y => Finset.sum_congr rfl fun k hk => by
    have hk := Finset.mem_Icc.1 hk
    rw [ha x y k hk.2, hb y z (n - k) (by omega)]

/-- The composite of two maps on the levels of hat or of `+` is given by their convolution. -/
theorem levelMap_comp_hat_plus [Finite G'] [Finite G''] {a : G → G' → ℤ → R}
    {b : G' → G'' → ℤ → R} (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hb : ∀ x y n, n < 0 → b x y n = 0) :
    levelMap b Flavour.hat.levels ∘ₗ levelMap a Flavour.hat.levels =
        levelMap (convolve a b) Flavour.hat.levels ∧
      levelMap b Flavour.plus.levels ∘ₗ levelMap a Flavour.plus.levels =
        levelMap (convolve a b) Flavour.plus.levels := by
  have := ordConnected_levels Flavour.hat
  have := ordConnected_levels Flavour.plus
  have hab := fun x z (n : ℤ) (hn : n < 0) => convolve_of_neg a b x z hn
  exact ⟨levelMap_comp ha hb (isSummable_hat_plus ha).1 (isSummable_hat_plus hb).1
      (isSummable_hat_plus hab).1,
    levelMap_comp ha hb (isSummable_hat_plus ha).2 (isSummable_hat_plus hb).2
      (isSummable_hat_plus hab).2⟩

/-- Convolution is associative. -/
theorem convolve_assoc [Finite G'] [Finite G''] [Finite H] {a : G → G' → ℤ → R}
    {b : G' → G'' → ℤ → R} {e : G'' → H → ℤ → R} (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hb : ∀ x y n, n < 0 → b x y n = 0) (he : ∀ x y n, n < 0 → e x y n = 0) :
    convolve (convolve a b) e = convolve a (convolve b e) := by
  refine eq_of_levelMap_plus_eq (fun x y n => convolve_of_neg _ _ x y)
    (fun x y n => convolve_of_neg _ _ x y) ?_
  rw [← (levelMap_comp_hat_plus (fun x y n => convolve_of_neg a b x y) he).2,
    ← (levelMap_comp_hat_plus ha fun x y n => convolve_of_neg b e x y).2,
    ← (levelMap_comp_hat_plus ha hb).2, ← (levelMap_comp_hat_plus hb he).2, LinearMap.comp_assoc]

/-- On hat only the multiplicity zero matters. -/
theorem levelMap_hat_congr {a b : G → G' → ℤ → R} (h : ∀ x y, a x y 0 = b x y 0) :
    levelMap a Flavour.hat.levels = levelMap b Flavour.hat.levels := by
  unfold levelMap
  refine congrArg _ (funext fun p => finsum_congr fun q => ?_)
  have hp : (p.2 : ℤ) = 0 := p.2.2
  have hq : (q.2 : ℤ) = 0 := q.2.2
  rw [hp, hq, sub_zero, h]

/-- The coefficients `f` are bijective from the hat homology of `c` onto that of `c'`. -/
def IsHatBijective (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) (f : G → G' → ℤ → R) : Prop :=
  (∀ v, levelMap c Flavour.hat.levels v = 0 →
    levelMap f Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
      v ∈ LinearMap.range (levelMap c Flavour.hat.levels)) ∧
  ∀ w, levelMap c' Flavour.hat.levels w = 0 → ∃ v,
    levelMap c Flavour.hat.levels v = 0 ∧
      levelMap f Flavour.hat.levels v - w ∈ LinearMap.range (levelMap c' Flavour.hat.levels)

/-- The coefficients `f` commute with those of two differentials in the multiplicities up to `N`
and are bijective on hat homology. -/
structure IsEquivUpTo (N : ℕ) (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) (f : G → G' → ℤ → R) :
    Prop where
  /-- There are no negative multiplicities. -/
  eq_zero_of_neg : ∀ x y n, n < 0 → f x y n = 0
  /-- The commutation in multiplicities up to `N`. -/
  comm : ∀ x y (n : ℤ), n ≤ N → convolve f c' x y n = convolve c f x y n
  /-- Bijectivity on hat homology. -/
  isHatBijective : IsHatBijective c c' f

/-- The differentials `c` and `c'` have maps in both directions that are equivalences up to `N`. -/
def AreEquivalentUpTo (N : ℕ) (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) : Prop :=
  (∃ f, IsEquivUpTo N c c' f) ∧ ∃ g, IsEquivUpTo N c' c g

variable {N : ℕ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}

/-- On hat the coefficients of negative multiplicities do not matter. -/
theorem levelMap_hat_cut (a : G → G' → ℤ → R) :
    levelMap a Flavour.hat.levels =
      levelMap (fun x y n => if n < 0 then 0 else a x y n) Flavour.hat.levels :=
  levelMap_hat_congr fun _ _ => (if_neg (lt_irrefl 0)).symm

/-- Cut coefficients vanish for negative multiplicities. -/
theorem cut_neg (a : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) (hn : n < 0) :
    (if n < 0 then 0 else a x y n) = 0 :=
  if_pos hn

/-- On hat two maps commute with the differentials when their coefficients of multiplicity zero
do. -/
theorem levelMap_hat_comm [Finite G] [Finite G'] {f : G → G' → ℤ → R}
    (h : ∀ x y, convolve f c' x y 0 = convolve c f x y 0) (v : G × Flavour.hat.levels →₀ R) :
    levelMap c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f Flavour.hat.levels (levelMap c Flavour.hat.levels v) := by
  rw [levelMap_hat_cut c, levelMap_hat_cut c', levelMap_hat_cut f, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    (levelMap_comp_hat_plus (cut_neg f) (cut_neg c')).1, (levelMap_comp_hat_plus (cut_neg c) (cut_neg f)).1,
    levelMap_hat_congr fun x y => ?_]
  simpa [convolve] using h x y

/-- A map up to `N` commutes on hat. -/
theorem IsEquivUpTo.hat_comm [Finite G] [Finite G'] {f : G → G' → ℤ → R}
    (h : IsEquivUpTo N c c' f) (v : G × Flavour.hat.levels →₀ R) :
    levelMap c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f Flavour.hat.levels (levelMap c Flavour.hat.levels v) :=
  levelMap_hat_comm (fun x y => h.comm x y 0 (by omega)) v

/-- Maps up to `N` compose. -/
theorem IsEquivUpTo.comp [Finite G] [Finite G'] [Finite G''] {f : G → G' → ℤ → R}
    {g : G' → G'' → ℤ → R} (hf : IsEquivUpTo N c c' f) (hg : IsEquivUpTo N c' c'' g)
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) : IsEquivUpTo N c c'' (convolve f g) where
  eq_zero_of_neg x y n := convolve_of_neg f g x y
  comm x y n hn := by
    rw [convolve_assoc hf.eq_zero_of_neg hg.eq_zero_of_neg hc'',
      convolve_congr (fun _ _ _ _ => rfl) (fun a b k hk => hg.comm a b k (hk.trans hn)) x y,
      ← convolve_assoc hf.eq_zero_of_neg hc' hg.eq_zero_of_neg,
      convolve_congr (fun a b k hk => hf.comm a b k (hk.trans hn)) (fun _ _ _ _ => rfl) x y,
      convolve_assoc hc hf.eq_zero_of_neg hg.eq_zero_of_neg]
  isHatBijective := by
    obtain ⟨hfi, hfs⟩ := hf.isHatBijective
    obtain ⟨hgi, hgs⟩ := hg.isHatBijective
    have e : ∀ v, levelMap (convolve f g) Flavour.hat.levels v =
        levelMap g Flavour.hat.levels (levelMap f Flavour.hat.levels v) := fun v =>
      (LinearMap.congr_fun
        (levelMap_comp_hat_plus hf.eq_zero_of_neg hg.eq_zero_of_neg).1 v).symm
    refine ⟨fun v hv hr => hfi v hv (hgi _ ?_ (e v ▸ hr)), fun w hw => ?_⟩
    · rw [hf.hat_comm, hv, map_zero]
    · obtain ⟨u, hu, hu'⟩ := hgs w hw
      obtain ⟨v, hv, t, ht⟩ := hfs u hu
      refine ⟨v, hv, ?_⟩
      rw [e, show levelMap g Flavour.hat.levels (levelMap f Flavour.hat.levels v) - w =
        levelMap g Flavour.hat.levels (levelMap f Flavour.hat.levels v - u) +
          (levelMap g Flavour.hat.levels u - w) by rw [map_sub]; abel, ← ht]
      refine add_mem ⟨levelMap g Flavour.hat.levels t, ?_⟩ hu'
      rw [hg.hat_comm]

/-- Equivalence up to `N` is symmetric. -/
theorem AreEquivalentUpTo.symm (h : AreEquivalentUpTo N c c') : AreEquivalentUpTo N c' c :=
  And.symm h

/-- Equivalence up to `N` is transitive. -/
theorem AreEquivalentUpTo.trans [Finite G] [Finite G'] [Finite G'']
    (h : AreEquivalentUpTo N c c') (h' : AreEquivalentUpTo N c' c'')
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) : AreEquivalentUpTo N c c'' := by
  obtain ⟨⟨f, hf⟩, g, hg⟩ := h
  obtain ⟨⟨f', hf'⟩, g', hg'⟩ := h'
  exact ⟨⟨_, hf.comp hf' hc hc' hc''⟩, _, hg'.comp hg hc'' hc' hc⟩

/-- A chain map of all multiplicities is one up to each. -/
theorem IsEquivUpTo.of_convolve_eq {f : G → G' → ℤ → R} (hf : ∀ x y n, n < 0 → f x y n = 0)
    (h : convolve f c' = convolve c f) (hbij : IsHatBijective c c' f) : IsEquivUpTo N c c' f :=
  ⟨hf, fun x y n _ => congrFun (congrFun (congrFun h x) y) n, hbij⟩

section Bijection

/-- The coefficients of a map of generators, of multiplicity zero. -/
def mapCoeff (R : Type*) [CommRing R] (e : G → G') (x : G) (y : G') (n : ℤ) : R :=
  open Classical in if e x = y ∧ n = 0 then 1 else 0

/-- A convolution after a map of generators. -/
theorem convolve_mapCoeff_left (e : G → G') (b : G' → G'' → ℤ → R) (x : G) (z : G'') {n : ℤ}
    (hn : 0 ≤ n) : convolve (mapCoeff R e) b x z n = b (e x) z n := by
  classical
  rw [convolve, finsum_eq_single _ (e x) fun y hy => Finset.sum_eq_zero fun k _ => by
    simp [mapCoeff, hy.symm], Finset.sum_eq_single 0]
  · simp [mapCoeff]
  · intro k _ hk
    simp [mapCoeff, hk]
  · exact fun h => absurd (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) h

/-- A convolution before a bijection of generators. -/
theorem convolve_mapCoeff_right (e : G ≃ G') (a : G'' → G → ℤ → R) (x : G'') (z : G') {n : ℤ}
    (hn : 0 ≤ n) : convolve a (mapCoeff R e) x z n = a x (e.symm z) n := by
  classical
  rw [convolve, finsum_eq_single _ (e.symm z) fun y hy => Finset.sum_eq_zero fun k _ => ?_,
    Finset.sum_eq_single n]
  · simp [mapCoeff]
  · intro k _ hk
    simp [mapCoeff, sub_eq_zero, Ne.symm hk]
  · exact fun h => absurd (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) h
  · simp [mapCoeff, show e y ≠ z from fun h => hy (by simp [← h])]

/-- The map of a bijection of generators on hat renames the generators. -/
theorem levelMap_mapCoeff_hat [Finite G'] (e : G ≃ G') (v : G × Flavour.hat.levels →₀ R) :
    levelMap (mapCoeff R e) Flavour.hat.levels v =
      Finsupp.domLCongr (R := R) (Equiv.prodCongrLeft fun _ => e) v := by
  classical
  have hneg : ∀ x y n, n < 0 → mapCoeff R e x y n = 0 := fun x y n hn => by
    simp [mapCoeff, hn.ne]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    obtain rfl : i = 0 := hi
    refine Finsupp.ext fun ⟨y, j, hj⟩ => ?_
    obtain rfl : j = 0 := hj
    rw [levelMap_single_apply (isSummable_hat_plus hneg).1]
    simp [mapCoeff, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_single, Finsupp.single_apply]

/-- A bijection of generators that carries the coefficients up to `N` is an equivalence up to
`N`. -/
theorem isEquivUpTo_mapCoeff [Finite G] [Finite G'] (e : G ≃ G')
    (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N → c' (e x) (e y) n = c x y n) :
    IsEquivUpTo N c c' (mapCoeff R e) := by
  have hneg : ∀ x y n, n < 0 → mapCoeff R e x y n = 0 := fun x y n hn => by
    simp [mapCoeff, hn.ne]
  have hcomm : ∀ x y (n : ℤ), n ≤ N →
      convolve (mapCoeff R e) c' x y n = convolve c (mapCoeff R e) x y n := fun x y n hn => by
    rcases lt_or_ge n 0 with h0 | h0
    · rw [convolve_of_neg _ _ _ _ h0, convolve_of_neg _ _ _ _ h0]
    · rw [convolve_mapCoeff_left _ _ _ _ h0, convolve_mapCoeff_right _ _ _ _ h0,
        ← h x (e.symm y) n h0 hn, e.apply_symm_apply]
  set E := Finsupp.domLCongr (R := R) (M := R)
    (Equiv.prodCongrLeft fun _ : Flavour.hat.levels => e)
  have hE : ∀ v, levelMap (mapCoeff R e) Flavour.hat.levels v = E v := levelMap_mapCoeff_hat e
  have hcE : ∀ v, levelMap c' Flavour.hat.levels (E v) = E (levelMap c Flavour.hat.levels v) :=
    fun v => by rw [← hE, ← hE]; exact levelMap_hat_comm (fun x y => hcomm x y 0 (by omega)) v
  refine ⟨hneg, hcomm, fun v _ hr => ?_, fun w hw => ⟨E.symm w, ?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := hE v ▸ hr
    refine ⟨E.symm t, E.injective ?_⟩
    rw [← hcE, E.apply_symm_apply, ht]
  · apply E.injective
    rw [← hcE, E.apply_symm_apply, hw, map_zero]
  · rw [hE, E.apply_symm_apply, sub_self]
    exact zero_mem _

/-- **Counts that agree up to `N`** under a bijection of generators give equivalent
differentials up to `N`. -/
theorem AreEquivalentUpTo.of_eq [Finite G] [Finite G'] (e : G ≃ G')
    (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N → c' (e x) (e y) n = c x y n) :
    AreEquivalentUpTo N c c' :=
  ⟨⟨_, isEquivUpTo_mapCoeff e h⟩, _, isEquivUpTo_mapCoeff e.symm fun x y n h0 hn => by
    rw [← h (e.symm x) (e.symm y) n h0 hn, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Equivalence up to `N` is reflexive. -/
theorem AreEquivalentUpTo.refl [Finite G] (c : G → G → ℤ → R) : AreEquivalentUpTo N c c :=
  .of_eq (Equiv.refl G) fun _ _ _ _ _ => rfl

end Bijection

/-- **The lift.**  Over a Noetherian ring, equivalences up to every multiplicity give one chain
map of all multiplicities that is bijective on hat homology. -/
theorem exists_map_of_forall [IsNoetherianRing R] [Finite G] [Finite G']
    (h : ∀ N, ∃ f, IsEquivUpTo N c c' f) :
    ∃ f, (∀ x y n, n < 0 → f x y n = 0) ∧ convolve f c' = convolve c f ∧
      IsHatBijective c c' f := by
  obtain ⟨k, hk⟩ := exists_forall_exists_convolve_eq c c'
  obtain ⟨f, hf⟩ := h k
  obtain ⟨g, hg, hg0, hconv⟩ := hk f hf.comm
  refine ⟨g, hg, hconv, ?_⟩
  simp only [IsHatBijective, levelMap_hat_congr hg0]
  exact hf.isHatBijective

/-- **Isomorphic `HF⁺` from equivalences up to every multiplicity.** -/
theorem nonempty_linearEquiv_plus [IsNoetherianRing R] [Finite G] [Finite G']
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (h : ∀ N, AreEquivalentUpTo N c c') :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
      levelHomology c' Flavour.plus.levels) := by
  obtain ⟨f, hf, hconv, hinj, hsurj⟩ := exists_map_of_forall fun N => (h N).1
  refine exists_linearEquiv_plus hc hc' hf hsq hsq' (fun v => ?_) hinj hsurj
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (levelMap_comp_hat_plus hf hc').2,
    (levelMap_comp_hat_plus hc hf).2, hconv]

end FloerAnalysis.FlavourLevels
