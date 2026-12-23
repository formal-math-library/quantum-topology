/-
Maps given by coefficients that respect a block of the generators.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated

/-!
# Blocks of generators

The complex of a Spin^c structure is spanned by a part of the generators, and the coefficients of
the differential and of the maps of moves join a generator of this part only with generators of
the corresponding part.  We say that coefficients respect two such parts.  Restricted to them the
coefficients keep the convolutions, chain maps and bijectivity on hat homology, so equivalences
of the whole complexes that respect the parts give equivalences of the parts, and with them
isomorphic hat and plus homologies of each structure (Ozsváth and Szabó, p.40).

## Main definitions

* `FloerAnalysis.FlavourLevels.RespectsBlock f S S'`: `f` joins `S` only with `S'`, the other
  generators only with the others.
* `FloerAnalysis.FlavourLevels.restrictCoeff f S S'`: the coefficients between the parts.
* `FloerAnalysis.FlavourLevels.AreBlockEquivalentUpTo N c c' S S'`: equivalences up to `N` in
  both directions that respect the parts.

## Main results

* `FloerAnalysis.FlavourLevels.IsEquivUpTo.restrict`: an equivalence up to `N` restricts.
* `FloerAnalysis.FlavourLevels.AreBlockEquivalentUpTo.restrict`: the parts are equivalent.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_plus_block`: isomorphic `HF⁺` of the parts.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_hat`: isomorphic hat homology from one map.
-/

open HeegaardFloer Set
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

/-- The coefficients join the generators in `S` only with those in `S'` and the generators outside
`S` only with those outside `S'`. -/
def RespectsBlock (f : G → G' → ℤ → R) (S : Set G) (S' : Set G') : Prop :=
  ∀ x y n, f x y n ≠ 0 → (x ∈ S ↔ y ∈ S')

/-- The coefficients between two parts of the generators. -/
abbrev restrictCoeff (f : G → G' → ℤ → R) (S : Set G) (S' : Set G') (x : S) (y : S') (n : ℤ) : R :=
  f x.1 y.1 n

section Respects

variable {S : Set G} {S' : Set G'} {S'' : Set G''} {f : G → G' → ℤ → R}

/-- A coefficient from a generator of the part to one outside it vanishes. -/
theorem RespectsBlock.eq_zero_of_mem (h : RespectsBlock f S S') {x : G} {y : G'} (n : ℤ)
    (hx : x ∈ S) (hy : y ∉ S') : f x y n = 0 := by
  by_contra hne
  exact hy ((h x y n hne).1 hx)

/-- A coefficient from a generator outside the part to one of it vanishes. -/
theorem RespectsBlock.eq_zero_of_notMem (h : RespectsBlock f S S') {x : G} {y : G'} (n : ℤ)
    (hx : x ∉ S) (hy : y ∈ S') : f x y n = 0 := by
  by_contra hne
  exact hx ((h x y n hne).2 hy)

/-- Coefficients that join only generators of equal labels respect the parts of each label. -/
theorem respectsBlock_of_label {ι : Type*} {σ : G → ι} {σ' : G' → ι}
    (h : ∀ x y n, f x y n ≠ 0 → σ x = σ' y) (A : Set ι) :
    RespectsBlock f (σ ⁻¹' A) (σ' ⁻¹' A) :=
  fun x y n hne => by rw [mem_preimage, mem_preimage, h x y n hne]

/-- All generators form a part. -/
theorem respectsBlock_univ (f : G → G' → ℤ → R) :
    RespectsBlock f (univ : Set G) (univ : Set G') :=
  fun _ _ _ _ => iff_of_true trivial trivial

/-- The coefficients of a map that carries the part onto the part respect them. -/
theorem respectsBlock_mapCoeff {e : G → G'} (h : ∀ x, x ∈ S ↔ e x ∈ S') :
    RespectsBlock (mapCoeff R e) S S' := fun x y n hne => by
  classical
  simp only [mapCoeff, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hne
  exact hne.1.1 ▸ h x

/-- A convolution respects the parts respected by its factors. -/
theorem RespectsBlock.convolve {g : G' → G'' → ℤ → R} (hf : RespectsBlock f S S')
    (hg : RespectsBlock g S' S'') : RespectsBlock (convolve f g) S S'' := by
  intro x z n hne
  obtain ⟨y, hy⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := univ)
    (f := fun y => ∑ k ∈ Finset.Icc 0 n, f x y k * g y z (n - k))
    (by rwa [finsum_mem_univ])
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.2
  exact (hf x y k (left_ne_zero_of_mul hk)).trans (hg y z _ (right_ne_zero_of_mul hk))

/-- The convolution of the coefficients between parts is the convolution between parts, when the
first factor respects them. -/
theorem convolve_restrictCoeff (hf : RespectsBlock f S S') (g : G' → G'' → ℤ → R) :
    convolve (restrictCoeff f S S') (restrictCoeff g S' S'') =
      restrictCoeff (FlavourLevels.convolve f g) S S'' := by
  refine funext₃ fun x z n => ?_
  simp only [FlavourLevels.convolve, restrictCoeff]
  rw [finsum_set_coe_eq_finsum_mem (f := fun y => ∑ k ∈ Finset.Icc 0 n, f x.1 y k * g y z.1 (n - k)) S',
    ← finsum_mem_univ (fun y => ∑ k ∈ Finset.Icc 0 n, f x.1 y k * g y z.1 (n - k))]
  refine finsum_mem_inter_support_eq' _ _ _ fun y hy => iff_of_true ?_ trivial
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact (hf x.1 y k (left_ne_zero_of_mul hk)).1 x.2

end Respects

/-- The chains on a part, read off from a chain. -/
def toBlock (S : Set G) (L : Set ℤ) : (G × L →₀ R) →ₗ[R] (S × L →₀ R) :=
  Finsupp.lcomapDomain (fun p : S × L => (p.1.1, p.2))
    (Subtype.val_injective.prodMap Function.injective_id)

/-- A chain on a part as a chain. -/
def ofBlock (S : Set G) (L : Set ℤ) : (S × L →₀ R) →ₗ[R] (G × L →₀ R) :=
  Finsupp.lmapDomain R R fun p : S × L => (p.1.1, p.2)

/-- A coordinate of the part of a chain. -/
@[simp]
theorem toBlock_apply (S : Set G) (v : G × L →₀ R) (p : S × L) :
    toBlock S L v p = v (p.1.1, p.2) :=
  rfl

/-- The part of a chain on the part is itself. -/
theorem toBlock_ofBlock (S : Set G) (v : S × L →₀ R) : toBlock S L (ofBlock S L v) = v :=
  Finsupp.ext fun p => by
    rw [toBlock_apply]
    exact Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) v p

variable {S : Set G} {S' : Set G'} {S'' : Set G''}

/-- Sums between parts are finite when those of all generators are. -/
theorem IsSummable.restrictCoeff {f : G → G' → ℤ → R} (h : IsSummable f L) (S : Set G)
    (S' : Set G') : IsSummable (FlavourLevels.restrictCoeff f S S') L :=
  fun x y => h x.1 y.1

/-- **Maps that respect the parts commute with reading off the parts.** -/
theorem toBlock_levelMap [Finite G'] {f : G → G' → ℤ → R} (hf : RespectsBlock f S S')
    (hfin : IsSummable f L) (v : G × L →₀ R) :
    toBlock S' L (levelMap f L v) = levelMap (restrictCoeff f S S') L (toBlock S L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [toBlock_apply, levelMap_single_apply hfin]
    by_cases hx : x ∈ S
    · rw [show toBlock S L (Finsupp.single (x, i) r) =
          Finsupp.single ((⟨x, hx⟩ : S), i) r from
        Finsupp.comapDomain_single
          (f := fun p : S × L => (p.1.1, p.2)) ((⟨x, hx⟩ : S), i) r
          (Subtype.val_injective.prodMap Function.injective_id).injOn,
        levelMap_single_apply (hfin.restrictCoeff S S')]
    · rw [show toBlock S L (Finsupp.single (x, i) r) = 0 from Finsupp.ext fun q => by
          rw [toBlock_apply, Finsupp.single_eq_of_ne (show ((q.1 : G), q.2) ≠ (x, i) from fun h =>
              hx ((show (q.1 : G) = x from congrArg Prod.fst h) ▸ q.1.2)),
            Finsupp.coe_zero, Pi.zero_apply],
        hf.eq_zero_of_notMem _ hx y.2, mul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Maps that respect the parts commute with the inclusion of the parts. -/
theorem levelMap_ofBlock [Finite G'] {f : G → G' → ℤ → R} (hf : RespectsBlock f S S')
    (hfin : IsSummable f L) (v : S × L →₀ R) :
    levelMap f L (ofBlock S L v) = ofBlock S' L (levelMap (restrictCoeff f S S') L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [show ofBlock S L (Finsupp.single (x, i) r) = Finsupp.single (x.1, i) r from
      Finsupp.mapDomain_single, levelMap_single_apply hfin]
    by_cases hy : y ∈ S'
    · exact ((Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id)
        _ ((⟨y, hy⟩ : S'), k)).trans
        (levelMap_single_apply (hfin.restrictCoeff S S') x i r _ k)).symm
    · rw [hf.eq_zero_of_mem _ x.2 hy, mul_zero]
      exact (Finsupp.mapDomain_of_notMem_range (f := fun q : S' × L => (q.1.1, q.2)) _ (y, k) (by
        rintro ⟨q, hq⟩
        exact hy ((show q.1.1 = y from congrArg Prod.fst hq) ▸ q.1.2))).symm

section Equivalence

variable {N : ℕ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}

/-- **An equivalence up to `N` that respects the parts restricts to them.** -/
theorem IsEquivUpTo.restrict [Finite G] [Finite G'] {f : G → G' → ℤ → R}
    (h : IsEquivUpTo N c c' f) (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hcS : RespectsBlock c S S)
    (hcS' : RespectsBlock c' S' S') (hfS : RespectsBlock f S S') :
    IsEquivUpTo N (restrictCoeff c S S) (restrictCoeff c' S' S') (restrictCoeff f S S') := by
  refine ⟨fun x y n hn => h.eq_zero_of_neg _ _ n hn, fun x y n hn => ?_, ?_⟩
  · rw [convolve_restrictCoeff hfS, convolve_restrictCoeff hcS]
    exact h.comm x.1 y.1 n hn
  obtain ⟨hinj, hsurj⟩ := h.isHatBijective
  have sc := (isSummable_hat_plus hc).1
  have sc' := (isSummable_hat_plus hc').1
  have sf := (isSummable_hat_plus h.eq_zero_of_neg).1
  refine ⟨fun v hv hfv => ?_, fun w hw => ?_⟩
  · obtain ⟨t, ht⟩ := hfv
    obtain ⟨u, hu⟩ := hinj (ofBlock S _ v) (by rw [levelMap_ofBlock hcS sc, hv, map_zero])
      ⟨ofBlock S' _ t, by rw [levelMap_ofBlock hcS' sc', ht, levelMap_ofBlock hfS sf]⟩
    exact ⟨toBlock S _ u, by rw [← toBlock_levelMap hcS sc, hu, toBlock_ofBlock]⟩
  · obtain ⟨v, hv, t, ht⟩ := hsurj (ofBlock S' _ w) (by rw [levelMap_ofBlock hcS' sc', hw, map_zero])
    refine ⟨toBlock S _ v, by rw [← toBlock_levelMap hcS sc, hv, map_zero],
      toBlock S' _ t, ?_⟩
    rw [← toBlock_levelMap hcS' sc', ht, map_sub, toBlock_levelMap hfS sf, toBlock_ofBlock]
variable (N c c') in
/-- Equivalences up to `N` in both directions that respect the two parts. -/
def AreBlockEquivalentUpTo (S : Set G) (S' : Set G') : Prop :=
  (∃ f, IsEquivUpTo N c c' f ∧ RespectsBlock f S S') ∧
    ∃ g, IsEquivUpTo N c' c g ∧ RespectsBlock g S' S

/-- The relation is symmetric. -/
theorem AreBlockEquivalentUpTo.symm (h : AreBlockEquivalentUpTo N c c' S S') :
    AreBlockEquivalentUpTo N c' c S' S :=
  And.symm h

/-- The relation is transitive. -/
theorem AreBlockEquivalentUpTo.trans [Finite G] [Finite G'] [Finite G'']
    (h : AreBlockEquivalentUpTo N c c' S S') (h' : AreBlockEquivalentUpTo N c' c'' S' S'')
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) : AreBlockEquivalentUpTo N c c'' S S'' := by
  obtain ⟨⟨f, hf, hfS⟩, g, hg, hgS⟩ := h
  obtain ⟨⟨f', hf', hfS'⟩, g', hg', hgS'⟩ := h'
  exact ⟨⟨_, hf.comp hf' hc hc' hc'', hfS.convolve hfS'⟩,
    _, hg'.comp hg hc'' hc' hc, hgS'.convolve hgS⟩

/-- **Counts that agree up to `N`** under a bijection that carries the part onto the part. -/
theorem AreBlockEquivalentUpTo.of_eq [Finite G] [Finite G'] (e : G ≃ G')
    (hS : ∀ x, x ∈ S ↔ e x ∈ S')
    (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N → c' (e x) (e y) n = c x y n) :
    AreBlockEquivalentUpTo N c c' S S' :=
  ⟨⟨_, isEquivUpTo_mapCoeff e h, respectsBlock_mapCoeff hS⟩,
    _, isEquivUpTo_mapCoeff e.symm fun x y n h0 hn => by
      rw [← h (e.symm x) (e.symm y) n h0 hn, e.apply_symm_apply, e.apply_symm_apply],
    respectsBlock_mapCoeff fun y => by rw [hS (e.symm y), e.apply_symm_apply]⟩

/-- Forgetting the parts. -/
theorem AreBlockEquivalentUpTo.areEquivalentUpTo (h : AreBlockEquivalentUpTo N c c' S S') :
    AreEquivalentUpTo N c c' :=
  ⟨h.1.imp fun _ => And.left, h.2.imp fun _ => And.left⟩

/-- **The parts are equivalent** when the differentials respect them. -/
theorem AreBlockEquivalentUpTo.restrict [Finite G] [Finite G']
    (h : AreBlockEquivalentUpTo N c c' S S') (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hcS : RespectsBlock c S S)
    (hcS' : RespectsBlock c' S' S') :
    AreEquivalentUpTo N (restrictCoeff c S S) (restrictCoeff c' S' S') := by
  obtain ⟨⟨f, hf, hfS⟩, g, hg, hgS⟩ := h
  exact ⟨⟨_, hf.restrict hc hc' hcS hcS' hfS⟩, _, hg.restrict hc' hc hcS' hcS hgS⟩

/-- A square that vanishes on all generators vanishes on a part. -/
theorem convolve_restrictCoeff_self_eq_zero (hcS : RespectsBlock c S S)
    (h : ∀ x y n, x ∈ S → y ∈ S → FlavourLevels.convolve c c x y n = 0) :
    ∀ x y n, FlavourLevels.convolve (restrictCoeff c S S) (restrictCoeff c S S) x y n = 0 :=
  fun x y n => by
    rw [convolve_restrictCoeff hcS]
    exact h x.1 y.1 n x.2 y.2

/-- **Isomorphic `HF⁺` of the parts** from equivalences up to every multiplicity respecting
them. -/
theorem nonempty_linearEquiv_plus_block [IsNoetherianRing R] [Finite G] [Finite G']
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hcS : RespectsBlock c S S) (hcS' : RespectsBlock c' S' S')
    (hsq : ∀ v, levelMap (restrictCoeff c S S) Flavour.plus.levels
      (levelMap (restrictCoeff c S S) Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap (restrictCoeff c' S' S') Flavour.plus.levels
      (levelMap (restrictCoeff c' S' S') Flavour.plus.levels v) = 0)
    (h : ∀ N, AreBlockEquivalentUpTo N c c' S S') :
    Nonempty (levelHomology (restrictCoeff c S S) Flavour.plus.levels ≃ₗ[R[X]]
      levelHomology (restrictCoeff c' S' S') Flavour.plus.levels) :=
  nonempty_linearEquiv_plus (fun x y => hc x.1 y.1) (fun x y => hc' x.1 y.1) hsq hsq' fun N =>
    (h N).restrict hc hc' hcS hcS'

open HeegaardFloer.PolynomialHomology in
/-- **Isomorphic hat homology from one equivalence up to some multiplicity.** -/
theorem nonempty_linearEquiv_hat [Finite G] [Finite G'] (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) {f : G → G' → ℤ → R} (h : IsEquivUpTo N c c' f) :
    Nonempty (levelHomology c Flavour.hat.levels ≃ₗ[R[X]]
      levelHomology c' Flavour.hat.levels) := by
  have sf := (isSummable_hat_plus h.eq_zero_of_neg).1
  have hU : Commute (lowerLevel R G Flavour.hat.levels)
      (levelDifferential c Flavour.hat.levels) := by
    refine LinearMap.ext fun v => ?_
    change lowerLevel R G Flavour.hat.levels (levelMap c Flavour.hat.levels v) =
      levelMap c Flavour.hat.levels (lowerLevel R G Flavour.hat.levels v)
    exact lowerLevel_levelMap Flavour.hat (isSummable_hat_plus hc).1 hc v
  have hU' : Commute (lowerLevel R G' Flavour.hat.levels)
      (levelDifferential c' Flavour.hat.levels) := by
    refine LinearMap.ext fun v => ?_
    change lowerLevel R G' Flavour.hat.levels (levelMap c' Flavour.hat.levels v) =
      levelMap c' Flavour.hat.levels (lowerLevel R G' Flavour.hat.levels v)
    exact lowerLevel_levelMap Flavour.hat (isSummable_hat_plus hc').1 hc' v
  obtain ⟨Φ, hΦ⟩ := PolynomialHomology.exists_map hU hU' (levelMap f Flavour.hat.levels)
    (fun v hv => by
      change levelMap c' _ (levelMap f _ v) = 0
      rw [h.hat_comm, show levelMap c Flavour.hat.levels v = 0 from hv, map_zero])
    (fun v => ⟨levelMap f _ v, h.hat_comm v⟩)
    (fun v _ => by rw [lowerLevel_levelMap _ sf h.eq_zero_of_neg, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU a
    rw [hΦ] at ha
    exact (cycleClass_eq_zero hU).2 (h.isHatBijective.1 v hv ((cycleClass_eq_zero hU').1 ha))
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hU' b
    obtain ⟨v, hv, hvw⟩ := h.isHatBijective.2 w hw
    exact ⟨cycleClass hU v hv, (hΦ _ _).trans (cycleClass_eq hU' hvw)⟩

/-- **Isomorphic hat homology of the parts** from one equivalence respecting them. -/
theorem nonempty_linearEquiv_hat_block [Finite G] [Finite G']
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hcS : RespectsBlock c S S) (hcS' : RespectsBlock c' S' S')
    (h : AreBlockEquivalentUpTo N c c' S S') :
    Nonempty (levelHomology (restrictCoeff c S S) Flavour.hat.levels ≃ₗ[R[X]]
      levelHomology (restrictCoeff c' S' S') Flavour.hat.levels) := by
  obtain ⟨⟨f, hf, hfS⟩, -⟩ := h
  exact nonempty_linearEquiv_hat (fun x y => hc x.1 y.1) (fun x y => hc' x.1 y.1)
    (hf.restrict hc hc' hcS hcS' hfS)

end Equivalence

end FloerAnalysis.FlavourLevels
