/-
The least number of product discs that span the bundle part of a characteristic submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Euler
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.Transport

/-!
# How many discs span the bundle part

Cutting along a spanning family leaves prisms and solid tori, so the family has at least as many
discs as the bundle part has negative Euler characteristic.  In a prime disc system this number is
enough, also when some squares that do not separate are to be among the discs.

Route: Futer–Kalfagianni–Purcell, Proposition 4.19.  Departure: that the bundle components of
negative Euler characteristic reach the parabolic part is carried over from a submanifold in normal
position, since isotopies permute the components of a characteristic submanifold.

## Main results

* `SkeinStructure.Guts.neg_eulerCharacteristic_le_card_of_spans`
* `SkeinStructure.Guts.exists_spans_of_isNormalFibred`
* `SkeinStructure.Guts.isLeast_card_spans`
-/

open Set Topology Metric Manifold3 AlgebraicTopology TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- A homeomorphism carries the component of a point into that of its image. -/
theorem image_connectedComponentIn_subset (e : X ≃ₜ X) (h : e '' C ⊆ C₀) {x : X} (hx : x ∈ C) :
    e '' connectedComponentIn C x ⊆ connectedComponentIn C₀ (e x) :=
  (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem e (mem_connectedComponentIn hx))
      ((image_mono (connectedComponentIn_subset C x)).trans h)

/-- **An isotopy that carries a characteristic submanifold into itself permutes its components.** -/
theorem exists_bijOn_components (hX : IsPared P) (hC : IsCharacteristicSubmanifold P C)
    {e : I → X ≃ₜ X} (he : KeepsSet P e) (hsub : e 1 '' C ⊆ C) :
    ∃ F : Set X → Set X,
      BijOn F (connectedComponentIn C '' C) (connectedComponentIn C '' C) ∧
      ∀ x ∈ C, F (connectedComponentIn C x) = connectedComponentIn C (e 1 x) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isManifold.locallyPathConnectedSpace
  let F : Set X → Set X := fun W => ⋃ x ∈ W, connectedComponentIn C (e 1 x)
  have hF : ∀ x ∈ C, F (connectedComponentIn C x) = connectedComponentIn C (e 1 x) := by
    refine fun x hx => Subset.antisymm (iUnion₂_subset fun y hy => ?_)
      (subset_iUnion₂_of_subset x (mem_connectedComponentIn hx) subset_rfl)
    rw [connectedComponentIn_eq (image_connectedComponentIn_subset (e 1) hsub hx
      (mem_image_of_mem _ hy))]
  refine ⟨F, ((finite_components_of_isFibred hC.2.1).surjOn_iff_bijOn_of_mapsTo ?_).1 ?_, hF⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hsub (mem_image_of_mem _ hx), (hF x hx).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    by_contra hne
    refine hC.2.2.1.1 y hy (he.isIsotopicInto ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hsub (mem_image_of_mem _ hx), fun h => hne ⟨_, mem_image_of_mem _ hx, ?_⟩⟩
    rw [hF x hx, connectedComponentIn_eq h]

/-- **The bundle components of a characteristic submanifold reach the parabolic part**, if they have
negative Euler characteristic and those of another submanifold do. -/
theorem nonempty_inter_parabolic_of_image (hX : IsPared P) (hC : IsCharacteristicSubmanifold P C)
    {e g : I → X ≃ₜ X} (he : KeepsSet P e) (heC : e 1 '' C ⊆ C₀) (hg : KeepsSet P g)
    (hgC : g 1 '' C₀ ⊆ C) {x : X} (hx : x ∈ C)
    (h : (connectedComponentIn C₀ (e 1 x) ∩ parabolic P).Nonempty) :
    (connectedComponentIn C x ∩ parabolic P).Nonempty := by
  have hsub : ((e 1).trans (g 1)) '' C ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact hgC (mem_image_of_mem _ (heC (mem_image_of_mem _ hy)))
  have hpar : ∀ {k : I → X ≃ₜ X}, KeepsSet P k → ∀ y ∈ parabolic P, k 1 y ∈ parabolic P :=
    fun hk y hy => (image_parabolic_homeomorph _ (hk.2.2 1)).subset (mem_image_of_mem _ hy)
  obtain ⟨F, hF, hFx⟩ := exists_bijOn_components hX hC (he.trans hg) hsub
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isManifold.locallyPathConnectedSpace
  have hfin := finite_components_of_isFibred hC.2.1
  let N : Set (Set X) := {W ∈ connectedComponentIn C '' C | (W ∩ parabolic P).Nonempty}
  have hmaps : MapsTo F N N := by
    rintro _ ⟨⟨y, hy, rfl⟩, z, hz, hzP⟩
    refine ⟨hF.mapsTo (mem_image_of_mem _ hy), g 1 (e 1 z), ?_, hpar hg _ (hpar he _ hzP)⟩
    rw [hFx y hy]
    exact image_connectedComponentIn_subset ((e 1).trans (g 1)) hsub hy (mem_image_of_mem _ hz)
  have hsurj : SurjOn F N N := (((hfin.subset fun W (hW : W ∈ N) => hW.1).injOn_iff_bijOn_of_mapsTo hmaps).1
    (hF.injOn.mono fun W (hW : W ∈ N) => hW.1)).surjOn
  have hW : F (connectedComponentIn C x) ∈ N := by
    obtain ⟨z, hz, hzP⟩ := h
    refine ⟨hF.mapsTo (mem_image_of_mem _ hx), g 1 z, ?_, hpar hg _ hzP⟩
    rw [hFx x hx]
    exact image_connectedComponentIn_subset (g 1) hgC (heC (mem_image_of_mem _ hx))
      (mem_image_of_mem _ hz)
  obtain ⟨W, hWN, hWF⟩ := hsurj hW
  rw [← hF.injOn hWN.1 (mem_image_of_mem _ hx) hWF]
  exact hWN.2

/-- **The bundle components of a characteristic submanifold reach the parabolic part**, if their
Euler characteristic is negative. -/
theorem nonempty_inter_parabolic_of_neg (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides)
    (hfac : ∀ c ∈ D.chords, ∀ b, ¬ (DiscSystem.partners c b).Subsingleton → DiscSystem.IsFacial c)
    (hC : IsCharacteristicSubmanifold P C) {x : X} (hx : x ∈ intervalBundlePart P C)
    (h0 : eulerCharacteristic ↥(connectedComponentIn C x) < 0) :
    (connectedComponentIn C x ∩ parabolic P).Nonempty := by
  obtain ⟨C₀, h₀, hr, hstrip⟩ := DiscSystem.exists_isNormalFibred_realises hX hP hD h2
  obtain ⟨h, -, hh, -, hn, -⟩ := exists_keepsSet_isNormalFibred_of_normalisation hX D
    (fun H hqA => exists_keepsSet_isNormal hX hP D hD H hqA) hC.2.1
    (fun j : Fin 0 => j.elim0) ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim Fin.elim0 Fin.elim0⟩ (fun j => j.elim0) fun j => j.elim0
  obtain ⟨k, hk, hsub⟩ := exists_keepsSet_subset_of_realises hX hP hm D hD h2 h₀ hr hn
  obtain ⟨g, hg, hgC⟩ := (isCharacteristicSubmanifold_iff.1 hC).2.2.2 C₀ h₀.isFibred
  have he := hh.trans hk
  have heC : (h 1).trans (k 1) '' C ⊆ C₀ := (image_comp (k 1) (h 1) C).subset.trans hsub
  refine nonempty_inter_parabolic_of_image hX hC he heC hg hgC hx.1 ?_
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  -- a point of the two sides in the component
  obtain ⟨y, hy, hyP⟩ : (connectedComponentIn C x ∩ P).Nonempty := by
    obtain ⟨τ, g, -, -, -, -, -, -, hr'⟩ := id hx.2
    obtain ⟨⟨a, -⟩, -⟩ := hr'.symm.subset (mem_connectedComponentIn hx.1)
    exact ⟨a, a.2⟩
  have hyC := connectedComponentIn_subset C x hy
  set e := (h 1).trans (k 1)
  have hey : e y ∈ connectedComponentIn C₀ (e x) :=
    image_connectedComponentIn_subset e heC hx.1 (mem_image_of_mem e hy)
  have heyC := connectedComponentIn_subset C₀ _ hey
  rw [connectedComponentIn_eq hey] at hne
  obtain ⟨w, hw⟩ : ∃ w, ∀ γ : Path (e y) (e y), (∀ t, γ t ∈ connectedComponentIn C₀ (e y)) →
      D.word γ ∈ Subgroup.zpowers w := by
    rcases h₀.isFibred.2.2.1 _ heyC with hb | hs
    · exact DiscSystem.exists_word_mem_zpowers_of_intervalBundle hX hD h₀ hb hne fun c hc =>
        DiscSystem.subsingleton_partners_of_mem_stripChords hX hD h₀ hb hne hfac hstrip hc
    · exact DiscSystem.exists_word_mem_zpowers_of_isSeifertPiece hX hm hD.two_le_sides h₀.isFibred
        heyC hs
  have heP : e '' P = P := he.2.2 1
  have hnn := D.eulerCharacteristic_component_nonneg hX (isFibredSubmanifold_image e heP hC.2.1)
    (mem_image_of_mem e hyC) (hX.subset_boundary (heP.subset (mem_image_of_mem e hyP))) w
    fun γ hγ => hw γ fun t => connectedComponentIn_mono _ heC (hγ t)
  rw [← e.image_connectedComponentIn hyC,
    ← eulerCharacteristic_eq_of_homeomorph (e.image _), ← connectedComponentIn_eq hy] at hnn
  exact h0.not_ge hnn

omit [T2Space X] in
/-- The components of the bundle part are components of the submanifold. -/
theorem connectedComponentIn_intervalBundlePart {x : X} (hx : x ∈ intervalBundlePart P C) :
    connectedComponentIn (intervalBundlePart P C) x = connectedComponentIn C x :=
  (connectedComponentIn_mono x fun _ h => h.1).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun _ hy =>
        ⟨connectedComponentIn_subset C x hy, connectedComponentIn_eq hy ▸ hx.2⟩)

/-- **A spanning family has at least as many discs as the bundle part has negative Euler
characteristic.** -/
theorem neg_eulerCharacteristic_le_card_of_spans (hX : IsPared P) (hC : IsFibredSubmanifold P C)
    {𝓔 : Finset (Set X)} (h : Spans P (intervalBundlePart P C) 𝓔) :
    -eulerCharacteristic ↥(intervalBundlePart P C) ≤ 𝓔.card := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isManifold.locallyPathConnectedSpace
  obtain ⟨e, he, -, hd, heB, hp⟩ := exists_squares h
  have hfin : (connectedComponentIn (intervalBundlePart P C) '' intervalBundlePart P C).Finite := by
    refine (finite_components_of_isFibred hC).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, (connectedComponentIn_intervalBundlePart hx).symm⟩
  rw [eulerCharacteristic_eq_of_pieces (isClosed_intervalBundlePart hC) hfin
    (fun Q => (he Q).1) hd heB hp, Fintype.card_coe]
  omega

/-- **A bundle part is spanned through given squares** by as many discs as its negative Euler
characteristic, if the squares do not separate. -/
theorem exists_spans_of_isNormalFibred (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (hC : D.IsNormalFibred C) {l : ℕ} {q : Fin l → C(I × I, X)}
    (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q) (hn : ∀ j, IsNormalSquare D (q j))
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    (hqC : ∀ j, range (q j) ⊆ interior C) (hqB : ∀ j, range (q j) ⊆ intervalBundlePart P C)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (hl : (l : ℤ) ≠ 1 - eulerCharacteristic X)
    (hpar : ∀ x ∈ intervalBundlePart P C, eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
      (connectedComponentIn C x ∩ parabolic P).Nonempty) :
    ∃ 𝓔 : Finset (Set X), Spans P (intervalBundlePart P C) 𝓔 ∧ (∀ j, range (q j) ∈ 𝓔) ∧
      (𝓔.card : ℤ) = -eulerCharacteristic ↥(intervalBundlePart P C) := by
  classical
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isManifold.locallyPathConnectedSpace
  obtain ⟨hM, -, ⟨o⟩, -⟩ := id hP
  have hor := Export.isOrientableManifold_of_orientation (by norm_num) hM o
  obtain ⟨s, hs, hsum⟩ := exists_finset_eulerCharacteristic_intervalBundlePart hX.isManifold
    hC.isFibred
  have hW : ∀ W : s, ∃ 𝓔 : Finset (Set X), Spans P W.1 𝓔 ∧
      (∀ j, range (q j) ⊆ W.1 → range (q j) ∈ 𝓔) ∧ (𝓔.card : ℤ) = -eulerCharacteristic ↥W.1 := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, rfl⟩ := (hs W).1 hW
    exact exists_spans_component (fun hC _ _ hq hn hqC hqA _ hx =>
      exists_blocks_of_squares hX hor hD hm hC hq hn hqC hqA hx) hX hC H hn hqA hqC hsep hx
      (Or.inr hl) (hpar x hx)
  choose E hE hqE hcard using hW
  have hd : Pairwise fun W W' : s => Disjoint W.1 W'.1 := fun W W' hne => disjoint_left.2
    fun y hy hy' => hne (Subtype.ext (by
      obtain ⟨x, -, hx⟩ := (hs W).1 W.2
      obtain ⟨x', -, hx'⟩ := (hs W').1 W'.2
      rw [← hx] at hy ⊢
      rw [← hx'] at hy' ⊢
      rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy']))
  have hU : ⋃ W : s, W.1 = intervalBundlePart P C := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨W, hy⟩
      obtain ⟨x, hx, hxW⟩ := (hs W).1 W.2
      rw [← hxW] at hy
      exact ⟨connectedComponentIn_subset C x hy, connectedComponentIn_eq hy ▸ hx.2⟩
    · exact fun hy => ⟨⟨_, (hs _).2 ⟨y, hy, rfl⟩⟩, mem_connectedComponentIn hy.1⟩
  have hsp := spans_biUnion (fun W : s => W.1) E hd (fun W => by
    obtain ⟨x, -, hx⟩ := (hs W).1 W.2
    rw [← hx]
    exact isClosed_component hC.isFibred.1 x) hE
  refine ⟨Finset.univ.biUnion E, hU ▸ hsp, fun j => ?_, ?_⟩
  · have hj := hqB j (mem_range_self 0)
    exact Finset.mem_biUnion.2 ⟨⟨_, (hs _).2 ⟨_, hj, rfl⟩⟩, Finset.mem_univ _, hqE _ j
      ((isPreconnected_range (q j).continuous).subset_connectedComponentIn (mem_range_self 0)
        ((hqB j).trans fun _ h => h.1))⟩
  · rw [Finset.card_biUnion fun W _ W' _ hne => Finset.disjoint_left.2 fun Q hQ hQ' => ?_,
      Nat.cast_sum, hsum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort s]
    · exact Finset.sum_congr rfl fun W _ => hcard W
    · obtain ⟨⟨c, -, hc, -⟩, hQW⟩ := (hE W).1 Q hQ
      have h := hc.subset (mem_range_self (0 : I × I))
      exact disjoint_left.1 (hd hne) (hQW h) (((hE W').1 Q hQ').2 h)

/-- **The least number of discs that span the bundle part** of a characteristic submanifold is its
negative Euler characteristic. -/
theorem isLeast_card_spans (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides)
    (hfac : ∀ c ∈ D.chords, ∀ b, ¬ (DiscSystem.partners c b).Subsingleton → DiscSystem.IsFacial c)
    (hχ : eulerCharacteristic X ≤ 0) (hC : IsCharacteristicSubmanifold P C) {k : ℕ}
    (hk : (k : ℤ) = -eulerCharacteristic ↥(intervalBundlePart P C)) :
    IsLeast {n | ∃ 𝓔 : Finset (Set X), Spans P (intervalBundlePart P C) 𝓔 ∧ 𝓔.card = n} k := by
  have := hX.compactSpace
  refine ⟨?_, ?_⟩
  · obtain ⟨h, -, hh, -, hn, -⟩ := exists_keepsSet_isNormalFibred_of_normalisation hX D
      (fun H hqA => exists_keepsSet_isNormal hX hP D hD H hqA) hC.2.1
      (fun j : Fin 0 => j.elim0) ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
        fun i => i.elim Fin.elim0 Fin.elim0⟩ (fun j => j.elim0) fun j => j.elim0
    have hP₁ : h 1 '' P = P := hh.2.2 1
    obtain ⟨𝓔, h𝓔, -, hcard⟩ := exists_spans_of_isNormalFibred hX hP hm hD hn
      (q := fun j : Fin 0 => j.elim0) ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
        fun i => i.elim Fin.elim0 Fin.elim0⟩ (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0)
      (by
        have := hX.connectedSpace
        simpa using isPreconnected_univ)
      (by
        push_cast
        omega)
      (inter_parabolic_nonempty_image (h 1) hP₁ fun x hx =>
        nonempty_inter_parabolic_of_neg hX hP hm hD h2 hfac hC hx)
    have hB := image_intervalBundlePart (h 1) hP₁ C
    have hs := spans_image (h 1).symm (hh.symm.2.2 1) h𝓔
    rw [hB, show (h 1).symm '' (h 1 '' intervalBundlePart P C) = intervalBundlePart P C from
      (h 1).toEquiv.symm_image_image _] at hs
    refine ⟨_, hs, ?_⟩
    rw [Finset.card_map]
    rw [hB, ← eulerCharacteristic_eq_of_homeomorph ((h 1).image _), ← hk] at hcard
    exact_mod_cast hcard
  · rintro _ ⟨𝓔, h𝓔, rfl⟩
    exact_mod_cast hk.le.trans (neg_eulerCharacteristic_le_card_of_spans hX hC.2.1 h𝓔)

end SkeinStructure.Guts

end
