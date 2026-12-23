import Canon.Topology.Knot.Braid.BandGenerator
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.BandEmbedding
import Canon.Lemmas.BraidGroup.SigmaWord
import Canon.Lemmas.LawrenceKrammer.Action

/-!
# Band generators of the braid group of the Coxeter matrix of type `A`

The library holds the band generators twice: `Braid.band`, in the braid group of Artin's
presentation, and `BraidGroup.bandGenerator`, in the braid group of the Coxeter matrix of type
`A`. This file shows that the isomorphism `BraidGroup.artinEquiv` between the two groups matches
them, and likewise the two elements `δ`, and transports the first facts: the permutation of a
band generator, the relations between band generators, conjugation by `δ`.
-/

/-- Reversing the list of all elements of `Fin m` is the same as applying `Fin.rev` to each of
its members. -/
theorem List.map_rev_finRange (m : ℕ) :
    (List.finRange m).map Fin.rev = (List.finRange m).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    rw [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.getElem_finRange]
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, List.length_finRange]
    omega

namespace ArtinFamily

variable {G : Type*} [Group G]

/-- The descending product `s (a + k - 1) * ⋯ * s a` as the product of the list of its factors,
indexed from the left. -/
theorem descProd_shift_eq_prod_range (s : ℕ → G) (a k : ℕ) :
    descProd (shift a s) k = ((List.range k).map fun r => s (a + k - 1 - r)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descProd_succ, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    have e : shift a s k = s (a + (k + 1) - 1 - 0) := by
      show s (a + k) = _
      congr 1
    rw [e]
    congr 2
    apply List.map_congr_left
    intro r _
    show s (a + k - 1 - r) = s (a + (k + 1) - 1 - (r + 1))
    congr 1
    omega

end ArtinFamily

namespace BraidGroup

variable {n : ℕ}

/-- The generators `sigmaOfNat 0, …, sigmaOfNat (n - 2)` of the braid group of the Coxeter
matrix of type `A` satisfy the braid relations. -/
theorem sigmaOfNat_rel (n : ℕ) : ArtinFamily.Rel (sigmaOfNat : ℕ → BraidGroup n) (n - 1) where
  comm i j hij _ := (sigmaOfNat_commute i j (by omega)).eq
  braid i hi := sigmaOfNat_braid i (i + 1) rfl hi

/-- The isomorphism between the two braid groups matches the families of generators indexed by
the natural numbers. -/
theorem artinEquiv_sigmaOfNat (k : ℕ) :
    artinEquiv n (sigmaOfNat k) = Braid.BraidGroup.σNat n k := by
  unfold sigmaOfNat Braid.BraidGroup.σNat
  split_ifs with h
  · exact artinEquiv_sigma _
  · exact map_one _

/-- The band generator of the letter `(t, s)` is the band of length `t - s` starting at `s` of
the family of generators `sigmaOfNat`. -/
theorem bandGenerator_eq_artinBand (a : BandLetter n) :
    bandGenerator a = ArtinFamily.band sigmaOfNat a.1.2.val (a.1.1.val - a.1.2.val) := by
  obtain ⟨⟨t, s⟩, h⟩ := a
  have hlt : s.val < t.val := h
  obtain ⟨k, hk⟩ : ∃ k, t.val - s.val = k + 1 := ⟨t.val - s.val - 1, by omega⟩
  show bandGenerator ⟨(t, s), h⟩ = ArtinFamily.band sigmaOfNat s.val (t.val - s.val)
  rw [hk, ArtinFamily.band_succ_eq, ArtinFamily.descProd_shift_eq_prod_range]
  have e : t.val - 1 - s.val = k := by omega
  have e' : ∀ r, s.val + 1 + k - 1 - r = t.val - 1 - r := fun r => by omega
  simp only [bandGenerator, e, e']

/-- The isomorphism between the two braid groups sends the band generator of the letter
`(t, s)` to the band generator `Braid.band t s`. -/
theorem artinEquiv_bandGenerator (a : BandLetter n) :
    artinEquiv n (bandGenerator a) = Braid.band a.1.1 a.1.2 := by
  rw [Braid.band_eq_artinBand a.2, bandGenerator_eq_artinBand]
  have h := ArtinFamily.map_band (artinEquiv n).toMonoidHom sigmaOfNat a.1.2.val
    (a.1.1.val - a.1.2.val)
  have e : (fun i => (artinEquiv n).toMonoidHom (sigmaOfNat i)) = Braid.BraidGroup.σNat n :=
    funext fun i => artinEquiv_sigmaOfNat i
  rw [e] at h
  exact h

/-- The isomorphism between the two braid groups is compatible with the permutations of
braids. -/
theorem toPerm_artinEquiv (x : BraidGroup n) :
    Braid.BraidGroup.toPerm n (artinEquiv n x) = toPerm n x := by
  have h : (Braid.BraidGroup.toPerm n).comp (artinEquiv n).toMonoidHom = toPerm n := by
    apply PresentedGroup.ext
    intro i
    show Braid.BraidGroup.toPerm n (artinEquiv n (sigma i)) = toPerm n (sigma i)
    rw [artinEquiv_sigma, Braid.BraidGroup.toPerm_σ_eq_swap, SigmaWord.toPerm_sigma]
  exact DFunLike.congr_fun h x

/-- The permutation of the band generator of the letter `(t, s)` is the transposition of `t`
and `s`. -/
theorem toPerm_bandGenerator (a : BandLetter n) :
    toPerm n (bandGenerator a) = Equiv.swap a.1.1 a.1.2 := by
  rw [← toPerm_artinEquiv, artinEquiv_bandGenerator, Braid.toPerm_band]

/-- The band generator of the adjacent letter `(i + 1, i)` is the generator `sigma i`. -/
theorem bandGenerator_adjacentLetter (i : Fin (n - 1)) :
    bandGenerator (adjacentLetter i) = sigma i := by
  have h := bandGenerator_eq_artinBand (adjacentLetter i)
  have e : (adjacentLetter i).1.1.val - (adjacentLetter i).1.2.val = 1 := by
    show i.val + 1 - i.val = 1
    omega
  rw [e, ArtinFamily.band_one] at h
  rw [h]
  exact sigmaOfNat_of_lt i.val i.isLt

/-- The element `δ` is the product of all the generators `sigma i` in decreasing order of the
index. -/
theorem dualGarside_eq_prod_sigma (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map sigma).prod := by
  unfold dualGarside
  have e : (fun i : Fin (n - 1) => bandGenerator (adjacentLetter i.rev)) =
      fun i : Fin (n - 1) => sigma i.rev :=
    funext fun i => bandGenerator_adjacentLetter _
  rw [e, ← List.map_rev_finRange, List.map_map]
  rfl

/-- The isomorphism between the two braid groups sends `δ` to `δ`. -/
theorem artinEquiv_dualGarside (n : ℕ) :
    artinEquiv n (dualGarside n) = Braid.dualGarside n := by
  rw [dualGarside_eq_prod_sigma, Braid.dualGarside_eq_prod, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => artinEquiv_sigma i)

/-- Relation (7) of Birman, Ko and Lee: the band generators of two letters `(t, s)` and `(r, q)`
commute when `(t - r) * (t - q) * (s - r) * (s - q)` is positive. -/
theorem bandGenerator_commute (a b : BandLetter n)
    (h : 0 < ((a.1.1.val : ℤ) - b.1.1.val) * ((a.1.1.val : ℤ) - b.1.2.val) *
      ((a.1.2.val : ℤ) - b.1.1.val) * ((a.1.2.val : ℤ) - b.1.2.val)) :
    Commute (bandGenerator a) (bandGenerator b) := by
  apply (artinEquiv n).injective
  rw [map_mul, map_mul, artinEquiv_bandGenerator, artinEquiv_bandGenerator]
  exact (Braid.band_commute a.2 b.2 h).eq

/-- Relation (8) of Birman, Ko and Lee, first half: `a_ts * a_sr = a_tr * a_ts` for
`r < s < t`. -/
theorem bandGenerator_mul_bandGenerator {t s r : Fin n} (hts : s < t) (hsr : r < s) :
    bandGenerator ⟨(t, s), hts⟩ * bandGenerator ⟨(s, r), hsr⟩ =
      bandGenerator ⟨(t, r), hsr.trans hts⟩ * bandGenerator ⟨(t, s), hts⟩ := by
  apply (artinEquiv n).injective
  simp only [map_mul, artinEquiv_bandGenerator]
  exact Braid.band_mul_band hsr hts

/-- Relation (8) of Birman, Ko and Lee, second half: `a_tr * a_ts = a_sr * a_tr` for
`r < s < t`. -/
theorem bandGenerator_mul_bandGenerator' {t s r : Fin n} (hts : s < t) (hsr : r < s) :
    bandGenerator ⟨(t, r), hsr.trans hts⟩ * bandGenerator ⟨(t, s), hts⟩ =
      bandGenerator ⟨(s, r), hsr⟩ * bandGenerator ⟨(t, r), hsr.trans hts⟩ := by
  apply (artinEquiv n).injective
  simp only [map_mul, artinEquiv_bandGenerator]
  exact Braid.band_mul_band' hsr hts

/-- Distinct band letters have distinct band generators. -/
theorem bandGenerator_injective : Function.Injective (bandGenerator (n := n)) := by
  intro a b h
  have h' := congrArg (artinEquiv n) h
  rw [artinEquiv_bandGenerator, artinEquiv_bandGenerator, Braid.band_eq_band_iff a.2 b.2] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

/-- A band generator is not the trivial braid. -/
theorem bandGenerator_ne_one (a : BandLetter n) : bandGenerator a ≠ 1 := by
  intro h
  have h' := congrArg (artinEquiv n) h
  rw [artinEquiv_bandGenerator, map_one] at h'
  exact Braid.band_ne_one (ne_of_gt a.2) h'

/-- The isomorphism between the two braid groups sends the set of band generators onto the set
of band generators. -/
theorem artinEquiv_image_range_bandGenerator (n : ℕ) :
    artinEquiv n '' Set.range (bandGenerator (n := n)) = Braid.bandGenerators n := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.1.1, a.1.2, a.2, artinEquiv_bandGenerator a⟩
  · rintro ⟨t, s, h, rfl⟩
    exact ⟨_, ⟨⟨(t, s), h⟩, rfl⟩, artinEquiv_bandGenerator _⟩

/-- The isomorphism between the two braid groups sends the submonoid generated by the band
generators onto the submonoid generated by the band generators. -/
theorem map_artinEquiv_closure_range_bandGenerator (n : ℕ) :
    (Submonoid.closure (Set.range (bandGenerator (n := n)))).map (artinEquiv n).toMonoidHom =
      Braid.bandSubmonoid n := by
  rw [MonoidHom.map_mclosure]
  exact congrArg Submonoid.closure (artinEquiv_image_range_bandGenerator n)

/-- The band generators generate the braid group. -/
theorem closure_range_bandGenerator (n : ℕ) :
    Subgroup.closure (Set.range (bandGenerator (n := n))) = ⊤ := by
  have h : Subgroup.closure (Set.range (sigma (n := n))) = ⊤ :=
    PresentedGroup.closure_range_of _
  rw [eq_top_iff, ← h, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure ⟨adjacentLetter i, bandGenerator_adjacentLetter i⟩

/-- Conjugation by `δ` lowers the index of a generator: `δ * σ_{i+1} = σ_i * δ`. -/
theorem dualGarside_mul_sigma {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    dualGarside n * sigma j = sigma i * dualGarside n := by
  apply (artinEquiv n).injective
  rw [map_mul, map_mul, artinEquiv_dualGarside, artinEquiv_sigma, artinEquiv_sigma]
  exact Braid.dualGarside_mul_σ h

/-- The permutation of `δ` sends the point `0` to the last point. -/
theorem toPerm_dualGarside_apply_zero (hn : 0 < n) :
    toPerm n (dualGarside n) ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
  rw [← toPerm_artinEquiv, artinEquiv_dualGarside]
  exact Braid.toPerm_dualGarside_apply_zero hn

/-- The permutation of `δ` lowers every point other than `0` by one. -/
theorem toPerm_dualGarside_apply_pos (x : Fin n) (hx : 0 < x.val) :
    toPerm n (dualGarside n) x = ⟨x.val - 1, by omega⟩ := by
  rw [← toPerm_artinEquiv, artinEquiv_dualGarside]
  exact Braid.toPerm_dualGarside_apply_pos x hx

/-- Every braid is a power of `δ`, possibly negative, times a product of band generators
(Lemma 3.1 of Birman, Ko and Lee). -/
theorem exists_dualGarside_zpow_mul_mem_closure (W : BraidGroup n) :
    ∃ p : ℤ, ∃ Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))),
      W = dualGarside n ^ p * Q := by
  obtain ⟨p, Q, hQ, e⟩ := Braid.exists_zpow_mul_mem_bandSubmonoid (artinEquiv n W)
  rw [← map_artinEquiv_closure_range_bandGenerator] at hQ
  obtain ⟨Q', hQ', rfl⟩ := hQ
  refine ⟨p, Q', hQ', (artinEquiv n).injective ?_⟩
  rw [e, map_mul, map_zpow, artinEquiv_dualGarside]
  rfl

/-- Every band generator is a left divisor of `δ` among the products of band generators. -/
theorem exists_bandGenerator_mul_eq_dualGarside (a : BandLetter n) :
    ∃ Q ∈ Submonoid.closure (Set.range (bandGenerator (n := n))),
      bandGenerator a * Q = dualGarside n := by
  obtain ⟨Q, hQ, e⟩ := Braid.exists_band_mul_eq_dualGarside (ne_of_gt a.2)
  rw [← map_artinEquiv_closure_range_bandGenerator] at hQ
  obtain ⟨Q', hQ', rfl⟩ := hQ
  refine ⟨Q', hQ', (artinEquiv n).injective ?_⟩
  rw [map_mul, artinEquiv_bandGenerator, artinEquiv_dualGarside]
  exact e

/-- The element `δ` is the descending product of the first `n - 1` members of the family of
generators `sigmaOfNat`. -/
theorem dualGarside_eq_descProd (n : ℕ) :
    dualGarside n = Garside.descProd (sigmaOfNat : ℕ → BraidGroup n) (n - 1) := by
  have h : ∀ k, Garside.descProd (sigmaOfNat : ℕ → BraidGroup n) k =
      ArtinFamily.descProd sigmaOfNat k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Garside.descProd_succ, ArtinFamily.descProd_succ, ih]
  rw [h]
  apply (artinEquiv n).injective
  rw [artinEquiv_dualGarside, Braid.dualGarside_eq_descProd]
  have e := ArtinFamily.map_descProd (artinEquiv n).toMonoidHom sigmaOfNat (n - 1)
  have e' : (fun i => (artinEquiv n).toMonoidHom (sigmaOfNat i)) = Braid.BraidGroup.σNat n :=
    funext fun i => artinEquiv_sigmaOfNat i
  rw [e'] at e
  exact e.symm

/-- The power `δ ^ n` commutes with every generator. -/
theorem dualGarside_pow_mul_sigma (i : Fin (n - 1)) :
    dualGarside n ^ n * sigma i = sigma i * dualGarside n ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  have hfam : Garside.ArtinFamily (sigmaOfNat : ℕ → BraidGroup (m + 2)) (m + 1) :=
    ⟨fun i j hij _ => (sigmaOfNat_commute i j (by omega)).eq,
      fun i hi => sigmaOfNat_braid i (i + 1) rfl hi⟩
  have key := hfam.descProd_pow_mul (i := i.val) (by have := i.isLt; omega)
  rw [dualGarside_eq_descProd]
  rw [sigmaOfNat_of_lt i.val i.isLt] at key
  exact key

/-- The power `δ ^ n` of the element `δ` of the braid group on `n` strands is central. -/
theorem dualGarside_pow_mem_center (n : ℕ) :
    dualGarside n ^ n ∈ Subgroup.center (BraidGroup n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Subgroup.closure (Set.range (sigma (n := n))) := by
    have h : Subgroup.closure (Set.range (sigma (n := n))) = ⊤ :=
      PresentedGroup.closure_range_of _
    rw [h]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact (dualGarside_pow_mul_sigma i).symm
  | one => simp
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x _ hx =>
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hx, ← mul_assoc, inv_mul_cancel, one_mul]

/-- A homomorphism from the braid group on three strands to the symmetric group on four points
under which the squares of the generators are not central: the two generators go to the
`3`-cycles `1 ↦ 2 ↦ 3 ↦ 1` and `0 ↦ 1 ↦ 3 ↦ 0`. -/
def threeCycleHom : BraidGroup 3 →* Equiv.Perm (Fin 4) :=
  (Braid.BraidGroup.lift (n := 3)
    (fun i : Fin (3 - 1) => if i.val = 0 then Equiv.swap 1 2 * Equiv.swap 2 3
      else Equiv.swap 0 1 * Equiv.swap 1 3)
    (fun i j h => by have := j.isLt; omega)
    (fun i j h => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj]
      decide)).comp (artinEquiv 3).toMonoidHom

/-- The first generator goes to the `3`-cycle `1 ↦ 2 ↦ 3 ↦ 1`. -/
theorem threeCycleHom_sigma_zero :
    threeCycleHom (sigma 0) = Equiv.swap 1 2 * Equiv.swap 2 3 := by
  unfold threeCycleHom
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, artinEquiv_sigma, Braid.BraidGroup.lift_σ]
  rfl

/-- The second generator goes to the `3`-cycle `0 ↦ 1 ↦ 3 ↦ 0`. -/
theorem threeCycleHom_sigma_one :
    threeCycleHom (sigma 1) = Equiv.swap 0 1 * Equiv.swap 1 3 := by
  unfold threeCycleHom
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, artinEquiv_sigma, Braid.BraidGroup.lift_σ]
  rfl

end BraidGroup
