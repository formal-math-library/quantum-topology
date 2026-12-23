import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Scale
import Canon.CobordismSingularities.Structured.Proofs.Extend.WideLinks

/-!
# The corrected vectors of the links

A link with a wide collar is there a product with a half-line, so the component of a vector along
it may be multiplied by any factor.  Near its own corners a link of product walls takes the
correction from the deeper or from the shorter link.

## Main definitions

* `CobordismSingularities.Extend.IsCorrectable p i₀ A W d`: where the correction is used.

## Main results

* `CobordismSingularities.Extend.correct_mem_wallSource`: corrected sources are sources.
* `CobordismSingularities.Extend.correctLink_cornerPoint_deep`, `correctLink_cornerPoint_shallow`:
  the correction at the corners of a link.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}

/-- A bordism over framed links, flat above a codimension `i₀ + 1`, with a depth of pushing and
links of collars four times as wide at the labels of the deeper strata. -/
structure IsCorrectable (p : X.toStructured.Tuple m K l) (i₀ : Fin k) (A W : ℝ)
    (d : ExtSimplex l → ℝ) : Prop where
  length_le : k ≤ n
  isLink : ∀ i x, X.IsLink i x
  flat : IsFlatAbove p ((i₀ : ℕ) + 1) A
  depth : IsPushDepth W d
  wide : ∀ i, i₀ < i → ∀ β, ∀ z ∈ p.strata i.succ β,
    IsWideLink X i z.2.proj.ofTopology (4 * W)

/-- The links of a correctable bordism are regular. -/
theorem IsCorrectable.regular {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ}
    {d : ExtSimplex l → ℝ} (h : IsCorrectable p i₀ A W d) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    IsRegularLink X.toStructured i j :=
  isRegularLink_toStructured h.length_le h.isLink i j

/-- A moved sequence with one coordinate replaced. -/
theorem linkEmb_update {k i : ℕ} (h : i ≤ k) (v : ℕ → ℝ) (c : ℕ) (x : ℝ) :
    linkEmb k i (update v c x) = update (linkEmb k i v) (linkCoord k i c) x := by
  funext r
  by_cases hr : ∃ r', linkCoord k i r' = r
  · obtain ⟨r', rfl⟩ := hr
    rw [linkEmb_apply_linkCoord h]
    rcases eq_or_ne r' c with rfl | hc
    · simp
    · rw [update_of_ne hc, update_of_ne ((linkCoord_injective h).ne hc),
        linkEmb_apply_linkCoord h]
  · rw [linkEmb_eq_zero (fun r' hr' => hr ⟨r', hr'⟩),
      update_of_ne (fun he => hr ⟨c, he.symm⟩), linkEmb_eq_zero fun r' hr' => hr ⟨r', hr'⟩]

/-- In the collar of a wide link the component along it may be multiplied by any factor. -/
theorem correctLink_mem_linkVectors (hX : ∀ i x, X.IsLink i x) {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {x : (X.toStructured.bundle i.succ).Base} {W : ℝ}
    (hw : IsWideLink X i x.ofTopology W) {e : PointVector}
    (he : (x, e) ∈ X.toStructured.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le)))
    (hlt : e.1 (radialCoord i i') < W) (s : ℝ) :
    (x, correctLink (radialCoord i i') s e) ∈
      X.toStructured.linkVectors i (j.castLE (Nat.succ_le_succ i'.isLt.le)) := by
  obtain ⟨zE, ⟨z, hz, hze, -, -⟩, hxe⟩ := he
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxe
  dsimp only at hlt ⊢
  rw [← hze] at hlt ⊢
  obtain ⟨zS, hS, zF, hF, a, b, ha, h1, h2, h3, -⟩ := (hw i' j z hlt).1 hz
  have hS0 := ((hX i zE.1.2.2.proj.ofTopology).1.2.1 i'.succ 0 zS hS (radialCoord i i')
    (_root_.CobordismSingularities.radialCoord_notMem_stratumCoords i'.isLt
      (Nat.lt_succ_self _))).2
  have hb : z.1.2.1 (radialCoord i i') = b := by
    rw [show z.1.2.1 = _ from congrArg Prod.fst h2]
    simp [hS0, linkEmb_eq_zero (linkCoord_ne_radialCoord i'.isLt)]
  obtain ⟨v, hv⟩ := (hX (i'.castLE i.isLt.le) zS.2.proj.ofTopology).exists_mem_vector hF
    (linkDirection n (i' : ℕ) (s * b) zS.2.snd) fun d hd => linkDirection_of_lt _ _ _ hd
  let z' : X.Graph ((j.castLE (Nat.succ_le_succ i'.isLt.le)).castLE
      (Nat.succ_le_succ i.isLt.le)) 0 :=
    ((z.1.1, (Pi.single (radialCoord i i') (s * b) + linkEmb i i' zF.1.2.1 + zS.1.2.1,
      zS.1.2.2)), ⟨zF.2.proj, v⟩)
  have hz' : z' ∈ X.link i zE.1.2.2.proj.ofTopology (j.castLE (Nat.succ_le_succ i'.isLt.le)) :=
    (hw i' j z' hlt).2 ⟨zS, hS, _, hv, a, s * b, ha, h1, rfl, rfl, rfl⟩
  obtain ⟨zE', hE', he', hx'⟩ := SingularityShape.exists_mem_toStructured_link hX hz'
  refine ⟨zE', hE', Prod.ext hx' (he'.trans (Prod.ext rfl ?_))⟩
  show _ = update z.1.2.1 (radialCoord i i') (s * z.1.2.1 (radialCoord i i'))
  rw [hb]
  funext r
  rcases eq_or_ne r (radialCoord i i') with rfl | hr
  · simp [hS0, linkEmb_eq_zero (linkCoord_ne_radialCoord i'.isLt), z']
  · rw [update_of_ne hr, show z.1.2.1 = _ from congrArg Prod.fst h2]
    simp [hr, z']

/-- **Corrected sources are sources.** -/
theorem correct_mem_wallSource {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ}
    {d : ExtSimplex l → ℝ} (h : IsCorrectable p i₀ A W d) {i : Fin k} (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β) {s : ℝ}
    (hs : 4 * W ≤ q.2.1 (radialCoord i i₀) → s = 1) :
    (q.1, correctLink (radialCoord i i₀) s q.2) ∈
      wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β := by
  rcases le_or_gt (4 * W) (q.2.1 (radialCoord i i₀)) with h4 | h4
  · rw [hs h4, correctLink_one]
    exact hq
  · obtain ⟨zS, hS, e1, hv⟩ := mem_wallSource_iff.1 hq
    exact mem_wallSource_iff.2 ⟨zS, hS, e1, correctLink_mem_linkVectors (i' := ⟨i₀, hi⟩) (j := j)
      h.isLink (h.wide i hi β zS hS) hv h4 s⟩

/-- **At a corner deeper than the pushed coordinate the shorter link is corrected.** -/
theorem correctLink_cornerPoint_deep {i i' c : ℕ} (h : i' < i) {a b : ℝ} {eS e : PointVector}
    (h1 : eS.1 (linkCoord i i' c) = 0) (h2 : eS.2 (linkCoord i i' c) = 0) (s : ℝ) :
    (cornerPoint i i' a b eS e).1 (linkCoord i i' c) = e.1 c ∧
      correctLink (linkCoord i i' c) s (cornerPoint i i' a b eS e) =
        cornerPoint i i' a b eS (correctLink c s e) := by
  have hne := linkCoord_ne_radialCoord h c
  refine ⟨?_, Prod.ext rfl ?_⟩
  · simp [cornerPoint, productPoint, hne, h1, linkEmb_apply_linkCoord h.le]
  · funext r
    simp only [correctLink, cornerPoint, productPoint, linkEmb_update h.le, Pi.add_apply]
    rcases eq_or_ne r (linkCoord i i' c) with rfl | hr
    · simp [hne, h2, linkEmb_apply_linkCoord h.le]
    · simp [hr]

/-- **At a corner shallower than the pushed coordinate the stratum of the link is corrected.** -/
theorem correctLink_cornerPoint_shallow {i i' r : ℕ} (h1 : r ≠ radialCoord i i')
    (h2 : ∀ c, linkCoord i i' c ≠ r) (a b s : ℝ) (eS e : PointVector) :
    (cornerPoint i i' a b eS e).1 r = eS.1 r ∧
      correctLink r s (cornerPoint i i' a b eS e) =
        cornerPoint i i' a b (correctLink r s eS) e := by
  refine ⟨?_, Prod.ext rfl ?_⟩
  · simp [cornerPoint, productPoint, h1, linkEmb_eq_zero h2]
  · funext c
    simp only [correctLink, cornerPoint, productPoint, Pi.add_apply]
    rcases eq_or_ne c r with rfl | hc
    · simp [h1, linkEmb_eq_zero h2]
    · simp [hc]

end CobordismSingularities.Extend
