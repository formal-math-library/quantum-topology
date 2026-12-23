/-
The union of placed patterns that are equal or apart.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.PatternMap
import Canon.Bridge.Proofs.SmithConjecture.Core.RimOrder
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Crossings
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Split

/-!
# Unions of placed patterns

Finitely many placed reduced patterns of which any two are equal or have no common place and do
not cross are the parts of one reduced pattern: the points are numbered by their places among
those of all of them, and arcs that do not cross do not interleave.

## Main definitions

* `SmithConjecture.Engine.IsSeparatedFamily`: such a family.
* `SmithConjecture.Engine.placeNumber`: the number of a point among all places on its edge.

## Main results

* `SmithConjecture.Engine.IsSeparatedFamily.exists_union`: the union and its parts.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex Exchange

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {ι : Type*}

/-- The identity is simplicial. -/
theorem isSimplicial_one : IsSimplicial K (1 : Equiv.Perm V) :=
  ⟨fun s hs => by simpa using hs, fun _ _ => strictMonoOn_id⟩

/-- Placed reduced patterns with the same arcs at common places and no crossings elsewhere. -/
structure IsSeparatedFamily (P : ι → K.Pattern) (u : ι → Finset V × ℤ → ℝ) : Prop where
  reduced : ∀ i, (P i).IsReduced
  placing : ∀ i, IsPlacing (P i) (u i)
  partner_common : ∀ i j F x z, (P i).IsIncidence F x → (P j).IsIncidence F z → x.1 = z.1 →
    u i x = u j z → ((P i).partner F x).1 = ((P j).partner F z).1 ∧
      u i ((P i).partner F x) = u j ((P j).partner F z)
  sideBit_eq : ∀ i j F x z, (P i).IsIncidence F x → (P j).IsIncidence F z →
    ¬ (x.1 = z.1 ∧ u i x = u j z) →
    ¬ (((P i).partner F x).1 = z.1 ∧ u i ((P i).partner F x) = u j z) →
    sideBit (P i) (u i) F x (location z.1 (u j z)) =
      sideBit (P i) (u i) F x (location ((P j).partner F z).1 (u j ((P j).partner F z)))

/-- **Equal or apart** placed disc patterns make a separated family. -/
theorem isSeparatedFamily_of_same_or_apart (hK : K.IsPseudoManifold) {P : ι → K.Pattern}
    {u : ι → Finset V × ℤ → ℝ} (hR : ∀ i, (P i).IsReduced) (hc : ∀ i, (P i).IsConnected)
    (ha : ∀ i, (P i).IsAcyclic) (hu : ∀ i, IsPlacing (P i) (u i))
    (h : ∀ i j, IsSamePlaced (P i) (u i) (P j) (u j) ∨ (NoCommonPlace (P i) (u i) (P j) (u j) ∧
      ∀ F x z q, ¬ Crosses (P i) (u i) (P j) (u j) F x z q)) :
    IsSeparatedFamily P u := by
  refine ⟨hR, hu, fun i j F x z hx hz he ht => ?_, fun i j F x z hx hz h₀ h₁ => ?_⟩
  · rcases h i j with ⟨φ, hbij, hφ, hcomm⟩ | ⟨hno, -⟩
    · obtain rfl : z = φ x := (hu j).eq_of_eq hz.2.1 (hbij.mapsTo hx.2.1)
        (he.symm.trans (hφ x hx.2.1).1.symm) (ht.symm.trans (hφ x hx.2.1).2.symm)
      rw [← hcomm F x hx]
      exact ⟨(hφ _ hx.partner.2.1).1.symm, (hφ _ hx.partner.2.1).2.symm⟩
    · exact absurd ht (hno x hx.2.1 z hz.2.1 he)
  · rcases h i j with ⟨φ, hbij, hφ, hcomm⟩ | ⟨hno, hcr⟩
    · obtain ⟨w, hw, rfl⟩ := hbij.surjOn hz.2.1
      have hwi : (P i).IsIncidence F w := ⟨hz.1, hw, (hφ w hw).1 ▸ hz.2.2⟩
      have hne : w ≠ x := by rintro rfl; exact h₀ ⟨(hφ _ hw).1.symm, (hφ _ hw).2.symm⟩
      have hne' : w ≠ (P i).partner F x := by
        rintro rfl
        exact h₁ ⟨(hφ _ hw).1.symm, (hφ _ hw).2.symm⟩
      rw [← hcomm F w hwi, (hφ _ hw).1, (hφ _ hw).2, (hφ _ hwi.partner.2.1).1,
        (hφ _ hwi.partner.2.1).2, ← sideBit_onArc_self (hR i) (hu i) hx hwi hne hne'
          (a := 1) ⟨zero_le_one, le_rfl⟩]
      refine congrArg signBit (arcSide_congr hx fun v _ => ?_)
      simp [onArc]
    · by_contra hne
      have hS : Setting (P i) (u i) (P j) (u j) :=
        ⟨hK, hR i, hR j, hc i, hc j, ha i, ha j, hu i, hu j, hno⟩
      obtain ⟨a, ha', b, hb, e⟩ := (hS.separates_iff hx hz).1 hne
      exact hcr F x z (onArc (P i) (u i) F x a) ⟨hx, hz, ⟨a, ha'.1, ha'.2, fun v _ => rfl⟩,
        b, hb.1, hb.2, fun v hv => e v hv⟩

variable [Fintype ι]

/-- The places of all patterns on an edge. -/
def placesOn (P : ι → K.Pattern) (u : ι → Finset V × ℤ → ℝ) (e : Finset V) : Finset ℝ :=
  univ.biUnion fun i => {x ∈ (P i).pts | x.1 = e}.image (u i)

/-- The number of a point among all places on its edge. -/
def placeNumber (P : ι → K.Pattern) (u : ι → Finset V × ℤ → ℝ) (i : ι) (x : Finset V × ℤ) :
    Finset V × ℤ :=
  (x.1, (({τ ∈ placesOn P u x.1 | τ < u i x}.card : ℕ) : ℤ))

variable {P : ι → K.Pattern} {u : ι → Finset V × ℤ → ℝ} {i j : ι} {x z : Finset V × ℤ}

/-- A place is among those on its edge. -/
theorem mem_placesOn (hx : x ∈ (P i).pts) : u i x ∈ placesOn P u x.1 :=
  Finset.mem_biUnion.2 ⟨i, mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, rfl⟩)⟩

/-- Numbers keep the order. -/
theorem placeNumber_lt_iff (hx : x ∈ (P i).pts) (hz : z ∈ (P j).pts) (he : x.1 = z.1) :
    (placeNumber P u i x).2 < (placeNumber P u j z).2 ↔ u i x < u j z := by
  have mono : ∀ {a b : ℝ}, a ∈ placesOn P u x.1 → a < b →
      {τ ∈ placesOn P u x.1 | τ < a}.card < {τ ∈ placesOn P u x.1 | τ < b}.card :=
    fun {a b} ha hab => Finset.card_lt_card ⟨fun τ hτ => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2.trans hab⟩, fun h =>
      (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨ha, hab⟩))).2.false⟩
  simp only [placeNumber, ← he, Nat.cast_lt]
  refine ⟨fun h => ?_, mono (mem_placesOn hx)⟩
  rcases lt_trichotomy (u i x) (u j z) with hl | hl | hl
  · exact hl
  · exact absurd h (by rw [hl]; exact lt_irrefl _)
  · exact absurd h (mono (he ▸ mem_placesOn hz) hl).not_gt

/-- Numbers agree exactly at common places. -/
theorem placeNumber_eq_iff (hx : x ∈ (P i).pts) (hz : z ∈ (P j).pts) :
    placeNumber P u i x = placeNumber P u j z ↔ x.1 = z.1 ∧ u i x = u j z := by
  refine ⟨fun h => ?_, fun h => by simp only [placeNumber, h.1, h.2]⟩
  have he : x.1 = z.1 := show (placeNumber P u i x).1 = (placeNumber P u j z).1 by rw [h]
  refine ⟨he, le_antisymm (not_lt.1 fun hl => ?_) (not_lt.1 fun hl => ?_)⟩
  · exact ((placeNumber_lt_iff hz hx he.symm).2 hl).ne' (congrArg Prod.snd h)
  · exact ((placeNumber_lt_iff hx hz he).2 hl).ne (congrArg Prod.snd h)

/-- A pattern with points and arcs of another is a part of it. -/
theorem eq_ofClosed {U Q : K.Pattern} (hsub : Q.pts ⊆ U.pts) (hp : Q.partner = U.partner) :
    Q = U.ofClosed Q.pts hsub fun F y hi hy => hp ▸ Q.partner_mem F hi.1 y hy hi.2.2 := by
  cases Q
  cases hp
  rfl

/-- **The union**: a separated family of placed patterns consists of renumbered parts of one
reduced pattern. -/
theorem IsSeparatedFamily.exists_union (h : IsSeparatedFamily P u) :
    ∃ (U : K.Pattern) (Q : ι → K.Pattern), U.IsReduced ∧
      (∀ y ∈ U.pts, ∃ i, y ∈ (Q i).pts) ∧
      ∀ i, IsPatternMap 1 (placeNumber P u i) (P i) (Q i) ∧ (Q i).pts ⊆ U.pts ∧
        (Q i).partner = U.partner := by
  classical
  let pts : Finset (Finset V × ℤ) := univ.biUnion fun i => (P i).pts.image (placeNumber P u i)
  have hpts : ∀ {y}, y ∈ pts → ∃ i, ∃ x ∈ (P i).pts, placeNumber P u i x = y := fun hy => by
    obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
    exact ⟨i, Finset.mem_image.1 hy⟩
  have hmem : ∀ i, ∀ x ∈ (P i).pts, placeNumber P u i x ∈ pts := fun i x hx =>
    Finset.mem_biUnion.2 ⟨i, mem_univ i, Finset.mem_image_of_mem _ hx⟩
  let pr : Finset V → Finset V × ℤ → Finset V × ℤ := fun F y =>
    if hy : ∃ q : ι × (Finset V × ℤ), q.2 ∈ (P q.1).pts ∧ placeNumber P u q.1 q.2 = y then
      placeNumber P u hy.choose.1 ((P hy.choose.1).partner F hy.choose.2)
    else y
  have hpr : ∀ {i F x}, (P i).IsIncidence F x →
      pr F (placeNumber P u i x) = placeNumber P u i ((P i).partner F x) := by
    intro i F x hx
    have hy : ∃ q : ι × (Finset V × ℤ), q.2 ∈ (P q.1).pts ∧
        placeNumber P u q.1 q.2 = placeNumber P u i x := ⟨(i, x), hx.2.1, rfl⟩
    simp only [pr, dif_pos hy]
    obtain ⟨hmem', heq⟩ := hy.choose_spec
    generalize hy.choose = q at hmem' heq ⊢
    obtain ⟨he, ht⟩ := (placeNumber_eq_iff hmem' hx.2.1).1 heq
    have hq : (P q.1).IsIncidence F q.2 := ⟨hx.1, hmem', he ▸ hx.2.2⟩
    exact (placeNumber_eq_iff hq.partner.2.1 hx.partner.2.1).2
      (h.partner_common _ _ F _ _ hq hx he ht)
  let U : K.Pattern :=
    { pts := pts
      partner := pr
      mem_edges := fun y hy => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        exact (P i).mem_edges x hx
      partner_mem := fun F hF y hy hyF => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        rw [hpr ⟨hF, hx, hyF⟩]
        exact hmem i _ ((P i).partner_mem F hF x hx hyF)
      partner_subset := fun F hF y hy hyF => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        rw [hpr ⟨hF, hx, hyF⟩]
        exact (P i).partner_subset F hF x hx hyF
      partner_partner := fun F hF y hy hyF => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        have hi : (P i).IsIncidence F x := ⟨hF, hx, hyF⟩
        rw [hpr hi, hpr hi.partner, hi.partner_partner]
      partner_ne := fun F hF y hy hyF e => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        have hi : (P i).IsIncidence F x := ⟨hF, hx, hyF⟩
        rw [hpr hi] at e
        obtain ⟨he, ht⟩ := (placeNumber_eq_iff hi.partner.2.1 hx).1 e
        exact hi.partner_ne ((h.placing i).eq_of_eq hi.partner.2.1 hx he ht)
      noncrossing := fun F hF y hy hyF w hw hwF hwy hwy' => by
        obtain ⟨i, x, hx, rfl⟩ := hpts hy
        obtain ⟨j, z, hz, rfl⟩ := hpts hw
        have hi : (P i).IsIncidence F x := ⟨hF, hx, hyF⟩
        have hj : (P j).IsIncidence F z := ⟨hF, hz, hwF⟩
        rw [hpr hi] at hwy' ⊢
        rw [hpr hj]
        obtain ⟨m, hm⟩ : ∃ m, IsLeast (↑F : Set V) m := ⟨_, F.isLeast_min'
          (Finset.card_pos.1 (by rw [card_of_mem_triangles hF]; norm_num))⟩
        have apart : ∀ {a w : Finset V × ℤ}, a ∈ (P i).pts → w ∈ (P j).pts →
            placeNumber P u j w ≠ placeNumber P u i a →
            ¬ (a.1 = w.1 ∧ u i a = u j w) ∧ ((placeNumber P u i a).1 = w.1 → u j w ≠ u i a ∧
              ((placeNumber P u i a).2 < (placeNumber P u j w).2 ↔ u i a < u j w) ∧
                (placeNumber P u i a).2 ≠ (placeNumber P u j w).2) := fun {a w} ha hw hne =>
          ⟨fun e => hne ((placeNumber_eq_iff ha hw).2 e).symm, fun e =>
            ⟨fun ht => hne ((placeNumber_eq_iff hw ha).2 ⟨e.symm, ht⟩),
              placeNumber_lt_iff ha hw e, fun hn => hne (Prod.ext e.symm hn.symm)⟩⟩
        -- the far end of the second arc is apart from the first as well
        have hne₁ : placeNumber P u j ((P j).partner F z) ≠ placeNumber P u i x := fun e => by
          have := congrArg (pr F) e
          rw [hpr hj.partner, hj.partner_partner, hpr hi] at this
          exact hwy' this
        have hne₂ : placeNumber P u j ((P j).partner F z) ≠
            placeNumber P u i ((P i).partner F x) := fun e => by
          have := congrArg (pr F) e
          rw [hpr hj.partner, hj.partner_partner, hpr hi.partner, hi.partner_partner] at this
          exact hwy this
        have key : ∀ {w}, (P j).IsIncidence F w →
            placeNumber P u j w ≠ placeNumber P u i x →
            placeNumber P u j w ≠ placeNumber P u i ((P i).partner F x) →
            before F (placeNumber P u i x) (placeNumber P u j w) +
              before F (placeNumber P u i ((P i).partner F x)) (placeNumber P u j w) =
            sideBit (P i) (u i) F x (Pi.single m 1) +
              sideBit (P i) (u i) F x (location w.1 (u j w)) := fun {w} hw n₀ n₁ =>
          Exchange.before_add_before (X := placeNumber P u i x)
            (X' := placeNumber P u i ((P i).partner F x)) (Z := placeNumber P u j w)
            (h.reduced i) (h.placing i) hi
            ⟨(h.placing j).pos w hw.2.1, (h.placing j).lt_one w hw.2.1⟩ rfl rfl hw.2.2
            ((P j).card_fst (x := w) hw.2.1) (apart hx hw.2.1 n₀).2
            (apart hi.partner.2.1 hw.2.1 n₁).2 hm
        rw [add_assoc (before F (placeNumber P u i x) (placeNumber P u j z) + _), key hj hwy hwy',
          key hj.partner hne₁ hne₂, h.sideBit_eq i j F x z hi hj (apart hx hz hwy).1
            (apart hi.partner.2.1 hz hwy').1]
        exact CharTwo.add_self_eq_zero _ }
  let S : ι → Finset (Finset V × ℤ) := fun i => (P i).pts.image (placeNumber P u i)
  have hS : ∀ i, S i ⊆ U.pts := fun i y hy => Finset.mem_biUnion.2 ⟨i, mem_univ i, hy⟩
  have hclosed : ∀ i F y, U.IsIncidence F y → y ∈ S i → U.partner F y ∈ S i :=
      fun i F y hy hyS => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyS
    show pr F _ ∈ _
    rw [hpr (i := i) ⟨hy.1, hx, hy.2.2⟩]
    exact Finset.mem_image_of_mem _ ((P i).partner_mem F hy.1 x hx hy.2.2)
  let Q : ι → K.Pattern := fun i => U.ofClosed (S i) (hS i) (hclosed i)
  have hmap : ∀ i, IsPatternMap 1 (placeNumber P u i) (P i) (Q i) := fun i =>
    { simplicial := isSimplicial_one
      bijOn := ⟨fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx),
        fun x hx z hz e => (h.placing i).eq_of_eq hx hz ((placeNumber_eq_iff hx hz).1 e).1
          ((placeNumber_eq_iff hx hz).1 e).2,
        fun y hy => (Finset.mem_image.1 (Finset.mem_coe.1 hy)).imp fun _ h => h⟩
      fst_eq := fun x _ => by simp [placeNumber]
      map_partner := fun F x hx => by
        show _ = pr _ _
        rw [show F.image ⇑(1 : Equiv.Perm V) = F by simp, hpr hx] }
  refine ⟨U, Q, fun s hs x y hxy he => ?_, fun y hy => ?_, fun i => ⟨hmap i, hS i, rfl⟩⟩
  · obtain ⟨hxU, hxs⟩ := Finset.mem_filter.1 x.2
    obtain ⟨i, a, ha, hax⟩ := hpts hxU
    have hxQ : x.1 ∈ (Q i).ptsIn s :=
      Finset.mem_filter.2 ⟨hax ▸ Finset.mem_image_of_mem _ ha, hxs⟩
    have hy : (y : Finset V × ℤ) ∈ U.curve hs x := Pattern.mem_curve.2 ⟨y.2, hxy⟩
    have hc := Pattern.curve_ofClosed (P := U) (hS := hS i) (h := hclosed i) hs ⟨x.1, hxQ⟩
    rw [← hc] at hy
    obtain ⟨hy', hxy'⟩ := Pattern.mem_curve.1 hy
    exact Subtype.ext (congrArg Subtype.val
      ((hmap i).isReduced (h.reduced i) s hs ⟨x.1, hxQ⟩ ⟨y.1, hy'⟩ hxy' he) :)
  · obtain ⟨i, x, hx, rfl⟩ := hpts hy
    exact ⟨i, Finset.mem_image_of_mem _ hx⟩

end SmithConjecture.Engine
