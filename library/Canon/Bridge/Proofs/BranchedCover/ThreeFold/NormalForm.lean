/-
Closed oriented three-manifolds are presented by descending diagrams with small circles.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.BasePoints
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingStep
import Canon.Lemmas.BranchedCover.ThreeFold.Descending
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# The normal form of a surgery presentation

A surgery link is put in general position and turned, so that each component has a single
rightmost point.  At every crossing where the branches are in the wrong order for the descending
link, the crossing is switched at the cost of one small circle around the two branches.  The
components, read from their rightmost points, and the circles form a descending diagram with
sites.

## Main results

* `BranchedCover.exists_descendingDiagram`
-/

open Function Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

open Canon
open Canon.Link (planeCross)

namespace RingedDiagram

variable {D : RingedDiagram}

/-- No visit lies below itself. -/
theorem not_isBelow_self (p : Fin D.link.numComponents × ℝ) : ¬D.IsBelow p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- Of two visits at most one is below the other. -/
theorem IsBelow.asymm {p q : Fin D.link.numComponents × ℝ} (h : D.IsBelow p q) :
    ¬D.IsBelow q p := by
  rintro (h' | ⟨e', h'⟩) <;> rcases h with h | ⟨e, h⟩
  · exact lt_asymm h h'
  · exact h'.ne e.symm
  · exact h.ne e'.symm
  · exact lt_asymm h h'

/-- The crossings at which the visit that comes first in the order from below is the upper one. -/
def switched (D : RingedDiagram) (f : Fin D.link.numComponents → ℝ → ℝ) :
    Set ((Fin D.link.numComponents × ℝ) × (Fin D.link.numComponents × ℝ)) :=
  {x | x.1.2 ∈ Ico (0 : ℝ) 1 ∧ x.2.2 ∈ Ico (0 : ℝ) 1 ∧
    D.link.shadow x.1.1 x.1.2 = D.link.shadow x.2.1 x.2.2 ∧ D.IsBelow x.1 x.2 ∧
      f x.2.1 x.2.2 < f x.1.1 x.1.2}

/-- There are finitely many switched crossings. -/
theorem finite_switched (f : Fin D.link.numComponents → ℝ → ℝ) : (D.switched f).Finite := by
  refine (D.isGeneric.finite_doublePoints.prod D.isGeneric.finite_doublePoints).subset ?_
  rintro ⟨p, q⟩ ⟨hp, hq, hs, hb, -⟩
  have hne : p ≠ q := fun e => not_isBelow_self q (e ▸ hb)
  exact ⟨⟨hp, q, hq, fun h => hne (D.link.eq_of_sameParam_of_mem hq hp h).symm, hs.symm⟩,
    ⟨hq, p, hp, fun h => hne (D.link.eq_of_sameParam_of_mem hp hq h), hs⟩⟩

/-- Without switched crossings separating heights are admissible. -/
theorem IsSeparating.isAdmissible {f : Fin D.link.numComponents → ℝ → ℝ} (hf : D.IsSeparating f)
    (h : D.switched f = ∅) : D.IsAdmissible f :=
  ⟨hf.smooth, hf.periodic, fun p q hp hq hs hb => lt_of_le_of_ne
    (le_of_not_gt fun hlt => eq_empty_iff_forall_notMem.1 h (p, q) ⟨hp, hq, hs, hb, hlt⟩)
    fun he => not_isBelow_self q ((hf.separates p q hp hq hs he) ▸ hb)⟩

/-- Rings can be added until the heights are admissible, through equivalent framed links. -/
theorem exists_admissible (n : ℕ) : ∀ {D : RingedDiagram} {G : SpatialFramedLink}
    {f : Fin D.link.numComponents → ℝ → ℝ} {ε : ℝ} {mid half : Fin D.numRings → ℝ},
    D.IsRealisedBy G f ε mid half → D.IsSeparating f → D.IsSmall ε →
    D.IsEncircling f mid half → (D.switched f).ncard ≤ n →
    (∀ x ∈ D.switched f, ∀ j b, D.visit j b ≠ x.1 ∧ D.visit j b ≠ x.2) →
    ∃ (D' : RingedDiagram) (G' : SpatialFramedLink) (f' : Fin D'.link.numComponents → ℝ → ℝ)
      (ε' : ℝ) (mid' half' : Fin D'.numRings → ℝ), G'.IsFennRourkeEquivalent G ∧
      D'.IsRealisedBy G' f' ε' mid' half' ∧ D'.IsAdmissible f' ∧ D'.IsSmall ε' ∧
      D'.IsEncircling f' mid' half' := by
  induction n with
  | zero =>
    intro D G f ε mid half hG hf hε henc hcard _
    exact ⟨D, G, f, ε, mid, half, Relation.EqvGen.refl _, hG, hf.isAdmissible
      ((ncard_eq_zero (finite_switched f)).1 (Nat.le_zero.1 hcard)), hε, henc⟩
  | succ n ih =>
    intro D G f ε mid half hG hf hε henc hcard hfree
    rcases (D.switched f).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨D, G, f, ε, mid, half, Relation.EqvGen.refl _, hG, hf.isAdmissible h, hε, henc⟩
    obtain ⟨p, q⟩ := x
    obtain ⟨hp, hq, hs, hb, hlt⟩ := hx
    have hpq : p ≠ q := fun e => hlt.ne (by rw [e])
    have hnp : ∀ j b, D.visit j b ≠ p := fun j b =>
      (hfree (p, q) ⟨hp, hq, hs, hb, hlt⟩ j b).1
    have hnq : ∀ j b, D.visit j b ≠ q := fun j b =>
      (hfree (p, q) ⟨hp, hq, hs, hb, hlt⟩ j b).2
    obtain ⟨f', G', ε', mid', half', hGG', hG', hf', hε', henc', hfp, hfq, hrest⟩ :=
      exists_switch (p := p) (q := q) (hp := hp) (hq := hq) (hpq := hpq) (hs := hs) (hnp := hnp)
        (hnq := hnq) hG hf hε henc
    set D' := D.addRing p q hp hq hpq hs hnp hnq
    have hkey : ∀ r r' : Fin D.link.numComponents × ℝ, (r, r') ∈ D'.switched f' →
        (r ≠ p ∧ r ≠ q ∧ r' ≠ p ∧ r' ≠ q) ∧ (r, r') ∈ D.switched f := by
      rintro r r' ⟨hr, hr', hsr, hbr, hltr⟩
      have hne : r ≠ r' := fun e => not_isBelow_self (D := D') r' (e ▸ hbr)
      have hother : ∀ {a b c : Fin D.link.numComponents × ℝ}, a.2 ∈ Ico (0 : ℝ) 1 →
          b.2 ∈ Ico (0 : ℝ) 1 → c.2 ∈ Ico (0 : ℝ) 1 →
          D.link.shadow a.1 a.2 = D.link.shadow b.1 b.2 →
          D.link.shadow a.1 a.2 = D.link.shadow c.1 c.2 → a ≠ b → a ≠ c → b = c :=
        fun ha hb hc e e' hab hac => by
          rcases D.isGeneric.double _ _ _ ha hb hc e e' with h | h | h
          exacts [absurd h hab, absurd h hac, h]
      have hrp : r ≠ p := by
        rintro rfl
        obtain rfl := hother hp hq hr' hs hsr hpq hne
        exact absurd hltr (by rw [hfp, hfq]; exact hlt.le.not_gt)
      have hr'q : r' ≠ q := by
        rintro rfl
        exact hrp (hother hq hp hr hs.symm hsr.symm hpq.symm hne.symm).symm
      have hrq : r ≠ q := by
        rintro rfl
        obtain rfl := hother hq hp hr' hs.symm hsr hpq.symm hne
        exact IsBelow.asymm (D := D) hb hbr
      have hr'p : r' ≠ p := by
        rintro rfl
        exact hrq (hother hp hq hr hs hsr.symm hpq hne.symm).symm
      have hd : ¬SameParam r r' := fun h => hne (D.link.eq_of_sameParam_of_mem hr hr' h)
      have hd' : ¬SameParam r' r := fun h => hne (D.link.eq_of_sameParam_of_mem hr' hr h).symm
      have e₁ := hrest r r' hd hsr (fun h => hrp (D.link.eq_of_sameParam_of_mem hr hp h))
        fun h => hrq (D.link.eq_of_sameParam_of_mem hr hq h)
      have e₂ := hrest r' r hd' hsr.symm
        (fun h => hr'p (D.link.eq_of_sameParam_of_mem hr' hp h))
        fun h => hr'q (D.link.eq_of_sameParam_of_mem hr' hq h)
      rw [e₁, e₂] at hltr
      exact ⟨⟨hrp, hrq, hr'p, hr'q⟩, hr, hr', hsr, hbr, hltr⟩
    have hsub : D'.switched f' ⊂ D.switched f :=
      ⟨fun y hy => (hkey y.1 y.2 hy).2, fun h => (hkey p q (h ⟨hp, hq, hs, hb, hlt⟩)).1.1 rfl⟩
    obtain ⟨D'', G'', f'', ε'', mid'', half'', hGG'', hrest''⟩ := ih hG' hf' hε' henc'
      (Nat.le_of_lt_succ ((ncard_lt_ncard hsub (finite_switched f)).trans_le hcard)) (by
        intro y hy j b
        obtain ⟨⟨h1, h2, h3, h4⟩, hy'⟩ := hkey y.1 y.2 hy
        refine Fin.lastCases ?_ (fun i => ?_) j
        · cases b <;> simp [addRing, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
        · simpa [D', addRing] using hfree _ hy' i b)
    exact ⟨D'', G'', f'', ε'', mid'', half'', Relation.EqvGen.trans _ _ _ hGG'' hGG', hrest''⟩

/-- Every framed link is equivalent to one realising a ringed diagram with admissible heights. -/
theorem exists_ringedDiagram (L : SpatialFramedLink) :
    ∃ (D : RingedDiagram) (G : SpatialFramedLink) (f : Fin D.link.numComponents → ℝ → ℝ)
      (ε : ℝ) (mid half : Fin D.numRings → ℝ), G.IsFennRourkeEquivalent L ∧
      D.IsRealisedBy G f ε mid half ∧ D.IsAdmissible f ∧ D.IsSmall ε ∧
      D.IsEncircling f mid half := by
  obtain ⟨v, -, hgen⟩ := GeneralPosition.exists_mem_isGeneric_shearLink L.toLink isOpen_univ
    univ_nonempty
  obtain ⟨θ, hgenθ, base, hbase, hnd⟩ := exists_turned_link_with_base hgen
  let D : RingedDiagram :=
    { link := (GeneralPosition.shearLink L.toLink v).move (turnIsotopy θ)
      isGeneric := hgenθ
      base := base
      lt_base := hbase
      not_isDoublePoint_base := hnd
      numRings := 0
      visit := fun j => j.elim0
      visit_mem := fun j => j.elim0
      visit_injective := fun x => x.1.elim0
      shadow_visit := fun j => j.elim0
      dir := fun j => j.elim0
      planeCross_dir := fun j => j.elim0 }
  let f : Fin D.link.numComponents → ℝ → ℝ := fun k t => D.link.curve k t 2
  obtain ⟨ε, hε, hsmall⟩ := D.exists_isSmall
  have hf : D.IsSeparating f := by
    refine ⟨fun k => contDiff_euclidean.1 (D.link.smooth k) 2,
      fun k t => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (D.link.periodic k t),
      fun p q hp hq hs he => ?_⟩
    by_contra hpq
    exact Link.height_ne hs (fun h => hpq (D.link.eq_of_sameParam_of_mem hp hq h)) he
  let φ := GeneralPosition.shearIsotopy v
  let G₀ : SpatialFramedLink := (L.move φ).move (turnIsotopy θ)
  have hG₀ : G₀.IsFennRourkeEquivalent L := Relation.EqvGen.trans _ _ _
    (isFennRourkeEquivalent_of_isotopic
      ((L.move φ).isIsotopic_move (turnIsotopy θ)).isIsotopicUnoriented)
    (isFennRourkeEquivalent_of_isotopic (L.isIsotopic_move φ).isIsotopicUnoriented)
  have hreal : D.IsRealisedBy G₀ f ε (fun j => j.elim0) (fun j => j.elim0) := by
    refine ⟨Equiv.sumEmpty _ _, fun k => funext fun t => ?_, fun j => j.elim0⟩
    have hφ : φ.toFun 1 (L.curve k t) = (GeneralPosition.shearLink L.toLink v).curve k t :=
      congrArg (fun w => GeneralPosition.shearBy w (L.curve k t)) (one_smul ℝ v)
    refine (congrArg ((turnIsotopy θ).toFun 1) hφ).trans (?_ : D.link.curve k t = _)
    ext i
    fin_cases i <;> simp [lift, f]
  obtain ⟨D', G', f', ε', mid', half', hGG', hrest⟩ := exists_admissible (D.switched f).ncard
    hreal hf (hsmall ε ⟨hε, le_rfl⟩) (fun j => j.elim0) le_rfl fun _ _ j => j.elim0
  exact ⟨D', G', f', ε', mid', half', Relation.EqvGen.trans _ _ _ hGG' hG₀, hrest⟩

/-- Two parameters read from the base points are one visit exactly when the parameters are. -/
theorem sameParam_shift {p q : Fin D.link.numComponents × ℝ} :
    SameParam (p.1, p.2 + D.base p.1) (q.1, q.2 + D.base q.1) ↔ SameVisit p q := by
  constructor <;> rintro ⟨h, k, hk⟩ <;> refine ⟨h, k, ?_⟩
  · rw [show q.1 = p.1 from h.symm] at hk
    simp only at hk
    linarith
  · simp only
    rw [show q.1 = p.1 from h.symm]
    linarith

/-- Crossings and their data, read from the base points, are a descending diagram whose curves
are the lifted components and the rings, shifted. -/
theorem IsAdmissible.exists_descendingDiagram {f : Fin D.link.numComponents → ℝ → ℝ}
    (hf : D.IsAdmissible f) {mid half : Fin D.numRings → ℝ} (henc : D.IsEncircling f mid half) :
    ∃ (E : DescendingDiagram)
      (e : Fin D.link.numComponents ⊕ Fin D.numRings ≃ Fin (E.numComponents + E.numSites)),
      ∀ ε t, (∀ k, pairPoint (E.combinedCurve ε (e (.inl k)) t) = D.lift f k (t + D.base k)) ∧
        ∀ j, pairPoint (E.combinedCurve ε (e (.inr j)) t) = D.ring ε mid half j t := by
  let c : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hcre : ∀ v : ℝ × ℝ, (c v).re = v.1 := fun v => by simp [c]
  have hcim : ∀ v : ℝ × ℝ, (c v).im = v.2 := fun v => by simp [c]
  have hcinj : Injective c := Complex.equivRealProdCLM.symm.injective
  have hcross : ∀ v w : ℝ × ℝ, (c v * conj (c w)).im = -planeCross v w := fun v w => by
    simp [planeCross, Complex.mul_im, hcre, hcim]
    ring
  let sh : Fin D.link.numComponents × ℝ → Fin D.link.numComponents × ℝ :=
    fun p => (p.1, p.2 + D.base p.1)
  let fr : Fin D.link.numComponents × ℝ → Fin D.link.numComponents × ℝ :=
    fun p => (p.1, Int.fract (p.2 + D.base p.1))
  have hfr : ∀ p, SameParam (fr p) (sh p) := fun p => D.link.sameParam_fract' (sh p)
  have hfrmem : ∀ p, (fr p).2 ∈ Ico (0 : ℝ) 1 := fun p =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsh : ∀ p, D.link.shadow (fr p).1 (fr p).2 = D.link.shadow (sh p).1 (sh p).2 := fun p =>
    (D.link.shadow_eq_of_sameParam (hfr p)).symm
  have hft : ∀ p, f (fr p).1 (fr p).2 = f (sh p).1 (sh p).2 := fun p =>
    (hf.isSeparating.eq_of_sameParam (hfr p)).symm
  have hd : ∀ k t, HasDerivAt (fun u => c (D.link.shadow k (u + D.base k)))
      (c (deriv (D.link.shadow k) (t + D.base k))) t := fun k t =>
    c.hasFDerivAt.comp_hasDerivAt t
      (((D.link.contDiff_shadow_infty k).differentiable (by simp) _).hasDerivAt.comp_add_const t _)
  let E : DescendingDiagram :=
    { numComponents := D.link.numComponents
      curve := fun k t => (c (D.link.shadow k (t + D.base k)), f k (t + D.base k))
      contDiff_curve := fun k =>
        (c.contDiff.comp ((D.link.contDiff_shadow_infty k).comp
          (contDiff_id.add contDiff_const))).prodMk
          ((hf.smooth k).comp (contDiff_id.add contDiff_const))
      periodic_curve := fun k t => by
        simp only [add_right_comm t 1, D.link.shadow_periodic k _, hf.periodic k _]
      deriv_shadow_ne_zero := fun k t => by
        rw [(hd k t).deriv]
        exact fun h => D.isGeneric.immersed k _ (hcinj (h.trans (map_zero c).symm))
      finite_crossings := by
        refine (D.isGeneric.finite_doublePoints.image
          fun r => (r.1, Int.fract (r.2 - D.base r.1))).subset ?_
        rintro p ⟨hp, q, hne, he⟩
        refine ⟨fr p, ⟨hfrmem p, fr q, hfrmem q, fun h => hne (sameParam_shift.1 ?_), ?_⟩,
          Prod.ext rfl ?_⟩
        · exact ((hfr p).symm.trans (SameParam.symm (p := fr q) (q := fr p) h)).trans (hfr q)
        · exact (hsh q).trans ((hcinj he).symm.trans (hsh p).symm)
        · simp only [fr]
          rw [Int.fract_eq_iff]
          refine ⟨hp.1, hp.2, -⌊p.2 + D.base p.1⌋, ?_⟩
          rw [← Int.self_sub_floor]
          push_cast
          ring
      double := fun p q r hq hr => by
        rcases D.isGeneric.sameParam_or (p := sh p) (q := sh q) (r := sh r) (hcinj hq) (hcinj hr)
          with h | h | h
        exacts [.inl (sameParam_shift.1 h), .inr (.inl (sameParam_shift.1 h)),
          .inr (.inr (sameParam_shift.1 h))]
      transverse := fun p q hne he => by
        rw [(hd p.1 p.2).deriv, (hd q.1 q.2).deriv, hcross, neg_ne_zero]
        have ht := D.isGeneric.transverse (fr p) (fr q) (hfrmem p) (hfrmem q)
          (fun h => hne (sameParam_shift.1
            (((hfr p).symm.trans (h ▸ hfr q) : SameParam (sh p) (sh q)))))
          ((hsh p).trans ((hcinj he).trans (hsh q).symm))
        rwa [← D.link.deriv_shadow_eq_of_sameParam (hfr p),
          ← D.link.deriv_shadow_eq_of_sameParam (hfr q)] at ht
      re_lt_base := fun k t ht => by
        rw [hcre, hcre, zero_add]
        refine D.lt_base k _ fun j hj => ?_
        have h0 : t = j := by linarith
        rw [h0] at ht
        have h1 : (0 : ℤ) < j := by exact_mod_cast ht.1
        have h2 : j < 1 := by exact_mod_cast ht.2
        omega
      base_simple := fun k q he => sameParam_shift.1 (by
        by_contra hne
        refine D.not_isDoublePoint_base k ⟨fr q, hfrmem q, fun h => hne ?_, ?_⟩
        · show SameParam (k, 0 + D.base k) (sh q)
          rw [zero_add]
          exact (SameParam.symm (p := fr q) (q := (k, D.base k)) h).trans (hfr q)
        · exact (hsh q).trans (by simpa using (hcinj he).symm))
      lt_of_lt_component := fun j k hjk s t he => by
        have h := hf.lt_of_isBelow (fr (j, s)) (fr (k, t)) (hfrmem _) (hfrmem _)
          ((hsh (j, s)).trans ((hcinj he).trans (hsh (k, t)).symm)) (Or.inl hjk)
        rwa [hft, hft] at h
      descending := fun k s hs t ht hst he => by
        have htu : ∀ u ∈ Ioo (0 : ℝ) 1, D.turn (fr (k, u)) = u := fun u hu => by
          simp only [turn, fr]
          rw [Int.fract_eq_iff]
          refine ⟨hu.1.le, hu.2, -⌊u + D.base k⌋, ?_⟩
          rw [← Int.self_sub_floor]
          push_cast
          ring
        have h := hf.lt_of_isBelow (fr (k, t)) (fr (k, s)) (hfrmem _) (hfrmem _)
          ((hsh (k, t)).trans ((hcinj he).symm.trans (hsh (k, s)).symm))
          (Or.inr ⟨rfl, by rw [htu s hs, htu t ht]; exact hst⟩)
        rwa [hft, hft] at h
      numSites := D.numRings
      visit := fun j => (((D.visit j false).1, (D.visit j false).2 - D.base (D.visit j false).1),
        ((D.visit j true).1, (D.visit j true).2 - D.base (D.visit j true).1))
      direction := fun j => c (D.dir j)
      middle := mid
      halfHeight := half
      visit_ne := fun j h => D.not_sameParam_visit j (by
        have := sameParam_shift.2 h
        simpa only [sub_add_cancel] using this)
      visit_shadow := fun j => by simp only [sub_add_cancel, D.shadow_visit j]
      site_injective := fun i j h => by
        simp only [sub_add_cancel] at h
        refine D.segmentPoint_zero_injective ?_
        simpa [segmentPoint] using hcinj h
      direction_transverse := fun j => by
        constructor <;> rw [(hd _ _).deriv, hcross, neg_ne_zero] <;>
          simp only [sub_add_cancel] <;> exact D.planeCross_dir j _
      encircles := fun j => by
        simp only [sub_add_cancel]
        exact ⟨henc j false, henc j true⟩ }
  refine ⟨E, finSumFinEquiv, fun ε t => ⟨fun k => ?_, fun j => ?_⟩⟩
  · ext i
    fin_cases i <;>
      simp [DescendingDiagram.combinedCurve, pairPoint, lift, E, hcre, hcim, Link.shadow]
  · ext i
    fin_cases i <;>
      simp [DescendingDiagram.combinedCurve, DescendingDiagram.siteCircle,
        DescendingDiagram.sitePoint, pairPoint, ring, segmentPoint, E, hcre, hcim,
        -Complex.ofReal_mul, -Complex.ofReal_cos]

end RingedDiagram

/-- Every connected closed oriented three-manifold has a descending diagram with sites such that
for every small width the components and the circles at the sites are a surgery presentation of
it. -/
theorem exists_descendingDiagram (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ D : DescendingDiagram, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (G : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        G.IsSurgeryPresentation N.orientation ∧
        AreOrientedHomeomorphic M.orientation N.orientation ∧
        ∃ idx : Fin (D.numComponents + D.numSites) ≃ Fin G.numComponents,
          ∀ i t, G.curve (idx i) t = pairPoint (D.combinedCurve ε i t) := by
  obtain ⟨L, N₀, hL, hM⟩ := lickorish_wallace_proved M
  obtain ⟨D, G, f, ε₁, mid, half, hGL, hreal, hf, hsmall, henc⟩ :=
    RingedDiagram.exists_ringedDiagram L
  obtain ⟨E, e, hE⟩ := hf.exists_descendingDiagram henc
  obtain ⟨ε₀, hε₀, hall⟩ := D.exists_isSmall
  refine ⟨E, eventually_of_mem (Ioc_mem_nhdsGT hε₀) fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁, e₁, hl, hr⟩ := RingedDiagram.exists_transfer hreal hf.isSeparating hsmall henc
    hf.smooth hf.periodic (fun p q _ _ _ h => h) (hall ε hε) henc
  obtain ⟨G₂, hG₂, e₂, h₂⟩ := exists_framedLink_reparam G₁ e₁ (fun _ => false)
    (Sum.elim D.base fun _ => 0)
  obtain ⟨N, hN⟩ := G₂.exists_isSurgeryPresentation
  have hequiv : G₂.IsFennRourkeEquivalent L :=
    Relation.EqvGen.trans _ _ _ hG₂ (Relation.EqvGen.trans _ _ _ hG₁ hGL)
  refine ⟨G₂, N, hN, hM.trans (hequiv.areOrientedHomeomorphic hN hL).symm, e.symm.trans e₂,
    fun i t => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective i
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, h₂]
  rcases x with k | j
  · rw [hl, (hE ε t).1]
    simp
  · rw [hr, (hE ε t).2]
    simp

end BranchedCover
