/-
The tables of lenses of the pairs of the auxiliary quadruple and their choices.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxBands
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxCells
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxClasses
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LensOperators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses

/-!
# Tables of the six pairs

Two of the four families bound two lenses in each band, and every other region holds
a marked point.  A common point of the two tori is a choice of a crossing in every band and of one
of the meetings on the torus.  So in each sector there is one tuple of upper crossings, and a
lower crossing is flipped up within the sector.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.auxTuple`: the tuple of a choice and a meeting.
* `FloerAnalysis.Surgery.TriangleFrame.IsAuxTable`: a table of the lenses.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_isAuxTable`: tables exist.
* `FloerAnalysis.Surgery.TriangleFrame.IsAuxTable.choice`, `eq_of_lowerCount_eq_zero`,
  `exists_flip`: the choices of the common points.
* `FloerAnalysis.Surgery.TriangleFrame.apply_auxMarked_eq`: a domain has one value at the marked
  points.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy Isotopy.LensTable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {a b : Fin 4}

/-- The tuple of the crossing `s i` in each band `i` and the point `p`. -/
def auxTuple (ε : ℝ) (a b : Fin 4) (s : Fin t → Bool) (p : S) : SymmetricProductSpace S (t + 1) :=
  SymmetricProductSpace.mk (Fin.snoc (α := fun _ => S)
    (fun i => F.auxBand ε a b i (Isotopy.cornerAngle (s i), 0)) p)

/-- The crossings of the bands are on both circles of their band. -/
theorem auxBand_corner_mem (hε : 0 < ε) (hε' : ε ≤ 1) (a b : Fin 4) (i : Fin t) (s : Bool) :
    F.auxBand ε a b i (Isotopy.cornerAngle s, 0) ∈ range (F.auxFamilies hε hε' a i.castSucc) ∧
      F.auxBand ε a b i (Isotopy.cornerAngle s, 0) ∈ range (F.auxFamilies hε hε' b i.castSucc) := by
  rw [F.range_auxFamilies_castSucc, F.range_auxFamilies_castSucc, ← (F.range_auxBand ε a b i).1,
    ← (F.range_auxBand ε a b i).2]
  refine ⟨⟨_, rfl⟩, Isotopy.cornerAngle s, ?_⟩
  show F.auxBand ε a b i _ = _
  rw [show lensHeight (Isotopy.cornerAngle s) = 0 by
    cases s <;> simp [Isotopy.cornerAngle, lensHeight]]

/-- The tuples with a meeting on the torus are common points of the two tori. -/
theorem auxTuple_mem (hε : 0 < ε) (hε' : ε ≤ 1) {a b : Fin 4} (s : Fin t → Bool) {p : S}
    (hp : p ∈ F.auxMeets hε hε' a b) :
    F.auxTuple ε a b s p ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b) := by
  constructor <;> refine ⟨_, fun k => ?_, rfl⟩ <;> induction k using Fin.lastCases <;>
    simp only [comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
  exacts [hp.1, (F.auxBand_corner_mem hε hε' a b _ _).1, hp.2, (F.auxBand_corner_mem hε hε' a b _ _).2]

/-- A table of the families `a` and `b`: the lenses of the bands, their corners and
the meetings on the torus, which see no lens. -/
structure IsAuxTable (T : RegionTable (range ∘ F.auxFamilies hε hε' a)
    (range ∘ F.auxFamilies hε hε' b) (F.auxMarked ε a b) (Fin t × Bool)
    ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))) : Prop where
  /-- The regions are the lenses. -/
  region : ∀ c, T.region c = bandLenses (F.auxBand ε a b c.1) c.2
  /-- The crossings in the bands. -/
  crossing_band : ∀ c : Fin t × Bool,
    (T.crossing (.inl c) : S) = F.auxBand ε a b c.1 (Isotopy.cornerAngle c.2, 0)
  /-- The crossings on the torus. -/
  crossing_meet : ∀ p, (T.crossing (.inr p) : S) = p
  /-- The quarters in the bands. -/
  quarter : ∀ c k, T.quarter (.inl c) k = (lensQuarter c.2 k).map (Prod.mk c.1)
  /-- No quarter on the torus is in a lens. -/
  quarter_meet : ∀ p k, T.quarter (.inr p) k = none

/-- **Tables exist.** -/
theorem exists_isAuxTable [RiemannSurface S] (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20)
    (hr : ε ≤ F.radius) {a b : Fin 4} (hab : a < b) :
    ∃ T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
        (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)),
      F.IsAuxTable T := by
  have hε2 : ε < 1 / 2 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hc := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  obtain ⟨T, h₁, h₂, h₃, h₄, h₅⟩ := F.exists_lensTable_of_marked (hc a) (hc b)
    (F.crosses_auxFamilies hε hε2 hr hab.ne) (hc a).contMDiff (hc b).contMDiff
    (periodic_auxGraphs ε a) (periodic_auxGraphs ε b) (abs_auxGraphs_lt hε hε4 a)
    (abs_auxGraphs_lt hε hε4 b) (F.range_auxFamilies_last_subset_half hε hε' hε2 hr a)
    (F.range_auxFamilies_last_subset_half hε hε' hε2 hr b) (F.circleSet_auxFamilies hε hε' a)
    (F.circleSet_auxFamilies hε hε' b) (W := F.auxMarked ε a b) (mem_insert _ _)
    (F.auxMarked_subset hε hr a b)
    (fun z hz hx => F.exists_auxMarked_mem_component hε hε' hε4 hr hab hz hx)
    (q := ((↑) : ↥(F.auxMeets hε hε' a b) → S)) Subtype.val_injective (fun u => u.2)
    (fun x hx => (F.mem_band_or_auxMeets hε hε' hε4 hr hx).imp id fun h => ⟨⟨x, h⟩, rfl⟩)
    (F.isBandFamily_auxBand hε hε20 hab) (F.isPositiveAt_auxBand hε hε20 hab)
    (fun i => (F.range_auxBand ε a b i).1) (fun i => (F.range_auxBand ε a b i).2)
    fun i s y hy => F.exists_auxBand_eq hε hab i hy
  exact ⟨T, h₁, h₂, h₃, h₄, h₅⟩

namespace IsAuxTable

variable {F} {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
  (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
  (h : F.IsAuxTable T)
include h

/-- The other crossings see no lens. -/
theorem quarter_other : ∀ c ∉ range (Sum.inl : Fin t × Bool → _), ∀ k, T.quarter c k = none := by
  rintro (c | p) hc k
  exacts [absurd ⟨c, rfl⟩ hc, h.quarter_meet p k]

open scoped Classical in
/-- How often a tuple passes through a crossing. -/
theorem count_auxTuple (s : Fin t → Bool) (p : ↥(F.auxMeets hε hε' a b))
    (c : (Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b)) :
    (SymmetricProductSpace.points (F.auxTuple ε a b s p)).count (T.crossing c : S) =
      Sum.elim (fun e => if s e.1 = e.2 then 1 else 0) (fun q => if p = q then 1 else 0) c := by
  have hmk : F.auxTuple ε a b s p = SymmetricProductSpace.mk (Fin.snoc (α := fun _ => S)
      (fun i => (T.crossing (.inl (i, s i)) : S)) (T.crossing (.inr p) : S)) := by
    simp only [auxTuple, h.crossing_band, h.crossing_meet]
  rw [hmk, DomainBoundary.count_points_mk, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Subtype.val_injective.eq_iff,
    T.crossing.injective.eq_iff]
  rcases c with ⟨i, u⟩ | q
  · simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, if_false, add_zero, Sum.elim_inl]
    rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun e => hl e.1)
      fun e => absurd (Finset.mem_univ i) e]
    simp
  · simp [Sum.inr.injEq]

/-- **A common point of the two tori is a choice** with a meeting on the torus. -/
theorem exists_eq_auxTuple (hd : IsCurveFamily (F.auxFamilies hε hε' a))
    {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b)) :
    ∃ (s : Fin t → Bool) (p : ↥(F.auxMeets hε hε' a b)), x = F.auxTuple ε a b s p := by
  obtain ⟨⟨P, hP, rfl⟩, hxj⟩ := hx
  have hc : ∀ k, ∃ c, (T.crossing c : S) = P k := fun k =>
    (T.crossing.surjective ⟨P k, mem_iUnion.2 ⟨k, hP k⟩,
      mem_circleSet_of_mem_points hxj (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)⟩).imp
      fun c hc => congrArg Subtype.val hc
  have hkl : ∀ {k l}, P k ∈ range (F.auxFamilies hε hε' a l) → k = l := fun {k l} h => by
    by_contra hne
    exact Set.disjoint_left.1 (hd.disjoint hne) (hP k) h
  have hband : ∀ c : Fin t × Bool,
      (T.crossing (.inl c) : S) ∈ range (F.auxFamilies hε hε' a c.1.castSucc) := fun c => by
    rw [h.crossing_band]
    exact (F.auxBand_corner_mem hε hε' a b c.1 c.2).1
  have hlast : ∀ p, (T.crossing (.inr p) : S) ∈ range (F.auxFamilies hε hε' a (Fin.last t)) :=
    fun p => (h.crossing_meet p).symm ▸ p.2.1
  have hb : ∀ i : Fin t, ∃ u, (T.crossing (.inl (i, u)) : S) = P i.castSucc := fun i => by
    obtain ⟨⟨l, u⟩ | p, hcP⟩ := hc i.castSucc
    · obtain rfl := Fin.castSucc_injective t (hkl (hcP ▸ hband (l, u)))
      exact ⟨u, hcP⟩
    · exact absurd (hkl (hcP ▸ hlast p)) (Fin.castSucc_ne_last i)
  choose s hs using hb
  obtain ⟨⟨l, u⟩ | p, hcP⟩ := hc (Fin.last t)
  · exact absurd (hkl (hcP ▸ hband (l, u))).symm (Fin.castSucc_ne_last l)
  refine ⟨s, p, congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))⟩
  · rw [Fin.snoc_last, ← h.crossing_meet, hcP]
  · rw [Fin.snoc_castSucc, ← hs, h.crossing_band]

/-- **Every common point takes one crossing in every band.** -/
theorem choice (hd : IsCurveFamily (F.auxFamilies hε hε' a))
    {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b)) :
    IsBandChoice T Sum.inl x := by
  refine ⟨fun q hq => (T.crossing.surjective ⟨q, mem_circleSet_of_mem_points hx.1 hq,
    mem_circleSet_of_mem_points hx.2 hq⟩).imp fun c hc => congrArg Subtype.val hc, fun i => ?_⟩
  obtain ⟨s, p, rfl⟩ := h.exists_eq_auxTuple hd hx
  rw [h.count_auxTuple, h.count_auxTuple]
  cases hs : s i <;> simp [hs]

/-- The lower crossings of a tuple are the bands where the choice is low. -/
theorem lowerCount_auxTuple (s : Fin t → Bool) (p : ↥(F.auxMeets hε hε' a b)) :
    lowerCount T Sum.inl (F.auxTuple ε a b s p) = (Finset.univ.filter fun i => s i = false).card := by
  classical
  rw [lowerCount, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => h.count_auxTuple s p (.inl (i, false))

/-- The crossing in the window is in a tuple when it is its meeting. -/
theorem mem_auxTuple_meet_iff (s : Fin t → Bool) (p q : ↥(F.auxMeets hε hε' a b)) :
    (q : S) ∈ SymmetricProductSpace.points (F.auxTuple ε a b s p) ↔ p = q := by
  classical
  have := h.count_auxTuple s p (.inr q)
  rw [h.crossing_meet] at this
  rw [← Multiset.count_pos, this]
  by_cases e : p = q <;> simp [e]

/-- **One tuple of upper crossings in each sector.** -/
theorem eq_of_lowerCount_eq_zero (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) (hab : a < b)
    (hd : IsCurveFamily (F.auxFamilies hε hε' a)) {x y : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b))
    (hy : y ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b))
    (hx0 : lowerCount T Sum.inl x = 0) (hy0 : lowerCount T Sum.inl y = 0)
    (hsector : a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points x ↔
      F.lowCrossing ε ∈ SymmetricProductSpace.points y)) : x = y := by
  obtain ⟨s, p, rfl⟩ := h.exists_eq_auxTuple hd hx
  obtain ⟨s', p', rfl⟩ := h.exists_eq_auxTuple hd hy
  rw [h.lowerCount_auxTuple, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx0 hy0
  obtain rfl : s = s' := funext fun i =>
    (Bool.eq_true_of_not_eq_false (hx0 (Finset.mem_univ i))).trans
      (Bool.eq_true_of_not_eq_false (hy0 (Finset.mem_univ i))).symm
  refine congrArg _ ?_
  have hiff := fun q : ↥(F.auxMeets hε hε' a b) => (F.mem_auxMeets_iff hε hε' hε4 hr hab).1 q.2
  by_cases h2 : a = 0 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h2
    set q : ↥(F.auxMeets hε hε' 0 2) :=
      ⟨F.lowCrossing ε, (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)⟩
    have hs : p = q ↔ p' = q := by
      rw [← h.mem_auxTuple_meet_iff s p q, ← h.mem_auxTuple_meet_iff s p' q]
      exact hsector rfl rfl
    by_cases hp : p = q
    · rw [hp, hs.1 hp]
    · have hp' : p' ≠ q := fun e => hp (hs.2 e)
      rw [(hiff p).resolve_right fun e => hp (Subtype.ext e.2),
        (hiff p').resolve_right fun e => hp' (Subtype.ext e.2)]
  · rw [(hiff p).resolve_right fun e => h2 e.1, (hiff p').resolve_right fun e => h2 e.1]

/-- **A lower crossing flips up within the sector.** -/
theorem exists_flip (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    (hd : IsCurveFamily (F.auxFamilies hε hε' a))
    {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
      HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b)) {i : Fin t}
    (hi : open scoped Classical in
      (SymmetricProductSpace.points x).count (T.crossing (.inl (i, false)) : S) ≠ 0) :
    ∃ y ∈ HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a) ∩
        HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b),
      IsFlip T Sum.inl y x i ∧ (a = 0 → b = 2 → (F.lowCrossing ε ∈ SymmetricProductSpace.points y ↔
        F.lowCrossing ε ∈ SymmetricProductSpace.points x)) := by
  classical
  obtain ⟨s, p, rfl⟩ := h.exists_eq_auxTuple hd hx
  rw [h.count_auxTuple, Sum.elim_inl] at hi
  have hs : s i = false := by_contra fun e => hi (if_neg e)
  refine ⟨_, F.auxTuple_mem hε hε' (update s i true) p.2, fun c => ?_, fun ha hb => ?_⟩
  · rw [h.count_auxTuple, h.count_auxTuple]
    rcases c with ⟨l, u⟩ | q
    · simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq]
      by_cases hl : l = i
      · subst hl
        cases u <;> simp [hs]
      · simp [hl]
    · simp
  · subst ha hb
    set q : ↥(F.auxMeets hε hε' 0 2) :=
      ⟨F.lowCrossing ε, (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2
        (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩)⟩
    exact (h.mem_auxTuple_meet_iff _ p q).trans (h.mem_auxTuple_meet_iff s p q).symm

end IsAuxTable

/-- **A domain has one value at the marked points.** -/
theorem apply_auxMarked_eq [RiemannSurface S] (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) {a b : Fin 4} {x y : SymmetricProductSpace S (t + 1)}
    (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' a))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' b)) x y) {f : S → ℤ}
    (hf : IsDomain (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) φ f) :
    ∀ p ∈ F.auxMarked ε a b, f p = f F.base := by
  rintro p (rfl | ⟨⟨rfl, rfl⟩, rfl⟩)
  · rfl
  have : Nonempty S := ⟨F.base⟩
  have hc := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr
  obtain ⟨g, hg, hl, hu, hmult⟩ := Plus.exists_discDomain (hc 0) (hc 2) φ
  have heq : ∀ z, z ∈ offCurves (range ∘ F.auxFamilies hε hε' 0)
      (range ∘ F.auxFamilies hε hε' 2) → g z = f z := fun z hz =>
    (hf z hz _).1 ((hmult z (fun e => hz (Or.inl e)) (fun e => hz (Or.inr e)) _).2 rfl)
  have hbase := F.base_mem_component_labelPoint_one hε hε' hε4 hr
  have hoff : ∀ k, F.labelPoint ε k ∈ offCurves (range ∘ F.auxFamilies hε hε' 0)
      (range ∘ F.auxFamilies hε hε' 2) := fun k h => F.labelPoint_notMem hε hε' (by linarith) hr k (h.elim
    (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨2, h⟩)
  have h1 := congrArg Prod.fst (F.label_of_disc hε hε' hε4 hr (i := 0) (j := 2) (by decide) hg hl hu).1
  rw [(F.label_fst_snd g).1, Prod.fst_zero, sub_eq_zero] at h1
  rw [← heq _ (hoff 0), h1, ← hg _ (hoff 1) _ hbase,
    heq _ (connectedComponentIn_subset _ _ hbase)]

end FloerAnalysis.Surgery.TriangleFrame

end
