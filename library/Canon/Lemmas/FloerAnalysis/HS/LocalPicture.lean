/-
Pieces of a picture of two families of curves, and the table of regions that they give.
-/
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Local pictures

A piece of a picture lists the discs among the regions inside it, open zones that cover what
the second family has there off the first, and in each zone one connected set, its host, that
holds every point off the curves and the listed regions.  If the pieces cover the second family
and every component of the surface without the first family holds a marked point, every other
region holds one too: the component of the host is locally constant on the complement of the
first family.  So the pieces give a table of the regions.

## Main results

* `FloerAnalysis.mem_regions_of_closure_subset`: a criterion for being a region.
* `FloerAnalysis.LocalPicture`: a piece; `FloerAnalysis.LocalPicture.sum`: two disjoint pieces;
  `FloerAnalysis.LocalPicture.family`: a family of disjoint pieces of one shape.
* `FloerAnalysis.LocalPicture.exists_marked`: the regions that are not listed hold marked points.
* `FloerAnalysis.LocalPicture.table`: the table.
-/

open Set Metric Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}

/-- An open connected set off the curves whose closure adds only points of the curves is a
region. -/
theorem mem_regions_of_closure_subset {R : Set S} (ho : IsOpen R) (hc : IsPreconnected R)
    (hne : R.Nonempty) (hoff : R ⊆ offCurves a b)
    (hcl : closure R ⊆ R ∪ (offCurves a b)ᶜ) : R ∈ regions a b := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hoff hp, Subset.antisymm (fun q hq => ?_) (hc.subset_connectedComponentIn hp hoff)⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
    isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_)
    ⟨p, mem_connectedComponentIn (hoff hp), hp⟩ hq
  by_cases h : x ∈ closure R
  · exact (hcl h).imp_right fun h' => absurd (connectedComponentIn_subset _ _ hx) h'
  · exact Or.inr h

variable [ChartedSpace ℂ S]

/-- A piece of a picture of the curves `a`, `b`, inside `support`: its listed regions, the zones
with their hosts, and the crossings with the listed regions at their quarters. -/
structure LocalPicture (a b : Fin d → Set S) (κ C σ : Type*) where
  /-- Where the piece lies. -/
  support : Set S
  /-- The listed regions. -/
  region : κ → Set S
  /-- They are regions. -/
  region_mem : ∀ n, region n ∈ regions a b
  /-- They are different. -/
  region_injective : Function.Injective region
  /-- They are discs. -/
  disc : ∀ n, Nonempty (region n ≃ₜ ball (0 : ℂ) 1)
  /-- The zones. -/
  zone : σ → Set S
  /-- The zones are open. -/
  isOpen_zone : ∀ i, IsOpen (zone i)
  /-- They lie in the piece. -/
  zone_subset : ∀ i, zone i ⊆ support
  /-- Different zones are disjoint. -/
  zone_eq : ∀ i i' p, p ∈ zone i → p ∈ zone i' → i = i'
  /-- Each listed region lies in a zone. -/
  region_subset : ∀ n, ∀ p ∈ region n, ∃ i, p ∈ zone i
  /-- The zones cover the second family off the first. -/
  exists_zone : ∀ p ∈ support, p ∈ curveUnion b → p ∉ curveUnion a → ∃ i, p ∈ zone i
  /-- The hosts. -/
  host : σ → Set S
  /-- They are connected. -/
  isPreconnected_host : ∀ i, IsPreconnected (host i)
  /-- They are off the curves. -/
  host_subset : ∀ i, host i ⊆ offCurves a b
  /-- The host of a zone holds what is neither on the curves nor listed. -/
  mem_host : ∀ i, ∀ p ∈ zone i, p ∈ offCurves a b → (∀ n, p ∉ region n) → p ∈ host i
  /-- The crossings. -/
  crossing : C → S
  /-- They are different. -/
  crossing_injective : Function.Injective crossing
  /-- They are common points in the piece. -/
  crossing_mem : ∀ c, crossing c ∈ support ∩ (curveUnion a ∩ curveUnion b)
  /-- All common points in the piece are listed. -/
  exists_crossing : ∀ p ∈ support, p ∈ curveUnion a ∩ curveUnion b → ∃ c, crossing c = p
  /-- A chart at every crossing. -/
  chart : C → OpenPartialHomeomorph S ℂ
  /-- It is positive. -/
  straightening : ∀ c, IsStraightening 1 (crossing c) (chart c)
  /-- It lies in the piece. -/
  source_subset : ∀ c, (chart c).source ⊆ support
  /-- The curves are its axes. -/
  axes : ∀ c, ∀ z ∈ (chart c).source,
    (z ∈ curveUnion a ↔ (chart c z).im = 0) ∧ (z ∈ curveUnion b ↔ (chart c z).re = 0)
  /-- The names of the quarters. -/
  quarter : C → ZMod 4 → Option κ
  /-- A quarter lies in a listed region exactly when it has its name. -/
  quarter_iff : ∀ c j n,
    quadrantPoint (CornerChart.onUniv (chart c)) j ∈ region n ↔ quarter c j = some n

namespace LocalPicture

variable {κ C σ κ' C' σ' : Type*}

/-- A listed region lies in the piece. -/
theorem region_subset_support (P : LocalPicture a b κ C σ) (n : κ) : P.region n ⊆ P.support :=
  fun p hp => by
    obtain ⟨i, hi⟩ := P.region_subset n p hp
    exact P.zone_subset i hi

/-- A listed region is not empty. -/
theorem region_nonempty (P : LocalPicture a b κ C σ) (n : κ) : (P.region n).Nonempty := by
  obtain ⟨q, hq, he⟩ := P.region_mem n
  exact ⟨q, he ▸ mem_connectedComponentIn hq⟩

/-- The point in a quarter lies in the source of the chart and off the curves. -/
theorem quadrantPoint_mem (P : LocalPicture a b κ C σ) (c : C) (j : ZMod 4) :
    quadrantPoint (CornerChart.onUniv (P.chart c)) j ∈ (P.chart c).source ∧
      quadrantPoint (CornerChart.onUniv (P.chart c)) j ∈ offCurves a b := by
  set z : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
  have hz : ‖z‖ < 1 ∧ z.re ≠ 0 ∧ z.im ≠ 0 := by
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have h3 : (3 : ZMod 4).val = 3 := rfl
    refine ⟨?_, ?_⟩
    · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_div]
      have : ‖(1 + Complex.I : ℂ)‖ < 2 := by
        refine (abs_lt_of_sq_lt_sq' ?_ zero_le_two).2
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      rw [Complex.norm_two]
      linarith
    · rcases quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [z, h1, h2, h3, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have ht : z ∈ (P.chart c).target := by
    rw [(P.straightening c).target_eq]
    exact mem_ball_zero_iff.2 hz.1
  have hs := (P.chart c).map_target ht
  have he : quadrantPoint (CornerChart.onUniv (P.chart c)) j = (P.chart c).symm z := rfl
  rw [he]
  refine ⟨hs, ?_⟩
  have hax := P.axes c _ hs
  rw [(P.chart c).right_inv ht] at hax
  rintro (h | h)
  · exact hz.2.2 (hax.1.1 h)
  · exact hz.2.1 (hax.2.1 h)

/-- Two pieces in disjoint places make one piece. -/
def sum (P : LocalPicture a b κ C σ) (Q : LocalPicture a b κ' C' σ')
    (h : Disjoint P.support Q.support) : LocalPicture a b (κ ⊕ κ') (C ⊕ C') (σ ⊕ σ') where
  support := P.support ∪ Q.support
  region := Sum.elim P.region Q.region
  region_mem n := n.rec P.region_mem Q.region_mem
  region_injective := by
    refine P.region_injective.sumElim Q.region_injective fun m n hmn => ?_
    obtain ⟨q, hq⟩ := P.region_nonempty m
    exact Set.disjoint_left.1 h (P.region_subset_support m hq)
      (Q.region_subset_support n (hmn ▸ hq))
  disc n := n.rec P.disc Q.disc
  zone := Sum.elim P.zone Q.zone
  isOpen_zone i := i.rec P.isOpen_zone Q.isOpen_zone
  zone_subset i := i.rec (fun i => (P.zone_subset i).trans subset_union_left)
    fun i => (Q.zone_subset i).trans subset_union_right
  zone_eq := by
    rintro (i | i) (i' | i') p hp hp'
    · exact congrArg Sum.inl (P.zone_eq i i' p hp hp')
    · exact absurd (Q.zone_subset i' hp') (Set.disjoint_left.1 h (P.zone_subset i hp))
    · exact absurd (Q.zone_subset i hp) (Set.disjoint_left.1 h (P.zone_subset i' hp'))
    · exact congrArg Sum.inr (Q.zone_eq i i' p hp hp')
  region_subset := by
    rintro (n | n) p hp
    · exact (P.region_subset n p hp).elim fun i hi => ⟨.inl i, hi⟩
    · exact (Q.region_subset n p hp).elim fun i hi => ⟨.inr i, hi⟩
  exists_zone := by
    rintro p (hp | hp) hb ha
    · exact (P.exists_zone p hp hb ha).elim fun i hi => ⟨.inl i, hi⟩
    · exact (Q.exists_zone p hp hb ha).elim fun i hi => ⟨.inr i, hi⟩
  host := Sum.elim P.host Q.host
  isPreconnected_host i := i.rec P.isPreconnected_host Q.isPreconnected_host
  host_subset i := i.rec P.host_subset Q.host_subset
  mem_host := by
    rintro (i | i) p hp hoff hn
    · exact P.mem_host i p hp hoff fun n => hn (.inl n)
    · exact Q.mem_host i p hp hoff fun n => hn (.inr n)
  crossing := Sum.elim P.crossing Q.crossing
  crossing_injective :=
    P.crossing_injective.sumElim Q.crossing_injective fun c c' e =>
      Set.disjoint_left.1 h (P.crossing_mem c).1 (e ▸ (Q.crossing_mem c').1)
  crossing_mem c := c.rec (fun c => ⟨Or.inl (P.crossing_mem c).1, (P.crossing_mem c).2⟩)
    fun c => ⟨Or.inr (Q.crossing_mem c).1, (Q.crossing_mem c).2⟩
  exists_crossing := by
    rintro p (hp | hp) hc
    · exact (P.exists_crossing p hp hc).elim fun c hc => ⟨.inl c, hc⟩
    · exact (Q.exists_crossing p hp hc).elim fun c hc => ⟨.inr c, hc⟩
  chart := Sum.elim P.chart Q.chart
  straightening c := c.rec P.straightening Q.straightening
  source_subset c := c.rec (fun c => (P.source_subset c).trans subset_union_left)
    fun c => (Q.source_subset c).trans subset_union_right
  axes c := c.rec P.axes Q.axes
  quarter := Sum.elim (fun c j => (P.quarter c j).map Sum.inl)
    fun c j => (Q.quarter c j).map Sum.inr
  quarter_iff := by
    rintro (c | c) j (n | n)
    · simpa using P.quarter_iff c j n
    · have hs := P.source_subset c (P.quadrantPoint_mem c j).1
      simpa using fun hn => Set.disjoint_left.1 h hs (Q.region_subset_support n hn)
    · have hs := Q.source_subset c (Q.quadrantPoint_mem c j).1
      simpa using fun hn => Set.disjoint_left.1 h (P.region_subset_support n hn) hs
    · simpa using Q.quarter_iff c j n

/-- Pieces of one shape in pairwise disjoint places make one piece. -/
def family {ι : Type*} (P : ι → LocalPicture a b κ C σ)
    (h : Pairwise fun l l' => Disjoint (P l).support (P l').support) :
    LocalPicture a b (ι × κ) (ι × C) (ι × σ) where
  support := ⋃ l, (P l).support
  region n := (P n.1).region n.2
  region_mem n := (P n.1).region_mem n.2
  region_injective := by
    rintro ⟨l, n⟩ ⟨l', n'⟩ he
    obtain rfl : l = l' := by
      by_contra hne
      obtain ⟨q, hq⟩ := (P l).region_nonempty n
      exact Set.disjoint_left.1 (h hne) ((P l).region_subset_support n hq)
        ((P l').region_subset_support n' ((Set.ext_iff.1 he q).1 hq))
    exact congrArg (Prod.mk l) ((P l).region_injective he)
  disc n := (P n.1).disc n.2
  zone i := (P i.1).zone i.2
  isOpen_zone i := (P i.1).isOpen_zone i.2
  zone_subset i := ((P i.1).zone_subset i.2).trans (subset_iUnion (fun l => (P l).support) i.1)
  zone_eq := by
    rintro ⟨l, i⟩ ⟨l', i'⟩ p hp hp'
    obtain rfl : l = l' := by
      by_contra hne
      exact Set.disjoint_left.1 (h hne) ((P l).zone_subset i hp) ((P l').zone_subset i' hp')
    exact congrArg (Prod.mk l) ((P l).zone_eq i i' p hp hp')
  region_subset n p hp := ((P n.1).region_subset n.2 p hp).elim fun i hi => ⟨(n.1, i), hi⟩
  exists_zone p hp hb ha := by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp
    exact ((P l).exists_zone p hl hb ha).elim fun i hi => ⟨(l, i), hi⟩
  host i := (P i.1).host i.2
  isPreconnected_host i := (P i.1).isPreconnected_host i.2
  host_subset i := (P i.1).host_subset i.2
  mem_host i p hp hoff hn := (P i.1).mem_host i.2 p hp hoff fun n => hn (i.1, n)
  crossing c := (P c.1).crossing c.2
  crossing_injective := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ he
    obtain rfl : l = l' := by
      by_contra hne
      exact Set.disjoint_left.1 (h hne) ((P l).crossing_mem c).1
        ((show (P l).crossing c = (P l').crossing c' from he) ▸ ((P l').crossing_mem c').1)
    exact congrArg (Prod.mk l) ((P l).crossing_injective he)
  crossing_mem c :=
    ⟨mem_iUnion.2 ⟨c.1, ((P c.1).crossing_mem c.2).1⟩, ((P c.1).crossing_mem c.2).2⟩
  exists_crossing p hp hc := by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp
    exact ((P l).exists_crossing p hl hc).elim fun c hc => ⟨(l, c), hc⟩
  chart c := (P c.1).chart c.2
  straightening c := (P c.1).straightening c.2
  source_subset c := ((P c.1).source_subset c.2).trans (subset_iUnion (fun l => (P l).support) c.1)
  axes c := (P c.1).axes c.2
  quarter c j := ((P c.1).quarter c.2 j).map fun n => (c.1, n)
  quarter_iff := by
    rintro ⟨l, c⟩ j ⟨l', n⟩
    constructor
    · intro hn
      obtain rfl : l = l' := by
        by_contra hne
        exact Set.disjoint_left.1 (h hne) ((P l).source_subset c ((P l).quadrantPoint_mem c j).1)
          ((P l').region_subset_support n hn)
      rw [((P l).quarter_iff c j n).1 hn]
      rfl
    · intro hn
      obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 hn
      cases he
      exact ((P l).quarter_iff c j n).2 hm

variable {W : Set S}

/-- Every point off the curves in no listed region shares its region with a marked point, when
the piece holds the second family and every component of the surface without the first holds a
marked point. -/
theorem exists_marked (P : LocalPicture a b κ C σ) [LocallyConnectedSpace S]
    (ha : IsClosed (curveUnion a)) (hb : IsClosed (curveUnion b))
    (hsub : curveUnion b ⊆ P.support) (hW : Disjoint P.support W) (hWoff : W ⊆ offCurves a b)
    (hcomp : ∀ p ∉ curveUnion a, ∃ w ∈ W, w ∈ connectedComponentIn (curveUnion a)ᶜ p)
    {p : S} (hp : p ∈ offCurves a b) (hn : ∀ n, p ∉ P.region n) :
    ∃ w ∈ W, w ∈ connectedComponentIn (offCurves a b) p := by
  classical
  have hopen : IsOpen (offCurves a b) := (ha.union hb).isOpen_compl
  set hostComponent : S → Set S := fun q =>
    if h : ∃ i, q ∈ P.zone i then
      (if h' : (P.host h.choose).Nonempty then connectedComponentIn (offCurves a b) h'.some else ∅)
    else connectedComponentIn (offCurves a b) q with hhc
  have hzone : ∀ i q, q ∈ P.zone i → hostComponent q =
      if h' : (P.host i).Nonempty then connectedComponentIn (offCurves a b) h'.some else ∅ := by
    intro i q hq
    have h : ∃ i, q ∈ P.zone i := ⟨i, hq⟩
    obtain rfl : h.choose = i := P.zone_eq _ _ q h.choose_spec hq
    simp only [hhc, dif_pos h]
  have hplain : ∀ q ∈ offCurves a b, (∀ n, q ∉ P.region n) →
      hostComponent q = connectedComponentIn (offCurves a b) q := by
    intro q hq hqn
    by_cases h : ∃ i, q ∈ P.zone i
    · obtain ⟨i, hi⟩ := h
      have hqh := P.mem_host i q hi hq hqn
      rw [hzone i q hi, dif_pos ⟨q, hqh⟩]
      exact (connectedComponentIn_eq ((P.isPreconnected_host i).subset_connectedComponentIn
        (Set.Nonempty.some_mem ⟨q, hqh⟩) (P.host_subset i) hqh))
    · simp only [hhc, dif_neg h]
  have hloc : ∀ q ∉ curveUnion a, ∀ᶠ x in nhds q, hostComponent x = hostComponent q := by
    intro q hq
    by_cases h : ∃ i, q ∈ P.zone i
    · obtain ⟨i, hi⟩ := h
      filter_upwards [(P.isOpen_zone i).mem_nhds hi] with x hx
      rw [hzone i x hx, hzone i q hi]
    · have hqb : q ∉ curveUnion b := fun hqb => h (P.exists_zone q (hsub hqb) hqb hq)
      have hqo : q ∈ offCurves a b := fun h' => h'.elim hq hqb
      have hqn : ∀ n, q ∉ P.region n := fun n hn => h (P.region_subset n q hn)
      filter_upwards [hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqo)] with x hx
      have hxn : ∀ n, x ∉ P.region n := fun n hn => hqn n (by
        rw [← RegionTable.eq_component (P.region_mem n) hn, ← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn hqo)
      rw [hplain x (connectedComponentIn_subset _ _ hx) hxn, hplain q hqo hqn]
      exact (connectedComponentIn_eq hx).symm
  have hpa : p ∉ curveUnion a := fun h => hp (Or.inl h)
  obtain ⟨w, hw, hwp⟩ := hcomp p hpa
  refine ⟨w, hw, ?_⟩
  have hwn : ∀ n, w ∉ P.region n := fun n hn =>
    Set.disjoint_left.1 hW (P.region_subset_support n hn) hw
  have hconst : hostComponent w = hostComponent p := by
    set K := connectedComponentIn (curveUnion a)ᶜ p
    have hK : IsPreconnected K := isPreconnected_connectedComponentIn
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK
    have hlc : IsLocallyConstant fun x : K => hostComponent x :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
        continuous_subtype_val.continuousAt.eventually
          (hloc x (connectedComponentIn_subset _ _ x.2))
    exact hlc.apply_eq_of_preconnectedSpace ⟨w, hwp⟩ ⟨p, mem_connectedComponentIn hpa⟩
  rw [hplain w (hWoff hw) hwn, hplain p hp hn] at hconst
  rw [← hconst]
  exact mem_connectedComponentIn (hWoff hw)

/-- The table of a piece that holds the second family. -/
def table (P : LocalPicture a b κ C σ) [LocallyConnectedSpace S]
    (ha : IsClosed (curveUnion a)) (hb : IsClosed (curveUnion b))
    (hsub : curveUnion b ⊆ P.support) (hW : Disjoint P.support W) (hWoff : W ⊆ offCurves a b)
    (hcomp : ∀ p ∉ curveUnion a, ∃ w ∈ W, w ∈ connectedComponentIn (curveUnion a)ᶜ p) :
    RegionTable a b W κ C where
  region := P.region
  region_mem := P.region_mem
  region_injective := P.region_injective
  disc := P.disc
  disjoint_marked n := hW.mono_left (P.region_subset_support n)
  exists_region p hp hdis := by
    by_contra h
    obtain ⟨w, hw, hwp⟩ := P.exists_marked ha hb hsub hW hWoff hcomp hp (not_exists.1 h)
    exact Set.disjoint_left.1 hdis hwp hw
  crossing := Equiv.ofBijective (fun c => ⟨P.crossing c, (P.crossing_mem c).2⟩)
    ⟨fun _ _ h => P.crossing_injective (congrArg Subtype.val h), fun p =>
      (P.exists_crossing p (hsub p.2.2) p.2).imp fun _ h => Subtype.ext h⟩
  chart := P.chart
  straightening := P.straightening
  axes := P.axes
  quarter := P.quarter
  quarter_some c j n h := (P.quarter_iff c j n).2 h
  quarter_none c j h := by
    refine P.exists_marked ha hb hsub hW hWoff hcomp (P.quadrantPoint_mem c j).2 fun n hn => ?_
    rw [(P.quarter_iff c j n).1 hn] at h
    exact Option.some_ne_none n h

end LocalPicture

end FloerAnalysis
