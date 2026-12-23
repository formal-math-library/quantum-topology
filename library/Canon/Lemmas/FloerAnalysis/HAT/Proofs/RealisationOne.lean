/-
Classes and shapes of non-negative functions of index one on a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance

/-!
# Realising functions of index one on a nice diagram

With one circle in each family the corners of a function on the regions fix a class only up to a
constant.  On a nice diagram a non-negative function of index one that vanishes at the basepoints
develops to a folded rectangle of cells, hence to a closed disc with its two sides on the two
circles.  This disc is a Whitney disk between the two generators; its domain vanishes wherever the
function does and has the same corners, so it is the function.

## Main results

* `FloerAnalysis.CodeCells.exists_grid`: the folded rectangle of such a function.
* `FloerAnalysis.CodeCells.realisesIndexOne`: every nice diagram realises index one.
* `FloerAnalysis.CodeCells.indexOneDomainsArePolygons`: the shape of these domains.
-/

noncomputable section

open Set Filter Metric Topology Complex HeegaardFloer
open FloerAnalysis.NICE (circlePoint arc norm_of_mem_arc IsDiscMap exists_isDiscMap)
open scoped Real

namespace FloerAnalysis

namespace CodeCells

open Cells (cellPair)

variable {D : PointedDiagram}

/-- With one circle in each family a generator is a single point. -/
theorem exists_points_eq_singleton (hd : D.d = 1) (x : D.Generator) :
    ∃ p, SymmetricProductSpace.points x.1 = {p} :=
  Multiset.card_eq_one.1 ((SymmetricProductSpace.card_points _).trans hd)

/-- **A disc as a class**: a closed disc with its circle on the two circles gives a class whose
domain vanishes off the disc. -/
theorem exists_isDomain_of_disc (hd : D.d = 1) {x y : D.Generator} {e G : ℂ → D.Surface}
    (hG : ContinuousOn G (closedBall 0 1)) (hGe : MapsTo G (closedBall 0 1) (e '' closedBall 0 1))
    (hx : SymmetricProductSpace.points x.1 = {G (-I)})
    (hy : SymmetricProductSpace.points y.1 = {G I})
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → G z ∈ (cellPair D).union false)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → G z ∈ (cellPair D).union true) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (g : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), q ∉ e '' closedBall 0 1 → g q = 0 := by
  have : Subsingleton (Fin D.d) := by rw [hd]; infer_instance
  have hk : ∀ {F : Fin D.d → Set D.Surface} {p : D.Surface}, p ∈ ⋃ k, F k →
      SymmetricProductSpace.mk (fun _ : Fin D.d => p) ∈ torus F := fun {F p} hp => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact ⟨fun _ => p, fun l => Subsingleton.elim k l ▸ hk, rfl⟩
  have hmk : ∀ (z : D.Generator) (p : D.Surface), SymmetricProductSpace.points z.1 = {p} →
      SymmetricProductSpace.mk (fun _ : Fin D.d => p) = z.1 := fun z p hz => by
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
    rw [← hq]
    refine congrArg _ (funext fun k => ?_)
    have : q k ∈ SymmetricProductSpace.points z.1 := by
      rw [← hq]; exact SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    rw [hz, Multiset.mem_singleton] at this
    exact this.symm
  let u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ⟨fun z => SymmetricProductSpace.mk fun _ => G z,
      SymmetricProductSpace.isQuotientMap_mk.continuous.comp
        (continuous_pi fun _ => hG.domRestrict)⟩
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hr => hk (ha z hn hr),
      fun z hn hr => hk (hb z hn hr)⟩
    · show SymmetricProductSpace.mk _ = _
      rw [hz]; exact hmk x _ hx
    · show SymmetricProductSpace.mk _ = _
      rw [hz]; exact hmk y _ hy
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨u, hW⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
  refine ⟨_, g, hg, fun q hq hqe => ((hg q hq 0).1 ?_).symm⟩
  refine Stab.hasClassMultiplicity_zero_of_notMem_points hW fun z hz => hqe ?_
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hz
  exact hk ▸ hGe z.2

variable {x y : D.Generator} {F : (cellPair D).Dart → ℤ}
  {W : (cellPair D).Dart → Prop}

open Classical in
/-- **The folded rectangle**: with one circle in each family a nice domain of index one is one on
the cells of a folded grid, with tips at its two corners, which are the two generators. -/
theorem exists_grid [Fintype (cellPair D).Dart] (hd : D.d = 1)
    (hN : (cellPair D).dartMap.IsNiceDomain W ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) F)
    (h4 : DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) F = 4) :
    ∃ (h : (cellPair D).Dart) (L n : ℕ) (px py : D.Surface),
      (cellPair D).IsGrid ((cellPair D).dartMap.pos h) L n True ∧
      (∀ j < L, ∀ s < n, F ((cellPair D).dartMap.pos h j s) = 1) ∧
      (cellPair D).dartMap.IsTip F h ∧
      SymmetricProductSpace.points x.1 = {px} ∧ SymmetricProductSpace.points y.1 = {py} ∧
      (((h.1 : D.Surface) = px ∧ (((cellPair D).dartMap.pos h L 0).1 : D.Surface) = py) ∨
        ((h.1 : D.Surface) = py ∧ (((cellPair D).dartMap.pos h L 0).1 : D.Surface) = px)) := by
  obtain ⟨px, hx⟩ := exists_points_eq_singleton hd x
  obtain ⟨py, hy⟩ := exists_points_eq_singleton hd y
  have hmark : ∀ k, ¬ ((cellPair D).vertexSet x.1 k ↔ (cellPair D).vertexSet y.1 k) →
      (k.1 : D.Surface) = px ∨ (k.1 : D.Surface) = py := fun k hk => by
    simp only [Cells.CurvePair.vertexSet, hx, hy, Multiset.mem_singleton] at hk
    tauto
  obtain ⟨-, hcase⟩ := hN.rectangle_or_bigon h4
  rcases hcase with ⟨h, L, n, -, -, hR, -, hC, -⟩ | ⟨h, hCh, ht, c, hc, L, n, hR, hD, hfold, hC,
    hne, -⟩
  · exfalso
    have hdist : ∀ {a b a' b' : ℕ}, a ≤ L → b ≤ n → a' ≤ L → b' ≤ n →
        ¬ (a = a' ∧ b = b') → (((cellPair D).dartMap.pos h a b).1 : D.Surface) ≠
          ((cellPair D).dartMap.pos h a' b').1 := by
      intro a b a' b' ha hb ha' hb' hne e
      have hcol : (cellPair D).dartMap.colour ((cellPair D).dartMap.pos h a b) =
          (cellPair D).dartMap.colour ((cellPair D).dartMap.pos h a' b') := by
        rw [DartMap.colour_pos, DartMap.colour_pos]
      rcases (cellPair D).atVertex_of_fst_eq (Subtype.ext e) with e' | e' | e' | e'
      · exact hne (hR.injective _ _ _ _ ha ha' hb hb' e')
      · rw [e', DartMap.colour_rot] at hcol; simp at hcol
      · exact hR.pos_ne_rot_rot _ _ _ _ ha ha' hb hb' e'
      · rw [e', DartMap.colour_rot, DartMap.colour_rot, DartMap.colour_rot] at hcol; simp at hcol
    have hL := hR.width_pos
    have hn := hR.height_pos
    have h0 := hmark _ ((hC _).2 ⟨0, 0, Or.inl rfl, Or.inl rfl, DartMap.atVertex_refl _ _⟩)
    have h1 := hmark _ ((hC _).2 ⟨L, 0, Or.inr rfl, Or.inl rfl, DartMap.atVertex_refl _ _⟩)
    have h2 := hmark _ ((hC _).2 ⟨0, n, Or.inl rfl, Or.inr rfl, DartMap.atVertex_refl _ _⟩)
    have d01 := hdist (a := 0) (b := 0) (a' := L) (b' := 0) (Nat.zero_le _) (Nat.zero_le _) le_rfl
      (Nat.zero_le _) (by omega)
    have d02 := hdist (a := 0) (b := 0) (a' := 0) (b' := n) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) le_rfl (by omega)
    have d12 := hdist (a := L) (b := 0) (a' := 0) (b' := n) le_rfl (Nat.zero_le _) (Nat.zero_le _)
      le_rfl (by omega)
    rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
      first
        | exact d01 (e0.trans e1.symm)
        | exact d02 (e0.trans e2.symm)
        | exact d12 (e1.trans e2.symm)
  · refine ⟨h, L, n, px, py, Cells.CurvePair.isGrid_of_doubleCover hR hfold,
      fun j hj s hs => ?_, ht, hx, hy, ?_⟩
    · have e := hD (((cellPair D).dartMap.doubleCover c hc).pos (h, 0) j s)
      rw [DartMap.fst_doubleCover_pos] at e
      rw [e, DartMap.indicator, if_pos ⟨j, hj, s, hs, Or.inl rfl⟩]
    · have h1 := hmark h hCh
      have h2 := hmark _ ((hC _).2 (Or.inr (DartMap.atVertex_refl _ _)))
      have h12 : (h.1 : D.Surface) ≠ ((cellPair D).dartMap.pos h L 0).1 := fun e =>
        hne ((cellPair D).atVertex_of_fst_eq (Subtype.ext e.symm))
      rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
      · exact absurd (e1.trans e2.symm) h12
      · exact Or.inl ⟨e1, e2⟩
      · exact Or.inr ⟨e1, e2⟩
      · exact absurd (e1.trans e2.symm) h12

open Classical in
/-- **One circle in each family**: on a nice diagram a non-negative function of index one is the
domain of a class. -/
theorem realisesIndexOne_of_eq_one (hd : D.d = 1)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    RealisesIndexOne D := by
  intro x y f hrc hK hfw hpos hone
  have : Fintype (cellPair D).Dart := Fintype.ofFinite _
  have : Subsingleton (Fin D.d) := by rw [hd]; infer_instance
  set P := cellPair D
  have hn := Cells.isNice_cellPair hnice
  have hdef : ∀ p, P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) -
      P.dartValue f (p, 2) = ((SymmetricProductSpace.points y.1).count (p : D.Surface) : ℤ) -
        (SymmetricProductSpace.points x.1).count (p : D.Surface) := fun p => by
    obtain ⟨Ψ, hΨ, hax, hsum⟩ := hK p p.2
    rw [alternatingSum_eq_dartValue hrc p hΨ hax] at hsum
    linarith
  have hN := Cells.isNiceDomain_of_defect hnice hrc hdef (fun q _ => hpos q) hfw
  have h4 : DartMap.indexSum P.dartMap (P.vertexSet x.1) (P.vertexSet y.1) (P.dartValue f) = 4 := by
    have h := Cells.indexSum_eq_of_isRegionConstant (x := x) (y := y) hnice hrc hfw
    rw [hone, mul_one] at h
    exact_mod_cast h
  obtain ⟨h, L, n, px, py, hA, hone', ht, hx, hy, hends⟩ := exists_grid hd hN h4
  have hunm : ∀ j < L, ∀ s < n, ¬ P.IsMarked (range D.w) (P.dartMap.pos h j s) :=
    fun j hj s hs hm => by
      have h0 := hN.zero_of_marked _ hm
      rw [hone' j hj s hs] at h0
      exact one_ne_zero h0
  obtain ⟨hdisc, hQ⟩ := hA.exists_cells hn hunm
  obtain ⟨e, φ₀, φ₁, h01, h10, hec, -, himg, he0, he1, hs0, hs1⟩ :=
    hA.exists_disc_bigon trivial hdisc hQ
  have hzero : ∀ q ∈ P.off, f q = 0 → q ∉ e '' closedBall 0 1 := by
    intro q hq hq0 hmem
    rw [himg] at hmem
    obtain ⟨r, hr, hrU⟩ := mem_closure_iff.1 hmem _ (P.isOpen_regionOf q)
      (mem_connectedComponentIn hq)
    obtain ⟨j, hj, s, hs, hrA⟩ : ∃ j < L, ∃ s < n,
        r ∈ P.cornerRegion (P.dartMap.pos h j s) := by
      simpa only [mem_iUnion, exists_prop] using hrU
    have e1 := hrc q hq r hr
    rw [hrc _ (P.cornerPoint_mem_off _) r hrA, hq0] at e1
    have e2 : P.dartValue f (P.dartMap.pos h j s) = 1 := hone' j hj s hs
    exact one_ne_zero (e2.symm.trans e1)
  obtain ⟨g₀, hg₀⟩ := exists_isDiscMap h01 h10
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, g₀ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (hg₀.norm_le h01 h10 (mem_closedBall_zero_iff.1 hz))
  have hsides : ∀ z : ℂ, ‖z‖ = 1 → (0 ≤ z.re → e (g₀ z) ∈ P.union (P.family h)) ∧
      (z.re ≤ 0 → e (g₀ z) ∈ P.union (!P.family h)) := by
    intro z hz
    have hsub : ∀ a : P.Dart, P.dartCircle a ⊆ P.union (P.family a) := fun a q hq =>
      mem_iUnion.2 ⟨_, hq⟩
    refine ⟨fun hr => hsub _ (hs0 (mem_image_of_mem e (hg₀.right z hz hr))), fun hr => ?_⟩
    have hcol : P.family (P.dartMap.rot (P.dartMap.pos h L 0)) = !P.family h :=
      (P.dartMap.colour_rot _).trans (congrArg (!·) (P.dartMap.colour_pos h L 0))
    rw [← hcol]
    exact hsub _ (hs1 (mem_image_of_mem e (hg₀.left z hz hr)))
  -- precompose by the isometry that puts the corners and the sides where they belong
  have main : ∀ T : ℂ → ℂ, Continuous T → (∀ z, ‖T z‖ = ‖z‖) → e (g₀ (T (-I))) = px →
      e (g₀ (T I)) = py → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → e (g₀ (T z)) ∈ P.union false) →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → e (g₀ (T z)) ∈ P.union true) →
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (g : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧
        ∀ q ∈ P.off, q ∉ e '' closedBall 0 1 → g q = 0 := by
    intro T hT hTn hTx hTy hTa hTb
    have hTm : MapsTo T (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by
      simpa only [mem_closedBall_zero_iff, hTn] using hz
    exact exists_isDomain_of_disc hd (G := fun z => e (g₀ (T z)))
      (hec.comp (hg₀.continuousOn.comp hT.continuousOn hTm) fun z hz => hle _ (hTm hz))
      (fun z hz => mem_image_of_mem e (hle _ (hTm hz))) (by rw [hx, hTx]) (by rw [hy, hTy]) hTa hTb
  have hneg : e (g₀ (-I)) = (h.1 : D.Surface) := by rw [hg₀.apply_neg_I, he0]; rfl
  have hpl : e (g₀ I) = ((P.dartMap.pos h L 0).1 : D.Surface) := by rw [hg₀.apply_I, he1]
  obtain ⟨φ, g, hg, hg0⟩ : ∃ (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧
      ∀ q ∈ P.off, q ∉ e '' closedBall 0 1 → g q = 0 := by
    cases hfam : P.family h <;> rw [hfam] at hsides <;>
      rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact main id continuous_id (fun _ => rfl) (hneg.trans e1) (hpl.trans e2)
        (fun z hz hr => (hsides z hz).1 hr) fun z hz hr => (hsides z hz).2 hr
    · refine main (starRingEnd ℂ) continuous_conj Complex.norm_conj ?_ ?_
        (fun z hz hr => (hsides _ ((Complex.norm_conj z).trans hz)).1 (by simpa using hr))
        fun z hz hr => (hsides _ ((Complex.norm_conj z).trans hz)).2 (by simpa using hr)
      · simpa using hpl.trans e2
      · simpa using hneg.trans e1
    · refine main (fun z => -starRingEnd ℂ z) continuous_conj.neg
        (fun z => (norm_neg _).trans (Complex.norm_conj z)) ?_ ?_
        (fun z hz hr => (hsides _ (by simpa using hz)).2 (by simpa using hr))
        fun z hz hr => (hsides _ (by simpa using hz)).1 (by simpa using hr)
      · simpa using hneg.trans e1
      · simpa using hpl.trans e2
    · refine main (fun z => -z) continuous_neg norm_neg ?_ ?_
        (fun z hz hr => (hsides _ (by simpa using hz)).2 (by simpa using hr))
        fun z hz hr => (hsides _ (by simpa using hz)).1 (by simpa using hr)
      · simpa using hpl.trans e2
      · simpa using hneg.trans e1
  -- the domain of the disc has the corners of the function and vanishes where it does
  have hgrc : P.IsRegionConstant g := Cells.CurvePair.isRegionConstant_of_isDomain hg
  set G : P.Dart → ℤ := fun a => P.dartValue g a - P.dartValue f a
  have hGc : P.dartMap.IsFaceConstant G := fun a => by
    simp only [G, hgrc.isFaceConstant a, hrc.isFaceConstant a]
  have hbal : ∀ a, P.dartMap.Balanced G a := by
    rintro ⟨p, j⟩
    have h1 := hdef p
    have h2 : P.dartValue g (p, 1) + P.dartValue g (p, 3) - P.dartValue g (p, 0) -
        P.dartValue g (p, 2) = ((SymmetricProductSpace.points y.1).count (p : D.Surface) : ℤ) -
          (SymmetricProductSpace.points x.1).count (p : D.Surface) := by
      convert Cells.CurvePair.dartValue_defect (P := P) hg p
    simp only [DartMap.Balanced, G, Cells.CurvePair.dartMap_rot]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> omega
  have hsupp : ∀ a, P.dartValue f a = 0 → G a = 0 := fun a ha => by
    have : P.dartValue g a = 0 :=
      hg0 _ (P.cornerPoint_mem_off a) (hzero _ (P.cornerPoint_mem_off a) ha)
    simp only [G, this, ha, sub_self]
  have hvert : ∀ k, P.dartMap.AtVertex h k → G k = 0 := by
    have h1 : G (P.dartMap.rot h) = 0 := hsupp _ ht.2.1
    have h2 : G (P.dartMap.rot (P.dartMap.rot h)) = 0 := hsupp _ ht.2.2.1
    have h3 : G (P.dartMap.rot (P.dartMap.rot (P.dartMap.rot h))) = 0 := hsupp _ ht.2.2.2
    have hb := hbal h
    simp only [DartMap.Balanced] at hb
    rintro k (rfl | rfl | rfl | rfl) <;> omega
  have hG : G = 0 := by
    refine hN.eq_zero_of_no_jump (P.family h) G hGc
      (fun a ha => hsupp a (hN.zero_of_marked a ha)) fun k hk => ?_
    obtain ⟨i, hi⟩ := P.exists_east_iterate k (φ := P.angleOf h)
      (by rw [show P.family k = P.family h from hk, Subsingleton.elim (P.curveIndex k)
          (P.curveIndex h), P.path_angleOf]; exact h.1.2)
    rw [show P.family k = P.family h from hk, Subsingleton.elim (P.curveIndex k) (P.curveIndex h),
      P.path_angleOf] at hi
    have hv := P.atVertex_of_fst_eq (h := h) (Subtype.ext hi)
    have hj := DartMap.jump_iterate hGc k i fun l _ _ => hbal _
    rw [hvert _ hv, hvert _ hv.rot.rot.rot, sub_zero] at hj
    rw [← hGc (P.dartMap.flip k), DartMap.next_apply, P.dartMap.flip_flip]
    linarith
  refine ⟨φ, hg.congr fun q hq => ?_⟩
  rcases eq_or_ne (f q) 0 with hq0 | hq0
  · rw [hq0]
    exact hg0 q hq (hzero q hq hq0)
  · have hdj : Disjoint (P.regionOf q) (range D.w) := disjoint_left.2 fun r hr ⟨m, hm⟩ =>
      hq0 (by rw [← hrc q hq r hr, ← hm, hfw m])
    obtain ⟨a, ha⟩ := hn.exists_corner hq hdj
    have hqa : q ∈ P.cornerRegion a := ha.symm ▸ mem_connectedComponentIn hq
    rw [hrc _ (P.cornerPoint_mem_off a) q hqa, hgrc _ (P.cornerPoint_mem_off a) q hqa]
    exact sub_eq_zero.1 (congrFun hG a)

/-- **On a nice diagram every non-negative function of index one is the domain of a class.** -/
theorem realisesIndexOne
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    RealisesIndexOne D :=
  if hd : 2 ≤ D.d then realisesIndexOne_of_two_le hd
  else realisesIndexOne_of_eq_one (by have := D.d_pos; omega) hnice

/-- **On a nice diagram every non-negative domain of index one avoiding the basepoints is an
empty bigon or square.** -/
theorem indexOneDomainsArePolygons
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    IndexOneDomainsArePolygons D := fun x y φ f hf hw hμ hpos =>
  Cells.isEmptyPolygon_of_index_one hnice hf hpos
    ((hf.isWFree_iff fun m => D.w_notMem m).1 hw) (D.maslovIndex_eq_measures x y hμ hf)

end CodeCells

end FloerAnalysis
