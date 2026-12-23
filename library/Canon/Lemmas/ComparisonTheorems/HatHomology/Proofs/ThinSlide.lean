/-
Lemmas only: thin slides of marked diagrams keep the groups of all levels.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.MatchingCriterion
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.PartnerMoves
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.TriangleMove
import Canon.Lemmas.ComparisonTheorems.HatHomology.SlideReduction
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.IsotopyInvariance
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideCounts
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideUnits
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideCycle
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.PairClasses
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.SmallTriangles

/-!
# Thin slides of marked diagrams

The lower circles, the circles before a thin slide and the thin family make an admissible triple.
Every generator of the last two families is a cycle of one system near the complex structure, with
any number of basepoints.  So each system of either outer pair has one of the other with signed
triangle maps.  They have units on the translates, and the other generators are pairs with units of
the differential.  The small triangles and rectangles avoid the basepoints and the marks.  So the
two sides of a thin slide have the same groups of all graded parts, up to the choice of systems
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.2).

## Main results

* `ComparisonTheorems.HatHomology.exists_hasNearCycle_thin`: the cycles of the last two families.
* `ComparisonTheorems.HatHomology.isThinSlideInvariant_areAdmissiblePartners`: thin slides.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isAdmissible_withCircles
  eventually_isAdmissible_thinTriple)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsThinTranslates thinTop exists_matchedSlide
  crosses_core_thinFamily toBasedDiagram)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- Finitely many systems with zero differential at generic paths contain one that has all cycles
near the complex structure. -/
theorem exists_hasNearCycle {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
    (Δ : FarFloer.Based.MultiAnalyticData N) {j l : Fin n} (hjl : j ≠ l)
    (hadm : (N.pair j l hjl).IsAdmissible) {W : Set (Systems (Δ.pairData j l hjl))}
    (hW : W.Finite)
    (hzero : (Δ.pairData j l hjl).HoldsForGenericPath fun J => ∃ o ∈ W, hatSigned o J = 0) :
    ∃ o, ∀ θ, HasNearCycle Δ hjl o θ := by
  by_contra! hno
  simp only [HasNearCycle] at hno
  push Not at hno
  choose θ O hO hbad using hno
  obtain ⟨U, hU, hd, h⟩ := (Δ.pairData j l hjl).toNearlySymmetricData.holdsForGenericPath_forall
    (ι := Bool) (P := fun b J => match b with
      | false => Δ.IsGoodPath 4 j l hjl J
      | true => ∃ o ∈ W, hatSigned o J = 0) fun b => by
    cases b
    exacts [Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) hjl hadm, hzero]
  obtain ⟨J, hJ, -, hgood, o, ho, h0⟩ :=
    (Δ.pairData j l hjl).toNearlySymmetricData.exists_generic_near_complexStructure
      (P := fun J => Δ.IsGoodPath 4 j l hjl J ∧ ∃ o ∈ W, hatSigned o J = 0)
      ⟨U, hU, hd, fun J hJ => ⟨h J hJ false, h J hJ true⟩⟩
      ((biInter_mem hW).2 fun o _ => hO o)
  exact hbad o J (mem_iInter₂.1 hJ o ho) hgood (by rw [h0, LinearMap.zero_apply])

/-- **The middle pair of a thin slide**: some system has every generator as a cycle near the complex
structure, with any number of basepoints. -/
theorem exists_hasNearCycle_thin {D : BasedDiagram} {K : Set D.Surface}
    {B : SlideFrame D.Surface D.d K} {ν η : ℝ} {a : Fin D.d → Circle → D.Surface}
    (P : IsThinParam B ν η) (hw : range D.w ⊆ K) {ha : IsDiagramFamily D a}
    {hcore : IsDiagramFamily D B.coreCurve} {hc : IsDiagramFamily D (thinFamily B ν η)}
    {hab : CurveFamily.Crosses a B.coreCurve}
    {hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η)}
    {hac : CurveFamily.Crosses a (thinFamily B ν η)}
    {h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅}
    (hadm : (withTriple ha hcore hc hab hbc hac h3).IsAdmissible)
    (Δ : FarFloer.Based.MultiAnalyticData (withTriple ha hcore hc hab hbc hac h3)) :
    ∃ o, ∀ θ, HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) o θ := by
  have hsys := FarFloer.Signs.hasTamedTriangleSystems
  have hconst : IsSmoothCircleIsotopy (range D.w) B.coreCurve B.coreCurve :=
    ⟨fun i p => B.coreCurve i p.2, fun i => (hcore.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨hcore.isSmoothEmbedding i, disjoint_left.2
        fun p hp ⟨m, hm⟩ => hcore.w_notMem m (hm ▸ mem_iUnion.2 ⟨i, hp⟩)⟩, hcore.disjoint⟩⟩
  obtain ⟨W, hW, hzero⟩ := exists_systems_hatSigned_eq_zero_thin P hw hcore hc hbc
    (fun c hc' hxc hadm' hmove => (hasSameHatGroups_of_isotopic (D := withCircles hcore hc hbc)
      hasHatSignedEnds
      (fun Δ _ => hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide))
      (fun _ Δ _ => hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide))
      (hadm.pair (show (1 : Fin 3) ≠ 2 by decide))
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hxc hadm' hconst
      hmove).1) (Δ.pairData 1 2 (by decide))
  exact exists_hasNearCycle Δ _ (hadm.pair _) hW hzero

/-- **Thin slides** of admissible diagrams give partners. -/
theorem isThinSlideInvariant_areAdmissiblePartners :
    IsThinSlideInvariant AreAdmissiblePartners := by
  classical
  intro D z K B a ha hcore hx Tw hwzK _ hTK hza harc hcorners hthin hwit
  have hwK : range D.w ⊆ K := subset_union_left.trans hwzK
  have haE : IsDiagramFamily (toBasedDiagram D) a :=
    ⟨ha.isSmoothEmbedding, ha.disjoint, ha.w_notMem, ha.component⟩
  have hcoreE : IsDiagramFamily (toBasedDiagram D) B.coreCurve :=
    ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
  -- the avoided set is off the circles before the slide and off the arc
  have hcoreK : ∀ p ∈ K, ∀ l, p ∉ range (B.coreCurve l) := fun p hp l hl => by
    obtain ⟨t, rfl⟩ := (B.range_coreCurve l).subset hl
    exact B.isBandFamily_shell.notMem l (t, 0) (by simp) hp
  have harcK : ∀ {Q : Set D.Surface}, Q ⊆ K →
      Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) := fun hQ =>
    disjoint_left.2 fun p hp h => disjoint_left.1 B.disjoint_avoid
      (image_mono (FarFloer.Signs.segment_subset_window B) h) (hQ hp)
  have hw₀ := hwit _ hcore (disjoint_left.2 fun p hp h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact hcoreK p hp l hl)
  have hR : (withCircles haE hcoreE hx).IsAdmissible := isAdmissible_withCircles haE hcoreE hx hw₀
  have hwoff : range D.w ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨trivial, (withCircles haE hcoreE hx).w_notMem i⟩, fun h =>
      disjoint_left.1 (harcK hwK) (mem_range_self i) h⟩
  -- units, counts and classes within neighbourhoods of the crossings
  obtain ⟨N₁, before, hN₁, htotal, hunits⟩ :=
    hasThinSlidePairs (toBasedDiagram D) K B a haE Tw hcoreE hx hwK hTK hw₀ harc hcorners
  obtain ⟨N₂, hN₂, hcounts⟩ := exists_thinSlideCounts haE hcoreE hx hwK hTK hw₀ harc hcorners
  have hzK : (z : Set D.Surface) ⊆ K := subset_union_right.trans hwzK
  obtain ⟨N₃, hN₃, hsmall⟩ := FloerTheory.Slide.exists_smallTriangles (B := B) ha hcore hx harc
    hcorners (Q := z) z.finite_toSet (fun p hp => hcoreK p (hzK hp)) (harcK hzK)
    (disjoint_left.2 hza) (fun l q hq h => B.isBandFamily_shell.notMem l q hq (hzK h)) hwK
  obtain ⟨lev, N₄, hN₄, hlev, hpairs⟩ := FloerTheory.Slide.exists_pairClasses B ha hcore hx harc hwK
    (Q := ∅) finite_empty (fun _ h => absurd h (notMem_empty _)) (empty_disjoint _)
  have hzone := FloerTheory.Slide.exists_offZone (B := B) (Q := range D.w ∪ (z : Set D.Surface))
    ((finite_range D.w).union z.finite_toSet) (fun p hp => hcoreK p (hwzK hp)) (harcK hwzK)
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, -, -, hfar, -, -, -, -, hmatched⟩ :=
    exists_matchedSlide (B := B) (withCircles haE hcoreE hx).isCurveFamily_lower
      ha.isSmoothEmbedding (withCircles haE hcoreE hx).isCurveFamily_upper hx harc
      (finite_range D.w) hwoff hR (N := fun p => N₁ p ∩ (N₂ p ∩ (N₃ p ∩ N₄ p)))
      (fun p hp => inter_mem (hN₁ p hp) (inter_mem (hN₂ p hp) (inter_mem (hN₃ p hp) (hN₄ p hp))))
      before htotal
  -- small parameters
  have hev : ∀ {P : ℝ → Prop}, (∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, P ν) → ∀ᶠ ν in 𝓝[>] (0 : ℝ), P ν :=
    fun ⟨_, h₀, h⟩ => mem_of_superset (Ioo_mem_nhdsGT h₀) h
  obtain ⟨ν, hν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((hev hmatched).and ((hev (hunits Q Kw circ lo hi ch q hfar)).and
      (hcounts.and (hsmall.and ((hev hpairs).and (hev hzone))))))).exists
  obtain ⟨η, ⟨P, T, T', H, E, _, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁, hcrit⟩,
    hunit, ⟨htop, hcount⟩, ⟨_, hsm⟩, hpc, hz₀, hadm⟩ := (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and
      (h₆.and (eventually_isAdmissible_thinTriple haE hcoreE hx hwK hTK hw₀ hcorners
        hν))))))).exists
  have hc := hthin ν η P
  have hcE : IsDiagramFamily (toBasedDiagram D) (thinFamily B ν η) :=
    ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩
  have hac := H.crosses
  have hbc := crosses_core_thinFamily P
  obtain ⟨h3, hadm⟩ := hadm P hcE hac
  have hthinK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  have hw₁ := hwit _ hc hthinK
  have hRc : (withCircles haE hcE hac).IsAdmissible := isAdmissible_withCircles haE hcE hac hw₁
  -- the triple and its middle generator
  set M := withTriple haE hcoreE hcE hx hbc hac h3
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let θ : M.Generator 1 2 := ⟨SymmetricProductSpace.mk (thinTop B ν η),
    ⟨_, fun l => (htop l).1, rfl⟩, ⟨_, fun l => (htop l).2, rfl⟩⟩
  obtain ⟨obc, hobc⟩ := exists_hasNearCycle_thin P hwK hadm Δ
  obtain ⟨hO, hpants, hband⟩ := hz₀ P
  have hθ : HasAllJumps B.coreCurve (thinFamily B ν η) (range D.w ∪ (z : Set D.Surface)) θ.1 :=
    ⟨fun n => (FloerTheory.Slide.exists_loop_thin P hcore hc θ.2.1 θ.2.2 hO hpants hband n).1,
      fun n => (FloerTheory.Slide.exists_loop_thin P hcore hc θ.2.1 θ.2.2 hO hpants hband n).2⟩
  have hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c) := fun p hp h => by
    obtain ⟨i, l, hl⟩ := mem_iUnion₂.1 h
    fin_cases i
    · exact hza p hp (mem_iUnion.2 ⟨l, hl⟩)
    · exact hcoreK p (hzK hp) l hl
    · exact disjoint_left.1 hthinK (hzK hp) (mem_iUnion.2 ⟨l, hl⟩)
  obtain ⟨O, hO, hcount⟩ := hcount Kw circ lo hi T T'
    (H.mono fun _ => inter_subset_right.trans inter_subset_left) hcE hac hbc h3 hadm Δ θ rfl
  have hdisk : ∀ m, ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ thinFamily B ν η))
      (e (.inr (.inl m))).1 (e (.inr (.inr m))).1) (f : D.Surface → ℤ),
      IsDomain (range ∘ a) (range ∘ thinFamily B ν η) φ f ∧
        ∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0 := fun m => by
    obtain ⟨hne, k₀, k₁, -⟩ := hpair m
    have hmem : ∀ j, pos (.inr m) j ∈ range (B.coreCurve B.kept) →
        pos (.inr m) j ∈ circleSet a ∩ range (B.coreCurve B.kept) := fun j hj =>
      ⟨mem_iUnion.2 ⟨j, (hpos (.inr m) j).1⟩, hj⟩
    have H' : IsThinTranslates B ν η a Kw circ lo hi N₄ T T' := H.mono fun _ =>
      inter_subset_right.trans (inter_subset_right.trans inter_subset_right)
    have hlt : lev (pos (.inr m) (j₀ m)) ≠ lev (pos (.inr m) (j₁ m)) := fun h =>
      disjoint_left.1 (ha.disjoint hne) (hpos (.inr m) (j₀ m)).1
        (hlev (hmem _ k₀) (hmem _ k₁) h ▸ (hpos (.inr m) (j₁ m)).1)
    rcases hlt.lt_or_gt with h | h
    · obtain ⟨β, g, hg, -, h0, -⟩ := hpc Kw circ lo hi T T' H' hc hac (pos (.inr m)) (j₀ m) (j₁ m)
        hne (hmem _ k₀) (hmem _ k₁) h ⟨_, (e (.inr (.inl m))).2⟩ ⟨_, (e (.inr (.inr m))).2⟩ (her₀ m)
        (her₁ m)
      exact ⟨β, g, hg, fun p hp => h0 p (Or.inl (hwzK hp))⟩
    · obtain ⟨β, g, hg, hμ, h0, -⟩ := hpc Kw circ lo hi T T' H' hc hac (pos (.inr m)) (j₁ m) (j₀ m)
        hne.symm (hmem _ k₁) (hmem _ k₀) h ⟨_, (e (.inr (.inr m))).2⟩ ⟨_, (e (.inr (.inl m))).2⟩
        (her₁ m) (her₀ m)
      obtain ⟨β', -, hβ'⟩ := FloerTheory.exists_reversed (withCircles haE hcE hac).isCurveFamily_lower
        (withCircles haE hcE hac).isCurveFamily_upper hac (e (.inr (.inr m))).2
        (e (.inr (.inl m))).2 hμ hg
      exact ⟨β', _, hβ', fun p hp => by simp [h0 p (Or.inl (hwzK hp))]⟩
  let off := (univ \ (circleSet a ∪ circleSet B.coreCurve)) \ circleSet (thinFamily B ν η)
  let IsTriangle : M.Generator 0 1 → M.Generator 0 2 → Prop := fun x v => ∃ y f,
    IsTriangleDomain a B.coreCurve (thinFamily B ν η) x.1 y v.1 f ∧
      y ∈ torus (range ∘ B.coreCurve) ∧ (∀ p ∈ range D.w, f p = 0) ∧ ∀ p ∈ off, 0 ≤ f p
  let IsDisk : M.Generator 0 2 → M.Generator 0 2 → Prop := fun v v' =>
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ thinFamily B ν η)) v.1 v'.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ a) (range ∘ thinFamily B ν η) φ f ∧
        (∀ p ∈ range D.w, f p = 0) ∧ ∀ p ∈ off, 0 ≤ f p
  have key : ∀ (o : Systems (Δ.pairData 0 1 h01)) (o' : Systems (Δ.pairData 0 2 h02)),
      HasGenericHatMap Δ h01 h12 h02 o o' θ → ∀ (G : GradedPart (M.pair 0 1 h01) z)
        (G' : GradedPart (M.pair 0 2 h02) z), AgreeAlongTriangles θ G G' →
        ∀ Good Good', (Δ.pairData 0 1 h01).HoldsForGenericPath Good →
          (Δ.pairData 0 2 h02).HoldsForGenericPath Good' →
          ∃ J J', Good J ∧ Good' J' ∧ G.HaveSameGroups o J G' o' J' :=
    fun o o' hmap G G' hG Good Good' hGood hGood' =>
    hG.exists_haveSameGroups hadm hz hmap e
      ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ Pr hPr =>
        (hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ Pr hPr).imp fun Kf hKf => ⟨hKf.1, fun x => hKf.2 x _
          ⟨pos (.inl x), fun k => (hpos _ k).1, hposx x, (hel x).symm⟩⟩⟩
      (by
        filter_upwards [hunit T T' (H.mono fun _ => inter_subset_left) hcE hac hw₁
          (Δ.pairData 0 2 h02)] with J hJ hs m
        obtain ⟨hne, k₀, k₁, hbefore⟩ := hpair m
        exact hJ hs o' _ _ _ (hpos _) hne k₀ k₁ hbefore _ _ (her₀ m) (her₁ m))
      (fun x => .inl (hsm hc hbc hac h3 Kw circ lo hi _ T T' H
        (fun _ _ => inter_subset_right.trans (inter_subset_right.trans inter_subset_left))
        (pos (.inl x)) (fun c => (hpos (.inl x) c).1) ⟨x.1, x.2⟩ (hposx x).symm ⟨θ.1, θ.2⟩ rfl
        ⟨(e (.inl x)).1, (e (.inl x)).2⟩ (hel x)).2) (fun m => .inl (hdisk m))
      (T := IsTriangle) (Q := IsDisk) (fun x v f hf hfw hnn => ⟨θ.1, f, hf, θ.2.1, hfw, hnn⟩)
      (fun v v' φ f hf hfw hnn => ⟨φ, f, hf, hfw, fun p hp => hnn p fun h =>
        h.elim (fun h' => hp.1.2 (Or.inl h')) hp.2⟩)
      (fun hP hQ => not_transGen_self_of_criterion (P := IsTriangle) (Q := IsDisk) e hP hQ
        fun dX dY F h₁ h₂ h₃ u u' t t' => (hcrit ℤ dX dY F h₁ h₂ h₃ u u' t t').2) hGood hGood'
  have hd : 2 ≤ D.d := by
    have h : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at h
  have hcont : ∀ l, Continuous (thinFamily B ν η l) := fun l =>
    (hc.isSmoothEmbedding l).isEmbedding.continuous
  have hjoined : ∀ y y' : M.Generator 1 2, Nonempty (WhitneyClass (torus (range ∘ M.curve 1))
      (torus (range ∘ M.curve 2)) y.1 y'.1) := fun y y' =>
    FarFloer.Signs.nonempty_whitneyClass_thinFamily P D.isOfType y.2 y'.2
  have hbase : HasTamedTriangleBase Δ 0 1 2 :=
    hasTamedTriangleBase_of_tamed FarFloer.Signs.hasTamedTriangleSystems Δ h01 h12 h02
  have hoff : ∀ p ∈ z, p ∉ circleSet a ∪ circleSet B.coreCurve ∧
      p ∉ circleSet a ∪ circleSet (thinFamily B ν η) := fun p hp =>
    ⟨fun h => h.elim (hza p hp) fun h => (mem_iUnion.1 h).elim (hcoreK p (hzK hp)),
      fun h => h.elim (hza p hp) (disjoint_left.1 hthinK (hzK hp))⟩
  have hI : IsPathIndependent ⟨withCircles haE hcoreE hx, z⟩ :=
    isPathIndependent hR fun p hp => (hoff p hp).1
  have hIc : IsPathIndependent ⟨withCircles haE hcE hac, z⟩ :=
    isPathIndependent hRc fun p hp => (hoff p hp).2
  refine ⟨ν, η, P, hc, hac, hRc, hR, fun p hp => (hoff p hp).2, fun p hp => (hoff p hp).1,
    hasPartners_of_pairs hIc hI (Δ.pairData 0 2 h02) (Δ.pairData 0 1 h01) fun o => ?_,
    hasPartners_of_pairs hI hIc (Δ.pairData 0 1 h01) (Δ.pairData 0 2 h02) fun o' => ?_⟩
  · obtain ⟨o', ho⟩ := exists_thirdSystem_hatMap (Δ := Δ) (hij := h01) (hil := h02) hadm
      hasHatSignedEnds hbase hjoined (hobc θ) (Or.inl hd)
      (FarFloer.Signs.exists_sum_degree_thinFamily P hcont) o
    refine ⟨o', fun G => ?_⟩
    obtain ⟨G', hG⟩ := exists_gradedPart_second (N := M) (hij := h01) (hil := h02) h12 hz hθ G
    refine ⟨G', fun Good' Good hGood' hGood => ?_⟩
    obtain ⟨J, J', hJ, hJ', f⟩ := key o o' ho G G' hG Good Good' hGood hGood'
    exact ⟨J', J, hJ', hJ, f⟩
  · obtain ⟨o, ho⟩ := exists_firstSystem_hatMap (Δ := Δ) (hij := h01) (hil := h02) hadm
      hasHatSignedEnds hbase hjoined (hobc θ) (Or.inl hd)
      (FarFloer.Signs.exists_sum_degree_coreCurve P hcont) o'
    refine ⟨o, fun G' => ?_⟩
    obtain ⟨G, hG⟩ := exists_gradedPart_first (N := M) (hij := h01) (hil := h02) h12 hz hθ G'
    refine ⟨G, fun Good Good' hGood hGood' => ?_⟩
    obtain ⟨J, J', hJ, hJ', f⟩ := key o o' ho G G' hG Good Good' hGood hGood'
    exact ⟨J, J', hJ, hJ', fun U hU m => ⟨(f U hU m).some.symm⟩⟩

end ComparisonTheorems.HatHomology

end
