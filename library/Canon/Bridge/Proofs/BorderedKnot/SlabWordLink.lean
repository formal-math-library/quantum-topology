/-
The word of a marked sliced diagram draws its knot.
-/
import Canon.Bridge.Proofs.BorderedKnot.SlabWordCode
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.MorseWord.Realisation
import Canon.Lemmas.BorderedKnot.Invariance.Topology.DrawnComponents
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.ReidemeisterOfProjections
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.QuiverSeries.Bridge.ClosedBraidPlat
import Canon.Lemmas.QuiverSeries.Bridge.FramedTransport
import Canon.Lemmas.Tangle.WordWrithe

/-!
# The word of a marked sliced diagram draws its knot

A tangle that reads as the word of slabs of a marked sliced diagram of a knot is, as a link of
the sphere, isotopic to the knot.  Hence two diagrams of one knot with the same writhe have one
morphism in the ribbon category.

This file contains auxiliary lemmas only.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.isotopicB_circleLink3_of_isMorseWord`: the word draws the
  knot.
* `BorderedKnot.ofWord_eq_of_isotopicB_of_sum_slabSign_eq`: isotopic closed words of one circle
  with one writhe have one morphism.
* `BorderedKnot.MarkedSlicedDiagram.ofWord_slabWord_eq`: the morphism of a diagram depends on
  the knot and the writhe only.
* `BorderedKnot.MarkedSlicedDiagram.exists_ofWord_twist_eq`: two diagrams of one knot differ by
  curls above the marked minimum.
-/

noncomputable section

open scoped Manifold Real
open Set

namespace Canon.SlicedTangle

variable {L : Link} {P R : List (EuclideanSpace ℝ (Fin 3))}
  {X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}

/-- A traced word with a crossing passes a point whose components have double points. -/
theorem Traced.exists_hasDoublePoint {v : List (Slice Unit (NoCoupon Unit))}
    (h : Traced L v P R X) (hX : X ≠ []) : ∃ p ∈ L.image, L.HasDoublePoint p := by
  induction h with
  | nil => exact absurd rfl hX
  | @cons x w P Q R Z Y hx _ ih =>
    by_cases hY : Y = []
    · subst hY
      obtain ⟨l, g, r⟩ := x
      obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, -, -, hg⟩ := hx
      cases g with
      | coupon box => exact box.elim
      | cup a =>
        obtain ⟨qa, qb, -, -, hZ, -⟩ := hg
        simp [hZ] at hX
      | cap a =>
        obtain ⟨pa, pb, -, -, hZ, -⟩ := hg
        simp [hZ] at hX
      | crossing a b o =>
        have hdp := TracedGenerator.hasDoublePoint_crossing hg
        obtain ⟨pa, pb, qa, qb, xa, xb, rfl, -, -, ⟨ha, -⟩, -⟩ := hg
        exact ⟨pa, (image_of_dirLeads ha).1, hdp pa (by simp)⟩
    · exact ih hY

/-- The crossings of a traced closed word are those of its code. -/
theorem Traced.numCrossings_eq (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hT : Traced L d.slices [] [] X) : d.linkDiagram.numCrossings = X.length := by
  have h₀ : IsTraced L (PartialCode.initial ([] : List (TangleEnd Unit))) [] [] :=
    ⟨rfl, rfl, fun _ => rfl, fun x hx => absurd hx List.not_mem_nil,
      fun c hc => absurd hc (by simp),
      fun x y hxy => by
        obtain ⟨a, -, -⟩ := hxy
        rcases a with c | i | i
        exacts [c.1.elim0, i.elim0, i.elim0]⟩
  have h := (Traced.isTraced d.isPath h₀ hT).num
  rw [List.nil_append] at h
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code → V.numCrossings = X.length from
    key _ rfl
  intro V hV
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  rw [heq] at h
  subst hV
  exact h

end Canon.SlicedTangle

namespace Canon.Link

/-- A knot without double points is the projection of every code of one free circle and no
crossing. -/
theorem isProjectionOf_of_no_isDoublePoint {L : Canon.Link} (hn : L.numComponents = 1)
    {D : LinkDiagram} (hc : D.numCrossings = 0) (hf : D.numFreeCircles = 1)
    (himm : ∀ i t, deriv (L.shadow i) t ≠ 0) (h : ∀ i u, ¬ L.IsDoublePoint (i, u)) :
    D.IsProjectionOf L := by
  have : IsEmpty (Fin D.numCrossings) := hc ▸ Fin.isEmpty
  have key : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 →
      q.2 ∈ Set.Ico (0 : ℝ) 1 → L.shadow p.1 p.2 = L.shadow q.1 q.2 → p = q := by
    intro p q hp hq e
    by_contra hne
    refine h p.1 p.2 ⟨q, hq, fun hsame => hne ?_, e.symm⟩
    obtain ⟨h₁, k, hk⟩ := hsame
    exact L.eq_of_sameParam_of_mem hp hq ⟨h₁.symm, -k, by push_cast at hk ⊢; linarith⟩
  refine ⟨⟨himm, fun p q r hp hq hr e _ => .inl (key p q hp hq e),
    fun p q hp hq hne e => absurd (key p q hp hq e) hne⟩,
    fun x => isEmptyElim x.1, fun x => isEmptyElim x.1, fun p => ?_, fun c => isEmptyElim c,
    fun c => isEmptyElim c, ?_⟩
  · exact ⟨fun ⟨x, _⟩ => isEmptyElim x.1, fun hp => (h _ _ hp.2).elim⟩
  · rw [hf, Nat.card_congr (Equiv.subtypeUnivEquiv fun i x => isEmptyElim x.1), Nat.card_fin, hn]

end Canon.Link

namespace TangleB

open Autonomous.WordCat

/-- A closed curve with a word that begins with a minimum is read, with a mark on the left strand
above the minimum, as the word with the curls of the mark inserted there. -/
theorem IsMorseWord.exists_isWordIn_twist {T : TangleB 0 1} {a : Bool}
    {W : List (Slab RibbonCat.sig)} (h : T.IsMorseWord (⟨[], .cup a, []⟩ :: W)) (n : ℤ) :
    ∃ t, T.IsWordIn 0 T.width 0 T.height [⟨Sum.inr 0, t, n⟩]
      (⟨[], .cup a, []⟩ :: (twistSlabs n a [] [!a] ++ W)) := by
  obtain ⟨ζ, l, h0, h1, hl, hlow, hupp⟩ := IsMorseWord.exists_cut_cons h
  have hbot := T.faceWord_of_no_arcs false
  obtain rfl : l = [a, !a] := by
    have hb : T.IsLevelWord 0 T.width 0 [] := by
      simpa [show T.botWord = [] from hbot] using h.isLevelWord_botWord
    have hp := hlow.isPath h0.le le_rfl h1.le hb hl
    exact Eq.symm hp.2
  obtain ⟨hclear, js, hjs, hpw, hreg, hsigns⟩ := hl
  obtain ⟨j, j', rfl⟩ : ∃ j j', js = [j, j'] := by
    rcases js with _ | ⟨j, _ | ⟨j', _ | ⟨_, _⟩⟩⟩ <;> simp [jetSigns] at hsigns
    exact ⟨j, j', rfl⟩
  simp only [jetSigns, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsigns
  have hj : j ∈ T.levelJets 0 T.width ζ := (hjs j).1 List.mem_cons_self
  obtain ⟨hjT, hjz, hj0, hj1⟩ := hj
  have hjj : j.1.1 < j'.1.1 := (List.pairwise_cons.1 hpw).1 j' List.mem_cons_self
  obtain ⟨k, t, rfl⟩ : ∃ k t, j = (T.circle k t, deriv (T.circle k) t) := by
    rcases hjT with ⟨i, -⟩ | hk
    · exact i.elim0
    · exact hk
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨t, ?_⟩
  have hL : T.IsStrandWord 0 (T.circle 0 t).1 ζ [] :=
    ⟨[], fun i => ⟨fun hi => absurd hi List.not_mem_nil, fun ⟨h2, h3, h4, h5⟩ => by
      rcases List.mem_cons.1 ((hjs i).2 ⟨h2, h3, h4, h5.trans hj1⟩) with rfl | hi
      · exact absurd h5 (lt_irrefl _)
      · rw [List.mem_singleton.1 hi] at h5
        exact absurd h5 (lt_asymm hjj)⟩,
      List.Pairwise.nil, fun i hi => absurd hi List.not_mem_nil, rfl⟩
  have hR : T.IsStrandWord (T.circle 0 t).1 T.width ζ [!a] :=
    ⟨[j'], fun i => ⟨fun hi => by
      obtain rfl := List.mem_singleton.1 hi
      obtain ⟨h2, h3, -, h5⟩ := (hjs i).1 (by simp)
      exact ⟨h2, h3, hjj, h5⟩, fun ⟨h2, h3, h4, h5⟩ => by
      rcases List.mem_cons.1 ((hjs i).2 ⟨h2, h3, hj0.trans h4, h5⟩) with rfl | hi
      · exact absurd h4 (lt_irrefl _)
      · exact hi⟩,
      List.pairwise_singleton _ _, fun i hi => hreg i (List.mem_cons_of_mem _ hi),
      by simp [jetSigns, hsigns.2]⟩
  have hm : T.IsMarkAt 0 T.width ζ ⟨Sum.inr 0, t, n⟩ (twistSlabs n a [] [!a]) := by
    refine ⟨hclear, mem_univ t, hjz, hj0, hj1, hreg _ List.mem_cons_self, fun i hi he => ?_,
      [], [!a], hL, hR, ?_⟩
    · have hx : i.1.1 = (T.circle 0 t).1 :=
        (congrArg Prod.fst he : (proj i.1).1 = (proj (T.circle 0 t)).1)
      have hz : i.1.2.2 = (T.circle 0 t).2.2 :=
        (congrArg Prod.snd he : (proj i.1).2 = (proj (T.circle 0 t)).2)
      rcases List.mem_cons.1 ((hjs i).2 ⟨hi, hz.trans hjz, hx ▸ hj0, hx ▸ hj1⟩) with rfl | hi'
      · rfl
      · rw [List.mem_singleton.1 hi'] at hx
        exact absurd hx hjj.ne'
    · show _ = twistSlabs n (decide ((deriv (T.circle 0) t).2.2 < 0)) [] [!a]
      rw [← hsigns.1]
  have he : (⟨Sum.inr 0, t, n⟩ : Mark 0 1).height T = ζ := hjz
  have := IsWordIn.insert_mark (M := []) (m := ⟨Sum.inr 0, t, n⟩) (he ▸ h0) (he ▸ h1)
    (he ▸ hlow) (he ▸ hupp) (he ▸ hm)
  simpa using this

end TangleB

namespace BorderedKnot

open Diagram Canon Canon.SlicedTangle Autonomous.WordCat

/-- **Closed words of one circle.** Two typed closed words whose tangles have one circle each,
isotopic in space, and the same writhe have one morphism. -/
theorem ofWord_eq_of_isotopicB_of_sum_slabSign_eq {T T' : TangleB 0 1}
    {W W' : List (Slab TangleB.RibbonCat.sig)} (hW : T.IsMorseWord W) (hW' : T'.IsMorseWord W')
    (hp : IsPath [] W []) (hp' : IsPath [] W' [])
    (hiso : (Kontsevich.circleLink3 T).IsotopicB (Kontsevich.circleLink3 T'))
    (hsum : (W.map TangleB.slabSign).sum = (W'.map TangleB.slabSign).sum) :
    TangleB.RibbonCat.ofWord W hp = TangleB.RibbonCat.ofWord W' hp' := by
  refine QuiverSeries.ofWord_eq_of_isotopicB (M := []) (M' := []) List.nodup_nil List.nodup_nil
    hW hW' hp hp' 1 ?_ fun j => ?_
  · rw [show (Equiv.symm (1 : Equiv.Perm (Fin 1))) = 1 from rfl, Knot.Link.reindex_one]
    exact QuiverSeries.isotopicB_circleLink_of_circleLink3 hiso
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [TangleB.IsMorseWord.boardNumber_eq_sum_slabSign hW,
      TangleB.IsMorseWord.boardNumber_eq_sum_slabSign hW', hsum]

/-- **Closed words of one circle up to curls.** Two typed closed words that begin with a minimum
and whose tangles have one circle each, isotopic in space, differ by curls above that minimum. -/
theorem exists_ofWord_twist_eq_of_isotopicB {T T' : TangleB 0 1} {a : Bool}
    {W W' : List (Slab TangleB.RibbonCat.sig)} (hW : T.IsMorseWord (⟨[], .cup a, []⟩ :: W))
    (hW' : T'.IsMorseWord W') (hp' : IsPath [] W' [])
    (hiso : (Kontsevich.circleLink3 T).IsotopicB (Kontsevich.circleLink3 T')) :
    ∃ (k : ℤ) (hp : IsPath [] (⟨[], .cup a, []⟩ :: (TangleB.twistSlabs k a [] [!a] ++ W)) []),
      TangleB.RibbonCat.ofWord W' hp' = TangleB.RibbonCat.ofWord _ hp := by
  obtain ⟨t, ht⟩ := hW.exists_isWordIn_twist ((W'.map TangleB.slabSign).sum -
    (((⟨[], .cup a, []⟩ : Slab TangleB.RibbonCat.sig) :: W).map TangleB.slabSign).sum)
  have hp := ht.isPath_botWord_topWord
  rw [show T.botWord = [] from T.faceWord_of_no_arcs false,
    show T.topWord = [] from T.faceWord_of_no_arcs true] at hp
  refine ⟨_, hp, (QuiverSeries.ofWord_eq_of_isotopicB (List.nodup_singleton _) List.nodup_nil
    ht hW' hp hp' 1 ?_ fun j => ?_).symm⟩
  · rw [show (Equiv.symm (1 : Equiv.Perm (Fin 1))) = 1 from rfl, Knot.Link.reindex_one]
    exact QuiverSeries.isotopicB_circleLink_of_circleLink3 hiso
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [TangleB.IsMorseWord.boardNumber_eq_sum_slabSign hW,
      TangleB.IsMorseWord.boardNumber_eq_sum_slabSign hW', TangleB.markSum]

namespace MarkedSlicedDiagram

variable {D : MarkedSlicedDiagram}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The code of a diagram of a knot is the projection of every tangle that reads as its word,
turned upright. -/
theorem isProjectionOf_drawnLink (hk : (Sliced.toPD D.word).numComponentsB = 1)
    (o : (Sliced.toPD D.word).Orientation)
    (ho : ∀ c i, o.out (c, i) = !Sliced.along D.dir
      ((Sliced.dartEnds D.word).getD (4 * c.val + i.val) (0, false, 0)))
    {T : TangleB 0 1} (hW : T.IsMorseWord D.slabWord) :
    ((Sliced.toPD D.word).toLinkDiagram o).IsProjectionOf (TangleB.drawnLink T) := by
  obtain ⟨C⟩ := D.isRowDiagram.nonempty_codeOf o fun d => ho d.1 d.2
  obtain ⟨e, hpos, hedge⟩ := D.exists_crossingEquiv C
  have hlen : T.topWord.length + T.botWord.length = 2 * 0 :=
    T.length_topWord_add_length_botWord
  have hbot : T.botWord = [] := List.eq_nil_of_length_eq_zero (by omega)
  have htop : T.topWord = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨js₀, hjs₀⟩ := (hbot ▸ hW.isLevelWord_botWord :
    T.IsLevelWord 0 T.width 0 []).exists_isLevelList
  obtain ⟨js₁, hjs₁⟩ := (htop ▸ hW.isLevelWord_topWord :
    T.IsLevelWord 0 T.width T.height []).exists_isLevelList
  obtain rfl : js₀ = [] := List.eq_nil_of_length_eq_zero hjs₀.length_eq
  obtain rfl : js₁ = [] := List.eq_nil_of_length_eq_zero hjs₁.length_eq
  have himm : ∀ i t, deriv ((TangleB.drawnLink T).shadow i) t ≠ 0 := fun (i : Fin 1) t => by
    rw [TangleB.deriv_drawnLink_shadow]
    exact hW.proj_ne_zero (j := (T.circle i t, deriv (T.circle i) t)) (Or.inr ⟨i, t, rfl⟩)
  have hW' : T.IsMorseWord (D.toSlicedTangle.slices.map slabOfSlice) :=
    D.map_slabOfSlice_slices.symm ▸ hW
  have hne : D.toSlicedTangle.slices ≠ [] := fun he => by
    have := Kontsevich.ParenthesizedDiagram.eq_zero_of_isMorseWord_nil
      (T := T) (by simpa [he] using hW')
    omega
  obtain ⟨X, hT, hnd, -, hcov, -⟩ := TangleB.exists_traced D.toSlicedTangle.slices hne
    D.toSlicedTangle.isPath T.height_pos.le le_rfl le_rfl hW' hjs₀ hjs₁
  have hcover : ∀ i u, (TangleB.drawnLink T).IsDoublePoint (i, u) →
      ∃ p ∈ X,
        (TangleB.drawnLink T).curve i u = p.1 ∨ (TangleB.drawnLink T).curve i u = p.2 :=
    fun (i : Fin 1) u hdp => by
      obtain ⟨p, hp, h⟩ := hcov i u
        ⟨(T.circle_mem_openBox i u).2.2.2.2.1.le, (T.circle_mem_openBox i u).2.2.2.2.2.le⟩ hdp
      rw [← TangleB.drawnLink_curve] at h
      exact ⟨p, hp, h⟩
  have hnum := Traced.numCrossings_eq D.toSlicedTangle hT
  have hcard : (Sliced.toPD D.word).numCrossings = D.toSlicedTangle.linkDiagram.numCrossings :=
    (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  rcases eq_or_ne X [] with rfl | hX
  · have hQ : (Sliced.toPD D.word).numCrossings = 0 := by rw [hcard, hnum, List.length_nil]
    have hl : (Sliced.toPD D.word).loops = 1 := by
      rcases (Sliced.toPD D.word).numComponents_eq_one_iff.1 hk with h | ⟨h, -⟩
      · exact h.2
      · have h0 := (Sliced.toPD D.word).numCycles_strand_eq_zero_iff.2 hQ
        omega
    refine Link.isProjectionOf_of_no_isDoublePoint rfl hQ hl himm fun i u hu => ?_
    obtain ⟨p, hp, -⟩ := hcover i u hu
    exact List.not_mem_nil hp
  · have hl : (Sliced.toPD D.word).loops = 0 := by
      rcases (Sliced.toPD D.word).numComponents_eq_one_iff.1 hk with h | ⟨-, h⟩
      · have := List.length_pos_of_ne_nil hX
        omega
      · exact h
    have hex : ∀ i, ∃ u, (TangleB.drawnLink T).IsDoublePoint (i, u) := fun (i : Fin 1) => by
      obtain ⟨p, hp, hdp⟩ := hT.exists_hasDoublePoint hX
      obtain ⟨j, w, hw⟩ := mem_iUnion.1 hp
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
      exact hdp i w hw
    have hproj := Traced.isProjectionOf D.toSlicedTangle hT himm hnd hcover hex
    refine hproj.of_isIso ⟨?_, e, hpos, hedge⟩
    obtain ⟨strand, hV⟩ := hproj.2
    obtain ⟨-, -, -, -, hfree⟩ := hV
    show _ = (Sliced.toPD D.word).loops
    rw [hl, hfree, Nat.card_eq_zero]
    have hpos' := List.length_pos_of_ne_nil hX
    exact .inl ⟨fun ⟨i, hi⟩ =>
      hi (⟨0, hnum ▸ hpos'⟩, true) (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- **The word draws the knot.** Every tangle that reads as the word of a diagram of a knot is
isotopic to the knot in the sphere. -/
theorem isotopicB_circleLink3_of_isMorseWord (hD : D.IsDiagramOf K) {T : TangleB 0 1}
    (hW : T.IsMorseWord D.slabWord) : K.IsotopicB (Kontsevich.circleLink3 T).toSphere := by
  obtain ⟨o, ho, hK⟩ := hD
  have hk := hK.numComponents_eq
  have hT : (Sliced.toPD D.word).IsDiagramOf o (Kontsevich.circleLink3 T) :=
    PD.isDiagramOf_iff_represents.2 ⟨TangleB.drawnLink T,
      (Kontsevich.circleLink3 T).toPeriodOne.isIsotopic_move _,
      isProjectionOf_drawnLink hk o ho hW⟩
  obtain ⟨L, hKL, hL⟩ := hK
  exact hKL.trans (Knot.Link.equivalent_iff_isotopic_of_one.1 (hL.equivalent hT)).toSphere

/-- The word of a diagram of a knot is read by a tangle isotopic to the knot. -/
theorem exists_isMorseWord_of_isDiagramOf (hD : D.IsDiagramOf K) :
    ∃ T : TangleB 0 1, T.IsMorseWord D.slabWord ∧
      K.IsotopicB (Kontsevich.circleLink3 T).toSphere := by
  obtain ⟨a, c, F, -, -, ⟨hbot, htop⟩, hW⟩ :=
    TangleB.exists_isMorseWord_of_isPath (v := []) (w := []) D.slabWord D.isPath_slabWord
  obtain rfl : a = 0 := by
    have h : F.toTangleB.topWord.length + F.toTangleB.botWord.length = 2 * a :=
      F.toTangleB.length_topWord_add_length_botWord
    rw [hbot, htop] at h
    simp at h
    omega
  obtain rfl : c = 1 := D.eq_one_of_isMorseWord hW
  exact ⟨F.toTangleB, hW, isotopicB_circleLink3_of_isMorseWord hD hW⟩

/-- **The morphism of a diagram depends on the knot and the writhe only.** -/
theorem ofWord_slabWord_eq {D' : MarkedSlicedDiagram} (hD : D.IsDiagramOf K)
    (hD' : D'.IsDiagramOf K)
    (hsum : (D.slabWord.map TangleB.slabSign).sum = (D'.slabWord.map TangleB.slabSign).sum) :
    TangleB.RibbonCat.ofWord D.slabWord D.isPath_slabWord =
      TangleB.RibbonCat.ofWord D'.slabWord D'.isPath_slabWord := by
  obtain ⟨T, hW, hT⟩ := exists_isMorseWord_of_isDiagramOf hD
  obtain ⟨T', hW', hT'⟩ := exists_isMorseWord_of_isDiagramOf hD'
  exact ofWord_eq_of_isotopicB_of_sum_slabSign_eq hW hW' _ _
    (Knot.Link.isotopic_of_isotopic_toSphere_both hT hT') hsum

/-- **Two diagrams of one knot differ by curls.** The morphism of a second diagram of the knot
is that of the first with some number of curls inserted above the marked minimum. -/
theorem exists_ofWord_twist_eq {D' : MarkedSlicedDiagram} (hD : D.IsDiagramOf K)
    (hD' : D'.IsDiagramOf K) {a : Bool} {W : List (Slab TangleB.RibbonCat.sig)}
    (h : D.slabWord = ⟨[], .cup a, []⟩ :: W) :
    ∃ (k : ℤ) (hp : IsPath [] (⟨[], .cup a, []⟩ :: (TangleB.twistSlabs k a [] [!a] ++ W)) []),
      TangleB.RibbonCat.ofWord D'.slabWord D'.isPath_slabWord =
        TangleB.RibbonCat.ofWord _ hp := by
  obtain ⟨T, hW, hT⟩ := exists_isMorseWord_of_isDiagramOf hD
  obtain ⟨T', hW', hT'⟩ := exists_isMorseWord_of_isDiagramOf hD'
  exact exists_ofWord_twist_eq_of_isotopicB (h ▸ hW) hW' _
    (Knot.Link.isotopic_of_isotopic_toSphere_both hT hT')

end MarkedSlicedDiagram

end BorderedKnot

end
