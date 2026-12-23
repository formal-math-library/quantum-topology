import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Export.Skein.BoundaryPush.General
import Canon.Lemmas.Export.Skein.CrossingCurves
import Canon.Lemmas.Export.Skein.CurveStack.Homotopic
import Canon.Lemmas.Export.Skein.DiagramHeights
import Canon.Lemmas.Export.Skein.UTurnSlide
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Skein.TangleEnds
import Canon.Skein.SimpleMulticurveClass.Sanity

/-!
# Tests for shifted lifts and ordered versions of simple multicurves

* In the half-plane with two marked points the U-turn between them, slid in the direction of the
  boundary and stated `+` at both ends, is a shifted lift of the U-turn.
* It is none for the reversed orientation, with states `-`, with raised heights, or when the
  empty tangle takes its place.
* A tangle and its shifted lifts have their ends at the same heights and are empty together.
* The U-turn is an ordered version of its class and of no other number of curves; the empty tangle
  is none of the class of the U-turn.
* On a compact surface with finitely many marked points on the boundary every class has an ordered
  version, and all ordered versions of a class of loops are isotopic.
-/

namespace Export.ShiftedLiftSanity

open Skein Skein.MarkedHalfPlane Set Filter ShiftedUTurn
open scoped Manifold ContDiff Topology

noncomputable section

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {T : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {T' : StatedSurfaceTangle (𝓡∂ 2) U}

/-- A system of bands sweeps out nothing exactly when it has no band. -/
theorem bandSystemSet_eq_empty_iff {M : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) : bandSystemSet c a = ∅ ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro h
    refine ⟨by_contra fun hn => ?_, by_contra fun hm => ?_⟩
    · exact h.subset (Or.inl ⟨⟨0, Nat.pos_of_ne_zero hn⟩, 0, 0, by norm_num, rfl⟩ :
        c ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSystemSet c a)
    · exact h.subset (Or.inr (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hm⟩, (0, 0),
        ⟨by norm_num, by norm_num⟩, rfl⟩) :
        a ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) ∈ bandSystemSet c a)
  · rintro ⟨rfl, rfl⟩
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro p (⟨i, -⟩ | hp)
    · exact i.elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0

/-- A tangle and a shifted lift of it are empty together. -/
theorem eq_empty_iff_of_isShiftedLift (h : IsShiftedLift o T T') :
    T.1.1 = ∅ ↔ T'.1.1 = ∅ := by
  obtain ⟨-, n, m, c, a, -, -, h0, -, -, h1⟩ := h
  rw [← image_eq_empty (f := fun p : U × ℝ => ((p.1 : S), p.2)) (s := T'.1.1), h0, h1,
    bandSystemSet_eq_empty_iff, bandSystemSet_eq_empty_iff]

/-- A tangle and a shifted lift of it have their ends at the same heights. -/
theorem heights_eq_of_isShiftedLift (h : IsShiftedLift o T T') :
    Prod.snd '' {p ∈ T.1.1 | p.1 ∈ (𝓡∂ 2).boundary S} =
      Prod.snd '' {p ∈ T'.1.1 | p.1 ∈ (𝓡∂ 2).boundary U} := by
  obtain ⟨-, n, m, c, a, -, hp0, h0, hpu, hends, h1⟩ := h
  have hp1 := (hpu 1 ⟨one_pos, le_rfl⟩).1
  have hb : ∀ p : S × ℝ, p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p.1 ∈ (𝓡∂ 2).boundary S := fun p => TangleStack.mem_boundary_prod_real_iff
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext z
  constructor
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    rw [h0] at hp
    obtain ⟨j, t, ht, s, hs, rfl⟩ := hp0.exists_end_of_mem_boundary hp ((hb _).2 hpb)
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hmem : a 1 j (t, s) ∈ bandSystemSet (c 1) (a 1) :=
      Or.inr (mem_iUnion.2 ⟨j, (t, s), ⟨htI, hs⟩, rfl⟩)
    rw [← h1] at hmem
    obtain ⟨q, hq, e⟩ := hmem
    have hbq : (a 1 j (t, s)).1 ∈ (𝓡∂ 2).boundary S := (hp1.2.1 j t ht s hs).1.2
    rw [← e] at hbq
    refine ⟨q, ⟨hq, (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hbq⟩, ?_⟩
    rw [← (hends j t ht).2 1 h1I s hs, ← e]
  · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
    have hmem : ((q.1 : S), q.2) ∈ bandSystemSet (c 1) (a 1) := h1 ▸ mem_image_of_mem _ hq
    obtain ⟨j, t, ht, s, hs, e⟩ := hp1.exists_end_of_mem_boundary hmem
      ((hb _).2 ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hqb))
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine ⟨a 0 j (t, s), ⟨?_, (hb _).1 ((hp0.1.2.2.2.2.1 j (t, s) ⟨htI, hs⟩).2 ht)⟩, ?_⟩
    · rw [h0]
      exact Or.inr (mem_iUnion.2 ⟨j, (t, s), ⟨htI, hs⟩, rfl⟩)
    · rw [← (hends j t ht).2 1 h1I s hs, e]

/-- The empty tangle is a shifted lift of the empty tangle, for either sense. -/
theorem isShiftedLift_empty (o : Manifold.Orientation (𝓡∂ 2) S) :
    IsShiftedLift o (StatedTangle.empty (𝓡∂ 2) ((U : Set S)ᶜ) Unit)
      (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary U) ℤˣ) := by
  refine ⟨rfl, 0, 0, fun _ i => i.elim0, fun _ j => j.elim0,
    ⟨fun i => i.elim0, fun j => j.elim0⟩, TangleStack.isTangleParam_empty, ?_,
    fun u _ => ⟨TangleStack.isTangleParam_empty, ?_⟩, fun j => j.elim0, ?_⟩
  · exact ((bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩).symm
  · intro p hp
    rw [(bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩] at hp
    exact hp.elim
  · rw [(bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩]
    exact image_empty _

/-- The tangle of a simple diagram is empty exactly when the diagram has no curve. -/
theorem bands_eq_empty_iff {M : Set S} {T : MarkedTangle (𝓡∂ 2) M} {n : ℕ}
    {loop : Fin n → Bool} {x : Fin n → ℝ → S}
    (h : IsSimpleDiagramTangle T loop x) : T.1.1 = ∅ ↔ n = 0 := by
  obtain ⟨-, η, r, -, -, hT⟩ := h
  rw [hT]
  refine ⟨fun he => by_contra fun hn => ?_, fun hn => by subst hn; simp⟩
  have : verticalBand (x ⟨0, Nat.pos_of_ne_zero hn⟩) (η ⟨0, Nat.pos_of_ne_zero hn⟩) r
      (0, 0) ∈ (∅ : Set (S × ℝ)) := he ▸ mem_iUnion.2 ⟨_, (0, 0),
        ⟨by simp only [HomotopicMulticurves.MarkedCurve.domain]; split_ifs <;> simp, by norm_num⟩,
        rfl⟩
  exact this

/-- An ordered version of the class of no curves is empty. -/
theorem eq_empty_of_isClassLift_zero {M : Set S} {T : MarkedTangle (𝓡∂ 2) M}
    {h₀ : IsSimpleMulticurve (0 : Multiset (HomotopicMulticurves.MarkedCurve (𝓡∂ 2) S M))}
    (h : IsClassLift T (Skein.SimpleMulticurveClass.mk 0 h₀)) : T.1.1 = ∅ := by
  obtain ⟨n, D, hs, hT, hc⟩ := h
  refine (bands_eq_empty_iff hT).2 ?_
  have := congrArg Multiset.card ((SimpleMulticurveClassSanity.mk_eq_mk_zero_iff hs).1 hc)
  simpa using this

end General

section Existence

open HomotopicMulticurves CurveStack

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}

/-- Homotopic simple multicurves in general position carry isotopic tangles. -/
theorem exists_isSimpleDiagramTangle [CompactSpace S] {n : ℕ}
    {D D' : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}
    (hD : IsDiagramCurves D) (hD' : IsDiagramCurves D') (h : ∀ i, (D i).Homotopic (D' i))
    (o : Manifold.Orientation (𝓡∂ 2) S) (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) :
    ∃ T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ,
      IsSimpleDiagramTangle T (fun i => (D i).loop) (fun i => (D i).toFun) ∧
      IsSimpleDiagramTangle T' (fun i => (D' i).loop) (fun i => (D' i).toFun) ∧
      (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) (U : Set S)ᶜ Unit) = Quot.mk _ T' := by
  obtain ⟨T, T', η, η', r, hr, hη, hT, hT', e⟩ := hD.exists_isotopic hD' h o hfin hb
  exact ⟨T, T',
    ⟨⟨D, fun _ => ⟨rfl, rfl⟩, hD.simple, hD.transverse⟩, η, r, hr,
      fun i => ⟨(hη i).1.1.contDiffOn, (hη i).1.2⟩, hT⟩,
    ⟨⟨D', fun _ => ⟨rfl, rfl⟩, hD'.simple, hD'.transverse⟩, η', r, hr,
      fun i => ⟨(hη i).2.1.contDiffOn, (hη i).2.2⟩, hT'⟩, e⟩

/-- **Every class has an ordered version**, on a compact surface with finitely many marked points,
all on the boundary. -/
theorem exists_isClassLift [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (x : SimpleMulticurveClass (𝓡∂ 2) (U : Set S)ᶜ) :
    ∃ T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ, IsClassLift T x := by
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ),
      X = Finset.univ.val.map c := by
    induction X using Quotient.inductionOn with
    | h L => exact ⟨_, L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨c', hc', hcc'⟩ := exists_isDiagramCurves_homotopic hfin hb hX
  obtain ⟨T, -, hT, -⟩ := exists_isSimpleDiagramTangle hc' hc'
    (fun i => HomotopicMulticurvesSanity.homotopic_refl (c' i)) o hfin hb
  exact ⟨T, n, c', hc'.simple, hT, Quot.sound
    (homotopicMulticurves_symm (homotopicMulticurves_of_equiv c c' (Equiv.refl _) hcc'))⟩

omit [T2Space S] in
/-- The curves of a tangle over a simple diagram of loops run in the interior of the surface. -/
theorem isDiagramCurves_of_loops {T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ} {n : ℕ}
    {D : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ} (hl : ∀ i, (D i).loop = true)
    (h : IsSimpleDiagramTangle T (fun i => (D i).loop) fun i => (D i).toFun) :
    IsDiagramCurves D := by
  obtain ⟨⟨c, hc, hs, ht⟩, η, r, -, -, hT⟩ := h
  obtain rfl : c = D := funext fun i => Subtype.ext (Prod.ext (hc i).1 (hc i).2)
  refine ⟨hs, ht, fun i t _ =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbd => ?_⟩
  obtain ⟨n', m, c', a, σ, hpar, hB, -⟩ := T.2
  have hmem : verticalBand (c i).toFun (η i) r (t, 0) ∈ T.1.1 :=
    hT ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨by simp [MarkedCurve.domain, hl], by norm_num⟩⟩
  rw [hB] at hmem
  obtain ⟨k, t', ht', s, hs, e⟩ :=
    hpar.exists_end_of_mem_boundary hmem (TangleStack.mem_boundary_prod_real_iff.2 hbd)
  refine (c i).2.2.2.2.2.2 t (Or.inl (hl i)) ?_
  have h1 := (hpar.2.1 k t' ht' s hs).1
  rwa [congrArg Prod.fst e] at h1

/-- Two tangles over the same simple diagram of loops are isotopic. -/
theorem isotopicB_of_loops {T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ} {n : ℕ}
    {D : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ} (hl : ∀ i, (D i).loop = true)
    (h : IsSimpleDiagramTangle T (fun i => (D i).loop) fun i => (D i).toFun)
    (h' : IsSimpleDiagramTangle T' (fun i => (D i).loop) fun i => (D i).toFun) :
    T.IsotopicB T' := by
  have hD := isDiagramCurves_of_loops hl h
  obtain ⟨-, η, r, hr, hη, hT⟩ := h
  obtain ⟨-, η', r', hr', hη', hT'⟩ := h'
  have hdom : ∀ i, MarkedCurve.domain (D i).loop = univ := fun i => by rw [hl]; rfl
  simp only [hdom, contDiffOn_univ] at hη hη' hT hT'
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D i).toFun := fun i => by
    have h : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (D i).toFun (MarkedCurve.domain (D i).loop) :=
      (D i).2.2.2.1
    rwa [hdom, contMDiffOn_univ] at h
  have himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D i).toFun t ≠ 0 := fun i t => by
    have h : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (D i).toFun (MarkedCurve.domain (D i).loop) t ≠ 0 :=
      (D i).2.2.2.2.1 t (by
        show t ∈ MarkedCurve.domain (D i).loop
        rw [hdom]
        exact mem_univ t)
    rwa [hdom, mfderivWithin_univ] at h
  refine StatedTangle.isotopicB_of_heights hr hr' hsm (fun i => (D i).2.1 (hl i)) himm
    (fun i t => hD.interior i t (Or.inl (hl i)))
    (fun i s j t e => Or.inl (hD.eq_and_period (Or.inl (hl i)) (Or.inl (hl j)) e))
    (fun i => (hη i).1) (fun i => (hη i).2 (hl i)) (fun i => (hη' i).1)
    (fun i => (hη' i).2 (hl i))
    (hT.trans (CrossingCurves.bandSet_verticalBand_eq_iUnion _ _ _).symm)
    (hT'.trans (CrossingCurves.bandSet_verticalBand_eq_iUnion _ _ _).symm)
    fun i s j t e hlt => ?_
  obtain ⟨rfl, k, rfl⟩ := hD.eq_and_period (Or.inl (hl i)) (Or.inl (hl j)) e
  have := ((hη i).2 (hl i)).int_mul k s
  rw [mul_one] at this
  exact absurd hlt (by rw [this]; exact lt_irrefl _)

/-- **Without arcs there is nothing to order**: all ordered versions of the class of a simple
multicurve of loops are isotopic.  Their common class in the skein algebra is the element of the
multicurve, which then has no simultaneous ends. -/
theorem class_eq_of_isClassLift_loops [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {X : Multiset (MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ)} {hX : IsSimpleMulticurve X}
    (hl : ∀ c ∈ X, c.loop = true) {T T' : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    (h : IsClassLift T (SimpleMulticurveClass.mk X hX))
    (h' : IsClassLift T' (SimpleMulticurveClass.mk X hX)) :
    (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) (U : Set S)ᶜ Unit) = Quot.mk _ T' := by
  classical
  obtain ⟨n, D, hs, hT, hx⟩ := h
  obtain ⟨n', D', hs', hT', hx'⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv_homotopic (homotopicMulticurves_of_mk_eq (hx.trans hx'.symm))
  obtain rfl : n = n' := by simpa using Fintype.card_congr e
  have hD : ∀ i, (D i).loop = true := fun i => by
    obtain ⟨f, hf⟩ := homotopicMulticurves_of_mk_eq hx
    obtain ⟨a, ha⟩ := exists_equiv_toType D
    have h1 := (exists_isCurveFamily (hf (a i))).1
    rw [ha] at h1
    exact h1.symm.trans (hl _ Multiset.coe_mem)
  have hD' : ∀ i, (D' (e i)).loop = true := fun i => (exists_isCurveFamily (he i)).1.trans (hD i)
  have hT₁ : IsSimpleDiagramTangle T' (fun i => (D' (e i)).loop) fun i => (D' (e i)).toFun := by
    obtain ⟨⟨c, hc, -, ht⟩, η, r, hr, hη, hset⟩ := hT'
    obtain rfl : c = D' := funext fun i => Subtype.ext (Prod.ext (hc i).1 (hc i).2)
    have hmap : Finset.univ.val.map (fun i => c (e i)) = Finset.univ.val.map c :=
      (Multiset.map_map c e _).symm.trans (congrArg _ (Multiset.map_univ_val_equiv e))
    exact ⟨⟨fun i => c (e i), fun i => ⟨rfl, rfl⟩, by rwa [hmap], fun i => ht (e i)⟩,
      fun i => η (e i), r, hr, fun i => hη (e i), hset.trans (e.surjective.iUnion_comp _).symm⟩
  obtain ⟨T₀, T₁, h₀, h₁, e₁⟩ := exists_isSimpleDiagramTangle (isDiagramCurves_of_loops hD hT)
    (isDiagramCurves_of_loops hD' hT₁) he o hfin hb
  exact (Quot.sound (isotopicB_of_loops hD hT h₀)).trans
    (e₁.trans (Quot.sound (isotopicB_of_loops hD' h₁ hT₁)))

end Existence

/-- The slid U-turn, stated `+`, is a shifted lift of the U-turn. -/
theorem isShiftedLift_uTurn :
    IsShiftedLift halfPlaneOrientation tangle (UTurnSlide.raised 0) := by
  refine ⟨UTurnSlide.isPlusStated_raised 0, 0, 1, UTurnSlide.loops, UTurnSlide.family 0,
    UTurnSlide.isSmoothBandDeformation_family 0, UTurnSlide.isTangleParam_zero 0,
    UTurnSlide.tangle_bands 0, fun u hu => UTurnSlide.isTangleParam_pos 0 hu.1,
    fun j t ht => ⟨?_, fun u _ s _ => by simp [UTurnSlide.family, verticalBand]⟩,
    UTurnSlide.image_raised 0⟩
  obtain ⟨x, hx, hx0, he, hev⟩ := UTurnSlide.eventually_end_below 0 j ht
  exact ⟨id, ⟨contMDiff_id, fun y => Manifold.Orientation.preservesAt_id _ y, injOn_id _,
    fun y => Manifold.mem_boundary_euclideanHalfSpace_iff y⟩, x, hx, hx0, he, hev⟩

/-- With the states `-` it is none. -/
theorem not_isShiftedLift_minus (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsShiftedLift o tangle (lifted (-1)) := fun h =>
  not_isPlusStated_lifted h.1

/-- The empty tangle is no shifted lift of the U-turn. -/
theorem not_isShiftedLift_empty (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsShiftedLift o tangle
      (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary MarkedHalfPlane.opens) ℤˣ) := fun h => by
  have := (bands_eq_empty_iff isSimpleDiagramTangle_tangle).1
    ((eq_empty_iff_of_isShiftedLift h).2 rfl)
  exact one_ne_zero this

/-- Slid and raised by ten, it is none: the ends have changed their heights. -/
theorem not_isShiftedLift_raised (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsShiftedLift o tangle (UTurnSlide.raised 10) := fun h => by
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : (10 : ℝ) ∈ Prod.snd '' {p ∈ (UTurnSlide.raised 10).1.1 |
      p.1 ∈ (𝓡∂ 2).boundary MarkedHalfPlane.opens} := by
    refine ⟨(shift 0, 10), ⟨?_, (shift_mem_boundary_iff hI).2 (Or.inl rfl)⟩, rfl⟩
    rw [UTurnSlide.raised, arcTangle_bands]
    exact ⟨(0, 0), ⟨hI, by norm_num⟩, by simp [verticalBand]⟩
  rw [← heights_eq_of_isShiftedLift h] at hmem
  obtain ⟨p, ⟨hp, hpb⟩, he⟩ := hmem
  rw [tangle, uTurnOpens, arcTangle_bands] at hp
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hp
  simp only [verticalBand] at he
  linarith [ht.2, hs.2]

/-- An oriented chart at the boundary for the reversed orientation runs up the boundary line. -/
theorem strictAnti_of_isOrientedHalfDisc_neg {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc (-halfPlaneOrientation) ψ) :
    StrictAnti fun u => (ψ (HalfPlaneBoundary.bpt u)).1 1 := by
  choose D hD hder hD1 hD0 using BoundaryDirection.exists_mfderiv_boundary hψ
  refine strictAnti_of_hasDerivAt_neg (f' := fun u => D u (EuclideanSpace.single 1 1) 1)
    (fun u => ?_) fun u => ?_
  · have h := (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (hder u)
    simp only [extChartAt_model_space_eq_id, Function.comp_def] at h
    exact h
  · specialize hD u
    specialize hD1 u
    specialize hD0 u
    obtain ⟨A, hA, hAo⟩ := hψ.2.1 (HalfPlaneBoundary.bpt u)
    let B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    let σ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      halfPlaneOrientation.toFun (HalfPlaneBoundary.bpt u)
    have hB : (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (D u : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ext fun v => (hA v).trans (congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD)
    have e : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr B.finrank_eq)
        (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B σ) = -σ :=
      hAo
    simp only [finCongr_refl, _root_.Orientation.reindex_refl] at e
    have hdet := (_root_.Orientation.map_eq_neg_iff_det_neg σ B (Fintype.card_fin _)).1 e
    rw [hB, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at hdet
    simp [LinearMap.toMatrix_apply, hD1] at hdet
    nlinarith [hdet, hD0]

/-- For the reversed orientation the U-turn slid down the boundary line is no shifted lift. -/
theorem not_isShiftedLift_neg :
    ¬ IsShiftedLift (-halfPlaneOrientation) tangle (UTurnSlide.raised 0) := by
  rintro ⟨-, n, m, c, a, hsm, hp0, h0, hpu, hends, h1⟩
  have hb : ∀ p : EuclideanHalfSpace 2 × ℝ,
      p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
        p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun p =>
    TangleStack.mem_boundary_prod_real_iff
  -- the end at the upper marked point
  have hq : verticalBand (arch id) (fun t => 0 + (2 - 0) * t) (1 / 2) ((1 : ℝ), (0 : ℝ)) ∈
      bandSystemSet (c 0) (a 0) := by
    rw [← h0, tangle, uTurnOpens, arcTangle_bands]
    exact mem_image_of_mem _ ⟨by simp, by norm_num⟩
  obtain ⟨j, t, ht, s, hs, he⟩ := hp0.exists_end_of_mem_boundary hq
    ((hb _).2 ((arch_mem_boundary_iff id (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)))
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  set w : ℝ → ℝ := fun u => (a u j (t, 0)).1.1 1 with hw
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hw0 : w 0 = 1 := by
    simp only [hw]
    rw [← (hp0.2.1 j t ht s hs).2, he]
    change (arch id 1).1 1 = 1
    exact arch_val_one id 1
  -- it never comes to a marked point again
  have hne : ∀ u ∈ Ioc (0 : ℝ) 1, w u ≠ 1 ∧ (a u j (t, 0)).1.1 0 = 0 := fun u hu => by
    obtain ⟨⟨hU, hB⟩, -⟩ := (hpu u hu).1.2.1 j t ht 0 hI0
    have hB0 := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hB
    exact ⟨fun h => (mem_opens_iff _).1 hU ⟨hB0, Or.inr h⟩, hB0⟩
  have hcont : ContinuousOn w (Icc 0 1) := by
    have h := (hsm.2 j).continuousOn
    exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).comp_continuousOn
      (h.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u _ => ⟨mem_univ u, htI, hI0⟩)
  -- it sets out upwards
  obtain ⟨⟨ψ, hψ, x, -, hx0, hxw, hev⟩, -⟩ := hends j t ht
  obtain ⟨u, ⟨y, -, hy0, hlt, hyw⟩, hu⟩ :=
    (hev.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hup : w 0 < w u := by
    have h := strictAnti_of_isOrientedHalfDisc_neg hψ hlt
    simp only [← HalfPlaneBoundary.eq_bpt hx0, ← HalfPlaneBoundary.eq_bpt hy0, hxw, hyw] at h
    exact h
  have hend : 1 < w 1 := by
    by_contra hle
    obtain ⟨v, hv, hv1⟩ := intermediate_value_Icc' hu.2
      (hcont.mono (Icc_subset_Icc hu.1.le le_rfl))
      (show (1 : ℝ) ∈ Icc (w 1) (w u) from ⟨not_lt.1 hle, by linarith⟩)
    exact (hne v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩).1 hv1
  -- but the slid U-turn ends below
  have hmem : a 1 j (t, 0) ∈ bandSystemSet (c 1) (a 1) :=
    Or.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨htI, hI0⟩, rfl⟩)
  rw [← h1, UTurnSlide.raised, arcTangle_bands] at hmem
  obtain ⟨-, ⟨⟨t', s'⟩, ⟨ht', -⟩, rfl⟩, e⟩ := hmem
  have h2 : w 1 = (slid t').1 1 := by simp only [hw, ← e]; rfl
  rw [slid_eq ht', arch_val_one] at h2
  linarith [ht'.2]

/-- The U-turn is an ordered version of its class. -/
theorem isClassLift_uTurn :
    IsClassLift tangle (Skein.SimpleMulticurveClass.mk _ isSimpleMulticurve_core) :=
  ⟨1, fun _ => core, isSimpleMulticurve_core, isSimpleDiagramTangle_tangle, rfl⟩

/-- The U-turn is no ordered version of the empty class. -/
theorem not_isClassLift_uTurn_zero
    (h₀ : IsSimpleMulticurve (0 : Multiset (HomotopicMulticurves.MarkedCurve (𝓡∂ 2)
      (EuclideanHalfSpace 2) ((MarkedHalfPlane.opens : Set (EuclideanHalfSpace 2))ᶜ)))) :
    ¬ IsClassLift tangle (Skein.SimpleMulticurveClass.mk 0 h₀) := fun h =>
  one_ne_zero ((bands_eq_empty_iff isSimpleDiagramTangle_tangle).1 (eq_empty_of_isClassLift_zero h))

/-- The empty tangle is an ordered version of the empty class only: it is none of the class of
the U-turn. -/
theorem not_isClassLift_empty :
    ¬ IsClassLift (StatedTangle.empty (𝓡∂ 2)
        ((MarkedHalfPlane.opens : Set (EuclideanHalfSpace 2))ᶜ) Unit)
      (Skein.SimpleMulticurveClass.mk _ isSimpleMulticurve_core) := by
  rintro ⟨n, D, hs, hT, hc⟩
  have h1 := SimpleMulticurveClassSanity.card_eq_of_mk_eq hs isSimpleMulticurve_core hc
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h1
  exact one_ne_zero (h1.symm.trans ((bands_eq_empty_iff hT).1 rfl))

end

end Export.ShiftedLiftSanity
