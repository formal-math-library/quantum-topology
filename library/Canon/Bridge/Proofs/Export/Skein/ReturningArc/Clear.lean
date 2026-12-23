/-
An arc apart from the rest over a half-plane kills the class, whatever the heights of its ends.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.PlusMonogon
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.StraightEnds
import Canon.Lemmas.Skein.MullerShift.Preimage
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.Wall.EndHeight

/-!
# Clearing the heights between the ends of an arc

In the normal form `Export.IsPrepared` the ends that stand between the two ends of the band `i`
are exchanged with the higher of these, the highest first.  When none is left the band is
compressed into the window of heights of its ends and inserted from its half-plane, where a
plus-stated arc is zero.

## Main statements

* `Export.mk_eq_zero_of_alone`: a band alone in its half-plane and window of heights.
* `Export.mk_eq_zero_of_isPrepared`: the vanishing in normal form.
-/

noncomputable section

open Set Function Filter Topology
open Skein (halfPlanePt)
open scoped Manifold ContDiff

namespace Export

/-- An increasing smooth map of the line that fixes `[lo, hi]` and has its values within `d` of
this interval. -/
theorem exists_compressHeights {lo hi d : ℝ} (hlt : lo < hi) (hd : 0 < d) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < deriv G t) ∧ (∀ t ∈ Icc lo hi, G t = t) ∧
      ∀ t, G t ∈ Icc (lo - d) (hi + d) := by
  set w := (hi - lo) / 6 with hw
  have hw0 : 0 < w := by positivity [sub_pos.2 hlt]
  have hε : 0 < d / w := div_pos hd hw0
  refine ⟨Skein.scaledCompress ((lo + hi) / 2) w (d / w), Skein.contDiff_scaledCompress _ _ _,
    Skein.deriv_scaledCompress_pos hw0 hε, fun t ht => ?_, fun t => ?_⟩
  · refine Skein.scaledCompress_of_abs_le hw0 hε (abs_le.2 ⟨?_, ?_⟩) <;> linarith [ht.1, ht.2]
  · have := abs_lt.1 (Skein.abs_scaledCompress_sub_lt (m := (lo + hi) / 2) hw0 hε t)
    rw [add_mul, div_mul_cancel₀ _ hw0.ne'] at this
    constructor <;> linarith [this.1, this.2]

variable {F : Type*} {n k : ℕ} {L : Type*}

/-- The points and the ends of a system of bands, one band taken out. -/
theorem bandSystemSet_succAbove (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin (k + 1) → ℝ × ℝ → F × ℝ) (i : Fin (k + 1)) (τ : Fin (k + 1) → Bool → L) :
    Skein.bandSystemSet c a =
      a i '' Skein.bandRect ∪ Skein.bandSystemSet c (fun l => a (i.succAbove l)) ∧
    ∀ l, Skein.bandEnds a τ l =
      Skein.bandEnds (fun _ : Fin 1 => a i) (fun _ => τ i) l ∪
        Skein.bandEnds (fun j => a (i.succAbove j)) (fun j => τ (i.succAbove j)) l := by
  constructor
  · ext y
    constructor
    · rintro (hy | hy)
      · exact .inr (.inl hy)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        rcases eq_or_ne j i with rfl | hji
        · exact .inl hj
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
          exact .inr (.inr (mem_iUnion.2 ⟨l, hj⟩))
    · rintro (hy | hy | hy)
      · exact .inr (mem_iUnion.2 ⟨i, hy⟩)
      · exact .inl hy
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
        exact .inr (mem_iUnion.2 ⟨i.succAbove l, hl⟩)
  · intro l
    ext y
    constructor
    · rintro ⟨j, s, hs, hy⟩
      rcases eq_or_ne j i with rfl | hji
      · exact .inl ⟨0, s, hs, hy⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
        exact .inr ⟨j', s, hs, hy⟩
    · rintro (⟨_, s, hs, hy⟩ | ⟨j, s, hs, hy⟩)
      · exact ⟨i, s, hs, hy⟩
      · exact ⟨i.succAbove j, s, hs, hy⟩

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}

/-- An embedded oriented half-plane is a marked embedding of the half-plane. -/
theorem isMarkedEmbedding_halfPlane (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f) :
    Skein.IsMarkedEmbedding Skein.halfPlaneOrientation o
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ((𝓡∂ 2).boundary F) f := by
  have hd := isOrientedHalfDisc_of_isPositiveHalfPlaneChart hf
  have hb : ∀ p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), f p ∈ (𝓡∂ 2).boundary F := fun p hp =>
    (hd.2.2.2 p).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff p).1 hp)
  have hconn : IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
    rw [show (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range Skein.HalfPlaneBoundary.bpt from
      Set.ext fun p => ⟨fun hp => ⟨_, (Skein.HalfPlaneBoundary.eq_bpt
        ((Manifold.mem_boundary_euclideanHalfSpace_iff p).1 hp)).symm⟩, by
          rintro ⟨s, rfl⟩
          exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2
            (Skein.HalfPlaneBoundary.bpt_val_zero s)⟩]
    exact isPreconnected_range Skein.BoundaryDirection.continuous_bpt
  exact ⟨hd.1, hf.1.injective, hd.2.1, hb, hb, fun p hp q hq _ => by
    rw [hconn.connectedComponentIn hp, hconn.connectedComponentIn hq]⟩

variable [T2Space F] {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin (k + 1) → ℝ × ℝ → F × ℝ}
  {i : Fin (k + 1)} {C₀ : Set F}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- In a tangle the other bands project outside `C₀` when all points that project into `C₀` are
points of the band `i`. -/
theorem fst_notMem_of_rest (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hrest : ∀ p ∈ Skein.bandSystemSet c a, p ∈ a i '' Skein.bandRect ∨ p.1 ∉ C₀) :
    ∀ p ∈ Skein.bandSystemSet c (fun l => a (i.succAbove l)), p.1 ∉ C₀ := by
  intro p hp
  refine (hrest p ((bandSystemSet_succAbove c a i (fun _ _ => ())).1 ▸ .inr hp)).resolve_left ?_
  rintro ⟨x, hx, rfl⟩
  rcases hp with hp | hp
  · exact Set.disjoint_left.1 h.1.2.2.2.2.2 hp (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩)
  · obtain ⟨l, y, hy, e⟩ := mem_iUnion.1 hp
    exact Fin.succAbove_ne i l (h.1.2.2.2.1 (i.succAbove l) i y hy x hx e).1

/-- **An arc alone.**  The band `i` of a plus-stated tangle lies over a half-plane chart apart
from the other bands, and the heights of its ends are in an interval which has no other end of
their boundary component near it.  Then the class is zero. -/
theorem mk_eq_zero_of_alone {R : Type*} [CommRing R] (r : Rˣ)
    (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hfC : range f ⊆ C₀)
    (harc : ∀ p ∈ Skein.bandRect, (a i p).1 ∈ range f)
    (hrest : ∀ p ∈ Skein.bandSystemSet c a, p ∈ a i '' Skein.bandRect ∨ p.1 ∉ C₀)
    {lo hi d : ℝ} (hlt : lo < hi) (hd : 0 < d)
    (hin : ∀ p ∈ Skein.bandRect, (a i p).1 ∈ (𝓡∂ 2).boundary F → (a i p).2 ∈ Icc lo hi)
    (hwin : ∀ q ∈ Skein.bandSystemSet c (fun l => a (i.succAbove l)),
      q.1 ∈ (𝓡∂ 2).boundary F → connectedComponentIn ((𝓡∂ 2).boundary F) q.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (f (halfPlanePt 0 0)) →
      q.2 ∉ Icc (lo - 2 * d) (hi + 2 * d)) :
    Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) = 0 := by
  classical
  obtain ⟨G, hG, hG', hGid, hGr⟩ := exists_compressHeights hlt hd
  obtain ⟨g, hg, hg', hgid, hgr⟩ := exists_compressHeights
    (show lo - d < hi + d by linarith) hd
  -- the band pressed into its window
  obtain ⟨χ, hχ, hχ0, hχ1, hχK, hχU⟩ := Skein.KRel.exists_contMDiff_cutoff_of_isCompact
    (I := 𝓡∂ 2) ((show IsCompact Skein.bandRect from isCompact_Icc.prod isCompact_Icc)
      |>.image_of_continuousOn (continuous_fst.comp_continuousOn (h.1.continuousOn_arc i)))
    hf.1.isOpen_range (by rintro _ ⟨p, hp, rfl⟩; exact harc p hp)
  set Φ : ℝ → F × ℝ → ℝ := fun u p => p.2 + u * χ p.1 * (G p.2 - p.2) with hΦ
  have hfix : ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F → ∀ u, Φ u p = p.2 := by
    intro p hp hpb u
    by_cases hr : p.1 ∈ range f
    · obtain ⟨x, hx, rfl⟩ := (hrest p hp).resolve_right fun hn => hn (hfC hr)
      show (a i x).2 + u * _ * (G (a i x).2 - (a i x).2) = _
      rw [hGid _ (hin x hx hpb), sub_self, mul_zero, add_zero]
    · show p.2 + u * χ p.1 * _ = _
      rw [hχU _ hr, mul_zero, zero_mul, add_zero]
  have hnew : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun j x => ((c j x).1, Φ u (c j x))) fun j x => ((a j x).1, Φ u (a j x)) := by
    intro u hu
    refine h.comp_heightChange ?_ (fun z t => ?_) fun p hp q hq hpb hqb hc e => ?_
    · exact contMDiff_snd.add ((contMDiff_const.mul (hχ.comp contMDiff_fst)).mul
        ((hG.contMDiff.comp contMDiff_snd).sub contMDiff_snd))
    · have hd' : HasDerivAt (fun s => Φ u (z, s)) (1 + u * χ z * (deriv G t - 1)) t :=
        (hasDerivAt_id' t).add ((((hG.differentiable (by simp)) t).hasDerivAt.sub
          (hasDerivAt_id' t)).const_mul (u * χ z))
      rw [hd'.deriv]
      have h0 : 0 ≤ u * χ z := mul_nonneg hu.1 (hχ0 z)
      have h1 : u * χ z ≤ 1 := mul_le_one₀ hu.2 (hχ0 z) (hχ1 z)
      rcases h0.eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith [mul_pos e (hG' t)]
    · rw [hfix p hp hpb, hfix q hq hqb] at e
      exact h.2.2.2 p hp q hq (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb)
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hqb) hc e
  set c₁ : Fin n → ℝ × ℝ → F × ℝ := fun j x => ((c j x).1, Φ 1 (c j x))
  set a₁ : Fin (k + 1) → ℝ × ℝ → F × ℝ := fun j x => ((a j x).1, Φ 1 (a j x))
  have h₁ : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c₁ a₁ := hnew 1 (by simp)
  have hiso : (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).IsotopicB
      (Skein.StatedTangle.ofParam h₁ fun _ _ => (1 : ℤˣ)) := by
    have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
      contDiff_fst.contMDiff
    refine ⟨n, k + 1, fun u j x => ((c j x).1, Φ u (c j x)),
      fun u j x => ((a j x).1, Φ u (a j x)), fun _ _ => 1, ⟨fun j => ?_, fun j => ?_⟩, hnew, ?_, ?_⟩
    · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          fun p : ℝ × ℝ × ℝ => c j p.2 := (h.1.1.1 j).comp contDiff_snd.contMDiff
      exact (contMDiff_fst.comp hc).prodMk ((contMDiff_snd.comp hc).add
        ((hu.mul (hχ.comp (contMDiff_fst.comp hc))).mul
          ((hG.contMDiff.comp (contMDiff_snd.comp hc)).sub (contMDiff_snd.comp hc))))
    · have ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ × ℝ => a j p.2) (univ ×ˢ Skein.bandRect) :=
        (h.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
      exact (contMDiff_fst.comp_contMDiffOn ha).prodMk ((contMDiff_snd.comp_contMDiffOn ha).add
        ((hu.contMDiffOn.mul (hχ.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn ha))).mul
          ((hG.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn ha)).sub
            (contMDiff_snd.comp_contMDiffOn ha))))
    · simp [hΦ]
    · rfl
  rw [Skein.StatedSkein.mk_eq_of_isotopic hiso]
  set P := a₁ i
  have hP : ∀ p ∈ Skein.bandRect, (P p).1 ∈ range f ∧ (P p).2 ∈ Icc (lo - d) (hi + d) := by
    intro p hp
    refine ⟨harc p hp, ?_⟩
    show (a i p).2 + 1 * χ (a i p).1 * (G (a i p).2 - (a i p).2) ∈ _
    rw [show χ (a i p).1 = 1 from hχK _ ⟨p, hp, rfl⟩, one_mul, one_mul, add_sub_cancel]
    exact hGr _
  -- the other bands have not moved
  obtain ⟨U, hU⟩ : ∃ U : Skein.StatedSurfaceTangle (𝓡∂ 2) F,
      U.1 = (Skein.bandSystemSet c₁ (fun l => a₁ (i.succAbove l)),
        Skein.bandEnds (fun l => a₁ (i.succAbove l)) fun _ _ => (1 : ℤˣ)) :=
    ⟨Skein.StatedTangle.ofParam (h₁.reindex (e := id) injective_id Fin.succAbove_right_injective)
      _, rfl⟩
  have hUO : ∀ q ∈ U.1.1, q.1 ∉ C₀ ∧ q ∈ Skein.bandSystemSet c (fun l => a (i.succAbove l)) := by
    intro q hq
    rw [congrArg Prod.fst hU] at hq
    have hq' : q ∈ (fun p : F × ℝ => (p.1, Φ 1 p)) ''
        Skein.bandSystemSet c (fun l => a (i.succAbove l)) :=
      (Skein.TangleStack.bandSystemSet_comp (fun p : F × ℝ => (p.1, Φ 1 p)) c
        fun l => a (i.succAbove l)).subset hq
    obtain ⟨p, hp, rfl⟩ := hq'
    have hpC := fst_notMem_of_rest h hrest p hp
    refine ⟨hpC, ?_⟩
    show (p.1, p.2 + 1 * χ p.1 * _) ∈ _
    rw [hχU _ fun hr => hpC (hfC hr), mul_zero, zero_mul, add_zero]
    exact hp
  -- the band comes from the half-plane
  have hfd := isMarkedEmbedding_halfPlane hf
  have hP1 : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun j : Fin 0 => j.elim0)
      fun _ : Fin 1 => P := by
    have := h₁.reindex (e := fun j : Fin 0 => j.elim0) (fun j => j.elim0)
      (e' := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _
    convert this using 1
  obtain ⟨b, hb, hbP⟩ := Skein.IsTangleParam.exists_preimage_of_range (j := f) hf.2.1
    (inv := invFun f) (fun z ⟨p, hp⟩ => hp ▸ (hf.contMDiffAt_invFun p).contMDiffWithinAt)
    (leftInverse_invFun hf.1.injective)
    (fun p => ((isOrientedHalfDisc_of_isPositiveHalfPlaneChart hf).2.2.2 p).trans
      (Manifold.mem_boundary_euclideanHalfSpace_iff p).symm) hP1 fun _ p hp => (hP p hp).1
  set A := Skein.StatedTangle.ofParam hb fun _ _ => (1 : ℤˣ)
  have hroom : Skein.IsInsertionRoom (𝓡∂ 2) (𝓡∂ 2) f g U.1.1 := by
    refine ⟨Set.disjoint_left.2 ?_, fun q hq hqb p hp hpe t t' ⟨ht, ht'⟩ => ?_⟩
    · rintro _ ⟨p, rfl⟩ hq
      exact (hUO _ hq).1 (hfC (mem_range_self p.1))
    · have h1 := (hgr t).1
      have h2 := (hgr t').2
      refine hwin q (hUO q hq).2 hqb ?_ ⟨by linarith, by linarith⟩
      rw [← hpe, Skein.HalfPlaneBoundary.eq_bpt
        ((Manifold.mem_boundary_euclideanHalfSpace_iff p).1 hp)]
      rw [Skein.eq_halfPlanePt_zero (Skein.HalfPlaneBoundary.bpt_val_zero (p.1 1))
        (Skein.HalfPlaneBoundary.bpt_val_one (p.1 1)), connectedComponentIn_halfPlanePt hf _ 0]
  obtain ⟨T, hT⟩ := Skein.StatedSkein.exists_linearMap_insert R r hfd hg hg' U hroom
  have key : (Skein.StatedTangle.ofParam h₁ fun _ _ => (1 : ℤˣ)) =
      Skein.StatedTangle.insert hfd hg hg' U hroom A := by
    have hmap : ∀ p ∈ Skein.bandRect, Prod.map f g (b 0 p) = P p := fun p hp => by
      have e := hbP 0 p hp
      have e2 : (b 0 p).2 = (P p).2 := congrArg Prod.snd e
      have e1 : f (b 0 p).1 = (P p).1 := congrArg Prod.fst e
      exact Prod.ext e1 ((congrArg g e2).trans (hgid _ (hP p hp).2))
    obtain ⟨hB, hE⟩ := bandSystemSet_succAbove c₁ a₁ i fun _ _ => (1 : ℤˣ)
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [Skein.StatedTangle.insert_fst, Skein.StatedTangle.ofParam_val, congrArg Prod.fst hU]
      refine hB.trans ?_
      congr 1
      show _ = Prod.map f g '' Skein.bandSystemSet (fun j : Fin 0 => j.elim0) b
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨b 0 p, .inr (mem_iUnion.2 ⟨0, mem_image_of_mem _ hp⟩), hmap p hp⟩
      · rintro ⟨z, hz | hz, rfl⟩
        · obtain ⟨j, -⟩ := hz
          exact j.elim0
        · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hz
          rw [Subsingleton.elim j 0]
          exact ⟨p, hp, (hmap p hp).symm⟩
    · rw [Skein.StatedTangle.insert_snd, Skein.StatedTangle.ofParam_val, congrArg Prod.snd hU]
      refine (hE l).trans ?_
      congr 1
      show _ = Prod.map f g '' Skein.bandEnds b (fun _ _ => (1 : ℤˣ)) l
      ext y
      constructor
      · rintro ⟨_, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
        · exact ⟨b 0 (0, s), ⟨0, s, hs, .inl ⟨e, rfl⟩⟩, hmap _ ⟨by simp, hs⟩⟩
        · exact ⟨b 0 (1, s), ⟨0, s, hs, .inr ⟨e, rfl⟩⟩, hmap _ ⟨by simp, hs⟩⟩
      · rintro ⟨_, ⟨j, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩, rfl⟩ <;> rw [Subsingleton.elim j 0]
        · exact ⟨0, s, hs, .inl ⟨e, (hmap _ ⟨by simp, hs⟩).symm⟩⟩
        · exact ⟨0, s, hs, .inr ⟨e, (hmap _ ⟨by simp, hs⟩).symm⟩⟩
  rw [key, ← hT A, mk_halfPlane_eq_zero R r A hb rfl, map_zero]

/-- A smooth function that is one near a point and zero near the complement of a neighbourhood
of it. -/
theorem exists_localBump {x : F} {U : Set F} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (χ : F → ℝ) (A Z : Set F), ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ ∧ IsOpen A ∧ x ∈ A ∧
      (∀ z ∈ A, χ z = 1) ∧ IsOpen Z ∧ Uᶜ ⊆ Z ∧ ∀ z ∈ Z, χ z = 0 := by
  obtain ⟨χ, hχ, -, -, h1, h0⟩ := Skein.KRel.exists_contMDiff_cutoff_of_isCompact (I := 𝓡∂ 2)
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.2 hx)
  refine ⟨fun z => Real.smoothTransition (4 * χ z - 2), {z | 3 / 4 < χ z}, {z | χ z < 1 / 2},
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contMDiff_const.mul hχ).sub contMDiff_const),
    isOpen_lt continuous_const hχ.continuous, by simp [h1 x rfl]; norm_num,
    fun z (hz : 3 / 4 < χ z) => Real.smoothTransition.one_of_one_le (by linarith),
    isOpen_lt hχ.continuous continuous_const, fun z hz => by simp [h0 z hz],
    fun z (hz : χ z < 1 / 2) => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

variable {ψ : EuclideanHalfSpace 2 → F} {V : Set F} {ρ : ℝ} {E : Finset (Fin (k + 1) × Bool)}
  {Y H : Fin (k + 1) × Bool → ℝ}

/-- **One exchange in normal form.**  Two ends with no other end between their heights change
their heights with each other. -/
theorem mk_eq_zero_of_swap {R : Type*} [CommRing R] (r : Rˣ)
    (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) (hρ : 0 < ρ)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hp : IsPrepared ψ V C₀ i ρ E Y H c a) {u e : Fin (k + 1) × Bool} (huE : u ∈ E) (heE : e ∈ E)
    (hlt : H e < H u) (hnone : ∀ q ∈ E, H e < H q → H q < H u → False)
    (hzero : ∀ (c' : Fin n → ℝ × ℝ → F × ℝ) (a' : Fin (k + 1) → ℝ × ℝ → F × ℝ)
      (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a'),
      IsPrepared ψ V C₀ i ρ E Y (fun q => H (Equiv.swap u e q)) c' a' →
      Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ)) = 0) :
    Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) = 0 := by
  classical
  have hue : u ≠ e := fun e' => hlt.ne' (congrArg H e')
  have hY : ∀ {x x' y y' : ℝ}, ψ (halfPlanePt x y) = ψ (halfPlanePt x' y') → y = y' := fun e' => by
    simpa [Skein.halfPlanePt_val_one] using congrArg (fun p => p.1 1) (hψ.1.injective e')
  have hmemB : ∀ q ∈ E, (ψ (halfPlanePt 0 (Y q)), H q) ∈ Skein.bandSystemSet c a := fun q hq =>
    hp.endPoint q hq ▸ .inr (mem_iUnion.2 ⟨q.1, mem_image_of_mem _
      ⟨by cases q.2 <;> simp [Skein.endParam], by simp⟩⟩)
  have hline : ∀ q ∈ E, ∀ p ∈ Skein.bandSystemSet c a, p.1 = ψ (halfPlanePt 0 (Y q)) →
      |p.2 - H q| ≤ ρ := fun q hq p hp' e' => by
    obtain ⟨N', hN⟩ := hp.straight q hq
    obtain ⟨-, -, -, ht⟩ := hN.line p.1 (e' ▸ hN.mem) p.2 hp'
    exact ht
  have hxne : ψ (halfPlanePt 0 (Y u)) ≠ ψ (halfPlanePt 0 (Y e)) := fun e' =>
    hue (hp.injOn huE heE (hY e'))
  obtain ⟨Su, Se, hSu, hSe, hxSu, hxSe, -⟩ := t2_separation hxne
  obtain ⟨Nu, hNu⟩ := hp.straight u huE
  obtain ⟨Ne', hNe⟩ := hp.straight e heE
  obtain ⟨χu, Au, Zu, hχu, hAu, hxAu, hAu1, hZu, hZu', hZu0⟩ :=
    exists_localBump (hNu.isOpen.inter hSu) ⟨hNu.mem, hxSu⟩
  obtain ⟨χe, Ae, Ze, hχe, hAe, hxAe, hAe1, hZe, hZe', hZe0⟩ :=
    exists_localBump (hNe.isOpen.inter hSe) ⟨hNe.mem, hxSe⟩
  set g : F → ℝ := fun z => (H u - H e) * (χe z - χu z) with hg
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g := contMDiff_const.mul (hχe.sub hχu)
  have hout : ∀ q ∈ E, q ≠ u → ψ (halfPlanePt 0 (Y q)) ∈ Zu := fun q hq hqu => hZu' fun hm => by
    obtain ⟨x, -, e', -⟩ := hNu.line _ hm.1 _ (hmemB q hq)
    exact hqu (hp.injOn hq huE (hY e'))
  have hout' : ∀ q ∈ E, q ≠ e → ψ (halfPlanePt 0 (Y q)) ∈ Ze := fun q hq hqe => hZe' fun hm => by
    obtain ⟨x, -, e', -⟩ := hNe.line _ hm.1 _ (hmemB q hq)
    exact hqe (hp.injOn hq heE (hY e'))
  -- the three places where the translation is constant
  have loc : ∀ q ∈ E, ∃ O, IsOpen O ∧ ψ (halfPlanePt 0 (Y q)) ∈ O ∧
      ∀ z ∈ O, g z = H (Equiv.swap u e q) - H q := by
    intro q hq
    by_cases hqu : q = u
    · subst hqu
      refine ⟨Au ∩ Ze, hAu.inter hZe, ⟨hxAu, hout' q hq hue⟩, fun z hz => ?_⟩
      rw [Equiv.swap_apply_left, hg]
      simp only [hAu1 z hz.1, hZe0 z hz.2]
      ring
    by_cases hqe : q = e
    · subst hqe
      refine ⟨Ae ∩ Zu, hAe.inter hZu, ⟨hxAe, hout q hq hqu⟩, fun z hz => ?_⟩
      rw [Equiv.swap_apply_right, hg]
      simp only [hAe1 z hz.1, hZu0 z hz.2]
      ring
    · refine ⟨Zu ∩ Ze, hZu.inter hZe, ⟨hout q hq hqu, hout' q hq hqe⟩, fun z hz => ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne hqu hqe, sub_self, hg]
      simp only [hZu0 z hz.1, hZe0 z hz.2]
      ring
  have hswap : ∀ q ∈ E, Equiv.swap u e q ∈ E := fun q hq => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hzeroAt : ∀ {N : Set F} {Z : Set F} {y t : ℝ} {S : Set F},
      IsStraightAt ψ (Skein.bandSystemSet c a) ρ N y t → (N ∩ S)ᶜ ⊆ Z →
      ∀ p ∈ Skein.bandSystemSet c a, p.1 ∈ (𝓡∂ 2).boundary F → p.1 ≠ ψ (halfPlanePt 0 y) →
      p.1 ∈ Z := by
    intro N Z y t S hN hZ p hp' hpb hne
    refine hZ fun hm => hne ?_
    obtain ⟨x, hx, e', -⟩ := hN.line _ hm.1 p.2 hp'
    rw [e'] at hpb ⊢
    have h0 := hψ.zero_of_isBoundaryPoint hpb
    rw [Skein.halfPlanePt_val_zero, max_eq_left hx] at h0
    rw [h0]
  refine mk_eq_zero_of_exchange r hψ h hρ (fun e' => hxne (by rw [e'])) hNu hNe
    (by rcases le_abs.1 (hp.gap u huE e heE hue) with hg | hg <;> linarith)
    (fun p hp' hpb hpc n1 n2 hph => ?_) hgs ?_ ?_ (fun p hp' hpb n1 n2 => ?_) fun h' => ?_
  · obtain ⟨q, hq, e'⟩ := hp.ends p hp' hpb (hpc.trans (connectedComponentIn_halfPlanePt hψ _ _))
    obtain ⟨h1, h2⟩ := abs_le.1 (hline q hq p hp' e')
    have g1 := le_abs.1 (hp.gap q hq u huE fun h'' => n1 (e'.trans (by rw [h''])))
    have g2 := le_abs.1 (hp.gap q hq e heE fun h'' => n2 (e'.trans (by rw [h''])))
    rw [mem_Icc] at hph
    refine hnone q hq ?_ ?_
    · rcases g2 with g | g <;> linarith
    · rcases g1 with g | g <;> linarith
  · obtain ⟨O, -, hxO, hO⟩ := loc u huE
    rw [hO _ hxO, Equiv.swap_apply_left]
  · obtain ⟨O, -, hxO, hO⟩ := loc e heE
    rw [hO _ hxO, Equiv.swap_apply_right]
  · rw [hg]
    simp only [hZu0 _ (hzeroAt hNu hZu' p hp' hpb n1), hZe0 _ (hzeroAt hNe hZe' p hp' hpb n2)]
    ring
  · have hB : ∀ p, p ∈ Skein.bandSystemSet (raised g c) (raised g a) ↔
        (p.1, p.2 - g p.1) ∈ Skein.bandSystemSet c a := fun p => mem_bandSystemSet_raised
    refine hzero _ _ h' ⟨fun p hp' => hp.arc p hp', fun p hp' => ?_, hp.mem, fun q hq => ?_,
      hp.injOn, fun q hq => ?_, fun p hp' hpb hpc =>
        hp.ends (p.1, p.2 - g p.1) ((hB p).1 hp') hpb hpc,
      fun q hq q' hq' hne' => hp.gap _ (hswap q hq) _ (hswap q' hq')
        fun e' => hne' ((Equiv.swap u e).injective e')⟩
    · refine (hp.rest _ ((hB p).1 hp')).imp_left ?_
      rintro ⟨x, hx, e'⟩
      exact ⟨x, hx, by simp [raised, raise, e']⟩
    · obtain ⟨O, -, hxO, hO⟩ := loc q hq
      show raise g (a q.1 _) = _
      rw [hp.endPoint q hq]
      show (_, H q + g _) = _
      rw [hO _ hxO, add_sub_cancel]
    · obtain ⟨Nq, hNq⟩ := hp.straight q hq
      obtain ⟨O, hOo, hxO, hO⟩ := loc q hq
      have := hNq.raised hψ.1.continuous (hNq.isOpen.inter hOo) inter_subset_left ⟨hNq.mem, hxO⟩
        (fun z hz => hO z hz.2) hB
      rw [add_sub_cancel] at this
      exact ⟨_, this⟩

/-- **The vanishing in normal form.** -/
theorem mk_eq_zero_of_isPrepared {R : Type*} [CommRing R] (r : Rˣ)
    (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f)
    (hψ : Canon.Skein.IsPositiveHalfPlaneChart o.toOther ψ) (hfC : range f ⊆ C₀)
    (hfψ : connectedComponentIn ((𝓡∂ 2).boundary F) (f (halfPlanePt 0 0)) =
      connectedComponentIn ((𝓡∂ 2).boundary F) (ψ (halfPlanePt 0 0))) (hρ : 0 < ρ)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hprep : IsPrepared ψ (range f) C₀ i ρ E Y H c a) :
    Skein.StatedSkein.mk o R r (Skein.StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) = 0 := by
  classical
  -- the ends between the two ends of the band
  set off : (Fin (k + 1) × Bool → ℝ) → Finset (Fin (k + 1) × Bool) := fun H => E.filter fun q =>
    q.1 ≠ i ∧ min (H (i, false)) (H (i, true)) < H q ∧ H q < max (H (i, false)) (H (i, true))
    with hoff
  induction hcard : (off H).card using Nat.strong_induction_on generalizing c a H with
  | _ N ih =>
  subst hcard
  have hbool : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  obtain ⟨bl, bh, hb, hbl, hmin, hmax⟩ : ∃ bl bh, bl ≠ bh ∧ H (i, bl) < H (i, bh) ∧
      min (H (i, false)) (H (i, true)) = H (i, bl) ∧
      max (H (i, false)) (H (i, true)) = H (i, bh) := by
    have := hprep.gap _ (hprep.mem false) _ (hprep.mem true) (by simp)
    rcases lt_trichotomy (H (i, false)) (H (i, true)) with hlt | heq | hgt
    · exact ⟨false, true, by simp, hlt, min_eq_left hlt.le, max_eq_right hlt.le⟩
    · rw [heq, sub_self, abs_zero] at this; linarith
    · exact ⟨true, false, by simp, hgt, min_eq_right hgt.le, max_eq_left hgt.le⟩
  have hline : ∀ q ∈ E, ∀ p ∈ Skein.bandSystemSet c a, p.1 = ψ (halfPlanePt 0 (Y q)) →
      |p.2 - H q| ≤ ρ := fun q hq p hp' e => by
    obtain ⟨N', hN⟩ := hprep.straight q hq
    obtain ⟨-, -, -, ht⟩ := hN.line p.1 (e ▸ hN.mem) p.2 hp'
    exact ht
  by_cases hne : (off H).Nonempty
  swap
  · -- nothing between the two ends
    refine mk_eq_zero_of_alone r hf h hfC hprep.arc hprep.rest (lo := H (i, bl) - ρ)
      (hi := H (i, bh) + ρ) (d := 5 * ρ) (by linarith) (by linarith) (fun p hp' hpb => ?_)
      fun q hq hqb hqc hqh => ?_
    · obtain ⟨b, hb'⟩ : ∃ b : Bool, p.1 = Skein.endParam b := by
        rcases (h.1.2.2.2.2.1 i _ hp').1 (Skein.TangleStack.mem_boundary_prod_real_iff.2 hpb) with
          hu | hu
        exacts [⟨false, hu⟩, ⟨true, hu⟩]
      have e : (a i p).1 = ψ (halfPlanePt 0 (Y (i, b))) := by
        rw [show p = (Skein.endParam b, p.2) from Prod.ext hb' rfl,
          (h.2.1 i _ (by cases b <;> simp [Skein.endParam]) _ hp'.2).2]
        exact congrArg Prod.fst (hprep.endPoint _ (hprep.mem b))
      obtain ⟨h1, h2⟩ := abs_le.1 (hline _ (hprep.mem b) _
        (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp'⟩)) e)
      have h3 : H (i, bl) ≤ H (i, b) ∧ H (i, b) ≤ H (i, bh) := by
        rw [← hmin, ← hmax]
        cases b <;> simp
      constructor <;> linarith
    · have hqa : q ∈ Skein.bandSystemSet c a :=
        (bandSystemSet_succAbove c a i fun _ _ => ()).1 ▸ .inr hq
      obtain ⟨⟨j, b⟩, hq', e⟩ := hprep.ends q hqa hqb (hqc.trans hfψ)
      have hqi : j ≠ i := by
        rintro rfl
        refine fst_notMem_of_rest h hprep.rest q hq (hfC ?_)
        have e' : (a j (Skein.endParam b, 0)).1 = ψ (halfPlanePt 0 (Y (j, b))) :=
          congrArg Prod.fst (hprep.endPoint _ hq')
        rw [e, ← e']
        exact hprep.arc _ (by cases b <;> simp [Skein.endParam, Skein.bandRect])
      obtain ⟨h1, h2⟩ := abs_le.1 (hline _ hq' q hqa e)
      have g1 := le_abs.1 (hprep.gap _ hq' _ (hprep.mem bl) fun e => hqi (congrArg Prod.fst e))
      have g2 := le_abs.1 (hprep.gap _ hq' _ (hprep.mem bh) fun e => hqi (congrArg Prod.fst e))
      have hnot : ¬(H (i, bl) < H (j, b) ∧ H (j, b) < H (i, bh)) := fun hb' =>
        hne ⟨(j, b), Finset.mem_filter.2 ⟨hq', hqi, by rw [hmin, hmax]; exact hb'⟩⟩
      rw [mem_Icc] at hqh
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
      · linarith
      · exact hnot ⟨by linarith, by linarith⟩
      · linarith
      · linarith
  · -- the highest end between the two changes places with the higher one
    obtain ⟨e, he, hemax⟩ := (off H).exists_max_image H hne
    obtain ⟨heE, hei, hel, heh⟩ := Finset.mem_filter.1 he
    rw [hmin] at hel
    rw [hmax] at heh
    refine mk_eq_zero_of_swap r hψ hρ h hprep (hprep.mem bh) heE heh ?_ fun c' a' h' hp' =>
      ih _ ?_ h' hp' rfl
    · rintro ⟨j, b⟩ hq h1 h2
      by_cases hj : j = i
      · subst hj
        obtain rfl : b = bl := hbool b bl bh (fun e' => h2.ne (by rw [e'])) hb
        linarith
      · have := hemax (j, b) (Finset.mem_filter.2 ⟨hq, hj, by rw [hmin]; linarith,
          by rw [hmax]; exact h2⟩)
        linarith
    · set H' := fun q => H (Equiv.swap (i, bh) e q) with hH'
      have hm : min (H' (i, false)) (H' (i, true)) = H (i, bl) ∧
          max (H' (i, false)) (H' (i, true)) = H e := by
        have hl : H' (i, bl) = H (i, bl) := congrArg H (Equiv.swap_apply_of_ne_of_ne
          (fun e' => hb (congrArg Prod.snd e')) fun e' => hei (e' ▸ rfl))
        have hh : H' (i, bh) = H e := congrArg H (Equiv.swap_apply_left _ _)
        rw [← hl, ← hh]
        have hbb : H' (i, bl) < H' (i, bh) := by rw [hl, hh]; exact hel
        clear_value H'
        cases bl <;> cases bh
        exacts [absurd rfl hb, ⟨min_eq_left hbb.le, max_eq_right hbb.le⟩,
          ⟨min_eq_right hbb.le, max_eq_left hbb.le⟩, absurd rfl hb]
      refine Finset.card_lt_card ⟨fun q hq => ?_, fun hsub => ?_⟩
      · obtain ⟨hqE, hqi, hql, hqh⟩ := Finset.mem_filter.1 hq
        rw [hm.1] at hql
        rw [hm.2] at hqh
        have hqe : q ≠ e := fun e' => by
          rw [e', hH'] at hqh
          simp only [Equiv.swap_apply_right] at hqh
          linarith
        have heq : H' q = H q :=
          congrArg H (Equiv.swap_apply_of_ne_of_ne (fun e' => hqi (e' ▸ rfl)) hqe)
        rw [heq] at hql hqh
        exact Finset.mem_filter.2 ⟨hqE, hqi, by rw [hmin]; linarith, by rw [hmax]; linarith⟩
      · obtain ⟨-, -, -, hh⟩ := Finset.mem_filter.1 (hsub he)
        rw [hm.2, hH'] at hh
        simp only [Equiv.swap_apply_right] at hh
        linarith

end Export

end
