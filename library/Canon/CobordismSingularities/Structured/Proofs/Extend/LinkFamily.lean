import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect
import Canon.CobordismSingularities.Structured.Proofs.Extend.BandedRetraction
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble

/-!
# The strata of a link in the free coordinates

The doubles of the strata of the link at a label, put in the free coordinates of a cone point in
`ℝ^N` for large `N`, are compact submanifolds with the vectors of the link as tangents.  When the
walls inside the link are straight, they are products in bands of one constant width: within a
band a point of the deeper stratum may be replaced by any point of it with the same label.

## Main definitions

* `CobordismSingularities.Extend.linkDouble X i x N j`: the double of the stratum `j`.
* `CobordismSingularities.Extend.linkLabelDouble X i x N j b`: its part with the label `b`.
* `CobordismSingularities.Extend.HasStraightWalls X i x`: the hypothesis on the walls of the link.
* `CobordismSingularities.Extend.IsLinkRoom X i x M N`: the bounds on the coordinates.

## Main results

* `CobordismSingularities.Extend.exists_isLinkRoom`: there is room in every large `ℝ^N`.
* `CobordismSingularities.Extend.isCompact_linkDouble`,
  `isFibrewiseSubmanifold_linkDouble`, `mem_span_tangentConeAt_linkDouble`: the submanifolds.
* `CobordismSingularities.Extend.exists_linkWidth`: the product bands.
* `CobordismSingularities.Extend.exists_linkRetraction`: banded retractions.
-/

open Bundle Filter HigherBord HigherCat Canon.Bordism Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (fibreDouble foldSeq isFibrewiseSubmanifold_fibreDouble
  span_tangentConeAt_image)

variable {n k : ℕ} (X : StructuredShape n k) (i : Fin k) (x : (X.bundle i.succ).Base) {M N : ℕ}

/-- The double in the free coordinates of `ℝ^N` of the stratum `j` of the link at `x`: what folds
to a point of that stratum. -/
def linkDouble (N : ℕ) (j : Fin ((i : ℕ) + 1)) : Set (Fin N → ℝ) :=
  {e | ∃ v : ℕ → ℝ, extendZero N e = linkEmb k i v ∧
    (x, (foldSeq ((i : ℕ) - (j : ℕ)) v, (0 : ℕ → ℝ))) ∈ X.linkVectors i j}

/-- The part of the double whose folded points have the label `b`. -/
def linkLabelDouble (N : ℕ) (j : Fin ((i : ℕ) + 1))
    (b : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Base) : Set (Fin N → ℝ) :=
  {e | ∃ v : ℕ → ℝ, extendZero N e = linkEmb k i v ∧
    ∃ z ∈ X.link i j, z.1.2.2.proj = x ∧ z.1.1.1 = foldSeq ((i : ℕ) - (j : ℕ)) v ∧ z.2.proj = b}

/-- The walls inside the link at `x` are straight: the sum of the moved vector of the deeper link
and the vector of the stratum. -/
def HasStraightWalls : Prop :=
  ∀ (m : Fin (i : ℕ)) (j : Fin ((m : ℕ) + 1)), ∀ w ∈ X.linkWall i m j, w.1.1.1 = x →
    w.2 = (linkEmb i m w.1.2.1 + w.1.1.2.1, linkEmb i m w.1.2.2 + w.1.1.2.2)

/-- The vectors of the link at `x` vanish from `M` on, and the first `M` coordinates of a link
are put below `N`. -/
structure IsLinkRoom (M N : ℕ) : Prop where
  lt : ∀ p < M, linkCoord k i p < N
  zero : ∀ (j : Fin ((i : ℕ) + 1)) (q : PointVector), (x, q) ∈ X.linkVectors i j →
    ∀ p, M ≤ p → q.1 p = 0 ∧ q.2 p = 0

variable {X i x}

/-- Folding is injective on zeros. -/
theorem foldSeq_apply_eq_zero {c p : ℕ} {v : ℕ → ℝ} : foldSeq c v p = 0 ↔ v p = 0 := by
  unfold foldSeq
  split_ifs <;> simp

variable (hX : ∀ α, X.IsLinkFibre i α)

include hX in
/-- **There is room in every large `ℝ^N`.** -/
theorem exists_isLinkRoom (hn : (i : ℕ) < n) :
    ∃ M N₀, ∀ N, N₀ ≤ N → k ≤ N ∧ IsLinkRoom X i x M N := by
  choose R hR using fun j => (isRegularLink_of_isLinkFibre hn hX j).bound x
  let M := Finset.univ.sup R
  refine ⟨M, max k ((Finset.range M).sup fun p => linkCoord k i p + 1), fun N hN =>
    ⟨(le_max_left _ _).trans hN, fun p hp => ?_, fun j q hq p hp =>
      hR j q hq p ((Finset.le_sup (Finset.mem_univ j)).trans hp)⟩⟩
  exact Nat.lt_of_succ_le ((Finset.le_sup (f := fun p => linkCoord k (i : ℕ) p + 1)
    (Finset.mem_range.2 hp)).trans ((le_max_right _ _).trans hN))

include hX in
/-- The double is the union of its parts with one label. -/
theorem mem_linkDouble_iff (hn : (i : ℕ) < n) {j : Fin ((i : ℕ) + 1)} {e : Fin N → ℝ} :
    e ∈ linkDouble X i x N j ↔ ∃ b, e ∈ linkLabelDouble X i x N j b := by
  constructor
  · rintro ⟨v, hv, z, hz, he⟩
    exact ⟨_, v, hv, z, hz, congrArg Prod.fst he, congrArg (fun y => y.2.1) he, rfl⟩
  · rintro ⟨b, v, hv, z, hz, hx, hp, -⟩
    refine ⟨v, hv, ?_⟩
    have h : (x, (foldSeq ((i : ℕ) - (j : ℕ)) v, z.1.1.2)) ∈ X.linkVectors i j :=
      ⟨z, hz, Prod.ext hx (Prod.ext hp rfl)⟩
    exact (isRegularLink_of_isLinkFibre hn hX j).zero_mem h

/-- A point of the double is the moved point of `ℝ^M` of the double of the link. -/
theorem linkDouble_eq_image (hroom : IsLinkRoom X i x M N) (j : Fin ((i : ℕ) + 1)) :
    linkDouble X i x N j = linkEmbFin M N k i '' fibreDouble X i j M x := by
  ext e
  constructor
  · rintro ⟨v, hv, hmem⟩
    have hM : extendZero M (fun p : Fin M => v p) = v := by
      funext p
      unfold extendZero
      split_ifs with hp
      · rfl
      · exact (foldSeq_apply_eq_zero.1 (hroom.zero j _ hmem p (not_lt.1 hp)).1).symm
    refine ⟨fun p => v p, ?_, extendZero_injective N ?_⟩
    · show (x, (foldSeq _ (extendZero M _), (0 : ℕ → ℝ))) ∈ X.linkVectors i j
      rwa [hM]
    · rw [extendZero_linkEmbFin i.isLt.le hroom.lt, hM, hv]
  · rintro ⟨e', he', rfl⟩
    exact ⟨_, extendZero_linkEmbFin i.isLt.le hroom.lt e', he'⟩

include hX in
/-- **The double is compact.** -/
theorem isCompact_linkDouble (hn : (i : ℕ) < n) (hroom : IsLinkRoom X i x M N)
    (j : Fin ((i : ℕ) + 1)) : IsCompact (linkDouble X i x N j) := by
  rw [linkDouble_eq_image hroom j]
  exact (isFibrewiseSubmanifold_fibreDouble X i j hX hn (hroom.zero j)).1.image
    (linkEmbFin M N k i).continuous

include hX in
/-- **The double is a submanifold**, as a constant family over any space. -/
theorem isFibrewiseSubmanifold_linkDouble (hn : (i : ℕ) < n) (hroom : IsLinkRoom X i x M N)
    (j : Fin ((i : ℕ) + 1)) (P : Type) [TopologicalSpace P] :
    IsFibrewiseSubmanifold ((i : ℕ) - (j : ℕ))
      {q : (Fin N → ℝ) × P | q.1 ∈ linkDouble X i x N j} := by
  have h := ((isFibrewiseSubmanifold_fibreDouble X i j hX hn (hroom.zero j)).2.1.image_of_retraction
    (linkEmbFin M N k i) (linkReadFin M N k i) (linkReadFin_linkEmbFin i.isLt.le hroom.lt)).preimage
      (continuous_const (y := ExtSimplex.vertex (l := 0) 0) (X := P))
  convert h using 1
  ext q
  rw [linkDouble_eq_image hroom j]
  constructor
  · rintro ⟨e, he, heq⟩
    exact ⟨(e, ExtSimplex.vertex 0), he, Prod.ext heq rfl⟩
  · rintro ⟨⟨e, s⟩, he, heq⟩
    exact ⟨e, he, congrArg Prod.fst heq⟩

include hX in
/-- **The tangent vectors at a point of the link are the moved vectors of the link.** -/
theorem mem_span_tangentConeAt_linkDouble (hn : (i : ℕ) < n) (hroom : IsLinkRoom X i x M N)
    {j : Fin ((i : ℕ) + 1)} {e : Fin N → ℝ} {v : ℕ → ℝ} (hev : extendZero N e = linkEmb k i v)
    (he : e ∈ linkDouble X i x N j) (hpos : ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ v p) (u : Fin N → ℝ) :
    u ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X i x N j) e) ↔
      ∃ w, extendZero N u = linkEmb k i w ∧ (x, (v, w)) ∈ X.linkVectors i j := by
  rw [linkDouble_eq_image hroom j] at he ⊢
  obtain ⟨e', he', rfl⟩ := he
  obtain rfl : extendZero M e' = v :=
    linkEmb_injective i.isLt.le ((extendZero_linkEmbFin i.isLt.le hroom.lt e').symm.trans hev)
  have hT := (isFibrewiseSubmanifold_fibreDouble X i j hX hn (hroom.zero j)).2.2 e' he'
    fun p hp => by simpa [extendZero] using hpos p hp
  rw [span_tangentConeAt_image (linkEmbFin M N k i) (linkReadFin M N k i)
    (linkReadFin_linkEmbFin i.isLt.le hroom.lt), Submodule.mem_map]
  constructor
  · rintro ⟨u', hu', rfl⟩
    exact ⟨_, extendZero_linkEmbFin i.isLt.le hroom.lt u', (hT u').1 hu'⟩
  · rintro ⟨w, hw, hmem⟩
    have hwM : extendZero M (fun p : Fin M => w p) = w := by
      funext p
      unfold extendZero
      split_ifs with hp
      · rfl
      · exact (hroom.zero j _ hmem p (not_lt.1 hp)).2.symm
    refine ⟨fun p => w p, (hT _).2 (by rwa [hwM]), extendZero_injective N ?_⟩
    show extendZero N (linkEmbFin M N k i _) = _
    rw [extendZero_linkEmbFin i.isLt.le hroom.lt, hwM, hw]

/-- **The double is symmetric** in the radial coordinates of its corners. -/
theorem update_neg_mem_linkDouble {m : Fin (i : ℕ)} {j : Fin ((i : ℕ) + 1)} (hj : j ≤ m.castSucc)
    {e : Fin N → ℝ} (he : e ∈ linkDouble X i x N j) (h : radialCoord k m < N) :
    Function.update e ⟨radialCoord k m, h⟩ (-e ⟨radialCoord k m, h⟩) ∈ linkDouble X i x N j := by
  obtain ⟨v, hv, hmem⟩ := he
  have hm := m.isLt
  have hj' : (j : ℕ) ≤ m := hj
  have hlc : linkCoord k i (radialCoord i m) = radialCoord k m :=
    Collar.linkCoord_radialCoord hm i.isLt.le
  have hval : e ⟨radialCoord k m, h⟩ = v (radialCoord i m) := by
    have := congrFun hv (radialCoord k m)
    rw [← hlc, linkEmb_apply_linkCoord i.isLt.le, hlc] at this
    simpa [extendZero, h] using this
  refine ⟨Function.update v (radialCoord i m) (-v (radialCoord i m)), funext fun q => ?_, ?_⟩
  · by_cases hq : q = radialCoord k m
    · subst hq
      conv_rhs => rw [← hlc, linkEmb_apply_linkCoord i.isLt.le, Function.update_self, ← hval]
      simp [extendZero, h]
    · have h1 : extendZero N (Function.update e ⟨radialCoord k m, h⟩ (-e ⟨radialCoord k m, h⟩)) q =
          extendZero N e q := by
        unfold extendZero
        split_ifs with hN
        · exact Function.update_of_ne (fun he => hq (congrArg Fin.val he)) _ _
        · rfl
      rw [h1, hv]
      by_cases hp : ∃ p, linkCoord k i p = q
      · obtain ⟨p, rfl⟩ := hp
        rw [linkEmb_apply_linkCoord i.isLt.le, linkEmb_apply_linkCoord i.isLt.le,
          Function.update_of_ne fun hp => hq (by rw [hp, hlc])]
      · rw [linkEmb_eq_zero fun p h' => hp ⟨p, h'⟩, linkEmb_eq_zero fun p h' => hp ⟨p, h'⟩]
  · have hfold : foldSeq ((i : ℕ) - (j : ℕ))
        (Function.update v (radialCoord i m) (-v (radialCoord i m))) =
          foldSeq ((i : ℕ) - (j : ℕ)) v := by
      funext p
      unfold foldSeq
      by_cases hp : p = radialCoord i m
      · subst hp
        simp [show radialCoord i m < (i : ℕ) - (j : ℕ) by unfold radialCoord; omega]
      · rw [Function.update_of_ne hp]
    rwa [hfold]

include hX in
/-- Folding to the vectors of a stratum of the link: the support of the double. -/
theorem eq_zero_of_mem_linkDouble {j : Fin ((i : ℕ) + 1)} {v : ℕ → ℝ}
    (hv : (x, (foldSeq ((i : ℕ) - (j : ℕ)) v, (0 : ℕ → ℝ))) ∈ X.linkVectors i j) {p : ℕ}
    (hp : p ∉ stratumCoords i j) : v p = 0 := by
  obtain ⟨α, rfl⟩ := Extend.exists_frame (X.bundle i.succ) x
  obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (hX α) (ExtSimplex.vertex 0) _).1 hv
  have h := ((hX α).2.1 j 0 z hz p hp).1
  rw [he] at h
  exact foldSeq_apply_eq_zero.1 h

include hX in
/-- The projection fixes the deeper strata. -/
theorem proj_linkDouble (m : Fin (i : ℕ)) {e : Fin N → ℝ}
    (he : e ∈ linkDouble X i x N m.succ) :
    (linkBandCoords N i.isLt).proj m e = e := by
  obtain ⟨v, hv, hmem⟩ := he
  refine extendZero_injective N ?_
  show extendZero N (keepCoords N _ e) = _
  rw [extendZero_keepCoords, hv, indicator_linkSlots_linkEmb i.isLt m.isLt]
  congr 1
  refine Set.indicator_eq_self.2 fun p hp => by_contra fun hn => hp ?_
  exact eq_zero_of_mem_linkDouble hX hmem (by rwa [Fin.val_succ])

/-- A width within which all the strata of the link read through a frame are collared at the
slice. -/
theorem exists_collarWidth {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber}
    (h : X.IsLinkFibre i α) (s : ExtSimplex 0) :
    ∃ c > (0 : ℝ), ∀ (m : Fin (i : ℕ)) (j : Fin ((m : ℕ) + 1))
      (z : (X.truncate i i.isLt.le).Graph (j.castLE (Nat.succ_le_succ m.isLt.le)) 0),
        z.1.1.2 = (Collar.sliceTime n i, s) → z.1.1.1 (radialCoord i m) < c →
          (z ∈ X.frameCylinder i α (j.castLE (Nat.succ_le_succ m.isLt.le)) ↔
            z ∈ (X.truncate i i.isLt.le).coneGraph m j (X.frameCylinder i α m.succ)
              (X.frameWalls i α m j)) := by
  choose ε hc hpos hε using fun (p : Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1)) => h.2.2.2.1 p.1 p.2 0
  let q := (Collar.sliceTime n i, s)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty
    fun o : Option (Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1)) =>
      o.elim 1 fun p => ε p q, ?_, fun m j z hz hlt => ?_⟩
  · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
    cases o with
    | none => exact one_pos
    | some p => exact hpos p q (Collar.sliceTime_mem_box i s)
  · refine hε ⟨m, j⟩ z (hlt.trans_le ?_)
    rw [hz]
    exact Finset.inf'_le (fun o : Option (Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1)) =>
      o.elim 1 fun p => ε p q) (Finset.mem_univ (some ⟨m, j⟩))

variable (hstraight : HasStraightWalls X i x)

include hX hstraight in
/-- **The product bands of a link with straight walls.**  In one width, the projection of a point
of the double lands in the double of the deeper stratum, and may be replaced by any point of it
with the same label. -/
theorem exists_linkWidth (hn : (i : ℕ) < n) :
    ∃ c > (0 : ℝ), ∀ (N : ℕ) (m : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m.castSucc →
      ∀ e ∈ linkDouble X i x N j, |(linkBandCoords N i.isLt).radial m e| < c →
        (linkBandCoords N i.isLt).proj m e ∈ linkDouble X i x N m.succ ∧
          ∀ b, (linkBandCoords N i.isLt).proj m e ∈ linkLabelDouble X i x N m.succ b →
            ∀ y ∈ linkLabelDouble X i x N m.succ b,
              (linkBandCoords N i.isLt).replace m e y ∈ linkDouble X i x N j := by
  obtain ⟨α, rfl⟩ := Extend.exists_frame (X.bundle i.succ) x
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨c, hc, hcollar⟩ := exists_collarWidth (hX α) s
  refine ⟨c, hc, fun N m j hj => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j' : Fin ((m : ℕ) + 1), j'.castLE (Nat.succ_le_succ m.isLt.le) = j :=
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  rintro e ⟨v, hev, hv⟩ hlt
  have hm := m.isLt
  have hjm : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
  set C := stratumCoords i ((m : ℕ) + 1) with hC
  set f : ℕ → ℝ := foldSeq ((i : ℕ) - (j : ℕ)) v
  have hrad : |(linkBandCoords N i.isLt).radial m e| = f (radialCoord i m) := by
    show |radialFunctional N k m e| = foldSeq ((i : ℕ) - (j : ℕ)) v (radialCoord i m)
    rw [radialFunctional_apply, hev, ← Collar.linkCoord_radialCoord hm i.isLt.le,
      linkEmb_apply_linkCoord i.isLt.le, foldSeq, if_pos (by unfold radialCoord; omega)]
  rw [hrad] at hlt
  obtain ⟨z, hz, he⟩ := (mem_linkVectors_iff_slice (hX α) s _).1 hv
  have hz1 : z.1.1 = (f, (Collar.sliceTime n i, s)) := congrArg Prod.fst he
  have hz2 : z.1.2 = (0, 0) := congrArg Prod.snd he
  have hzc := (hcollar m j z (congrArg Prod.snd hz1) (by rw [hz1]; exact hlt)).1 hz
  obtain ⟨zS, hS, zE, hE, p, hp, a, b₀, ha, hval, hpt, hvec, hv2⟩ := hzc
  obtain ⟨-, -, hwall⟩ := id hp
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (hX α).2.2.1 m j 0
  have hp' := hp
  change ((zS.1, zE.1.1), p) ∈ (fun i' j x => X.frameWalls i α i' j) m j 0 at hp'
  rw [hW] at hp'
  obtain ⟨src, hsrc, hsrc'⟩ := hp'
  have hι : ι src = p := congrArg Prod.snd hsrc'
  have hsrc1 : src.1 = zS.1 := congrArg (fun y => y.1.1) hsrc'
  obtain ⟨hind1, hind2, -, -⟩ := hproj src hsrc
  rw [hι, hsrc1] at hind1 hind2
  have hrC : radialCoord i m ∉ C := radialCoord_notMem_stratumCoords hm
  have hsingle : ∀ t : ℝ, C.indicator (Pi.single (radialCoord i m) t : ℕ → ℝ) = 0 := fun t => by
    funext q
    by_cases hq : q ∈ C
    · rw [Set.indicator_of_mem hq, Pi.single_eq_of_ne fun (h : q = _) => hrC (by rwa [← h])]
      rfl
    · rw [Set.indicator_of_notMem hq]
      rfl
  have hf : f = Pi.single (radialCoord i m) a + p.1 :=
    (congrArg Prod.fst (hz1.symm.trans hpt) :)
  have h0 : (0 : ℕ → ℝ) = Pi.single (radialCoord i m) b₀ + p.2 :=
    (congrArg Prod.fst (hz2.symm.trans hvec) :)
  have hS1 : zS.1.1.1 = C.indicator f := by
    rw [hf, Set.indicator_add', hsingle, zero_add]
    exact hind1.symm
  have hS2 : zS.1.2 = (0, 0) := Prod.ext (by
    have h1 := congrArg C.indicator h0
    rw [Set.indicator_add', hsingle, zero_add] at h1
    exact hind2.symm.trans (h1.symm.trans (Set.indicator_zero' ℝ)))
    (congrArg Prod.snd (hz2.symm.trans hvec) :).symm
  -- the straight wall
  have hstr := hstraight m j _ hwall rfl
  have hp1 : p.1 = linkEmb i m zE.1.1.1 + C.indicator f :=
    (congrArg Prod.fst hstr).trans (by rw [← hS1])
  have hp2 : p.2 = linkEmb i m zE.1.1.2 :=
    (congrArg Prod.snd hstr).trans (by
      show linkEmb i m zE.1.1.2 + zS.1.2.1 = _
      rw [hS2, add_zero])
  have hb₀ : b₀ = 0 := by
    have h1 := congrFun h0 (radialCoord i m)
    rw [Pi.add_apply, Pi.single_eq_same, hp2,
      linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord hm q), add_zero] at h1
    exact h1.symm
  subst hb₀
  rw [Pi.single_zero, zero_add] at h0
  -- the projection lands in the deeper stratum
  have hfold : ∀ u : ℕ → ℝ, ∀ q ∈ C, foldSeq ((i : ℕ) - (m.succ : ℕ)) u q =
      foldSeq ((i : ℕ) - (j : ℕ)) u q := fun u q hq => by
    simp only [foldSeq, Fin.val_succ]
    rcases hq with hq | ⟨hq, -⟩
    · rw [if_pos hq, if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  have hprojv : foldSeq ((i : ℕ) - (m.succ : ℕ)) (C.indicator v) = C.indicator f := by
    funext q
    by_cases hq : q ∈ C
    · rw [hfold _ q hq, Set.indicator_of_mem hq]
      simp only [f, foldSeq, Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq, foldSeq_apply_eq_zero, Set.indicator_of_notMem hq]
  have hPe : extendZero N ((linkBandCoords N i.isLt).proj m e) =
      linkEmb k i (C.indicator v) := by
    show extendZero N (keepCoords N _ e) = _
    rw [extendZero_keepCoords, hev, indicator_linkSlots_linkEmb i.isLt hm]
  obtain ⟨-, -, bS, vS, -, hSlink⟩ := id hS
  refine ⟨⟨_, hPe, ?_⟩, ?_⟩
  · rw [hprojv, ← hS1]
    exact ⟨_, hSlink, Prod.ext rfl (Prod.ext rfl (congrArg Prod.fst hS2))⟩
  rintro b ⟨vP, hvP, zP, hzP, hzPx, hzPpt, rfl⟩ y ⟨vy, hvy, zy, hzy, hzyx, hzypt, hyb⟩
  obtain rfl : vP = C.indicator v := linkEmb_injective i.isLt.le (hvP.symm.trans hPe)
  have hreg := isRegularLink_of_isLinkFibre hn hX m.succ
  have hSb : zS.2.proj = zP.2.proj := hreg.proj_eq _ hSlink zP hzP hzPx.symm
    (hS1.trans (hprojv.symm.trans hzPpt.symm))
  -- the point of the deeper stratum over the new point
  have hw : (α.proj, (foldSeq ((i : ℕ) - (m.succ : ℕ)) vy, (0 : ℕ → ℝ))) ∈
      X.linkVectors i m.succ :=
    hreg.zero_mem (u := zy.1.1.2) ⟨zy, hzy, Prod.ext hzyx (Prod.ext hzypt rfl)⟩
  obtain ⟨zT, hT, heT⟩ := (mem_linkVectors_iff_slice (hX α) s _).1 hw
  have hT1 : zT.1.1 = (foldSeq _ vy, (Collar.sliceTime n i, s)) := congrArg Prod.fst heT
  have hT2 : zT.1.2 = (0, 0) := congrArg Prod.snd heT
  obtain ⟨-, -, bT, vT, -, hTlink⟩ := id hT
  have hTb : zT.2.proj = zS.2.proj := (hreg.proj_eq _ hTlink zy hzy hzyx.symm
    ((congrArg Prod.fst hT1 :).trans hzypt.symm)).trans (hyb.trans hSb.symm)
  have hzero : ∀ {u : (X.truncate i i.isLt.le).Graph m.succ 0},
      u ∈ X.frameCylinder i α m.succ → u.1.2 = (0, 0) → u.2 = ⟨u.2.proj, 0⟩ := fun {u} hu hu2 =>
    (congrArg Prod.snd (eq_of_fst_eq ((hX α).1 m.succ) (0 : Fin 1) hu
      (exists_zero_vector ((hX α).1 m.succ) (0 : Fin 1) hu) (Prod.ext rfl hu2)) :)
  have hTS : zT.2 = zS.2 := by rw [hzero hT hT2, hzero hS hS2, hTb]
  -- the new point of the stratum
  have hvyC : ∀ q ∉ C, vy q = 0 := fun q hq =>
    eq_zero_of_mem_linkDouble hX hw (by rwa [Fin.val_succ])
  set w : ℕ → ℝ := foldSeq ((i : ℕ) - (m.succ : ℕ)) vy
  let f' : ℕ → ℝ := Pi.single (radialCoord i m) a + (linkEmb i m zE.1.1.1 + w)
  have hsrcT : (zT.1, zE.1.1) ∈ (X.truncate i i.isLt.le).wallDomain m j
      (X.frameCylinder i α m.succ) :=
    ⟨zT, hT, zE, hE, by
      rw [hTS]
      exact congrArg (fun y => y.2.proj) hval, rfl⟩
  have hWT : ((zT.1, zE.1.1), ι (zT.1, zE.1.1)) ∈ X.frameWalls i α m j := by
    change _ ∈ (fun i' j x => X.frameWalls i α i' j) m j 0
    rw [hW]
    exact ⟨_, hsrcT, rfl⟩
  have hιT : ι (zT.1, zE.1.1) = (linkEmb i m zE.1.1.1 + w, linkEmb i m zE.1.1.2) := by
    obtain ⟨-, -, hwallT⟩ := hWT
    have h1 := hstraight m j _ hwallT rfl
    refine h1.trans (Prod.ext ?_ ?_)
    · show linkEmb i m zE.1.1.1 + zT.1.1.1 = _
      rw [hT1]
    · show linkEmb i m zE.1.1.2 + zT.1.2.1 = _
      rw [hT2, add_zero]
  let z' : (X.truncate i i.isLt.le).Graph (j.castLE (Nat.succ_le_succ hm.le)) 0 :=
    (((f', (Collar.sliceTime n i, s)), (0, 0)), zE.2)
  have hf'r : f' (radialCoord i m) = a := by
    show (Pi.single (radialCoord i m) a : ℕ → ℝ) (radialCoord i m) +
      (linkEmb i m zE.1.1.1 _ + w _) = a
    rw [Pi.single_eq_same, linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord hm q),
      show w (radialCoord i m) = 0 from foldSeq_apply_eq_zero.2 (hvyC _ hrC), add_zero, add_zero]
  have hfa : f (radialCoord i m) = a := by
    rw [hf, hp1]
    show (Pi.single (radialCoord i m) a : ℕ → ℝ) (radialCoord i m) +
      (linkEmb i m zE.1.1.1 _ + _) = a
    rw [Pi.single_eq_same, linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord hm q),
      Set.indicator_of_notMem hrC, add_zero, add_zero]
  have hz' : z' ∈ X.frameCylinder i α (j.castLE (Nat.succ_le_succ hm.le)) := by
    refine (hcollar m j z' rfl ?_).2 ⟨zT, hT, zE, hE, ι (zT.1, zE.1.1), hWT, a, 0, ha,
      by rw [hTS]; exact hval, ?_, ?_, rfl⟩
    · show f' (radialCoord i m) < c
      rwa [hf'r, ← hfa]
    · rw [hιT, hT1]
    · rw [hιT, hT2, Pi.single_zero, zero_add, ← hp2, ← h0]
  -- it folds as the replaced point
  let v' : ℕ → ℝ := v + (vy - C.indicator v)
  have hfold' : foldSeq ((i : ℕ) - (j : ℕ)) v' = f' := by
    funext q
    by_cases hq : q ∈ C
    · have h1 : v' q = vy q := by
        simp [v', Set.indicator_of_mem hq]
      have h2 : linkEmb i m zE.1.1.1 q = 0 := linkEmb_eq_zero
        (fun q' h' => ((mem_range_linkCoord hm).1 ⟨q', h'⟩).1 hq) _
      show _ = (Pi.single (radialCoord i m) a : ℕ → ℝ) q + (linkEmb i m zE.1.1.1 q + w q)
      rw [Pi.single_eq_of_ne fun (h : q = _) => hrC (by rwa [← h]), h2, zero_add, zero_add,
        show w q = foldSeq ((i : ℕ) - (j : ℕ)) vy q from hfold vy q hq]
      simp only [foldSeq, h1]
    · have h1 : v' q = v q := by
        simp [v', Set.indicator_of_notMem hq, hvyC q hq]
      show foldSeq _ v' q = (Pi.single (radialCoord i m) a : ℕ → ℝ) q +
        (linkEmb i m zE.1.1.1 q + w q)
      rw [show foldSeq ((i : ℕ) - (j : ℕ)) v' q = f q by simp only [f, foldSeq, h1], hf, hp1,
        show w q = 0 from foldSeq_apply_eq_zero.2 (hvyC q hq)]
      simp [Set.indicator_of_notMem hq]
  refine ⟨v', ?_, ?_⟩
  · have hsplit : extendZero N ((linkBandCoords N i.isLt).replace m e y) = extendZero N e +
        (extendZero N y - extendZero N ((linkBandCoords N i.isLt).proj m e)) := by
      funext q
      simp only [BandCoords.replace, extendZero, Pi.add_apply, Pi.sub_apply]
      split_ifs <;> simp
    rw [hsplit, hev, hvy, hPe, ← linkEmb_sub i.isLt.le, ← linkEmb_add i.isLt.le]
  · rw [Fin.val_castLE, hfold']
    obtain ⟨-, -, b', v'', -, hlink⟩ := hz'
    exact ⟨_, hlink, rfl⟩

include hX hstraight in
/-- **Banded retractions onto the doubles of a link with straight walls**, constant over any
normed space. -/
theorem exists_linkRetraction (hn : (i : ℕ) < n) (hroom : IsLinkRoom X i x M N) (Q : Type)
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
    ∃ c > (0 : ℝ), (linkBandCoords N i.isLt).IsProduct (Q := Q) (fun _ _ => 1) c
        (fun j => {q | q.1 ∈ linkDouble X i x N j})
        (fun j => {q | q.1 ∈ linkDouble X i x N j}) ∧
      ∀ c', 0 ≤ c' → c' < c → ∃ O R, (linkBandCoords N i.isLt).IsBandedRetraction (Q := Q)
        (fun _ _ => 1) c c' (fun j => {q | q.1 ∈ linkDouble X i x N j}) O R := by
  obtain ⟨c, hc, hband⟩ := exists_linkWidth hX hstraight hn
  have hprod : (linkBandCoords N i.isLt).IsProduct (Q := Q) (fun _ _ => 1) c
      (fun j => {q | q.1 ∈ linkDouble X i x N j})
      (fun j => {q | q.1 ∈ linkDouble X i x N j}) :=
    ⟨fun m j hj q hq hb => (hband N m j hj q.1 hq (hb.trans_eq (mul_one c))).1,
      fun m q hq => proj_linkDouble hX m hq⟩
  refine ⟨c, hc, hprod, fun c' hc'₀ hc' => ?_⟩
  let β : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ := ∑ p : Fin N,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p)
  have hβ : ∀ v, v ≠ 0 → 0 < β v v := fun v hv => by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hv
    simp only [β, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun p _ => mul_self_nonneg _)
      ⟨p, Finset.mem_univ _, mul_self_pos.2 hp⟩
  choose g W hg _ using fun j =>
    Product.exists_normalDefect hβ (isFibrewiseSubmanifold_linkDouble hX hn hroom j (Fin 0 → ℝ))
  let at0 : (Fin N → ℝ) → (Fin N → ℝ) × (Fin 0 → ℝ) := fun e => (e, 0)
  have hat0 : Continuous at0 := continuous_id.prodMk continuous_const
  refine BandCoords.exists_isBandedRetraction ⟨fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ _ => rfl⟩ hc'₀ hc' hprod (O := fun j => (fun q => at0 q.1) ⁻¹' W j)
    (R := fun j q => q.1 - g j (at0 q.1)) (fun j => (hg j).isOpen.preimage
      (hat0.comp continuous_fst)) (fun j q hq => (hg j).subset hq) (fun j q hq => ?_)
    (fun j q hq => ?_) (fun j q hq => ((hg j).foot_mem (at0 q.1) hq :))
  · exact (contDiffAt_fst.sub (((hg j).isSmoothAlongFibres.1 (at0 q.1) hq).comp q
      contDiffAt_fst)).contDiffWithinAt
  · show q.1 - g j (at0 q.1) = q.1
    rw [(hg j).eq_zero (at0 q.1) hq, sub_zero]

end CobordismSingularities.Extend
