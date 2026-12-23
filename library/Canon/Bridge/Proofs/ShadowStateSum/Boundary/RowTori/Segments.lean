/-
The segments of the bands on the path through a corner of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Joints
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori.OfSegments
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Finite
import Canon.Lemmas.Topology.CircleMaps

/-!
# The segments on the path through a corner

In a triangle `{v, a, c}` listed positively as `v a c` the rims of the bands at `v` are segments of
the path from the middle of `v a` through `v` to that of `v c`, times the circle.  Their places
along the arcs are one to one, so two segments share a point at most, and there they have opposite
ends.  The band at the middle of `v a` starts there; so all the segments run forwards.

## Main definitions

* `Canon.ShadowRow.IsBandSegment`: the segment of a band from where it starts to where it ends.

## Main results

* `Canon.ShadowRow.IsCornerPictures.exists_bandSegment`: the segments run forwards;
* `Canon.ShadowRow.IsBandSegment.eq_of_mem_inter`: two of them share a point at most.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Real
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  (P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ))

/-- The rim of a band is the segment between `x₀` and `x₁` of the path of the corner at `v` of
`{v, a, c}` times the circle; it starts at `x₀`, and the angle is a point of the circle turned
with the place. -/
structure IsBandSegment (A : E → Bool → Set E) (v a c : E) (ξ : RowBlock ε F)
    (j : BlockBand ε F ξ) (x₀ x₁ : ℝ) (place turn : ℝ → ℝ) (base : E → Circle) : Prop where
  ne : x₀ ≠ x₁
  mem₀ : x₀ ∈ Icc (0 : ℝ) 1
  mem₁ : x₁ ∈ Icc (0 : ℝ) 1
  continuousOn : ContinuousOn place (uIcc x₀ x₁)
  le₀ : place x₀ ≤ 1 / 4
  le₁ : 3 / 4 ≤ place x₁
  continuous_turn : Continuous turn
  turn_sub : turn x₁ - turn x₀ = -((blockShape ε F ξ).halves j : ℝ) / 2
  mem_rim_iff : ∀ y, y ∈ rim ξ j ↔ y ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c} ∧
    pathPlace K {v, a, c} {v, a} {v, c} y ∈ uIcc x₀ x₁
  picture_eq : ∀ y ∈ rim ξ j, (P ξ).picture y = toSphereThree (ribbonTube
    ((blockPattern ε F ξ).arcs.arc j)
    (place (pathPlace K {v, a, c} {v, a} {v, c} y), (angle ξ j y : ℂ)))
  continuousOn_base : ContinuousOn base (levelFibre K X {v, a, c})
  injOn_base : InjOn base (levelFibre K X {v, a, c})
  angle_eq : ∀ y ∈ rim ξ j, angle ξ j y =
    Circle.exp (2 * π * turn (pathPlace K {v, a, c} {v, a} {v, c} y)) *
      base (fibrePoint K {v, a, c} y)
  base_im_iff : ∀ z ∈ levelFibre K X {v, a, c},
    ((base z : ℂ).im = 0 ↔ z ∈ A v true ∩ A v false)

variable {P}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty (Triangle (restrict K X))] in
private theorem pair_ne {v a c : E} (h : ({v, a, c} : Finset E).card = 3) :
    v ≠ a ∧ v ≠ c ∧ a ≠ c := by
  have h23 : ∀ p q : E, ({v, a, c} : Finset E) ≠ {p, q} := fun p q e => by
    have := (e ▸ h).symm.trans_le Finset.card_le_two
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact h23 v c (by simp)
  · exact h23 v a (by ext; simp; tauto)
  · exact h23 v a (by simp)

omit [Nonempty (Triangle (restrict K X))] in
/-- The two sides at the vertex of a triangle. -/
theorem pair_mem_facesAt {v a c : E} (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) :
    ({v, a} : Finset E) ∈ facesAt K X v 2 ∧ ({v, c} : Finset E) ∈ facesAt K X v 2 ∧
      ({v, a} : Finset E) ≠ {v, c} ∧ ({v, a} : Finset E) ∪ {v, c} = {v, a, c} := by
  obtain ⟨h1, h2, h3⟩ := pair_ne ht.2.2
  refine ⟨⟨(restrict K X).down_closed ht.1 (fun u hu => by simp at hu ⊢; tauto) ⟨v, by simp⟩,
      by simp, Finset.card_pair h1⟩,
    ⟨(restrict K X).down_closed ht.1 (fun u hu => by simp at hu ⊢; tauto) ⟨v, by simp⟩,
      by simp, Finset.card_pair h2⟩, fun e => ?_, by ext; simp⟩
  have : a ∈ ({v, c} : Finset E) := e ▸ by simp
  simp [h1.symm, h3] at this

namespace IsBandSegment

variable {v a c : E} {ξ η : RowBlock ε F} {j : BlockBand ε F ξ} {i : BlockBand ε F η}
  {x₀ x₁ y₀ y₁ : ℝ} {place turn place' turn' : ℝ → ℝ} {base base' : E → Circle}
  (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3)
  (h : IsBandSegment P A v a c ξ j x₀ x₁ place turn base)

include hcard ht h

omit h [Nonempty (Triangle (restrict K X))] in
/-- Each place on the path has a point over every point of the fibre. -/
theorem exists_point {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {z : E}
    (hz : z ∈ levelFibre K X {v, a, c}) :
    ∃ y ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c},
      pathPlace K {v, a, c} {v, a} {v, c} y = x ∧ fibrePoint K {v, a, c} y = z := by
  obtain ⟨ha, hc, -, hu⟩ := pair_mem_facesAt ht
  obtain ⟨y, hy, e⟩ := (bijOn_pathPlace hcard ht ha hc hu).surjOn (show (x, z) ∈ _ from ⟨hx, hz⟩)
  exact ⟨y, hy, congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- Over a point of the segment there are points of the rim. -/
theorem exists_mem_rim {x : ℝ} (hx : x ∈ uIcc x₀ x₁) {z : E}
    (hz : z ∈ levelFibre K X {v, a, c}) :
    ∃ y ∈ rim ξ j, pathPlace K {v, a, c} {v, a} {v, c} y = x ∧ fibrePoint K {v, a, c} y = z := by
  obtain ⟨y, hy, h1, h2⟩ :=
    exists_point hcard ht (uIcc_subset_Icc h.mem₀ h.mem₁ hx) hz
  exact ⟨y, (h.mem_rim_iff y).2 ⟨hy, h1 ▸ hx⟩, h1, h2⟩

/-- The place along the arc is one to one. -/
theorem injOn_place (hrim : rim ξ j ⊆ reg ξ) {φ : Circle → E} (hφ : Continuous φ)
    (hφ' : BijOn φ univ (levelFibre K X {v, a, c})) : InjOn place (uIcc x₀ x₁) := by
  intro x hx x' hx' e
  have hs : Function.Surjective fun w => base (φ w) :=
    Circle.surjective_of_continuous_of_injective
      (h.continuousOn_base.comp_continuous hφ fun w => hφ'.mapsTo (mem_univ w))
      fun w w' e => hφ'.injOn (mem_univ w) (mem_univ w')
        (h.injOn_base (hφ'.mapsTo (mem_univ w)) (hφ'.mapsTo (mem_univ w')) e)
  obtain ⟨y, hy, hp, hf⟩ := h.exists_mem_rim hcard ht hx (hφ'.mapsTo (mem_univ 1))
  obtain ⟨w, hw⟩ :=
    hs ((Circle.exp (2 * π * turn x'))⁻¹ * (Circle.exp (2 * π * turn x) * base (φ 1)))
  obtain ⟨y', hy', hp', hf'⟩ := h.exists_mem_rim hcard ht hx' (hφ'.mapsTo (mem_univ w))
  have hang : angle ξ j y' = angle ξ j y := by
    rw [h.angle_eq y hy, h.angle_eq y' hy', hp, hf, hp', hf']
    simp only at hw
    rw [hw, mul_inv_cancel_left]
  have hy'' : y = y' := (P ξ).injOn_picture (hrim hy) (hrim hy') (by
    rw [h.picture_eq y hy, h.picture_eq y' hy', hp, hp', hang, e])
  rw [← hp, ← hp', hy'']

/-- The ends of two segments at a shared point are opposite. -/
theorem place_eq_of_mem (hc : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X)) {φ : Circle → E}
    (hφ' : BijOn φ univ (levelFibre K X {v, a, c}))
    (h' : IsBandSegment P A v a c η i y₀ y₁ place' turn' base')
    (hv : blockVertex ε F ξ = blockVertex ε F η)
    (hne : (⟨ξ, j⟩ : Σ ξ, BlockBand ε F ξ) ≠ ⟨η, i⟩) {x : ℝ} (hx : x ∈ uIcc x₀ x₁)
    (hx' : x ∈ uIcc y₀ y₁) :
    ∃ up, place x = uprightParam up faceHeight ∧ place' x = uprightParam (!up) faceHeight := by
  obtain ⟨y, hy, hp, -⟩ := h.exists_mem_rim hcard ht hx (hφ'.mapsTo (mem_univ 1))
  have hy' : y ∈ rim η i := (h'.mem_rim_iff y).2 ⟨((h.mem_rim_iff y).1 hy).1, hp ▸ hx'⟩
  by_cases e : ξ = η
  · subst e
    exact absurd ((P ξ).eq_of_mem_rim ((mem_blockArcSet ε F ξ).2 j.2)
      ((mem_blockArcSet ε F ξ).2 i.2) (hc.rim_subset ξ j ((mem_blockArcSet ε F ξ).2 j.2) hy) hy hy')
      fun e' => hne (by obtain rfl : j = i := Subtype.ext e'; rfl)
  · exact hc.exists_meet_ends hT e hv j i hy hy' (hp ▸ h.picture_eq y hy)
      (hp ▸ h'.picture_eq y hy')

/-- Two segments share a point at most. -/
theorem eq_of_mem_inter (hc : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X)) {φ : Circle → E} (hφ : Continuous φ)
    (hφ' : BijOn φ univ (levelFibre K X {v, a, c}))
    (h' : IsBandSegment P A v a c η i y₀ y₁ place' turn' base')
    (hv : blockVertex ε F ξ = blockVertex ε F η)
    (hne : (⟨ξ, j⟩ : Σ ξ, BlockBand ε F ξ) ≠ ⟨η, i⟩) {x x' : ℝ}
    (hx : x ∈ uIcc x₀ x₁ ∩ uIcc y₀ y₁) (hx' : x' ∈ uIcc x₀ x₁ ∩ uIcc y₀ y₁) : x = x' := by
  have hinj := h.injOn_place hcard ht (hc.rim_subset ξ j ((mem_blockArcSet ε F ξ).2 j.2)) hφ hφ'
  have key := fun {r} (hr : r ∈ uIcc x₀ x₁ ∩ uIcc y₀ y₁) =>
    h.place_eq_of_mem hcard ht hc hT hφ' h' hv hne hr.1 hr.2
  by_contra hxx
  have hm : (x + x') / 2 ∈ uIcc x₀ x₁ ∩ uIcc y₀ y₁ := by
    have hI : (uIcc x₀ x₁ ∩ uIcc y₀ y₁).OrdConnected := inferInstance
    refine hI.uIcc_subset hx hx' ?_
    rcases le_total x x' with l | l
    · rw [uIcc_of_le l]; constructor <;> linarith
    · rw [uIcc_of_ge l]; constructor <;> linarith
  obtain ⟨u₁, e₁, -⟩ := key hx
  obtain ⟨u₂, e₂, -⟩ := key hx'
  obtain ⟨u₃, e₃, -⟩ := key hm
  have n₁ : u₁ ≠ u₂ := fun e => hxx (hinj hx.1 hx'.1 (by rw [e₁, e₂, e]))
  have n₂ : u₁ ≠ u₃ := fun e => hxx (by linarith [hinj hx.1 hm.1 (by rw [e₁, e₃, e])])
  have n₃ : u₂ ≠ u₃ := fun e => hxx (by linarith [hinj hx'.1 hm.1 (by rw [e₂, e₃, e])])
  cases u₁ <;> cases u₂ <;> cases u₃ <;> simp at n₁ n₂ n₃

end IsBandSegment

variable {v a c : E} (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
include h

/-- A band has a segment, running some way. -/
theorem IsCornerPictures.exists_segment_path
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) {ξ : RowBlock ε F}
    (hv : blockVertex ε F ξ = v) (j : BlockBand ε F ξ)
    (hj : (bandTriangle ε F ξ j).1 = {v, a, c}) :
    ∃ x₀ x₁ place turn base, IsBandSegment P A v a c ξ j x₀ x₁ place turn base := by
  subst hv
  obtain ⟨ha, hc, hne, -⟩ := pair_mem_facesAt ht
  obtain ⟨lo, hi, place, β, hlh, hlo, hhi, hpl, hl, hh, hβ, hsub, hmem, hpic, base, hb, hbi,
    hang, hzero⟩ := h.segment ξ j ⟨_, ht⟩ hj.symm
  have hu := hends _ ⟨_, ht⟩
  have hor : ∀ e : Finset E, e ∈ facesAt K X (blockVertex ε F ξ) 2 →
      e ⊆ ({blockVertex ε F ξ, a, c} : Finset E) →
        e = (ends _ ⟨_, ht⟩ false).1 ∨ e = (ends _ ⟨_, ht⟩ true).1 := fun e he hsub =>
    eq_or_eq_of_subset he (ends _ _ false).2 (ends _ _ true).2 (hsub.trans hu.symm.subset)
  rcases hor _ ha (fun u => by simp; tauto) with ea | ea <;>
    rcases hor _ hc (fun u => by simp; tauto) with ec | ec
  · exact absurd (ea.trans ec.symm) hne
  · rw [← ea, ← ec] at hmem hpic hang
    exact ⟨lo, hi, place, β, base, hlh, hlo, hhi, hpl, hl, hh, hβ, hsub, hmem, hpic, hb, hbi,
      hang, hzero⟩
  · have hp : ∀ y, pathPlace K {blockVertex ε F ξ, a, c} (ends _ ⟨_, ht⟩ false).1
        (ends _ ⟨_, ht⟩ true).1 y = 1 - pathPlace K {blockVertex ε F ξ, a, c}
          {blockVertex ε F ξ, a} {blockVertex ε F ξ, c} y := fun y => by
      rw [← ea, ← ec, pathPlace_swap]
    have hI : ∀ r, r ∈ uIcc (1 - lo) (1 - hi) ↔ 1 - r ∈ uIcc lo hi := fun r => by
      simp only [mem_uIcc]
      constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
        first
          | (left; constructor <;> linarith)
          | (right; constructor <;> linarith)
    simp only [hp] at hmem hpic hang
    refine ⟨1 - lo, 1 - hi, fun r => place (1 - r), fun r => β (1 - r), base,
      fun e => hlh (by linarith), ⟨by linarith [hlo.2], by linarith [hlo.1]⟩,
      ⟨by linarith [hhi.2], by linarith [hhi.1]⟩, ?_, by simpa using hl, by simpa using hh,
      hβ.comp (by fun_prop), by simpa using hsub, fun y => by simp only [hmem, hI], hpic, hb, hbi,
      hang, hzero⟩
    exact hpl.comp (by fun_prop) fun r hr => (hI r).1 hr
  · exact absurd (ea.trans ec.symm) hne

variable (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hT : IsSpineComplex (restrict K X))
  (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
include hcard hT hends

/-- At the middle of `v a` a band starts. -/
theorem IsCornerPictures.exists_segment_start (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3)
    (hε : ε.toFun ![v, a, c] = 1) {z : E} (hz : z ∈ levelFibre K X {v, a, c}) :
    ∃ ξ, blockVertex ε F ξ = v ∧ ∃ j : BlockBand ε F ξ, (bandTriangle ε F ξ j).1 = {v, a, c} ∧
      ∃ x₀ x₁ place turn base,
        IsBandSegment P A v a c ξ j x₀ x₁ place turn base ∧ x₀ < x₁ := by
  obtain ⟨ha, hc, -, hu⟩ := pair_mem_facesAt ht
  obtain ⟨y, hy, hp, -⟩ :=
    IsBandSegment.exists_point (v := v) (a := a) (c := c) hcard ht ⟨le_rfl, zero_le_one⟩ hz
  have hye : y ∈ levelFibre K X {v, a} :=
    (mem_levelFibre_iff_pathPlace hcard ht ha hc hu hy).2 hp
  have hn : IsNode (restrict K X) v a := by
    by_cases hs : (restrict K X).IsSingularEdge v a
    · exact .inl hs
    · exact .inr (isRegularEdge_of_isOrderedFace (isOrderedFace_of_eq_one ε hε) hs)
  obtain ⟨⟨ξ, k⟩, hk, hkey⟩ := (existsUnique_fingerKey_node ε F hT hn).exists
  obtain rfl : v = blockVertex ε F ξ := fst_eq_blockVertex ε F hk hkey
  have hf : y ∈ face (blockSide ε F ξ k).1 := (h.face_edge ξ k hk a hkey).symm ▸ hye
  have hyr : y ∈ reg ξ := h.face_subset ξ k hk hf
  obtain ⟨j, hj, hr⟩ := h.exists_rim ξ _ ht.1 ht.2.2 y ⟨hyr, hy.2⟩
  obtain ⟨x₀, x₁, place, turn, base, hs⟩ := h.exists_segment_path hends ht rfl j hj
  refine ⟨ξ, rfl, j, hj, x₀, x₁, place, turn, base, hs, ?_⟩
  have hx := ((hs.mem_rim_iff y).1 hr).2
  rw [hp] at hx
  obtain ⟨up, m, hend, -, he⟩ := (P ξ).exists_slot_place hk
    ((mem_blockArcSet ε F ξ).2 j.2) hyr hr hf (hs.picture_eq y hr)
  rw [BlockPattern.arcs_endAt] at hend
  have hdir := toFun_of_edgeBand ε F hT (ξ := ξ) (j := j) (b := up)
    (show fingerKey ε F ξ ((blockPattern ε F ξ).endAt j up).1 = _ by rw [hend]; exact hkey) hj
  rw [hε] at hdir
  cases up
  swap
  · simp at hdir
  rw [hp] at he
  refine hs.ne.lt_or_gt.resolve_right fun hlt => ?_
  have : x₁ = 0 := le_antisymm
    ((mem_uIcc.1 hx).elim (fun h => absurd (hs.mem₁.1.trans_lt hlt) (not_lt.2 h.1)) fun h => h.1)
    hs.mem₁.1
  have h1 := hs.le₁
  rw [this, he] at h1
  norm_num [uprightParam] at h1

/-- **The segments run forwards**: from the middle of `v a` to that of `v c`. -/
theorem IsCornerPictures.exists_bandSegment {φ : Circle → E} (hφ : Continuous φ)
    (hφ' : BijOn φ univ (levelFibre K X {v, a, c}))
    (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) (hε : ε.toFun ![v, a, c] = 1)
    {ξ : RowBlock ε F} (hv : blockVertex ε F ξ = v) (j : BlockBand ε F ξ)
    (hj : (bandTriangle ε F ξ j).1 = {v, a, c}) :
    ∃ x₀ x₁ place turn base, IsBandSegment P A v a c ξ j x₀ x₁ place turn base ∧ x₀ < x₁ := by
  classical
  have := finite_rowBlock ε F hT
  let ι := {p : Σ η : RowBlock ε F, BlockBand ε F η //
    blockVertex ε F p.1 = v ∧ (bandTriangle ε F p.1 p.2).1 = {v, a, c}}
  choose l r place turn base hs using fun p : ι => h.exists_segment_path hends ht p.2.1 p.1.2 p.2.2
  let U : Set ℝ := ⋃ p ∈ {p : ι | l p < r p}, uIcc (l p) (r p)
  let W : Set ℝ := ⋃ p ∈ {p : ι | r p < l p}, uIcc (l p) (r p)
  have hfin : ∀ s : Set ι, s.Finite := fun s => s.toFinite
  have hU : IsClosed U := (hfin _).isClosed_biUnion fun p _ => isClosed_Icc
  have hW : IsClosed W := (hfin _).isClosed_biUnion fun p _ => isClosed_Icc
  have hz := hφ'.mapsTo (mem_univ 1)
  have hcov : Icc (0 : ℝ) 1 ⊆ U ∪ W := fun x hx => by
    obtain ⟨y, hy, hp, -⟩ := IsBandSegment.exists_point (v := v) (a := a) (c := c) hcard ht hx hz
    obtain ⟨η, hη, hyη⟩ := h.cover v (by
      exact (restrict K X).down_closed ht.1 (by simp) (Finset.singleton_nonempty v)) y hy.1
    obtain ⟨i, hi, hr⟩ := h.exists_rim η _ ht.1 ht.2.2 y ⟨hyη, hy.2⟩
    let p : ι := ⟨⟨η, i⟩, hη, hi⟩
    have hmem : x ∈ uIcc (l p) (r p) := hp ▸ (((hs p).mem_rim_iff y).1 hr).2
    exact (hs p).ne.lt_or_gt.imp (fun hl => mem_biUnion hl hmem) fun hl => mem_biUnion hl hmem
  have hdisj : Disjoint U W := disjoint_left.2 fun x hxU hxW => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxW
    have hpq : (p : Σ η, BlockBand ε F η) ≠ q := fun e => by
      rw [Subtype.ext e] at hp
      exact lt_asymm (show l q < r q from hp) hq
    have hvv : blockVertex ε F p.1.1 = blockVertex ε F q.1.1 := p.2.1.trans q.2.1.symm
    obtain ⟨up, e1, e2⟩ := (hs p).place_eq_of_mem hcard ht h hT hφ' (hs q) hvv hpq hxp hxq
    -- the segments share no more, so the point is an end of both
    have huniq : ∀ w ∈ uIcc (l p) (r p), w ∈ uIcc (l q) (r q) → w = x := fun w hw hw' =>
      (hs p).eq_of_mem_inter hcard ht h hT hφ hφ' (hs q) hvv hpq ⟨hw, hw'⟩ ⟨hxp, hxq⟩
    have hp' : l p < r p := hp
    have hq' : r q < l q := hq
    rw [uIcc_of_le hp'.le] at hxp
    rw [uIcc_of_ge hq'.le] at hxq
    simp only [uIcc_of_le hp'.le, uIcc_of_ge hq'.le] at huniq
    rcases le_or_gt (r p) (l q) with g | g <;> rcases le_or_gt (l p) (r q) with g' | g'
    · -- the first ends where the second ends
      by_cases g'' : r q ≤ r p
      · have a₁ := huniq (r q) ⟨g', g''⟩ ⟨le_rfl, hq'.le⟩
        have a₂ := huniq (r p) ⟨hp'.le, le_rfl⟩ ⟨g'', g⟩
        have b₁ := (hs p).le₁
        have b₂ := (hs q).le₁
        rw [a₂, e1] at b₁
        rw [a₁, e2] at b₂
        cases up
        · norm_num [uprightParam] at b₁
        · norm_num [uprightParam] at b₂
      · linarith [hxp.2, hxq.1]
    · linarith [huniq (l p) ⟨le_rfl, hp'.le⟩ ⟨g'.le, by linarith⟩,
        huniq (r p) ⟨hp'.le, le_rfl⟩ ⟨by linarith, g⟩]
    · linarith [huniq (r q) ⟨g', by linarith⟩ ⟨le_rfl, hq'.le⟩,
        huniq (l q) ⟨by linarith, g.le⟩ ⟨hq'.le, le_rfl⟩]
    · -- the first starts where the second starts
      have g'' : l p ≤ l q := by linarith [hxp.1, hxq.2]
      have a₁ := huniq (l p) ⟨le_rfl, hp'.le⟩ ⟨g'.le, g''⟩
      have a₂ := huniq (l q) ⟨g'', g.le⟩ ⟨hq'.le, le_rfl⟩
      have b₁ := (hs p).le₀
      have b₂ := (hs q).le₀
      rw [a₁, e1] at b₁
      rw [a₂, e2] at b₂
      cases up
      · norm_num [uprightParam] at b₂
      · norm_num [uprightParam] at b₁
  obtain ⟨η, hη, i, hi, x₀, x₁, pl, tu, ba, hst, hlt⟩ :=
    h.exists_segment_start hcard hT hends ht hε hz
  -- the rim fixes the segment
  have same : ∀ (p : ι) {x₀ x₁ pl tu ba}, IsBandSegment P A v a c p.1.1 p.1.2 x₀ x₁ pl tu ba →
      x₀ < x₁ → l p < r p := by
    intro p x₀ x₁ pl tu ba hst hlt
    have hset : uIcc (l p) (r p) = uIcc x₀ x₁ := Set.ext fun w => by
      constructor
      · intro hw
        obtain ⟨y, hy, e, -⟩ := (hs p).exists_mem_rim hcard ht hw hz
        exact e ▸ ((hst.mem_rim_iff y).1 hy).2
      · intro hw
        obtain ⟨y, hy, e, -⟩ := hst.exists_mem_rim hcard ht hw hz
        exact e ▸ (((hs p).mem_rim_iff y).1 hy).2
    refine (hs p).ne.lt_or_gt.resolve_right fun hgt => ?_
    rw [uIcc_of_ge hgt.le, uIcc_of_le hlt.le, Icc_eq_Icc_iff hgt.le] at hset
    obtain ⟨y, hy, e, -⟩ := (hs p).exists_mem_rim hcard ht right_mem_uIcc hz
    have q₁ := (hs p).picture_eq y hy
    rw [hst.picture_eq y hy, e] at q₁
    have := (Prod.ext_iff.1 ((blockPattern ε F p.1.1).arcs.ribbonTube_inj _ _ _ _
      (by rw [Circle.norm_coe]; norm_num) (by rw [Circle.norm_coe]; norm_num)
      (toSphereThree_injective q₁)).2).1
    have b₁ := (hs p).le₁
    have b₂ := hst.le₀
    simp only [← hset.1] at b₂
    linarith
  have hUne : (Icc (0 : ℝ) 1 ∩ U).Nonempty :=
    ⟨_, (hs ⟨⟨η, i⟩, hη, hi⟩).mem₀,
      mem_biUnion (same ⟨⟨η, i⟩, hη, hi⟩ hst hlt) left_mem_uIcc⟩
  let p : ι := ⟨⟨ξ, j⟩, hv, hj⟩
  refine ⟨l p, r p, place p, turn p, base p, hs p, (hs p).ne.lt_or_gt.resolve_right fun hgt => ?_⟩
  obtain ⟨w, -, hw⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc U W hU hW hcov hUne
    ⟨_, (hs p).mem₀, mem_biUnion hgt left_mem_uIcc⟩
  exact disjoint_left.1 hdisj hw.1 hw.2

end Canon.ShadowRow

end
