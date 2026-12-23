/-
The value of the potential between two lines at the points of the boundary.
-/
import Canon.Bridge.Proofs.AnnulusLemma.LineJump

/-!
# The value at the points of the boundary

What the potential between the lines leaves at the boundary triangles has one value round each
vertex that is not a line vertex, so it is a locally constant function of the points of the boundary
without line vertices in their carriers. The potential takes different values at translates of two
tetrahedra at finitely many cosets only, and moves by a constant under the translation.

## Main definitions

* `AnnulusLemma.IsLineFree`: a point without line vertices.
* `AnnulusLemma.pointValue`: the value at a point.

## Main results

* `AnnulusLemma.IsLineJump.pointValue_eq_of_joinedIn`: one value on the paths of such points.
* `AnnulusLemma.IsLineJump.exists_shift`, `AnnulusLemma.IsLineJump.exists_finset_of_ne`: the
  translation and the finitely many cosets.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell Incidence carrier cellCofaces cellFace deckLoopEquiv)
open Canon.SphereTheorem (liftedFaces outside)

attribute [local instance] TorusTheorem.pointOrder

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}

/-- A point over the boundary whose carrier has no line vertex. -/
def IsLineFree (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (L : C(ℝ × ℝ, T))
    (δ : Canon.deckTransformations p) (k : ℤ) {y₀ : T} (γ : Path y₀ ((δ ^ k) • y₀)) (x : T) :
    Prop :=
  p x ∈ manifoldBoundary 3 M ∧ ∀ v ∈ carrier p K ρ x, v ∉ lineVertices p K ρ L δ k γ

variable [FiniteDimensional ℝ E] (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)
  {n : LiftedCell p K ρ 3 → ℚ} {z : hS.system.Orb hS.lineGroup 2 →₀ ℚ}
  {cP cR : hS.system.Orb hS.lineGroup 1 →₀ ℚ}

namespace IsLineSetting

include hS

/-- Outside the middle of the band and the region every point is free. -/
theorem isLineFree_of_notMem {x : T} (hx : p x ∈ manifoldBoundary 3 M) (hm : p x ∉ middle η)
    (hR : p x ∉ R) : IsLineFree p K ρ L δ k γ x :=
  ⟨hx, fun _ hv hl => (hS.mem_of_lineVertex hx hv hl).elim (fun e => hm e.1) fun e => hR e.1⟩

/-- The other lifts of the band are free. -/
theorem isLineFree_of_band {x : T} (hx : p x ∈ range η) (hL : x ∉ range L) :
    IsLineFree p K ρ L δ k γ x :=
  ⟨hS.band_subset hx, fun _ hv hl => (hS.mem_of_lineVertex (hS.band_subset hx) hv hl).elim
    (fun e => hL e.2) fun e => hS.disjoint.le_bot ⟨hx, hS.region_subset e.1⟩⟩

/-- The other lifts of the neighbourhood of the region are free. -/
theorem isLineFree_of_region {x : T} (hx : p x ∈ Rp) (hy : ¬ JoinedIn (p ⁻¹' Rp) y₀ x) :
    IsLineFree p K ρ L δ k γ x :=
  ⟨hS.nbhd_subset hx, fun _ hv hl => (hS.mem_of_lineVertex (hS.nbhd_subset hx) hv hl).elim
    (fun e => hS.disjoint.le_bot ⟨middle_subset_range η e.1, hx⟩) fun e => hy e.2⟩

/-- A boundary point has its carrier in a triangle with a rim. -/
theorem exists_rim_superset {x : T} (hx : p x ∈ manifoldBoundary 3 M) :
    ∃ t : LiftedCell p K ρ 2, hS.system.rim t ≠ 0 ∧ carrier p K ρ x ⊆ t.1 := by
  obtain ⟨t, ht, q, hq⟩ := TorusTheorem.exists_boundaryCell hS.piece.covered hS.piece.image_space
    (hS.mem_outside hx)
  refine ⟨t, (hS.piece.rim_ne_zero_iff (L 0) t).2 (Finset.card_eq_one.2 ⟨q, ?_⟩), ht⟩
  ext y
  rw [TorusTheorem.mem_cellCofaces, hq, Finset.mem_singleton]

/-- A function whose weighted boundary is zero at a triangle off the boundary has one value at
the two sides. -/
theorem eq_of_dhat_eq_zero {f : LiftedCell p K ρ 3 → ℚ} {t : LiftedCell p K ρ 2}
    (h0 : hS.system.rim t = 0)
    (hf : hS.system.dhat 2 (fun q => hS.system.weight q * f q) t = 0) {q q' : LiftedCell p K ρ 3}
    (hq : t.1 ⊆ q.1) (hq' : t.1 ⊆ q'.1) : f q = f q' := by
  rw [← TorusTheorem.mem_cellCofaces hS.piece.covered] at hq hq'
  rcases hS.piece.rim_cases (L 0) t with ⟨a, -, -, hne, -⟩ | ⟨a, b, hab, ha, -⟩
  · exact absurd h0 hne
  · suffices e : f a = f b by
      rw [ha, Finset.mem_insert, Finset.mem_singleton] at hq hq'
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> simp [e]
    rw [hS.piece.dhat_two_apply (L 0), ha, Finset.sum_pair hab] at hf
    change ∑ x ∈ cellCofaces hS.piece.covered 2 t,
      TorusTheorem.cellWeight hS.piece.orientation coord x * cellFace p K ρ coord 2 x t = 0 at h0
    rw [ha, Finset.sum_pair hab] at h0
    have hne : TorusTheorem.cellWeight hS.piece.orientation coord a *
        cellFace p K ρ coord 2 a t ≠ 0 :=
      mul_ne_zero (TorusTheorem.cellWeight_ne_zero _ a) (TorusTheorem.cellFace_ne_zero_iff.2
        ((TorusTheorem.mem_cellCofaces hS.piece.covered).1 (ha ▸ Finset.mem_insert_self a _)))
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show _ * (f a - f b) = 0 by
      linear_combination hf - f b * h0)).resolve_left hne)

end IsLineSetting

/-- The value at a boundary triangle. -/
abbrev triangleValue (n : LiftedCell p K ρ 3 → ℚ) (z : hS.system.Orb hS.lineGroup 2 →₀ ℚ)
    (t : LiftedCell p K ρ 2) : ℚ :=
  hS.piece.rimValue (L 0) n (hS.system.lift hS.lineGroup z) t

/-- The value at a point of the boundary: that of a triangle round its carrier. -/
def pointValue (n : LiftedCell p K ρ 3 → ℚ) (z : hS.system.Orb hS.lineGroup 2 →₀ ℚ) (x : T) : ℚ :=
  if h : ∃ t : LiftedCell p K ρ 2, hS.system.rim t ≠ 0 ∧ carrier p K ρ x ⊆ t.1 then
    triangleValue hS n z h.choose else 0

namespace IsLineJump

variable {hS} (hJ : IsLineJump hS n z cP cR)
include hJ

/-- Off the line vertices the chain has no boundary. -/
theorem dhat_eq_zero {e : LiftedCell p K ρ 1} {v : T} (hv : v ∈ e.1)
    (hl : v ∉ lineVertices p K ρ L δ k γ) :
    hS.system.dhat 1 (hS.system.lift hS.lineGroup z) e = 0 := by
  rw [Incidence.dhat_lift, hJ.boundary]
  show (cP - cR) (hS.system.cls hS.lineGroup e) = 0
  have hP : hS.system.lift hS.lineGroup cP e = 0 :=
    by_contra fun h => hl (Or.inl (hJ.near_band e h v hv))
  have hR : hS.system.lift hS.lineGroup cR e = 0 :=
    by_contra fun h => by
      obtain ⟨j, u, hu⟩ := hJ.near_path e h
      exact hl (Or.inr ⟨j, u, hu v hv⟩)
  rw [Finsupp.sub_apply, show cP (hS.system.cls hS.lineGroup e) = 0 from hP,
    show cR (hS.system.cls hS.lineGroup e) = 0 from hR, sub_zero]

/-- The value at a free point is that of every triangle round its carrier. -/
theorem pointValue_eq {x : T} (hx : IsLineFree p K ρ L δ k γ x) {t : LiftedCell p K ρ 2}
    (ht : hS.system.rim t ≠ 0) (hxt : carrier p K ρ x ⊆ t.1) :
    pointValue hS n z x = triangleValue hS n z t := by
  have hex : ∃ t : LiftedCell p K ρ 2, hS.system.rim t ≠ 0 ∧ carrier p K ρ x ⊆ t.1 := ⟨t, ht, hxt⟩
  rw [pointValue, dif_pos hex]
  obtain ⟨v, hv⟩ := TorusTheorem.carrier_nonempty hS.piece.covered hS.piece.image_space x
  exact hS.piece.rimValue_eq_of_mem (L 0) hJ.jump (v := v)
    (fun e he => hJ.dhat_eq_zero he (hx.2 v hv)) hex.choose_spec.1 ht (hex.choose_spec.2 hv)
    (hxt hv)

/-- A path of free points has one value. -/
theorem pointValue_eq_of_joinedIn {x y : T}
    (h : JoinedIn {w | IsLineFree p K ρ L δ k γ w} x y) :
    pointValue hS n z x = pointValue hS n z y := by
  obtain ⟨Γ, hΓ⟩ := h
  have hl : IsLocallyConstant fun u => pointValue hS n z (Γ u) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
      filter_upwards [(Γ.continuous.tendsto u).eventually (TorusTheorem.eventually_carrier_subset
        hS.piece.covered hS.piece.image_space (Γ u))] with u' hu'
      obtain ⟨t, ht, htu⟩ := hS.exists_rim_superset (hΓ u').1
      rw [hJ.pointValue_eq (hΓ u') ht htu, hJ.pointValue_eq (hΓ u) ht (hu'.trans htu)]
  simpa using hl.apply_eq_of_preconnectedSpace 0 1

/-- **The potential is moved by a constant** along the translation. -/
theorem exists_shift : ∃ χ : ℚ,
    (∀ q : LiftedCell p K ρ 3,
      n ((hS.system.action 3).smul (hS.coreElement ^ k) q) = n q + χ) ∧
    ∀ t : LiftedCell p K ρ 2, hS.system.rim t ≠ 0 →
      triangleValue hS n z ((hS.system.action 2).smul (hS.coreElement ^ k) t) =
        triangleValue hS n z t + χ := by
  let C := hS.system
  let g := hS.coreElement ^ k
  let n' : LiftedCell p K ρ 3 → ℚ := fun q => n ((C.action 3).smul g q)
  have hzinv : ∀ t : C.Cell 2, C.lift hS.lineGroup z (g • t) = C.lift hS.lineGroup z t := fun t =>
    congrArg z (Incidence.cls_smul (Subgroup.mem_zpowers g) t)
  have hmove : ∀ t : C.Cell 2, C.dhat 2 (fun q => C.weight q * n q) (g • t) =
      C.dhat 2 (fun q => C.weight q * n' q) t := fun t => by
    have e := Incidence.dhat_smul (C := C) 2 g⁻¹ (fun q => C.weight q * n q) t
    rw [inv_inv] at e
    rw [← e]
    exact congrArg (C.dhat 2 · t) (funext fun q => by
      show C.weight (g • q) * n (g • q) = C.weight q * n' q
      rw [show C.weight (g • q) = C.weight q from C.weight_smul g q]
      rfl)
  have hlin : ∀ t : C.Cell 2, C.dhat 2 (fun q => C.weight q * (n' q - n q)) t =
      C.dhat 2 (fun q => C.weight q * n' q) t - C.dhat 2 (fun q => C.weight q * n q) t := fun t => by
    simp only [Incidence.dhat, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hadj : ∀ (t : LiftedCell p K ρ 2) (q q' : LiftedCell p K ρ 3), t.1 ⊆ q.1 → t.1 ⊆ q'.1 →
      n' q - n q = n' q' - n q' := by
    intro t q q' hq hq'
    by_cases h0 : C.rim t = 0
    · have h0' : C.rim ((C.action 2).smul g t) = 0 :=
        (Incidence.rim_smul (C := C) g t).trans h0
      exact hS.eq_of_dhat_eq_zero (f := fun q => n' q - n q) h0 ((hlin t).trans (sub_eq_zero.2
        (((hmove t).symm.trans ((hJ.jump _ h0').trans (hzinv t))).trans (hJ.jump t h0).symm)))
        hq hq'
    · have hc := (hS.piece.rim_ne_zero_iff (L 0) t).1 h0
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      rw [← TorusTheorem.mem_cellCofaces hS.piece.covered, ha, Finset.mem_singleton] at hq hq'
      rw [hq, hq']
  rcases isEmpty_or_nonempty (LiftedCell p K ρ 3) with hE | ⟨⟨q₀⟩⟩
  · refine ⟨0, fun q => hE.elim q, fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hS.piece.rim_ne_zero_iff (L 0) t).1 ht)
    exact hE.elim a
  refine ⟨n' q₀ - n q₀, fun q => ?_, fun t ht => ?_⟩
  · have e := hS.piece.eq_of_forall_adjacent hadj q q₀
    show n' q = _
    linarith
  · have hsum : C.dhat 2 (fun q => C.weight q * (n' q - n q)) t = C.rim t * (n' q₀ - n q₀) := by
      show ∑ q ∈ cellCofaces hS.piece.covered 2 t, _ =
        (∑ q ∈ cellCofaces hS.piece.covered 2 t, _) * _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show TorusTheorem.cellWeight hS.piece.orientation coord q * (n' q - n q) *
          cellFace p K ρ coord 2 q t =
        TorusTheorem.cellWeight hS.piece.orientation coord q * cellFace p K ρ coord 2 q t * _
      rw [hS.piece.eq_of_forall_adjacent hadj q q₀]
      ring
    have e1 : C.dhat 2 (fun q => C.weight q * n q) ((C.action 2).smul g t) =
        C.dhat 2 (fun q => C.weight q * n q) t + C.rim t * (n' q₀ - n q₀) :=
      (hmove t).trans (eq_add_of_sub_eq' ((hlin t).symm.trans hsum))
    have e2 : C.lift hS.lineGroup z ((C.action 2).smul g t) = C.lift hS.lineGroup z t := hzinv t
    have e3 : C.rim ((C.action 2).smul g t) = C.rim t := Incidence.rim_smul (C := C) g t
    simp only [triangleValue, IsLiftedPiece.rimValue]
    show (C.dhat 2 (fun q => C.weight q * n q) ((C.action 2).smul g t) -
        C.lift hS.lineGroup z ((C.action 2).smul g t)) / C.rim ((C.action 2).smul g t) =
      (C.dhat 2 (fun q => C.weight q * n q) t - C.lift hS.lineGroup z t) / C.rim t + _
    rw [e1, e2, e3, add_sub_right_comm, add_div]
    exact congrArg _ (mul_div_cancel_left₀ _ ht)

/-- **The potential separates two tetrahedra at finitely many cosets only.** -/
theorem exists_finset_of_ne (q₀ q : LiftedCell p K ρ 3) :
    ∃ F : Finset (FundamentalGroup M (p (L 0))), ∀ g,
      n ((hS.system.action 3).smul g q₀) ≠ n ((hS.system.action 3).smul g q) →
        ∃ f ∈ F, g * f⁻¹ ∈ hS.lineGroup := by
  let Rel : LiftedCell p K ρ 3 → LiftedCell p K ρ 3 → Prop := fun a b =>
    ∃ F : Finset (FundamentalGroup M (p (L 0))), ∀ g,
      n ((hS.system.action 3).smul g a) ≠ n ((hS.system.action 3).smul g b) →
        ∃ f ∈ F, g * f⁻¹ ∈ hS.lineGroup
  have trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c := fun {a b c} ⟨F, h⟩ ⟨F', h'⟩ =>
    ⟨F ∪ F', fun g e => by
      by_cases hab : n ((hS.system.action 3).smul g a) = n ((hS.system.action 3).smul g b)
      · obtain ⟨f, hf, hfg⟩ := h' g (hab ▸ e)
        exact ⟨f, Finset.mem_union_right F hf, hfg⟩
      · obtain ⟨f, hf, hfg⟩ := h g hab
        exact ⟨f, Finset.mem_union_left F' hf, hfg⟩⟩
  have step : ∀ (t : LiftedCell p K ρ 2) (a b : LiftedCell p K ρ 3), t.1 ⊆ a.1 → t.1 ⊆ b.1 →
      Rel a b := by
    intro t a b ha hb
    obtain ⟨F, hF⟩ := Incidence.exists_finset_of_lift_ne z (t : hS.system.Cell 2)
    refine ⟨F, fun g hg => hF g fun h0 => hg ?_⟩
    have hmem : ∀ {x : LiftedCell p K ρ 3}, t.1 ⊆ x.1 →
        ((hS.system.action 2).smul g t : LiftedCell p K ρ 2).1 ⊆
          ((hS.system.action 3).smul g x : LiftedCell p K ρ 3).1 := fun hx =>
      Finset.image_subset_image hx
    by_cases hr : hS.system.rim ((hS.system.action 2).smul g t) = 0
    · exact hS.eq_of_dhat_eq_zero hr ((hJ.jump _ hr).trans h0) (hmem ha) (hmem hb)
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((hS.piece.rim_ne_zero_iff (L 0) _).1 hr)
      have e : ∀ {y : LiftedCell p K ρ 3}, t.1 ⊆ y.1 → (hS.system.action 3).smul g y = x :=
        fun hy => Finset.mem_singleton.1
          (hx ▸ (TorusTheorem.mem_cellCofaces hS.piece.covered).2 (hmem hy))
      rw [e ha, e hb]
  have hR : ∀ q', Rel q₀ q' := fun q' =>
    (hS.piece.eq_of_forall_adjacent (f := fun x => Rel q₀ x)
      (fun t a b ha hb => propext ⟨fun e => trans e (step t a b ha hb),
        fun e => trans e (step t b a hb ha)⟩) q₀ q') ▸
      (⟨∅, fun g e => (e rfl).elim⟩ : Rel q₀ q₀)
  exact hR q

end IsLineJump

end AnnulusLemma
