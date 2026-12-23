/-
Surgery on the diagram of a fundamental shadow link.
-/
import Canon.Lemmas.Checks.ShadowLink.Diagram
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.FundamentalShadowLink.Handles
import Canon.Lemmas.Topology.FundamentalShadowLink.PillowBraid
import Canon.Lemmas.Topology.ReflectedTube

/-!
# Surgery on a diagram

The surgery on a diagram of a fundamental shadow link gives the space of the link with the link in
it, whatever the diagram.  The balls and the tubes along the tree fill one half of the 3-sphere, and
the reflection shows the other half as a second copy.  After the surgery the two copies are joined
by a sphere times an interval for each tube in the second half, wherever these tubes run.  So there
is a doubled block for each vertex of the graph and a sphere times an interval for each edge, with
three strands in it.  Three points of a sphere are moved to any other three by exactly one Möbius
map, which straightens the strands.

## Main results

* `Checks.ShadowLinkDiagram.exists_homeomorph`.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace Checks

variable {g : ℕ} {D : FundamentalShadowLink g}

namespace ShadowLinkGraph

variable (G : ShadowLinkGraph D)

/-- What the gluing does to the triangle along an edge. -/
theorem exists_turn (e : D.ShadowEdge) : ∃ s : Equiv.Perm (Fin 3),
    ∀ k, D.gluing e.1 (G.start e k.succ) = G.stop e (s k).succ := by
  obtain ⟨⟨a, s⟩, h⟩ := Equiv.Perm.decomposeFin.symm.surjective
    ((G.stop e)⁻¹ * D.gluing e.1 * G.start e)
  have h0 : a = 0 := by
    have h1 := congrArg (fun π : Equiv.Perm (Fin 4) => π 0) h
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply, G.start_zero,
      D.gluing_apply] at h1
    rw [h1, ← G.stop_zero]
    exact (G.stop e).symm_apply_apply 0
  subst h0
  refine ⟨s, fun k => ?_⟩
  have h1 := congrArg (fun π : Equiv.Perm (Fin 4) => G.stop e (π k.succ)) h
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Equiv.Perm.mul_apply] at h1
  rw [h1]
  exact ((G.stop e).apply_symm_apply _).symm

/-- A tube meets the balls in its ends. -/
theorem tube_eq_ball_iff (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) (t : I) (x : Fin g × Block) :
    G.tube (e, G.disc w, t) = G.ball x ↔
      t = 0 ∧ x = (e.1.1, permBlock (G.start e) (slab 1 w)) ∨
        t = 1 ∧ x = ((D.partner e.1).1, permBlock (G.stop e) (slab 1 w)) := by
  constructor
  · intro h
    rcases G.eq_of_tube_eq_ball _ _ _ _ h with rfl | rfl
    · exact Or.inl ⟨rfl, G.injective_ball (h.symm.trans (G.tube_zero e w))⟩
    · exact Or.inr ⟨rfl, G.injective_ball (h.symm.trans (G.tube_one e w))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact G.tube_zero e w
    · exact G.tube_one e w

/-- The balls and the tubes along the tree, apart. -/
abbrev Part : Type := Fin g × Block ⊕ {e : D.ShadowEdge // e.1 ∈ G.tree} × closedBall (0 : ℂ) 1 × I

/-- The points of the balls and of the tubes along the tree. -/
def toTreePart : C(G.Part, G.treePart) where
  toFun := Sum.elim (fun x => ⟨G.ball x, Or.inl ⟨x, rfl⟩⟩)
    fun x => ⟨G.tube (x.1.1, x.2), Or.inr ⟨_, x.1.2, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.sumElim (G.ball.continuous.subtype_mk _) (Continuous.subtype_mk ?_ _)
    exact G.tube.continuous.comp (by fun_prop)

/-- They fill `treePart`. -/
theorem surjective_toTreePart : Function.Surjective G.toTreePart := by
  rintro ⟨_, ⟨x, rfl⟩ | ⟨⟨e, z, t⟩, he, rfl⟩⟩
  · exact ⟨Sum.inl x, rfl⟩
  · exact ⟨Sum.inr (⟨e, he⟩, z, t), rfl⟩

/-- `treePart` is glued from them. -/
theorem isQuotientMap_toTreePart : IsQuotientMap G.toTreePart :=
  G.toTreePart.continuous.isClosedMap.isQuotientMap G.toTreePart.continuous G.surjective_toTreePart

instance : CompactSpace G.treePart := G.surjective_toTreePart.compactSpace G.toTreePart.continuous

/-- The points of the parts on the faces of the tetrahedra and on the walls of the tubes. -/
def Part.IsFace : G.Part → Prop :=
  Sum.elim (fun x => ∃ k, x.2.1 k = 0) fun x => ‖(x.2.1 : ℂ)‖ = 1

/-- The points of the boundary of a disc in the coordinates of the triangle. -/
theorem norm_eq_one_iff (z : closedBall (0 : ℂ) 1) :
    ‖(z : ℂ)‖ = 1 ↔ ∃ k, (G.disc.symm z).1 k = 0 := by
  rw [← G.norm_disc_eq_one_iff, G.disc.apply_symm_apply]

end ShadowLinkGraph

namespace ShadowLinkDiagram

variable (R : ShadowLinkDiagram D)

/-- The braid in a tube in the coordinates of the triangle, drawn apart if a circle runs around
it. -/
def strand (e : D.ShadowEdge) (k : Fin 3) : C(I, stdSimplex ℝ (Fin 3)) where
  toFun t := open Classical in R.disc.symm <| if e.1 ∈ R.tree then R.braid e k t
    else ⟨R.braid e k t / TubeSurgery.waist t, by
      have h := TubeSurgery.waist_pos t
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
        div_le_one h]
      exact R.norm_braid_le e k t⟩
  continuous_toFun := by
    refine R.disc.symm.continuous.comp ?_
    by_cases h : e.1 ∈ R.tree
    · simp only [h, if_true]
      exact (R.braid e k).continuous
    · simp only [h, if_false]
      refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun t => ?_) _
      · exact continuous_subtype_val.comp (R.braid e k).continuous
      · unfold TubeSurgery.waist
        fun_prop
      · exact Complex.ofReal_ne_zero.2 (TubeSurgery.waist_pos t).ne'

/-- Along the tree the braid stays as it is. -/
theorem disc_strand_of_mem {e : D.ShadowEdge} (h : e.1 ∈ R.tree) (k : Fin 3) (t : I) :
    R.disc (R.strand e k t) = R.braid e k t :=
  (R.disc.apply_symm_apply _).trans (if_pos h)

/-- Inside the circles the braid is that of the diagram. -/
theorem disc_strand_of_notMem {e : D.ShadowEdge} (h : e.1 ∉ R.tree) (k : Fin 3) (t : I) :
    TubeSurgery.inside (R.disc (R.strand e k t)) t = (R.braid e k t, t) := by
  have h1 : (R.disc (R.strand e k t) : ℂ) = R.braid e k t / TubeSurgery.waist t :=
    congrArg Subtype.val ((R.disc.apply_symm_apply _).trans (if_neg h))
  refine Prod.ext (Subtype.ext ?_) rfl
  change (TubeSurgery.waist t : ℂ) * R.disc (R.strand e k t) = _
  rw [h1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (TubeSurgery.waist_pos t).ne')]

/-- At the ends of the tubes nothing is moved. -/
theorem disc_strand_of_end (e : D.ShadowEdge) (k : Fin 3) {t : I} (ht : t = 0 ∨ t = 1) :
    R.disc (R.strand e k t) = R.braid e k t := by
  by_cases h : e.1 ∈ R.tree
  · exact R.disc_strand_of_mem h k t
  · refine Eq.trans (Subtype.ext ?_) (congrArg Prod.fst (R.disc_strand_of_notMem h k t))
    change _ = (TubeSurgery.waist t : ℂ) * _
    rw [TubeSurgery.waist_eq_one.2 ht, Complex.ofReal_one, one_mul]

/-- The movement of the doubled triangle along an edge that follows the braid. -/
theorem exists_isotopy (e : D.ShadowEdge) {s : Equiv.Perm (Fin 3)}
    (hs : ∀ k, D.gluing e.1 (R.start e k.succ) = R.stop e (s k).succ) :
    ∃ Ψ : I × Pillow ≃ₜ I × Pillow, (∀ y, (Ψ y).1 = y.1) ∧ (∀ x, Ψ (0, x) = (0, x)) ∧
      (∀ x, Ψ (1, x) = (1, Pillow.turn s x)) ∧
      ∀ t k, Ψ (t, Pillow.corner k) = (t, Pillow.ofLayer false (R.strand e k t)) := by
  have hinj : ∀ t, Function.Injective fun k => R.strand e k t := fun t k k' h => by
    refine R.injective_braid e t ?_
    by_cases he : e.1 ∈ R.tree
    · exact (R.disc_strand_of_mem he k t).symm.trans
        ((congrArg R.disc h).trans (R.disc_strand_of_mem he k' t))
    · have h5 := R.disc_strand_of_notMem he k t
      rw [show R.strand e k t = R.strand e k' t from h, R.disc_strand_of_notMem he k' t] at h5
      exact (Prod.mk.inj h5).1.symm
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := Pillow.exists_isotopy_of_braid s (R.strand e) hinj
    (fun k => congrArg Subtype.val (R.disc.injective
      ((R.disc_strand_of_end e k (Or.inl rfl)).trans (R.braid_zero e k))))
    fun k => congrArg Subtype.val (R.disc.injective
      ((R.disc_strand_of_end e k (Or.inr rfl)).trans (R.braid_one e k (s k) (hs k))))
  refine ⟨Ψ, h1, h2, h3, fun t k => Prod.ext (h1 _) ?_⟩
  have h5 := Pillow.ofLayer_base (Ψ (t, Pillow.corner k)).2
  rw [decide_eq_false (not_lt.2 (h4 t k).2)] at h5
  rw [← h5]
  exact congrArg (Pillow.ofLayer false) (Subtype.ext (h4 t k).1)

/-- The handles in the space of the link that follow the tubes and the braids of the diagram. -/
def handles : D.Handles where
  start := R.start
  stop := R.stop
  start_zero := R.start_zero
  stop_zero := R.stop_zero
  side := R.mirror
  sign_eq_iff := R.sign_eq_iff
  turn e := (R.exists_turn e).choose
  gluing_start e := (R.exists_turn e).choose_spec
  isotopy e := (R.exists_isotopy e (R.exists_turn e).choose_spec).choose
  isotopy_fst e := (R.exists_isotopy e (R.exists_turn e).choose_spec).choose_spec.1
  isotopy_zero e := (R.exists_isotopy e (R.exists_turn e).choose_spec).choose_spec.2.1
  isotopy_one e := (R.exists_isotopy e (R.exists_turn e).choose_spec).choose_spec.2.2.1

/-- The two copies of the balls and of the tubes along the tree in the space of the link. -/
def partMap (b : Bool) : C(R.Part, D.Space) where
  toFun := Sum.elim (R.handles.core b)
    fun x => R.handles.handle (x.1.1, R.disc.symm x.2.1, x.2.2, b)
  continuous_toFun := by
    refine (R.handles.core b).continuous.sumElim (R.handles.handle.continuous.comp ?_)
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((R.disc.symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))

/-- A tube meets the doubled blocks as it meets the balls. -/
theorem handle_eq_core_iff (e : D.ShadowEdge) (z : closedBall (0 : ℂ) 1) (t : I) (b b' : Bool)
    (x : Fin g × Block) : R.handles.handle (e, R.disc.symm z, t, b) = R.handles.core b' x ↔
      R.tube (e, z, t) = R.ball x ∧ (b = b' ∨ ‖(z : ℂ)‖ = 1) := by
  rw [R.handles.handle_eq_core_iff, R.norm_eq_one_iff, ← R.disc.apply_symm_apply z,
    R.tube_eq_ball_iff, R.disc.apply_symm_apply]
  rfl

/-- At the end of a tube the faces of the ball continue the wall of the tube. -/
theorem exists_eq_zero_iff {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1} {t : I}
    {x : Fin g × Block} (h : R.tube (e, z, t) = R.ball x) :
    (∃ k, x.2.1 k = 0) ↔ ‖(z : ℂ)‖ = 1 := by
  rw [← R.disc.apply_symm_apply z, R.tube_eq_ball_iff] at h
  rw [R.norm_eq_one_iff]
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact exists_permBlock_slab_eq_zero_iff

/-- **The two copies** meet on the faces and the walls. -/
theorem partMap_eq_iff (b b' : Bool) (x y : R.Part) : R.partMap b x = R.partMap b' y ↔
    R.toTreePart x = R.toTreePart y ∧ (b = b' ∨ ShadowLinkGraph.Part.IsFace _ x) := by
  rw [Subtype.ext_iff]
  rcases x with x | ⟨e, z, t⟩ <;> rcases y with y | ⟨e', z', t'⟩
  · refine (R.handles.core_eq_core_iff b b' x y).trans (and_congr_left' ?_)
    exact R.injective_ball.eq_iff.symm
  · refine eq_comm.trans ((R.handle_eq_core_iff e'.1 z' t' b' b x).trans ?_)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, h2.imp Eq.symm (R.exists_eq_zero_iff h1).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, h2.imp Eq.symm (R.exists_eq_zero_iff h1.symm).1⟩
  · exact R.handle_eq_core_iff e.1 z t b b' y
  · refine (R.handles.handle_eq_handle_iff _ _ _ _ _ _ b b').trans ?_
    rw [← R.norm_eq_one_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain rfl := R.disc.symm.injective h2
      obtain rfl := h3
      exact ⟨congrArg (fun e => R.tube (e, z, t)) h1, h4⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h1, h3⟩ := Prod.mk.inj (R.injective_tube h1)
      obtain ⟨h3, h4⟩ := Prod.mk.inj h3
      exact ⟨h1, congrArg R.disc.symm h3, h4, h2⟩

/-- The copies of `treePart` in the space of the link. -/
def treeMap (b : Bool) : C(R.treePart, D.Space) :=
  IsQuotientMap.lift R.isQuotientMap_toTreePart (R.partMap b) fun x y h =>
    (R.partMap_eq_iff b b x y).2 ⟨h, Or.inl rfl⟩

/-- Their points. -/
theorem treeMap_toTreePart (b : Bool) (x : R.Part) :
    R.treeMap b (R.toTreePart x) = R.partMap b x :=
  congrArg (fun f : C(R.Part, D.Space) => f x)
    (IsQuotientMap.lift_comp R.isQuotientMap_toTreePart (R.partMap b) fun x y h =>
      (R.partMap_eq_iff b b x y).2 ⟨h, Or.inl rfl⟩)

/-- The ends of the tubes off the tree lie on the boundary of `treePart`. -/
theorem outerTube_mem_treeBoundary (e : {e : D.ShadowEdge // e.1 ∉ R.tree})
    (z : closedBall (0 : ℂ) 1) {t : I} (ht : t = 0 ∨ t = 1) :
    R.outerTube (e, z, t) ∈ R.treeBoundary := by
  have h (v : Fin g) (π : Equiv.Perm (Fin 4)) (hv : (v, π 0) ∉ R.tree) (w : stdSimplex ℝ (Fin 3)) :
      R.ball (v, permBlock π (slab 1 w)) ∈ R.treeBoundary :=
    Or.inl ⟨_, Or.inr ⟨π 0, hv, (permBlock_slab_zero _ _ _).trans (by norm_num)⟩, rfl⟩
  obtain ⟨w, rfl⟩ := R.disc.surjective z
  rcases ht with rfl | rfl
  · refine (R.tube_zero e.1 w).symm ▸ h _ _ ?_ w
    rw [R.start_zero]
    exact e.2
  · refine (R.tube_one e.1 w).symm ▸ h _ _ ?_ w
    rw [R.stop_zero]
    exact fun h => e.2 (D.partner_partner e.1.1 ▸ R.partner_mem _ h)

/-- The boundary belongs to `treePart`. -/
theorem treeBoundary_subset : R.treeBoundary ⊆ R.treePart :=
  union_subset_union (image_subset_range _ _) (image_mono fun _ h => h.1)

/-- The tubes off the tree meet `treePart` in their ends. -/
theorem outerTube_mem_treePart_iff (e : {e : D.ShadowEdge // e.1 ∉ R.tree})
    (z : closedBall (0 : ℂ) 1) (t : I) :
    R.outerTube (e, z, t) ∈ R.treePart ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨⟨e', z', t'⟩, he, h⟩)
    · exact R.eq_of_tube_eq_ball _ _ _ _ hx.symm
    · exact (e.2 ((Prod.mk.inj (R.injective_tube h)).1 ▸ he)).elim
  · exact fun ht => R.treeBoundary_subset (R.outerTube_mem_treeBoundary e z ht)

/-- The reflection fixes the boundary. -/
theorem reflection_eq_self {s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : s ∈ R.treeBoundary) : R.reflection s = s :=
  (R.reflection_eq_iff s (R.treeBoundary_subset h) s (R.treeBoundary_subset h)).2 ⟨rfl, h⟩

/-- The tubes off the tree lie in the second half. -/
theorem reflection_outerTube_mem
    (x : {e : D.ShadowEdge // e.1 ∉ R.tree} × closedBall (0 : ℂ) 1 × I) :
    R.reflection (R.outerTube x) ∈ R.treePart := by
  by_cases h : R.outerTube x ∈ R.treePart
  · rwa [R.reflection_eq_self (R.outerTube_mem_treeBoundary x.1 x.2.1
      ((R.outerTube_mem_treePart_iff _ _ _).1 h))]
  · exact (R.mem_or_reflection_mem _).resolve_left h

/-- The reflections of the tubes off the tree. -/
def innerTube : C({e : D.ShadowEdge // e.1 ∉ R.tree} × closedBall (0 : ℂ) 1 × I, R.treePart) where
  toFun x := ⟨R.reflection (R.outerTube x), R.reflection_outerTube_mem x⟩
  continuous_toFun := (R.reflection.continuous.comp R.outerTube.continuous).subtype_mk _

/-- At their ends they are the tubes themselves. -/
theorem innerTube_of_end (e : {e : D.ShadowEdge // e.1 ∉ R.tree}) (z : closedBall (0 : ℂ) 1) {t : I}
    (ht : t = 0 ∨ t = 1) : (R.innerTube (e, z, t)).1 = R.outerTube (e, z, t) :=
  R.reflection_eq_self (R.outerTube_mem_treeBoundary e z ht)

/-- The reflection of a tube meets the boundary in its ends. -/
theorem innerTube_mem_treeBoundary_iff (e : {e : D.ShadowEdge // e.1 ∉ R.tree})
    (z : closedBall (0 : ℂ) 1) (t : I) :
    (R.innerTube (e, z, t)).1 ∈ R.treeBoundary ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    rw [← R.outerTube_mem_treePart_iff e z t, ← R.reflection_reflection (R.outerTube (e, z, t))]
    have h1 := R.reflection_eq_self h
    exact h1.symm ▸ R.treeBoundary_subset h
  · intro ht
    rw [R.innerTube_of_end e z ht]
    exact R.outerTube_mem_treeBoundary e z ht

/-- They are disjoint. -/
theorem injective_innerTube : Function.Injective R.innerTube := fun _ _ h =>
  R.injective_outerTube ((R.reflection_reflection _).symm.trans
    ((congrArg R.reflection (congrArg Subtype.val h)).trans (R.reflection_reflection _)))

/-- The reflections of the open tubes are open in `treePart`. -/
theorem isOpen_image_innerTube : IsOpen (R.innerTube '' {x | ‖(x.2.1 : ℂ)‖ < 1}) := by
  have hfix : ∀ s ∈ R.treePart, R.reflection s ∈ R.treePart → R.reflection s = s := fun s h h' =>
    ((R.reflection_eq_iff s h _ h').1 rfl).1.symm
  have h := ReflectedTube.isOpen_of_reflection (isCompact_iff_compactSpace.2 inferInstance).isClosed
    R.reflection_reflection R.mem_or_reflection_mem hfix R.injective_outerTube
    R.outerTube_mem_treePart_iff
  convert h using 1
  ext k
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (R.reflection_reflection _).symm⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, Subtype.ext ((congrArg R.reflection h).trans (R.reflection_reflection _))⟩

/-- A triangle at an end off the tree is the end of a tube. -/
theorem exists_innerTube_eq {x : Fin g × Block} {i : Fin 4} (hi : (x.1, i) ∉ R.tree)
    (hx : x.2.1 i = 2 / 3) : ∃ e z t, (R.innerTube (e, z, t)).1 = R.ball x := by
  obtain ⟨v, p⟩ := x
  rcases Handles.mem_firstEnds_or (D := D) (v, i) with h | h
  · obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := R.start ⟨(v, i), h⟩) (p := p)
      ((congrArg p.1 (R.start_zero _)).trans hx)
    exact ⟨⟨⟨(v, i), h⟩, hi⟩, R.disc w, 0, (R.innerTube_of_end _ _ (Or.inl rfl)).trans
      (R.tube_zero _ w)⟩
  · have h1 : D.partner (D.partner (v, i)) = (v, i) := D.partner_partner _
    have hi' : D.partner (v, i) ∉ R.tree := fun h2 => hi (h1 ▸ R.partner_mem _ h2)
    obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := R.stop ⟨D.partner (v, i), h⟩) (p := p)
      ((congrArg p.1 ((R.stop_zero _).trans (by rw [h1]))).trans hx)
    refine ⟨⟨⟨D.partner (v, i), h⟩, hi'⟩, R.disc w, 1, (R.innerTube_of_end _ _ (Or.inr rfl)).trans
      ((R.tube_one _ w).trans ?_)⟩
    simp only [h1]

/-- The faces and the walls are the boundary of `treePart` without the open ends of the tubes. -/
theorem isFace_iff (x : R.Part) : ShadowLinkGraph.Part.IsFace _ x ↔
    (R.toTreePart x).1 ∈ R.treeBoundary ∧
      R.toTreePart x ∉ R.innerTube '' {x | ‖(x.2.1 : ℂ)‖ < 1} := by
  constructor
  · intro hx
    have hb : (R.toTreePart x).1 ∈ R.treeBoundary := by
      rcases x with x | x
      · exact Or.inl ⟨x, Or.inl hx, rfl⟩
      · exact Or.inr ⟨(x.1.1, x.2), ⟨x.1.2, hx⟩, rfl⟩
    refine ⟨hb, ?_⟩
    rintro ⟨⟨e, z, t⟩, hz, h⟩
    have h1 := (R.innerTube_mem_treeBoundary_iff e z t).1 (h ▸ hb)
    have h2 := (R.innerTube_of_end e z h1).symm.trans (congrArg Subtype.val h)
    rcases x with x | x
    · exact hz.ne ((R.exists_eq_zero_iff h2).1 hx)
    · exact e.2 ((Prod.mk.inj (R.injective_tube h2)).1 ▸ x.1.2)
  · rintro ⟨hb, hx⟩
    rcases x with x | ⟨e, z, t⟩
    · have hb' := hb
      rcases hb with ⟨y, hy, h⟩ | ⟨⟨e, z, t⟩, ⟨-, hz⟩, h⟩
      · obtain rfl := R.injective_ball h
        refine hy.elim id fun ⟨i, hi, hp⟩ => ?_
        obtain ⟨e, z, t, h1⟩ := R.exists_innerTube_eq hi hp
        by_contra h2
        refine hx ⟨(e, z, t), lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun hz => h2 ?_,
          Subtype.ext h1⟩
        have h3 := (R.innerTube_mem_treeBoundary_iff e z t).1 (h1.symm ▸ hb')
        exact (R.exists_eq_zero_iff ((R.innerTube_of_end e z h3).symm.trans h1)).2 hz
      · exact (R.exists_eq_zero_iff h).2 hz
    · rcases hb with ⟨y, hy, h⟩ | ⟨y, ⟨-, hz⟩, h⟩
      · refine hy.elim (R.exists_eq_zero_iff h.symm).1 fun ⟨i, hi, hp⟩ => (hi ?_).elim
        obtain ⟨w, rfl⟩ := R.disc.surjective z
        rcases (R.tube_eq_ball_iff _ _ _ _).1 h.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · replace hp : (permBlock (R.start e.1) (slab 1 w)).1 i = 2 / 3 := hp
          obtain rfl := eq_of_permBlock_slab (by rw [hp]; norm_num)
          rw [R.start_zero]
          exact e.2
        · replace hp : (permBlock (R.stop e.1) (slab 1 w)).1 i = 2 / 3 := hp
          obtain rfl := eq_of_permBlock_slab (by rw [hp]; norm_num)
          rw [R.stop_zero]
          exact R.partner_mem _ e.2
      · obtain rfl := R.injective_tube h
        exact hz

/-- **The surgery on the diagram gives the space of the link.** -/
theorem exists_homeomorph_treeMap [T2Space D.Space] : ∃ F : R.Surgery ≃ₜ D.Space,
    (∀ (s : R.treePart) h, F (DehnFilling.ofSpace _ ⟨s, h⟩) = R.treeMap false s) ∧
    ∀ e z t h, F (DehnFilling.ofSpace _ ⟨R.outerTube (e, TubeSurgery.inside z t), h⟩) =
      R.handles.handle (e.1, R.disc.symm z, t, false) := by
  let down : C(R.treePart, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨_, continuous_subtype_val⟩
  let up := R.reflection.comp down
  have hup : Function.Injective up := fun s s' h => Subtype.ext
    ((R.reflection_reflection _).symm.trans
      ((congrArg R.reflection h).trans (R.reflection_reflection _)))
  have hout : ∀ x, up (R.innerTube x) = R.outerTube x := fun x => R.reflection_reflection _
  let P : C({e : D.ShadowEdge // e.1 ∉ R.tree} × closedBall (0 : ℂ) 1 × I × Bool, D.Space) :=
    ⟨fun x => R.handles.handle (x.1.1, R.disc.symm x.2.1, x.2.2),
      R.handles.handle.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((R.disc.symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))⟩
  have key : ∀ N hN, N = TubeSurgery.meridianTube up R.innerTube →
      ∃ F : DehnFilling (LinkTubularNeighborhood.surgeryGluing N hN fun _ => 1) ≃ₜ D.Space,
        (∀ q h, F (DehnFilling.ofSpace _ ⟨down q, h⟩) = R.treeMap false q) ∧
        ∀ i z t h, F (DehnFilling.ofSpace _ ⟨up (R.innerTube (i, TubeSurgery.inside z t)), h⟩) =
          P (i, z, t, false) := by
    rintro _ _ rfl
    refine TubeSurgery.exists_homeomorph_dehnFilling (R := {s : R.treePart | s.1 ∈ R.treeBoundary})
      hup Subtype.val_injective ?_ (fun s s' => ?_) R.injective_innerTube
      R.innerTube_mem_treeBoundary_iff R.isOpen_image_innerTube (J := R.treeMap) (P := P)
      (fun b b' s s' => ?_) (fun e e' z z' t t' b b' => ?_) (fun e z t b b' s => ?_) fun x => ?_
    · refine eq_univ_of_forall fun s =>
        (R.mem_or_reflection_mem s).symm.imp (fun h => ?_) fun h => ?_
      · exact ⟨⟨_, h⟩, R.reflection_reflection s⟩
      · exact ⟨⟨_, h⟩, rfl⟩
    · exact (R.reflection_eq_iff _ s.2 _ s'.2).trans (and_congr_left' Subtype.ext_iff.symm)
    · obtain ⟨x, rfl⟩ := R.surjective_toTreePart s
      obtain ⟨y, rfl⟩ := R.surjective_toTreePart s'
      rw [treeMap_toTreePart, treeMap_toTreePart, partMap_eq_iff, isFace_iff]
      rfl
    · refine (R.handles.handle_eq_handle_iff e.1 e'.1 _ _ t t' b b').trans ?_
      rw [← R.norm_eq_one_iff, R.disc.symm.injective.eq_iff]
      exact and_congr_left' Subtype.val_inj
    · obtain ⟨x | ⟨e', z', t'⟩, rfl⟩ := R.surjective_toTreePart s
      · rw [treeMap_toTreePart]
        refine (R.handle_eq_core_iff e.1 z t b b' x).trans ?_
        constructor
        · rintro ⟨h, h'⟩
          have ht := R.eq_of_tube_eq_ball _ _ _ _ h
          exact ⟨ht, Subtype.ext ((R.innerTube_of_end e z ht).trans h), h'⟩
        · rintro ⟨ht, h, h'⟩
          exact ⟨(R.innerTube_of_end e z ht).symm.trans (congrArg Subtype.val h), h'⟩
      · rw [treeMap_toTreePart]
        refine iff_of_false (fun h => ?_) fun ⟨ht, h, _⟩ => ?_
        · exact e.2 (((R.handles.handle_eq_handle_iff _ _ _ _ _ _ _ _).1 h).1 ▸ e'.2)
        · have h1 := (R.innerTube_of_end e z ht).symm.trans (congrArg Subtype.val h)
          exact e.2 ((Prod.mk.inj (R.injective_tube h1)).1 ▸ e'.2)
    · rcases R.handles.exists_eq x with ⟨b, y, rfl⟩ | ⟨⟨e, w, t, b⟩, rfl⟩
      · exact Or.inl ⟨b, R.toTreePart (Sum.inl y), R.treeMap_toTreePart b _⟩
      · have hw : R.disc.symm (R.disc w) = w := R.disc.symm_apply_apply w
        by_cases h : e.1 ∈ R.tree
        · refine Or.inl ⟨b, R.toTreePart (Sum.inr (⟨e, h⟩, R.disc w, t)),
            (R.treeMap_toTreePart b _).trans ?_⟩
          exact congrArg (fun w => R.handles.handle (e, w, t, b)) hw
        · exact Or.inr ⟨(⟨e, h⟩, R.disc w, t, b),
            congrArg (fun w => R.handles.handle (e, w, t, b)) hw⟩
  obtain ⟨F, h1, h2⟩ := key R.meridian R.injective_meridian
    (ContinuousMap.ext fun x => (hout _).symm)
  exact ⟨F, h1, fun e z t h => (congrArg (fun s => F (DehnFilling.ofSpace _ s))
    (Subtype.ext (hout _).symm)).trans (h2 e z t ((hout _).symm ▸ h))⟩

/-- The points of the space on the link. -/
theorem mk_mem_link {v : Fin g} {p : Block} {b : Bool} (h : p ∈ blockEdges) :
    Quot.mk D.Glued (v, p, b) ∈ D.link :=
  ⟨(v, p, b), h, rfl⟩

/-- The handles follow the braids. -/
theorem handle_strand (e : D.ShadowEdge) (k : Fin 3) (t : I) :
    R.handles.handle (e, R.strand e k t, t, false) =
      D.slabRep e.1.1 (R.start e) (R.mirror e.1.1) (t, Pillow.corner k) := by
  refine congrArg (D.slabRep _ _ _) ?_
  rw [Homeomorph.symm_apply_eq]
  exact ((R.exists_isotopy e (R.exists_turn e).choose_spec).choose_spec.2.2.2 t k).symm

/-- So the braids go to the link. -/
theorem handle_strand_mem_link (e : D.ShadowEdge) (k : Fin 3) (t : I) :
    R.handles.handle (e, R.strand e k t, t, false) ∈ D.link := by
  rw [handle_strand]
  exact mk_mem_link (permBlock_slab_mem_blockEdges_iff.2 ⟨k, Subtype.ext rfl⟩)

/-- The link lies in the exterior of the circles. -/
theorem link_subset_exterior : R.link ⊆ LinkTubularNeighborhood.exterior R.meridian := by
  rintro s hs ⟨⟨e, w, ζ⟩, -, rfl⟩
  have h0 := mem_closedBall_zero_iff.1 ζ.2
  have hζ : ‖(ζ : ℂ) / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  rcases hs with ⟨x, -, hx⟩ | ⟨e', k, t, h⟩
  · have h1 := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans h0)
    have h2 : TubeSurgery.place ((ζ : ℂ) / 2) = 1 / 2 + (ζ : ℂ).im / 4 := by
      simp [TubeSurgery.place]
      ring
    rcases R.eq_of_tube_eq_ball _ _ _ _ hx.symm with h3 | h3
    · have h4 : TubeSurgery.place ((ζ : ℂ) / 2) = 0 := congrArg Subtype.val h3
      linarith
    · have h4 : TubeSurgery.place ((ζ : ℂ) / 2) = 1 := congrArg Subtype.val h3
      linarith
  · obtain ⟨-, h1⟩ := Prod.mk.inj (R.injective_tube h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h1
    have h3 : (R.braid e' k t : ℂ) = (TubeSurgery.radius (ζ / 2) : ℂ) * w := congrArg Subtype.val h1
    have h4 : (t : ℝ) = TubeSurgery.place (ζ / 2) := congrArg Subtype.val h2
    have h5 := R.norm_braid_le e' k t
    rw [h3, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [TubeSurgery.half_le_radius hζ.le]), h4] at h5
    exact (TubeSurgery.waist_lt_radius hζ).not_ge h5

/-- **The surgery on every diagram gives the space of the link with the link in it.** -/
theorem exists_homeomorph [T2Space D.Space] :
    ∃ F : R.Surgery ≃ₜ D.Space, F '' R.surgeryLink = D.link := by
  obtain ⟨F, h1, h2⟩ := R.exists_homeomorph_treeMap
  have hball : ∀ x h, F (DehnFilling.ofSpace _ ⟨R.ball x, h⟩) = R.handles.core false x := fun x h =>
    (h1 ⟨R.ball x, Or.inl ⟨x, rfl⟩⟩ h).trans (R.treeMap_toTreePart false (Sum.inl x))
  have hbraid : ∀ e k t h, F (DehnFilling.ofSpace _ ⟨R.tube (e, R.braid e k t, t), h⟩) =
      R.handles.handle (e, R.strand e k t, t, false) := by
    intro e k t h
    have h3 : R.disc.symm (R.disc (R.strand e k t)) = R.strand e k t := R.disc.symm_apply_apply _
    rw [← h3]
    by_cases he : e.1 ∈ R.tree
    · rw [R.disc_strand_of_mem he]
      exact (h1 (R.toTreePart (Sum.inr (⟨e, he⟩, R.braid e k t, t))) h).trans
        (R.treeMap_toTreePart false _)
    · have h4 : R.outerTube (⟨e, he⟩, TubeSurgery.inside (R.disc (R.strand e k t)) t) =
          R.tube (e, R.braid e k t, t) :=
        congrArg (fun y => R.tube (e, y)) (R.disc_strand_of_notMem he k t)
      exact (congrArg (fun s => F (DehnFilling.ofSpace _ s)) (Subtype.ext h4.symm)).trans
        (h2 ⟨e, he⟩ _ t (h4.symm ▸ h))
  refine ⟨F, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨⟨s, hs⟩, hl, rfl⟩, rfl⟩
    rcases hl with ⟨⟨v, p⟩, hp, rfl⟩ | ⟨e, k, t, rfl⟩
    · rw [hball]
      exact mk_mem_link (squeeze_mem_blockEdges_iff.2 hp)
    · rw [hbraid]
      exact R.handle_strand_mem_link e k t
  · rintro _ ⟨⟨v, p, b⟩, hp, rfl⟩
    have hb : ∀ b', Quot.mk D.Glued (v, p, b) = Quot.mk D.Glued (v, p, b') := fun b' => by
      obtain ⟨i, -, -, hi, -⟩ := hp
      exact D.mk_eq_mk_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨i, hi⟩⟩)
    have hlink : ∀ s (hs : s ∈ R.link),
        F (DehnFilling.ofSpace _ ⟨s, R.link_subset_exterior hs⟩) ∈ F '' R.surgeryLink :=
      fun s hs => ⟨_, ⟨_, hs, rfl⟩, rfl⟩
    by_cases h : ∀ i ∈ Handles.firstEnds D v, p.1 i ≤ 7 / 12
    · obtain ⟨p, rfl⟩ := exists_squeeze_eq h
      have h3 := hlink _ (Or.inl ⟨(v, p), squeeze_mem_blockEdges_iff.1 hp, rfl⟩)
      rw [hball] at h3
      rw [hb (xor false (R.mirror v))]
      exact h3
    · push Not at h
      obtain ⟨i, hi, h⟩ := h
      obtain ⟨t, w, rfl⟩ := exists_permBlock_slab_eq (π := R.start ⟨(v, i), hi⟩) (p := p)
        (by rw [R.start_zero]; exact h.le)
      obtain ⟨k, rfl⟩ := permBlock_slab_mem_blockEdges_iff.1 hp
      have h3 := hlink _ (Or.inr ⟨⟨(v, i), hi⟩, k, t, rfl⟩)
      rw [hbraid, handle_strand] at h3
      rw [hb (xor (decide ((0 : ℝ) < 0)) (R.mirror v))]
      exact h3

end ShadowLinkDiagram

end Checks
