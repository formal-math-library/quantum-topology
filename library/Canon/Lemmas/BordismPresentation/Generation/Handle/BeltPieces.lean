/-
Handles whose tubes correspond under a homeomorphism of the outgoing surfaces are homeomorphic.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltTube
import Canon.Lemmas.BordismPresentation.Generation.Handle.Match
import Canon.Lemmas.Topology.SphereCone

/-!
# Handles with corresponding tubes

A homeomorphism of the outgoing surfaces of two handles of index one which carries the side of
the one solid cylinder onto that of the other carries the rest of the one surface onto the rest
of the other.  Coned over the two feet it gives a homeomorphism of the incoming surfaces, and
coned over the centre of the solid cylinder a homeomorphism of the handles which agrees with it
on the outgoing ends.

## Main results

* `BordismPresentation.Handle.exists_homeomorph_solidCylinder`: a homeomorphism of the side of a
  solid cylinder which keeps its two rims extends to the solid cylinder.
* `BordismPresentation.Handle.IsHandlePieces.exists_homeomorph_of_tube`: the homeomorphism of
  the handles.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric BordismB

noncomputable section

namespace BordismPresentation.Handle

/-- The side of the solid cylinder `[0, 1] × D²`. -/
abbrev HandleSide : Type :=
  I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- A point of the circle as a point of the disc. -/
def circleToDisc (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨z.1, sphere_subset_closedBall z.2⟩

/-- The side in the solid cylinder. -/
def sideIncl (q : HandleSide) : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (q.1, circleToDisc q.2)

theorem continuous_sideIncl : Continuous sideIncl :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem injective_sideIncl : Injective sideIncl := fun _ _ he =>
  Prod.ext (congrArg Prod.fst he :)
      (Subtype.ext (congrArg (fun x => (x.2 : EuclideanSpace ℝ (Fin 2))) he :))

/-- The side consists of the points of norm one. -/
theorem mem_range_sideIncl {q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1} :
    q ∈ range sideIncl ↔ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  ⟨by rintro ⟨p, rfl⟩; exact mem_sphere_zero_iff_norm.1 p.2.2,
    fun hq => ⟨(q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩⟩

/-- The boundary of the solid cylinder `[0, 1] × D²`. -/
def handleBoundary : Set (I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {q | ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∨ q.1 = 0 ∨ q.1 = 1}

/-- The boundary of the solid cylinder is closed. -/
theorem isClosed_handleBoundary : IsClosed handleBoundary :=
  (isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const))

/-- The solid cylinder is the ball of the norm `max |2 t - 1| ‖z‖`. -/
theorem exists_homeomorph_cylinder_ball :
    ∃ a : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        closedBall (0 : ℝ × EuclideanSpace ℝ (Fin 2)) 1,
      ∀ q, q ∈ handleBoundary ↔ (a q : ℝ × EuclideanSpace ℝ (Fin 2)) ∈
          sphere (0 : ℝ × EuclideanSpace ℝ (Fin 2)) 1 := by
  refine ⟨
    { toFun := fun q => ⟨(2 * (q.1 : ℝ) - 1, q.2), by
        simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
        exact max_le (abs_le.2 ⟨by linarith [q.1.2.1], by linarith [q.1.2.2]⟩)
          (mem_closedBall_zero_iff.1 q.2.2)⟩
      invFun := fun p => (⟨(p.1.1 + 1) / 2, by
          have := abs_le.1 (((norm_fst_le p.1).trans (mem_closedBall_zero_iff.1 p.2)) :
            |p.1.1| ≤ 1)
          constructor <;> linarith⟩,
        ⟨p.1.2, mem_closedBall_zero_iff.2 ((norm_snd_le p.1).trans
          (mem_closedBall_zero_iff.1 p.2))⟩)
      left_inv := fun q => Prod.ext (Subtype.ext (by simp)) rfl
      right_inv := fun p => Subtype.ext (Prod.ext (by simp; ring) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun ⟨⟨t, ht0, ht1⟩, z⟩ => ?_⟩
  have hz := mem_closedBall_zero_iff.1 z.2
  show (‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 ∨ (⟨t, ht0, ht1⟩ : I) = 0 ∨ (⟨t, ht0, ht1⟩ : I) = 1)
      ↔ _
  simp only [mem_sphere_zero_iff_norm, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
  show _ ↔ max |2 * t - 1| ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1
  constructor
  · rintro (h | h | h)
    · rw [h, max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)]
    · rw [h]; norm_num [hz]
    · rw [h]; norm_num [hz]
  · intro h
    rcases max_cases |2 * t - 1| ‖(z : EuclideanSpace ℝ (Fin 2))‖ with
        ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · rcases abs_cases (2 * t - 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at h
      · exact .inr (.inr (by linarith))
      · exact .inr (.inl (by linarith))
    · exact .inl h

/-- A homeomorphism of the boundary of the solid cylinder is coned over the centre. -/
theorem exists_homeomorph_extend_boundary (k : handleBoundary ≃ₜ handleBoundary) :
    ∃ F : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ q : handleBoundary, F q = k q) ∧ ∀ q ∉ handleBoundary, F q ∉ handleBoundary := by
  obtain ⟨a, ha⟩ := exists_homeomorph_cylinder_ball
  let aS : handleBoundary ≃ₜ sphere (0 : ℝ × EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun q => ⟨(a q.1 : ℝ × EuclideanSpace ℝ (Fin 2)), (ha q.1).1 q.2⟩
      invFun := fun p => ⟨a.symm ⟨p.1, sphere_subset_closedBall p.2⟩,
        (ha _).2 (by rw [a.apply_symm_apply]; exact p.2)⟩
      left_inv := fun q => Subtype.ext (a.symm_apply_apply q.1)
      right_inv := fun p => by
        refine Subtype.ext ?_
        show ((a (a.symm ⟨p.1, sphere_subset_closedBall p.2⟩)) : ℝ × EuclideanSpace ℝ (Fin 2)) = p.1
        rw [a.apply_symm_apply]
      continuous_toFun := (continuous_subtype_val.comp
        (a.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (a.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  refine ⟨(a.trans (Homeomorph.SphereCone.coneHomeomorph ((aS.symm.trans k).trans aS))).trans
    a.symm, fun q => ?_, fun q hq hFq => hq ((ha q).2 (mem_sphere_zero_iff_norm.2 ?_))⟩
  · refine a.injective ((a.apply_symm_apply _).trans (Subtype.ext ?_))
    refine (Homeomorph.SphereCone.cone_of_norm_eq_one _
      (mem_sphere_zero_iff_norm.1 ((ha q.1).1 q.2))).trans ?_
    show ((aS (k (aS.symm (aS q)))) : ℝ × EuclideanSpace ℝ (Fin 2)) = _
    rw [aS.symm_apply_apply]
    rfl
  · have h₁ := mem_sphere_zero_iff_norm.1 ((ha _).1 hFq)
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone] at h₁
    exact h₁

/-- **Extension to the solid cylinder.**  A homeomorphism of the side which keeps each rim
extends to the solid cylinder, keeping each end disc. -/
theorem exists_homeomorph_solidCylinder (β : HandleSide ≃ₜ HandleSide)
    (hβ : ∀ i q, (β q).1 = endPoint i ↔ q.1 = endPoint i) :
    ∃ F : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ q, F (sideIncl q) = sideIncl (β q)) ∧
      ∀ i q, (F q).1 = endPoint i ↔ q.1 = endPoint i := by
  let k : Bool → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i z => (β (endPoint i, z)).2
  have hk : ∀ i z, β (endPoint i, z) = (endPoint i, k i z) := fun i z =>
    Prod.ext ((hβ i (endPoint i, z)).2 rfl) rfl
  have hkb : ∀ i, Bijective (k i) := fun i =>
    ⟨fun a b he => congrArg Prod.snd (β.injective ((hk i a).trans ((congrArg _ he).trans
      (hk i b).symm))), fun z => by
      obtain ⟨⟨a, w⟩, hw⟩ := β.surjective (endPoint i, z)
      obtain rfl : a = endPoint i := (hβ i _).1 (congrArg Prod.fst hw)
      exact ⟨w, congrArg Prod.snd hw⟩⟩
  let kh : Bool → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (k i) (hkb i))
      (continuous_snd.comp (β.continuous.comp (continuous_const.prodMk continuous_id)))
  let c : HandleSide → handleBoundary := fun q =>
    ⟨sideIncl q, .inl (mem_sphere_zero_iff_norm.1 q.2.2)⟩
  let b : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → handleBoundary := fun q =>
    ⟨(endPoint q.1, q.2), .inr (by cases q.1 <;> simp)⟩
  let D : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun q =>
    (q.1, Homeomorph.SphereCone.coneHomeomorph (kh q.1) q.2)
  have hDc : Continuous D := continuous_prod_of_discrete_left.2 fun i =>
    continuous_const.prodMk (Homeomorph.SphereCone.coneHomeomorph (kh i)).continuous
  have hDb : Bijective D := by
    refine ⟨fun p q he => ?_, fun q => ⟨(q.1, (Homeomorph.SphereCone.coneHomeomorph (kh q.1)).symm
      q.2), by simp [D]⟩⟩
    obtain ⟨i, z⟩ := p
    obtain ⟨j, w⟩ := q
    obtain rfl : i = j := congrArg Prod.fst he
    exact Prod.ext rfl ((Homeomorph.SphereCone.coneHomeomorph (kh i)).injective
      (congrArg Prod.snd he))
  have hD : ∀ i z, D (i, circleToDisc z) = (i, circleToDisc (k i z)) := fun i z =>
    Prod.ext rfl (Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _
      (mem_sphere_zero_iff_norm.1 z.2)))
  have hcb : ∀ p q, c p = b q ↔ p.1 = endPoint q.1 ∧ circleToDisc p.2 = q.2 := fun p q =>
    Subtype.ext_iff.trans Prod.ext_iff
  have hcc : Continuous c := continuous_sideIncl.subtype_mk _
  have hci : Injective c := fun p q he => injective_sideIncl (congrArg Subtype.val he)
  have hbc : Continuous b := continuous_prod_of_discrete_left.2 fun i =>
    ((continuous_const (y := endPoint i)).prodMk continuous_id).subtype_mk _
  have hbi : Injective b := fun p q he => Prod.ext
    (endPoint_injective (congrArg (fun x : handleBoundary => x.1.1) he))
    (congrArg (fun x : handleBoundary => x.1.2) he)
  have hu : range c ∪ range b = univ := eq_univ_of_forall fun ⟨⟨a, z⟩, hq⟩ => by
    rcases hq with hq | hq
    · exact .inl ⟨(a, ⟨z, mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩
    · obtain ⟨i, hi⟩ := eq_endPoint hq
      exact .inr ⟨(i, z), Subtype.ext (Prod.ext hi.symm rfl)⟩
  have : CompactSpace handleBoundary :=
    isCompact_iff_compactSpace.1 isClosed_handleBoundary.isCompact
  obtain ⟨FS, hFc, hFb⟩ := exists_homeomorph_of_pieces hcc hbc (hcc.comp β.continuous)
    (hbc.comp hDc) hci hbi (hci.comp β.injective) (hbi.comp hDb.1) hu
    (by rw [β.surjective.range_comp, hDb.2.range_comp, hu]) fun p q => by
      obtain ⟨a, z⟩ := p
      obtain ⟨i, w⟩ := q
      simp only [comp_apply, hcb]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨(hβ i (endPoint i, z)).2 rfl, by rw [hD]⟩
      · rintro ⟨h₁, h₂⟩
        obtain rfl : a = endPoint i := (hβ i _).1 h₁
        refine ⟨rfl, ?_⟩
        have h₃ : D (i, circleToDisc z) = D (i, w) := by
          rw [hD]
          exact Prod.ext rfl h₂
        exact congrArg Prod.snd (hDb.1 h₃)
  obtain ⟨F, hF, hFnot⟩ := exists_homeomorph_extend_boundary FS
  refine ⟨F, fun q => ?_, fun i q => ?_⟩
  · exact (hF (c q)).trans (congrArg Subtype.val (hFc q))
  · by_cases hq : q ∈ handleBoundary
    · rw [hF ⟨q, hq⟩]
      rcases (hu.symm ▸ mem_univ (⟨q, hq⟩ : handleBoundary) : _ ∈ range c ∪ range b) with
        ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [← hp, hFc]
        obtain rfl : sideIncl p = q := congrArg Subtype.val hp
        exact hβ i p
      · rw [← hp, hFb]
        obtain rfl : (endPoint p.1, p.2) = q := congrArg Subtype.val hp
        exact Iff.rfl
    · refine iff_of_false (fun h => hFnot q hq (.inr ?_)) fun h => hq (.inr ?_) <;>
      · rw [h]; cases i <;> simp

variable {L L' M M' : ClosedOrientedManifold 2} {W : BordismB L M} {W' : BordismB L' M'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier}
  {e' : L'.carrier × I → W'.carrier}
  {h' : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W'.carrier}

/-- The side of the solid cylinder is the tube in the outgoing surface. -/
theorem IsHandlePieces.exists_sideHomeomorph (H : IsHandlePieces W d e h) :
    ∃ j : HandleSide ≃ₜ (W.outEnd ⁻¹' range h : Set M.carrier),
      ∀ q, W.outEnd (j q) = h (sideIncl q) := by
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  have hmem : ∀ q : HandleSide, h (sideIncl q) ∈ range W.outEnd := fun q =>
    (H.mem_range_outEnd_iff _).2 (mem_sphere_zero_iff_norm.1 q.2.2)
  let f : HandleSide → (W.outEnd ⁻¹' range h : Set M.carrier) := fun q =>
    ⟨o.symm ⟨_, hmem q⟩, ⟨sideIncl q, (congrArg Subtype.val (o.apply_symm_apply ⟨_, hmem q⟩)).symm⟩⟩
  have hf : ∀ q, W.outEnd (f q) = h (sideIncl q) := fun q =>
    congrArg Subtype.val (o.apply_symm_apply ⟨_, hmem q⟩)
  have hfc : Continuous f :=
    (o.symm.continuous.comp ((H.continuous.comp continuous_sideIncl).subtype_mk _)).subtype_mk _
  have hfb : Bijective f := by
    refine ⟨fun p q he => injective_sideIncl (H.injective ?_), fun ⟨y, hy⟩ => ?_⟩
    · rw [← hf p, ← hf q, he]
    · obtain ⟨q, hq⟩ : W.outEnd y ∈ range h := hy
      obtain ⟨p, hp⟩ := mem_range_sideIncl.2 ((H.mem_range_outEnd_iff q).1 ⟨y, hq.symm⟩)
      exact ⟨p, Subtype.ext (injective_outEnd W ((hf p).trans ((congrArg h hp).trans hq)))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf⟩

/-- A homeomorphism of the outgoing surfaces which keeps the rims of the sides extends to the
handles. -/
private theorem exists_homeomorph_of_side (H : IsHandlePieces W d e h)
    (H' : IsHandlePieces W' d' e' h') (G : M.carrier ≃ₜ M'.carrier) (β : HandleSide ≃ₜ HandleSide)
    (hG : ∀ y q, W.outEnd y = h (sideIncl q) → W'.outEnd (G y) = h' (sideIncl (β q)))
    (hK : G '' (W.outEnd ⁻¹' range e) = W'.outEnd ⁻¹' range e')
    (hβ : ∀ i q, (β q).1 = endPoint i ↔ q.1 = endPoint i) :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, ∀ y, ψ (W.outEnd y) = W'.outEnd (G y) := by
  obtain ⟨F, hFs, hFe⟩ := exists_homeomorph_solidCylinder β hβ
  let κ : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun q =>
    (q.1, (F (endPoint q.1, q.2)).2)
  have hκF : ∀ q : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F (endPoint q.1, q.2) = (endPoint q.1, (κ q).2) := fun q =>
    Prod.ext ((hFe q.1 (endPoint q.1, q.2)).2 rfl) rfl
  have hκb : Bijective κ := by
    refine ⟨fun p q he => ?_, fun q => ?_⟩
    · have h₁ : p.1 = q.1 := (congrArg Prod.fst he :)
      have h₃ : F (endPoint p.1, p.2) = F (endPoint q.1, q.2) := by rw [hκF, hκF, h₁, he]
      exact Prod.ext h₁ (congrArg Prod.snd (F.injective h₃) :)
    · obtain ⟨⟨t, z⟩, hz⟩ := F.surjective (endPoint q.1, q.2)
      obtain rfl : t = endPoint q.1 := (hFe q.1 _).1 (congrArg Prod.fst hz)
      exact ⟨(q.1, z), Prod.ext rfl (congrArg Prod.snd hz :)⟩
  have hκc : Continuous κ := continuous_fst.prodMk (continuous_snd.comp (F.continuous.comp
    (((continuous_of_discreteTopology (f := endPoint)).comp continuous_fst).prodMk continuous_snd)))
  let eR := ((H.cylinder.continuous.isClosedEmbedding H.cylinder.injective).isEmbedding
    ).toHomeomorph
  let eR' := ((H'.cylinder.continuous.isClosedEmbedding H'.cylinder.injective).isEmbedding
    ).toHomeomorph
  let K : Set M.carrier := W.outEnd ⁻¹' range e
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (((isCompact_range H.cylinder.continuous).isClosed.preimage W.outEnd.continuous).isCompact)
  let p : K → L.carrier := fun y => (eR.symm ⟨W.outEnd y.1, y.2⟩).1
  let p' : K → L'.carrier := fun y =>
    (eR'.symm ⟨W'.outEnd (G y.1), hK.subset (mem_image_of_mem G y.2)⟩).1
  have hp : ∀ y : K, W.outEnd y.1 = e (p y, 1) := fun y => by
    have h₁ : e (eR.symm ⟨W.outEnd y.1, y.2⟩) = W.outEnd y.1 :=
      congrArg Subtype.val (eR.apply_symm_apply _)
    rw [← H.eq_one_of_outEnd h₁.symm]
    exact h₁.symm
  have hp' : ∀ y : K, W'.outEnd (G y.1) = e' (p' y, 1) := fun y => by
    have h₁ : e' (eR'.symm ⟨W'.outEnd (G y.1), hK.subset (mem_image_of_mem G y.2)⟩) =
        W'.outEnd (G y.1) := congrArg Subtype.val (eR'.apply_symm_apply _)
    rw [← H'.eq_one_of_outEnd h₁.symm]
    exact h₁.symm
  have hpc : Continuous p := continuous_fst.comp (eR.symm.continuous.comp
    ((W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _))
  have hpc' : Continuous p' := continuous_fst.comp (eR'.symm.continuous.comp
    ((W'.outEnd.continuous.comp (G.continuous.comp continuous_subtype_val)).subtype_mk _))
  have hpi : Injective p := fun y y' he =>
    Subtype.ext (injective_outEnd W (by rw [hp, hp, he]))
  have hpi' : Injective p' := fun y y' he =>
    Subtype.ext (G.injective (injective_outEnd W' (by rw [hp', hp', he])))
  let f : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier := fun q => d q.1 q.2
  let f' : Bool × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L'.carrier := fun q => d' q.1 q.2
  have hfc : Continuous f := continuous_prod_of_discrete_left.2 fun i =>
    (H.disc.isLocalDiffeomorph i).contMDiff.continuous.comp continuous_subtype_val
  have hfc' : Continuous f' := continuous_prod_of_discrete_left.2 fun i =>
    (H'.disc.isLocalDiffeomorph i).contMDiff.continuous.comp continuous_subtype_val
  have hfi : Injective f := fun a b he => by
    have := Prod.ext_iff.1 (@H.disc.injective (a.1, a.2.1) (b.1, b.2.1) he)
    exact Prod.ext this.1 (Subtype.ext this.2)
  have hfi' : Injective f' := fun a b he => by
    have := Prod.ext_iff.1 (@H'.disc.injective (a.1, a.2.1) (b.1, b.2.1) he)
    exact Prod.ext this.1 (Subtype.ext this.2)
  have hu₁ : range p ∪ range f = univ := eq_univ_of_forall fun x => by
    by_cases hx : ∀ i v, ‖v‖ < 1 → d i v ≠ x
    · obtain ⟨y, hy⟩ := H.mem_range_outEnd_top hx
      have hyK : y ∈ K := ⟨_, hy.symm⟩
      refine .inl ⟨⟨y, hyK⟩, ?_⟩
      exact congrArg Prod.fst (H.cylinder.injective ((hp ⟨y, hyK⟩).symm.trans hy))
    · push Not at hx
      obtain ⟨i, v, hv, rfl⟩ := hx
      exact .inr ⟨(i, ⟨v, mem_closedBall_zero_iff.2 hv.le⟩), rfl⟩
  have hu₂ : range p' ∪ range (f' ∘ κ) = univ := eq_univ_of_forall fun x => by
    rw [hκb.2.range_comp]
    by_cases hx : ∀ i v, ‖v‖ < 1 → d' i v ≠ x
    · obtain ⟨y', hy⟩ := H'.mem_range_outEnd_top hx
      obtain ⟨y, hyK, rfl⟩ := hK.symm.subset (show y' ∈ W'.outEnd ⁻¹' range e' from ⟨_, hy.symm⟩)
      refine .inl ⟨⟨y, hyK⟩, ?_⟩
      exact congrArg Prod.fst (H'.cylinder.injective ((hp' ⟨y, hyK⟩).symm.trans hy))
    · push Not at hx
      obtain ⟨i, v, hv, rfl⟩ := hx
      exact .inr ⟨(i, ⟨v, mem_closedBall_zero_iff.2 hv.le⟩), rfl⟩
  obtain ⟨φ, hφp, hφf⟩ := exists_homeomorph_of_pieces hpc hfc hpc' (hfc'.comp hκc) hpi hfi hpi'
    (hfi'.comp hκb.1) hu₁ hu₂ fun y q => by
      constructor
      · intro he
        have h₁ : W.outEnd y.1 = h (endPoint q.1, q.2) := by rw [hp, he, H.apply_end]
        obtain ⟨s, hs⟩ := mem_range_sideIncl.2 ((H.mem_range_outEnd_iff _).1 ⟨y.1, h₁⟩)
        have h₂ := hG y.1 s (by rw [hs]; exact h₁)
        rw [← hFs, hs, hκF, H'.apply_end, hp'] at h₂
        exact congrArg Prod.fst (H'.cylinder.injective h₂)
      · intro he
        have h₁ : W'.outEnd (G y.1) = h' (F (endPoint q.1, q.2)) := by
          rw [hκF, H'.apply_end, hp', he]
          rfl
        obtain ⟨s, hs⟩ := mem_range_sideIncl.2 ((H'.mem_range_outEnd_iff _).1 ⟨G y.1, h₁⟩)
        have hs' : sideIncl (β.symm s) = (endPoint q.1, q.2) :=
          F.injective (by rw [hFs, β.apply_symm_apply, hs])
        obtain ⟨y₀, hy₀⟩ := (H.mem_range_outEnd_iff _).2
          (mem_range_sideIncl.1 ⟨_, hs'⟩)
        have h₂ := hG y₀ (β.symm s) (by rw [hs', hy₀])
        rw [β.apply_symm_apply, hs, ← h₁] at h₂
        rw [G.injective (injective_outEnd W' h₂), hp, H.apply_end] at hy₀
        exact congrArg Prod.fst (H.cylinder.injective hy₀)
  let P : L.carrier × I → W'.carrier := fun x => e' (φ x.1, x.2)
  obtain ⟨ψ, hψe, hψh⟩ := exists_homeomorph_of_pieces H.cylinder.continuous H.continuous
    (c' := P) (h' := h' ∘ F) (H'.cylinder.continuous.comp (φ.continuous.prodMap continuous_id))
    (H'.continuous.comp F.continuous) H.cylinder.injective H.injective
    (H'.cylinder.injective.comp (φ.injective.prodMap injective_id))
    (H'.injective.comp F.injective) H.cover
    (by
      rw [F.surjective.range_comp, show P = e' ∘ Prod.map φ id from rfl,
        (φ.surjective.prodMap surjective_id).range_comp, H'.cover]) fun x q => by
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := H.exists_foot he
        show e' (φ (d i q.2), 1) = h' (F q)
        rw [show q = (endPoint i, q.2) from Prod.ext hi rfl]
        rw [hκF (i, q.2), H'.apply_end]
        exact congrArg (fun z => e' (z, 1)) (hφf (i, q.2))
      · intro he
        obtain ⟨i, hi, hx⟩ := H'.exists_foot (show e' (φ x.1, x.2) = h' (F q) from he)
        have hq : q = (endPoint i, q.2) := Prod.ext ((hFe i q).1 hi) rfl
        rw [hq, H.apply_end]
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hx
        refine congrArg e (Prod.ext (φ.injective (h₁.trans ?_)) h₂)
        rw [hq, hκF (i, q.2)]
        exact (hφf (i, q.2)).symm
  refine ⟨ψ, fun y => ?_⟩
  by_cases hy : y ∈ K
  · rw [hp ⟨y, hy⟩, hψe, hp' ⟨y, hy⟩]
    exact congrArg (fun z => e' (z, 1)) (hφp ⟨y, hy⟩)
  · obtain ⟨q, hq⟩ :=
      (H.cover.symm ▸ mem_univ (W.outEnd y) : W.outEnd y ∈ range e ∪ range h).resolve_left hy
    obtain ⟨s, hs⟩ := mem_range_sideIncl.2 ((H.mem_range_outEnd_iff q).1 ⟨y, hq.symm⟩)
    rw [← hq, hψh, comp_apply, ← hs, hFs, ← hG y s (by rw [hs, hq])]

/-- **Handles with corresponding tubes.**  A homeomorphism of the outgoing surfaces of two
handles of index one which carries tube onto tube is the restriction of a homeomorphism of the
handles. -/
theorem IsHandlePieces.exists_homeomorph_of_tube (H : IsHandlePieces W d e h)
    (H' : IsHandlePieces W' d' e' h') (G : M.carrier ≃ₜ M'.carrier)
    (hT : G '' (W.outEnd ⁻¹' range h) = W'.outEnd ⁻¹' range h') :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, ∀ y, ψ (W.outEnd y) = W'.outEnd (G y) := by
  have hK : G '' (W.outEnd ⁻¹' range e) = W'.outEnd ⁻¹' range e' := by
    rw [H.preimage_range_cylinder, H'.preimage_range_cylinder, G.image_closure,
      image_compl_eq G.bijective, hT]
  obtain ⟨j, hj⟩ := H.exists_sideHomeomorph
  obtain ⟨j', hj'⟩ := H'.exists_sideHomeomorph
  let β : HandleSide ≃ₜ HandleSide :=
    (j.trans ((G.image _).trans (Homeomorph.setCongr hT))).trans j'.symm
  have hG : ∀ y q, W.outEnd y = h (sideIncl q) → W'.outEnd (G y) = h' (sideIncl (β q)) := by
    intro y q he
    obtain rfl : y = j q := injective_outEnd W (he.trans (hj q).symm)
    rw [← hj']
    show W'.outEnd (G (j q)) = W'.outEnd (j' (j'.symm _))
    rw [j'.apply_symm_apply]
    rfl
  have hrim : ∀ q, (∃ i, (β q).1 = endPoint i) ↔ ∃ i, q.1 = endPoint i := fun q => by
    have h₁ : W.outEnd (j q) ∈ range e ↔ ∃ i, q.1 = endPoint i := by
      rw [hj]
      refine ⟨fun hr => eq_endPoint (H.meet (sideIncl q) hr), fun ⟨i, hi⟩ => ⟨(d i q.2.1, 1), ?_⟩⟩
      exact (H.apply_end i (circleToDisc q.2)).symm.trans (by rw [← hi]; rfl)
    have h₂ : W'.outEnd (G (j q)) ∈ range e' ↔ ∃ i, (β q).1 = endPoint i := by
      rw [hG _ _ (hj q)]
      refine ⟨fun hr => eq_endPoint (H'.meet (sideIncl (β q)) hr),
        fun ⟨i, hi⟩ => ⟨(d' i (β q).2.1, 1), ?_⟩⟩
      exact (H'.apply_end i (circleToDisc (β q).2)).symm.trans (by rw [← hi]; rfl)
    rw [← h₁, ← h₂, ← mem_preimage, ← hK, G.injective.mem_set_image, mem_preimage]
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) _ _)
  let z₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  choose π hπ using fun i => (hrim (endPoint i, z₀)).2 ⟨i, rfl⟩
  have hconst : ∀ i z, (β (endPoint i, z)).1 = endPoint (π i) := fun i z => by
    let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun z => ((β (endPoint i, z)).1 : ℝ)
    have hg : IsPreconnected (range g) := isPreconnected_range
      (continuous_subtype_val.comp (continuous_fst.comp
        (β.continuous.comp (continuous_const.prodMk continuous_id))))
    obtain ⟨k, hk⟩ := (hrim (endPoint i, z)).2 ⟨i, rfl⟩
    suffices k = π i by rw [hk, this]
    by_contra hne
    have hhalf : (1 / 2 : ℝ) ∈ range g := by
      have h₁ : ((endPoint k : I) : ℝ) ∈ range g := ⟨z, congrArg Subtype.val hk⟩
      have h₂ : ((endPoint (π i) : I) : ℝ) ∈ range g := ⟨z₀, congrArg Subtype.val (hπ i)⟩
      revert h₁ h₂ hne
      cases k <;> cases π i <;> simp only [endPoint_false, endPoint_true, Icc.coe_zero,
        Icc.coe_one, not_true_eq_false, false_implies] <;> intro _ h₁ h₂
      exacts [hg.Icc_subset h₁ h₂ ⟨by norm_num, by norm_num⟩,
        hg.Icc_subset h₂ h₁ ⟨by norm_num, by norm_num⟩]
    obtain ⟨w, hw⟩ := hhalf
    obtain ⟨k', hk'⟩ := (hrim (endPoint i, w)).2 ⟨i, rfl⟩
    simp only [g, hk'] at hw
    cases k' <;> norm_num at hw
  have hsurj : Surjective π := fun k => by
    obtain ⟨⟨t, z⟩, hq⟩ := β.surjective (endPoint k, z₀)
    obtain ⟨i, rfl : t = endPoint i⟩ := (hrim (t, z)).1 ⟨k, congrArg Prod.fst hq⟩
    exact ⟨i, endPoint_injective ((hconst i z).symm.trans (congrArg Prod.fst hq))⟩
  have hfix : ∀ i q, (β q).1 = endPoint (π i) ↔ q.1 = endPoint i := fun i q => by
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨k, hk⟩ := (hrim q).1 ⟨_, he⟩
      have h₁ := hconst k q.2
      rw [← hk] at h₁
      rw [hk, Finite.injective_iff_surjective.2 hsurj (endPoint_injective (h₁.symm.trans he))]
    · have h₁ := hconst i q.2
      rwa [← he] at h₁
  have hπ' : π = id ∨ π = (!·) :=
    (show ∀ g : Bool → Bool, Surjective g → g = id ∨ g = (!·) by
      unfold Surjective; decide) π hsurj
  rcases hπ' with rfl | rfl
  · exact exists_homeomorph_of_side H H' G β hG hK hfix
  · let r : HandleSide ≃ₜ HandleSide :=
      unitInterval.symmHomeomorph.prodCongr
          (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    refine exists_homeomorph_of_side H H'.swap G (β.trans r) (fun y q he => ?_) hK fun i q => ?_
    · rw [hG y q he]
      exact congrArg h' (Prod.ext (unitInterval.symm_symm _).symm rfl)
    · rw [← hfix i q]
      have hσ : σ (endPoint (!i)) = endPoint i := by cases i <;> simp
      show σ (β q).1 = endPoint i ↔ _
      rw [← hσ]
      exact unitInterval.symm_bijective.injective.eq_iff

end BordismPresentation.Handle
