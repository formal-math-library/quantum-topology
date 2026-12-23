/-
Marks carried into the double of a cut world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.PartialLift
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Marks on the double of a cut sheet

Let the world sheet `Y` keep the insertions of `X` through a map `r` of an open part of `X`, with
some new insertions outside its image.  In any double of `Y` the marks of a double of `X`, carried
by a lift of `r`, and given marks over the new insertions may serve as marks.

## Main results

* `DefectTQFT.FRS.Double.withMarks`: a double with other marks.
* `DefectTQFT.FRS.IsDoubling.exists_lift`: lifts over open sets exist.
* `DefectTQFT.FRS.exists_inverse_on`: inverses of injective local diffeomorphisms.
* `DefectTQFT.FRS.exists_markFamily`: the marks.
-/

open CategoryTheory Set Filter Function DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Surfaces

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  [IsManifold (𝓡∂ 2) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 2) X'}

/-- Over an open set a local diffeomorphism lifts to the doublings. -/
theorem IsDoubling.exists_lift {S S' : BordismB.ClosedOrientedManifold 2} {h : X → ℝ}
    {i : C(S.carrier, X × ℝ)} {h' : X' → ℝ} {i' : C(S'.carrier, X' × ℝ)}
    (hd : IsDoubling oX h S i) (hd' : IsDoubling oX' h' S' i') [Nonempty S'.carrier] {φ : X → X'}
    {U : Set X} (hU : IsOpen U)
    (hφ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x ∧ oX.PreservesAt oX' φ x) :
    ∃ g : S.carrier → S'.carrier, ∀ s, (i s).1 ∈ U →
      (i' (g s)).1 = φ (i s).1 ∧ SignType.sign (i' (g s)).2 = SignType.sign (i s).2 ∧
        ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ S.orientation.PreservesAt S'.orientation g s := by
  classical
  have hex : ∀ s, ∃ s', (i s).1 ∈ U →
      (i' s').1 = φ (i s).1 ∧ SignType.sign (i' s').2 = SignType.sign (i s).2 := fun s => by
    by_cases hs : (i s).1 ∈ U
    · obtain ⟨s', h1, h2⟩ := hd'.exists_over (y := φ (i s).1) (σ := SignType.sign (i s).2) (by
        rw [sign_eq_zero_iff, hd.snd_eq_zero_iff]
        exact (hφ _ hs).1.isBoundaryPoint_iff (by simp))
      exact ⟨s', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hs⟩
  choose g hg using hex
  refine ⟨g, fun s hs => ⟨(hg s hs).1, (hg s hs).2, hd.lift_spec hd' ?_ (hφ _ hs).1 (hφ _ hs).2⟩⟩
  filter_upwards [(hU.preimage (continuous_fst.comp i.continuous)).mem_nhds hs] with y hy
  exact hg y hy

omit [T2Space X] [T2Space X'] in
/-- An injective orientation preserving local diffeomorphism of an open set has an inverse of the
same kind on its open image. -/
theorem exists_inverse_on [Nonempty X] {r : X → X'} {U : Set X} (hU : IsOpen U)
    (hr : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ r x ∧ oX.PreservesAt oX' r x)
    (hri : InjOn r U) :
    IsOpen (r '' U) ∧ ∃ π : X' → X, (∀ x ∈ U, π (r x) = x) ∧ ∀ y ∈ r '' U,
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ π y ∧ oX'.PreservesAt oX π y := by
  have hπ : ∀ x ∈ U, invFunOn r U (r x) = x := fun x hx => hri.leftInvOn_invFunOn hx
  refine ⟨isOpen_iff_mem_nhds.2 ?_, invFunOn r U, hπ, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := (hr x hx).1
    have h := Φ.toOpenPartialHomeomorph.image_mem_nhds (x := x) hxΦ
      (inter_mem (hU.mem_nhds hx) (Φ.open_source.mem_nhds hxΦ))
    rw [hΦ hxΦ]
    exact mem_of_superset h fun _ ⟨z, ⟨hzU, hzΦ⟩, e⟩ => ⟨z, hzU, (hΦ hzΦ).trans e⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hl, ho⟩ := hr x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := id hl
    have ht : Φ x ∈ Φ.target := Φ.map_source hxΦ
    have heq : invFunOn r U =ᶠ[𝓝 (r x)] Φ.symm := by
      rw [hΦ hxΦ]
      have hc : ContinuousAt Φ.symm (Φ x) :=
        Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds ht)
      have hsymm : Φ.symm (Φ x) = x := Φ.left_inv hxΦ
      have hn : U ∩ Φ.source ∈ 𝓝 (Φ.symm (Φ x)) :=
        hsymm.symm ▸ inter_mem (hU.mem_nhds hx) (Φ.open_source.mem_nhds hxΦ)
      filter_upwards [Φ.open_target.mem_nhds ht, hc.eventually hn] with y hy hz
      have e : r (Φ.symm y) = y := (hΦ hz.2).trans (Φ.right_inv hy)
      conv_lhs => rw [← e]
      exact hπ _ hz.1
    have hπl : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFunOn r U) (r x) :=
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ⟨Φ.symm, (hΦ hxΦ).symm ▸ ht, fun _ _ => rfl⟩ heq.symm
    refine ⟨hπl, Manifold.Orientation.PreservesAt.of_comp_right ho ?_
      (hπl.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩
    exact (Manifold.Orientation.preservesAt_id oX x).congr_of_eventuallyEq
      ((hU.eventually_mem hx).mono fun z hz => (hπ z hz).symm)

end Surfaces

section Transport

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {o : Manifold.Orientation (𝓡∂ 2) X}

/-- Positive pairs only depend on the two rays, in coordinates. -/
theorem isPositivePair_congr {p p' : X} (hp : p = p') {u v : TangentSpace (𝓡∂ 2) p}
    {u' v' : TangentSpace (𝓡∂ 2) p'} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : tangentCoord u = a • tangentCoord u') (hv : tangentCoord v = c • tangentCoord v') :
    IsPositivePair o p u v ↔ IsPositivePair o p' u' v' := by
  subst hp
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o p
  have e : σ * area (tangentCoord u) (tangentCoord v) =
      (a * c) * (σ * area (tangentCoord u') (tangentCoord v')) := by
    rw [hu, hv]
    simp [area]
    ring
  rw [hσ, hσ, e]
  exact mul_pos_iff_of_pos_left (mul_pos ha hc)

/-- Being positive on the boundary only depends on the ray, in coordinates. -/
theorem isBoundaryPositive_congr_ray {p p' : X} (hp : p = p') {v : TangentSpace (𝓡∂ 2) p}
    {v' : TangentSpace (𝓡∂ 2) p'} {c : ℝ} (hc : 0 < c)
    (hv : tangentCoord v = c • tangentCoord v') :
    IsBoundaryPositive o p v ↔ IsBoundaryPositive o p' v' := by
  subst hp
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive o p
  rw [hσ, hσ, hv]
  simp [hc.ne', mul_left_comm σ c, hc]

end Transport

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- The marks `M` may replace those of the double `E`. -/
structure IsMarkFamily (E : Double Y) (M : Set (MarkedPoint C E.surface.surface)) : Prop where
  /-- There are finitely many. -/
  finite : M.Finite
  /-- They are at distinct points. -/
  injOn_pt : InjOn MarkedPoint.pt M
  /-- The points over a bulk insertion. -/
  bulk : ∀ (b : Y.Bulk) (above : Bool), ∃ m ∈ M,
    E.incl m.pt = (Y.bulkPt b, (if above then 1 else -1) * Real.sqrt (E.height (Y.bulkPt b))) ∧
    m.positive = false ∧ m.colour = (if above then Y.bulkLeft b else Y.bulkRight b) ∧
    if above then IsPositivePair Y.orientation (Y.bulkPt b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) m.pt m.vec) (Y.bulkVec b)
      else IsPositivePair Y.orientation (Y.bulkPt b) (Y.bulkVec b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) m.pt m.vec)
  /-- The framings above and below a bulk insertion lie over opposite directions. -/
  opposite : ∀ (b : Y.Bulk), ∀ m ∈ M, ∀ m' ∈ M,
    (E.incl m.pt).1 = Y.bulkPt b → (E.incl m'.pt).1 = Y.bulkPt b →
    0 < (E.incl m.pt).2 → (E.incl m'.pt).2 < 0 →
      ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) m'.pt m'.vec) =
        -c • tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) m.pt m.vec)
  /-- The point at a boundary insertion. -/
  bdry : ∀ b : Y.Bdry, ∃ m ∈ M, E.incl m.pt = (Y.bdryPt b, 0) ∧
    m.positive = false ∧ m.colour = Y.bdryColour b ∧
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) m.pt m.vec = 0 ∧
    (IsBoundaryPositive Y.orientation (Y.bdryPt b) (Y.bdryVec b) →
      0 < rateAlong (fun y => (E.incl y).2) m.pt m.vec) ∧
    (¬ IsBoundaryPositive Y.orientation (Y.bdryPt b) (Y.bdryVec b) →
      rateAlong (fun y => (E.incl y).2) m.pt m.vec < 0)
  /-- There is no other marked point. -/
  over : ∀ m ∈ M, (E.incl m.pt).1 ∈ range Y.bulkPt ∪ range Y.bdryPt

/-- The double with other marks. -/
def Double.withMarks (E : Double Y) {M : Set (MarkedPoint C E.surface.surface)}
    (h : IsMarkFamily E M) : Double Y :=
  { E with
    surface := { E.surface with marks := M, finite_marks := h.finite, injOn_pt := h.injOn_pt }
    marks_bulk := h.bulk
    marks_bulk_opposite := h.opposite
    marks_bdry := h.bdry
    marks_over := h.over }

/-- **Marks on the double of a cut sheet.**  The marks of the double `D` carried by a lift `g` of
the map `r`, with marks `q` over the new insertions. -/
theorem exists_markFamily (D : Double X) (E : Double Y) {r : X.carrier → Y.carrier}
    {U : Set X.carrier} (hU : IsOpen U)
    (hr : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ r x ∧
      X.orientation.PreservesAt Y.orientation r x)
    (hri : InjOn r U) {g : D.surface.surface.carrier → E.surface.surface.carrier}
    (hg : ∀ s, (D.incl s).1 ∈ U → (E.incl (g s)).1 = r (D.incl s).1 ∧
      SignType.sign (E.incl (g s)).2 = SignType.sign (D.incl s).2)
    {iB : X.Bulk → Y.Bulk} (hiB : ∀ b, X.bulkPt b ∈ U ∧ Y.bulkPt (iB b) = r (X.bulkPt b) ∧
      (∃ c > (0 : ℝ), tangentCoord (Y.bulkVec (iB b)) =
        c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) r (X.bulkPt b) (X.bulkVec b))) ∧
      Y.bulkLeft (iB b) = X.bulkLeft b ∧ Y.bulkRight (iB b) = X.bulkRight b)
    {iE : X.Bdry → Y.Bdry} (hiE : ∀ b, X.bdryPt b ∈ U ∧ Y.bdryPt (iE b) = r (X.bdryPt b) ∧
      (∃ c > (0 : ℝ), tangentCoord (Y.bdryVec (iE b)) =
        c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) r (X.bdryPt b) (X.bdryVec b))) ∧
      Y.bdryColour (iE b) = X.bdryColour b)
    {κ : Type} [Finite κ] (q : κ → MarkedPoint C E.surface.surface)
    (hq : Injective fun a => (q a).pt) (hqU : ∀ a, (E.incl (q a).pt).1 ∉ r '' U)
    (hqover : ∀ a, (E.incl (q a).pt).1 ∈ range Y.bulkPt ∪ range Y.bdryPt)
    (hB : ∀ b ∉ range iB, (∀ above : Bool, ∃ a,
      E.incl (q a).pt = (Y.bulkPt b,
        (if above then 1 else -1) * Real.sqrt (E.height (Y.bulkPt b))) ∧
      (q a).positive = false ∧ (q a).colour = (if above then Y.bulkLeft b else Y.bulkRight b) ∧
      if above then IsPositivePair Y.orientation (Y.bulkPt b)
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q a).pt (q a).vec) (Y.bulkVec b)
        else IsPositivePair Y.orientation (Y.bulkPt b) (Y.bulkVec b)
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q a).pt (q a).vec)) ∧
      ∀ a a', (E.incl (q a).pt).1 = Y.bulkPt b → (E.incl (q a').pt).1 = Y.bulkPt b →
        0 < (E.incl (q a).pt).2 → (E.incl (q a').pt).2 < 0 → ∃ c > (0 : ℝ),
          tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q a').pt (q a').vec) =
            -c • tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q a).pt (q a).vec))
    (hE : ∀ b ∉ range iE, ∃ a, E.incl (q a).pt = (Y.bdryPt b, 0) ∧
      (q a).positive = false ∧ (q a).colour = Y.bdryColour b ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (q a).pt (q a).vec = 0 ∧
      (IsBoundaryPositive Y.orientation (Y.bdryPt b) (Y.bdryVec b) →
        0 < rateAlong (fun y => (E.incl y).2) (q a).pt (q a).vec) ∧
      (¬ IsBoundaryPositive Y.orientation (Y.bdryPt b) (Y.bdryVec b) →
        rateAlong (fun y => (E.incl y).2) (q a).pt (q a).vec < 0)) :
    ∃ M : Set (MarkedPoint C E.surface.surface), IsMarkFamily E M ∧ range q ⊆ M ∧
      (∀ m ∈ M, m ∈ range q ∨ ∃ m₀ ∈ D.surface.marks, (D.incl m₀.pt).1 ∈ U ∧
        m.pt = g m₀.pt ∧ m.positive = m₀.positive ∧ m.colour = m₀.colour ∧
        (m.vec : EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) g m₀.pt m₀.vec) ∧
      ∀ m₀ ∈ D.surface.marks, ∃ m ∈ M, m.pt = g m₀.pt ∧ (E.incl m.pt).1 ∈ r '' U := by
  classical
  -- the lift at the marks
  have hmU : ∀ m ∈ D.surface.marks, (D.incl m.pt).1 ∈ U := fun m hm => by
    rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hb ▸ (hiB b).1
    · exact hb ▸ (hiE b).1
  have hev : ∀ m ∈ D.surface.marks, ∀ᶠ y in 𝓝 m.pt, (E.incl (g y)).1 = r (D.incl y).1 ∧
      SignType.sign (E.incl (g y)).2 = SignType.sign (D.incl y).2 := fun m hm =>
    ((hU.preimage (continuous_fst.comp D.incl.continuous)).eventually_mem (hmU m hm)).mono
      fun y hy => hg y hy
  have hsm := fun m hm => D.isDoubling.lift_smooth E.isDoubling (hev m hm) (hr _ (hmU m hm)).1
  have hfst : ∀ m ∈ D.surface.marks, ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (g m.pt)
        (mfderiv (𝓡 2) (𝓡 2) g m.pt v) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) r (D.incl m.pt).1
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt v) := fun m hm v => by
    have h1 := mfderiv_comp_apply (g := fun y => (E.incl y).1) m.pt
      ((contMDiff_fst.comp E.contMDiff_incl).mdifferentiableAt (by simp))
      ((hsm m hm).1.mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply (g := r) (f := fun y => (D.incl y).1) m.pt
      ((hr _ (hmU m hm)).1.mdifferentiableAt (by simp))
      ((contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)) v
    have h3 : (fun y => (E.incl y).1) ∘ g =ᶠ[𝓝 m.pt] r ∘ fun y => (D.incl y).1 :=
      (hev m hm).mono fun y hy => hy.1
    rw [h3.mfderiv_eq] at h1
    exact h1.symm.trans h2
  let push : D.surface.marks → MarkedPoint C E.surface.surface := fun m =>
    ⟨g m.1.pt, m.1.positive, mfderiv (𝓡 2) (𝓡 2) g m.1.pt m.1.vec,
      fun h => m.1.vec_ne_zero ((hsm _ m.2).2.1.1 (h.trans (map_zero _).symm)), m.1.colour⟩
  have hpushU : ∀ m, (E.incl (push m).pt).1 ∈ r '' U := fun m =>
    ⟨_, hmU _ m.2, ((hev _ m.2).self_of_nhds.1).symm⟩
  have hback : ∀ (m : D.surface.marks) x, x ∈ U → (E.incl (push m).pt).1 = r x →
      (D.incl m.1.pt).1 = x := fun m x hx h =>
    hri (hmU _ m.2) hx ((hev _ m.2).self_of_nhds.1.symm.trans h)
  refine ⟨range q ∪ range push, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, subset_union_left, ?_, ?_⟩
  · have := D.surface.finite_marks.to_subtype
    exact (finite_range q).union (finite_range push)
  · rintro _ (⟨a, rfl⟩ | ⟨m, rfl⟩) _ (⟨a', rfl⟩ | ⟨m', rfl⟩) h
    · exact congrArg q (hq h)
    · exact absurd (h ▸ hpushU m') (hqU a)
    · exact absurd (h.symm ▸ hpushU m) (hqU a')
    · refine congrArg push (Subtype.ext (D.surface.injOn_pt m.2 m'.2 (D.isDoubling.eq_of ?_ ?_)))
      · exact hri (hmU _ m.2) (hmU _ m'.2) (((hev _ m.2).self_of_nhds.1.symm.trans
          (congrArg (fun y => (E.incl y).1) h)).trans (hev _ m'.2).self_of_nhds.1)
      · exact ((hev _ m.2).self_of_nhds.2.symm.trans
          (congrArg (fun y => SignType.sign (E.incl y).2) h)).trans (hev _ m'.2).self_of_nhds.2
  · intro b above
    by_cases hb : b ∈ range iB
    · obtain ⟨b₀, rfl⟩ := hb
      obtain ⟨hbU, hpt, ⟨c, hc, hvec⟩, hl, hrt⟩ := hiB b₀
      obtain ⟨m, hm, hmpt, hmp, hmc, hmo⟩ := D.marks_bulk b₀ above
      refine ⟨push ⟨m, hm⟩, Or.inr ⟨_, rfl⟩, ?_, hmp, ?_, ?_⟩
      · have h1 : (E.incl (g m.pt)).1 = Y.bulkPt (iB b₀) := by
          rw [(hev m hm).self_of_nhds.1, hmpt, hpt]
        refine Prod.ext h1 ?_
        have h2 : |(E.incl (g m.pt)).2| = Real.sqrt (E.height (Y.bulkPt (iB b₀))) := by
          rw [← Real.sqrt_sq_eq_abs, E.incl_level, h1]
        have hpos : 0 < Real.sqrt (D.height (X.bulkPt b₀)) := Real.sqrt_pos.2
          ((D.isBoundaryDefining.nonneg _).lt_of_ne fun e =>
            Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (X.bulkPt_interior b₀)
              ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm))
        show (E.incl (g m.pt)).2 = _
        rw [← sign_mul_abs (E.incl (g m.pt)).2, h2, (hev m hm).self_of_nhds.2, hmpt]
        cases above <;> simp [hpos]
      · show m.colour = _
        rw [hmc, hl, hrt]
      · have hdr := hfst m hm m.vec
        rw [show (D.incl m.pt).1 = X.bulkPt b₀ by rw [hmpt]] at hdr
        cases above <;> simp only [Bool.false_eq_true, if_false, if_true] at hmo ⊢
        · exact (isPositivePair_congr hpt hc one_pos hvec
            (hdr.trans (one_smul ℝ _).symm)).2 ((isPositivePair_mfderiv_iff (hr _ hbU).2).2 hmo)
        · exact (isPositivePair_congr hpt one_pos hc (hdr.trans (one_smul ℝ _).symm)
            hvec).2 ((isPositivePair_mfderiv_iff (hr _ hbU).2).2 hmo)
    · obtain ⟨a, ha⟩ := (hB b hb).1 above
      exact ⟨q a, Or.inl ⟨a, rfl⟩, ha⟩
  · intro b m hm m' hm' h h' hp hn
    by_cases hb : b ∈ range iB
    · obtain ⟨b₀, rfl⟩ := hb
      obtain ⟨hbU, hpt, -⟩ := hiB b₀
      rcases hm with ⟨a, rfl⟩ | ⟨n, rfl⟩
      · exact absurd ⟨_, hbU, (h.trans hpt).symm⟩ (hqU a)
      rcases hm' with ⟨a, rfl⟩ | ⟨n', rfl⟩
      · exact absurd ⟨_, hbU, (h'.trans hpt).symm⟩ (hqU a)
      obtain ⟨c, hc, hcc⟩ := D.marks_bulk_opposite b₀ n.1 n.2 n'.1 n'.2
        (hback n _ hbU (h.trans hpt)) (hback n' _ hbU (h'.trans hpt))
        (sign_eq_one_iff.1 ((hev _ n.2).self_of_nhds.2.symm.trans (sign_pos hp)))
        (sign_eq_neg_one_iff.1 ((hev _ n'.2).self_of_nhds.2.symm.trans (sign_neg hn)))
      refine ⟨c, hc, (hfst _ n'.2 _).trans ?_⟩
      refine Eq.trans ?_ (congrArg (-c • ·) (hfst _ n.2 n.1.vec)).symm
      have e : (D.incl n.1.pt).1 = (D.incl n'.1.pt).1 :=
        (hback n _ hbU (h.trans hpt)).trans (hback n' _ hbU (h'.trans hpt)).symm
      rw [e]
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡∂ 2) r (D.incl n'.1.pt).1
      exact (congrArg L hcc).trans (map_smul L (-c) _)
    · rcases hm with ⟨a, rfl⟩ | ⟨n, rfl⟩
      · rcases hm' with ⟨a', rfl⟩ | ⟨n', rfl⟩
        · exact (hB b hb).2 a a' h h' hp hn
        · exact absurd (h.trans h'.symm ▸ hpushU n') (hqU a)
      · exfalso
        rcases D.marks_over n.1 n.2 with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact hb ⟨c, Y.bulkPt_injective (((hiB c).2.1.trans (congrArg r hc)).trans
            ((hev _ n.2).self_of_nhds.1.symm.trans h))⟩
        · have h1 : Y.bdryPt (iE c) = Y.bulkPt b := ((hiE c).2.1.trans (congrArg r hc)).trans
            ((hev _ n.2).self_of_nhds.1.symm.trans h)
          exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Y.bulkPt_interior b)
            (h1 ▸ Y.bdryPt_boundary (iE c))
  · intro b
    by_cases hb : b ∈ range iE
    · obtain ⟨b₀, rfl⟩ := hb
      obtain ⟨hbU, hpt, ⟨c, hc, hvec⟩, hcol⟩ := hiE b₀
      obtain ⟨m, hm, hmpt, hmp, hmc, hmv, hmpos, hmneg⟩ := D.marks_bdry b₀
      obtain ⟨a, ha, hrate⟩ := (hsm m hm).2.2 (by rw [hmpt])
      have hiff : IsBoundaryPositive Y.orientation (Y.bdryPt (iE b₀)) (Y.bdryVec (iE b₀)) ↔
          IsBoundaryPositive X.orientation (X.bdryPt b₀) (X.bdryVec b₀) :=
        (isBoundaryPositive_congr_ray hpt hc hvec).trans
          (isBoundaryPositive_mfderiv_iff (hr _ hbU).1 (hr _ hbU).2 (X.bdryPt_boundary b₀))
      refine ⟨push ⟨m, hm⟩, Or.inr ⟨_, rfl⟩, Prod.ext ?_ ?_, hmp, hmc.trans hcol.symm,
        (hfst m hm m.vec).trans ?_, fun h => ?_, fun h => ?_⟩
      · show (E.incl (g m.pt)).1 = _
        rw [(hev m hm).self_of_nhds.1, hmpt, hpt]
      · show (E.incl (g m.pt)).2 = 0
        rw [← sign_eq_zero_iff, (hev m hm).self_of_nhds.2, hmpt]
        exact sign_zero
      · exact (congrArg _ hmv).trans (map_zero _)
      · exact lt_of_lt_of_eq (mul_pos ha (hmpos (hiff.1 h))) (hrate m.vec).symm
      · exact (hrate m.vec).trans_lt (mul_neg_of_pos_of_neg ha (hmneg (mt hiff.2 h)))
    · obtain ⟨a, ha⟩ := hE b hb
      exact ⟨q a, Or.inl ⟨a, rfl⟩, ha⟩
  · rintro _ (⟨a, rfl⟩ | ⟨m, rfl⟩)
    · exact hqover a
    · rw [show (E.incl (push m).pt).1 = r (D.incl m.1.pt).1 from (hev _ m.2).self_of_nhds.1]
      rcases D.marks_over m.1 m.2 with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨iB c, (hiB c).2.1.trans (congrArg r hc)⟩
      · exact Or.inr ⟨iE c, (hiE c).2.1.trans (congrArg r hc)⟩
  · rintro _ (⟨a, rfl⟩ | ⟨m, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨m.1, m.2, hmU _ m.2, rfl, rfl, rfl, rfl⟩
  · exact fun m hm => ⟨push ⟨m, hm⟩, Or.inr ⟨_, rfl⟩, rfl, hpushU ⟨m, hm⟩⟩

end DefectTQFT.FRS

end
