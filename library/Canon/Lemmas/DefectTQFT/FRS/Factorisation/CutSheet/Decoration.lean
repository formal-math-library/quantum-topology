/-
The decoration of a cut and capped world sheet off the caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Surface
import Canon.Lemmas.Manifold.BoundaryInverse

/-!
# The old decoration of a cut sheet

Off the cut the surface of a cut world sheet has the boundary of the old one, and there boundary
insertions keep their modules on both sides.

## Main results

* `DefectTQFT.FRS.CutSurface.exists_near_rest`: the sides of an old boundary insertion.
* `DefectTQFT.FRS.isLocalDiffeomorphAt_of_preservesAt`: a criterion for the embedding of the band.
-/

open CategoryTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {oP : Manifold.Orientation (𝓡∂ 2) P}

/-- A smooth map which preserves orientation and keeps the boundary is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_preservesAt {B : Opens P} {F : P → X}
    (hs : ∀ p ∈ B, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ F p)
    (hbd : ∀ p ∈ B, p ∈ (𝓡∂ 2).boundary P → F p ∈ (𝓡∂ 2).boundary X) {p : P} (hp : p ∈ B)
    (ho : oP.PreservesAt oX F p) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ F p := by
  refine isLocalDiffeomorphAt_of_comp_val (⟨p, hp⟩ : B) ?_
  have hFs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (F ∘ Subtype.val : B → X) := fun y =>
    (hs y y.2).comp y contMDiff_subtype_val.contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hFs ?_
    (Eventually.of_forall fun y hy =>
      hbd y y.2 (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hy))
  obtain ⟨A, hA, -⟩ := ho
  rw [mfderiv_comp (⟨p, hp⟩ : B) ((hs p hp).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
    Manifold.mfderiv_opens_subtype_val]
  show Function.Bijective fun v => mfderiv (𝓡∂ 2) (𝓡∂ 2) F p v
  rw [← (funext hA : (fun v => A v) = fun v => mfderiv (𝓡∂ 2) (𝓡∂ 2) F p v)]
  exact A.bijective

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
  {oP : Manifold.Orientation (𝓡∂ 2) P} {F : P → X.carrier} {h : P → ℝ} {ε : ℝ}
  (Y : CutSurface X.orientation oP F h ε)

theorem CutSurface.rest_mem_boundary_iff {x : X.carrier} (hx : x ∉ F '' {p | h p = 0}) :
    Y.rest x ∈ (𝓡∂ 2).boundary Y.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier :=
  ((Y.rest_spec x hx).1.isBoundaryPoint_iff (by simp)).symm

theorem CutSurface.cap_mem_boundary_iff {b : Bool} {p : P} (hp : -ε < side b * h p) :
    Y.cap b p ∈ (𝓡∂ 2).boundary Y.carrier ↔ p ∈ (𝓡∂ 2).boundary P :=
  ((Y.cap_spec b p hp).1.isBoundaryPoint_iff (by simp)).symm

/-- A label which is the old one off the cut is constant near the old points. -/
theorem CutSurface.eventually_label_rest {J : Type} {pt : J → Y.carrier}
    (label : ↥((𝓡∂ 2).boundary Y.carrier \ range pt) → Mod C A)
    (hpt : ∀ b, Y.rest (X.bdryPt b) ∈ range pt)
    (hlabel : ∀ x y, x.1 ∉ F '' {p | h p = 0} → Y.rest x.1 = y.1 → label y = X.segmentLabel x)
    {x : X.carrier} (hx : x ∉ F '' {p | h p = 0})
    {y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt)} (e : Y.rest x = y.1) :
    ∀ᶠ y' in 𝓝 y, label y' = label y := by
  have hold : ∀ x ∉ F '' {p | h p = 0}, ∀ y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt),
      Y.rest x = y.1 → x ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
    fun x hx y e => ⟨(Y.rest_mem_boundary_iff hx).1 (e ▸ y.2.1), by
      rintro ⟨b, rfl⟩
      exact y.2.2 (e ▸ hpt b)⟩
  rw [hlabel ⟨x, hold x hx y e⟩ y hx e]
  have hev := X.isLocallyConstant_segmentLabel.eventually_eq ⟨x, hold x hx y e⟩
  rw [nhds_subtype, eventually_comap] at hev
  obtain ⟨Φ, hxΦ, hΦ⟩ := (Y.rest_spec x hx).1
  have hS : {z | (∀ a : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), a.1 = z →
      X.segmentLabel a = X.segmentLabel ⟨x, hold x hx y e⟩) ∧
        z ∉ F '' {p | h p = 0} ∧ z ∈ Φ.source} ∈ 𝓝 x := by
    filter_upwards [hev, Y.isClosed_cut.isOpen_compl.mem_nhds hx, Φ.open_source.mem_nhds hxΦ]
      with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have himg := Φ.toOpenPartialHomeomorph.image_mem_nhds (x := x) hxΦ hS
  rw [nhds_subtype]
  have he : Φ.toOpenPartialHomeomorph x = y.1 := (hΦ hxΦ).symm.trans e
  rw [he] at himg
  refine eventually_comap.2 (mem_of_superset himg ?_)
  rintro _ ⟨z, ⟨hz, hzZ, hzΦ⟩, rfl⟩ y' hy'
  have e' : Y.rest z = y'.1 := (hΦ hzΦ).trans hy'.symm
  rw [hlabel ⟨z, hold z hzZ y' e'⟩ y' hzZ e']
  exact hz ⟨z, hold z hzZ y' e'⟩ rfl

/-- Next to an old boundary insertion the labels are the old ones, with the old sides. -/
theorem CutSurface.exists_near_rest {J : Type} {pt : J → Y.carrier}
    (label : ↥((𝓡∂ 2).boundary Y.carrier \ range pt) → Mod C A)
    (hpt : ∀ b, Y.rest (X.bdryPt b) ∈ range pt)
    (hlabel : ∀ x y, x.1 ∉ F '' {p | h p = 0} → Y.rest x.1 = y.1 → label y = X.segmentLabel x)
    {b : X.Bdry} (hb : X.bdryPt b ∉ F '' {p | h p = 0})
    (v : TangentSpace (𝓡∂ 2) (Y.rest (X.bdryPt b)))
    (hv : IsBoundaryPositive Y.orientation (Y.rest (X.bdryPt b)) v) :
    ∃ O ∈ 𝓝 (Y.rest (X.bdryPt b)),
      ∀ y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt), y.1 ∈ O →
        (0 < (extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) y.1 1 -
            extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) (Y.rest (X.bdryPt b)) 1) *
              tangentCoord v 1 → label y = X.bdrySource b) ∧
        ((extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) y.1 1 -
            extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) (Y.rest (X.bdryPt b)) 1) *
              tangentCoord v 1 < 0 → label y = X.bdryTarget b) := by
  obtain ⟨hld, ho⟩ := Y.rest_spec _ hb
  obtain ⟨v₀, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv hld (by simp)).2 v
  rw [isBoundaryPositive_mfderiv_iff hld ho (X.bdryPt_boundary b)] at hv
  obtain ⟨O, hO, hnear⟩ := X.segmentLabel_near b v₀ hv
  obtain ⟨c, -, -, hside⟩ :=
    exists_coord_mfderiv_of_isLocalDiffeomorphAt hld (X.bdryPt_boundary b)
  have hv0 : v₀ ≠ 0 := by
    obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
    rintro rfl
    have := ((hσ _).1 hv).2
    simp [tangentCoord_zero] at this
  obtain ⟨Φ, hΦb, hΦ⟩ := id hld
  set S : Set X.carrier := {x | x ∈ O ∧ x ∉ F '' {p | h p = 0} ∧ x ∈ Φ.source ∧
    (x ∈ (𝓡∂ 2).boundary X.carrier →
      SignType.sign ((extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) (Y.rest x) 1 -
            extChartAt (𝓡∂ 2) (Y.rest (X.bdryPt b)) (Y.rest (X.bdryPt b)) 1) *
          tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bdryPt b) v₀) 1) =
        SignType.sign ((extChartAt (𝓡∂ 2) (X.bdryPt b) x 1 -
          extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) * tangentCoord v₀ 1))} with hS
  have hSb : S ∈ 𝓝 (X.bdryPt b) := by
    filter_upwards [hO, Y.isClosed_cut.isOpen_compl.mem_nhds hb, Φ.open_source.mem_nhds hΦb,
      hside v₀ hv.1 hv0] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨Y.rest '' S, ?_, fun y hy => ?_⟩
  · have h1 := Φ.toOpenPartialHomeomorph.image_mem_nhds (x := X.bdryPt b) hΦb hSb
    rw [hΦ hΦb]
    refine mem_of_superset h1 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, hΦ hx.2.2.1⟩
  obtain ⟨x, ⟨hxO, hxZ, -, hx⟩, e⟩ := hy
  have hxb : x ∈ (𝓡∂ 2).boundary X.carrier := (Y.rest_mem_boundary_iff hxZ).1 (e ▸ y.2.1)
  have hxr : x ∉ range X.bdryPt := by
    rintro ⟨b', rfl⟩
    exact y.2.2 (e ▸ hpt b')
  rw [hlabel ⟨x, hxb, hxr⟩ y hxZ e]
  have hs := hx hxb
  rw [e] at hs
  exact ⟨fun hp => (hnear ⟨x, hxb, hxr⟩ hxO).1
      (sign_eq_one_iff.1 (hs.symm.trans (sign_pos hp))),
    fun hn => (hnear ⟨x, hxb, hxr⟩ hxO).2
      (sign_eq_neg_one_iff.1 (hs.symm.trans (sign_neg hn)))⟩

end DefectTQFT.FRS

end
