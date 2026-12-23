/-
World sheets on one and on two flat discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc
import Canon.Lemmas.DefectTQFT.FRS.PolarCap
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Two-point sheets on flat discs

The flat disc with boundary insertions at `(0, ±1)`, germs anticlockwise, the half `x < 0` of the
circle labelled by the module `ms true` and the other by `ms false`; two such discs.

## Main definitions

* `DefectTQFT.FlatDisc.discPair ms ψ hψ`: one disc.
* `DefectTQFT.FlatDisc.discPairs ms ψ hψ`: two discs.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB Set Filter
open DefectTQFT.FRS DefectTQFT.RoundSphere

noncomputable section

universe w v u

namespace DefectTQFT.FlatDisc

/-- The angle of the rim at `(0, 1)` (`b = true`) and at `(0, -1)`. -/
def endAngle (b : Bool) : ℝ :=
  -(heightSign b * (Real.pi / 2))

theorem flatCoord_end (b : Bool) : flatCoord (rimPath (endAngle b)) = (0, heightSign b) := by
  cases b <;> simp [flatCoord_rimPath, endAngle, heightSign]

theorem endAngle_injective : Function.Injective fun b => rimPath (endAngle b) := fun a b h => by
  have := congrArg (fun x => (flatCoord x).2) h
  simp only [flatCoord_end] at this
  cases a <;> cases b <;> first | rfl | norm_num [heightSign] at this

theorem flatPt_pole (b : Bool) : flatPt (0, heightSign b) = rimPath (endAngle b) :=
  (congrArg flatPt (flatCoord_end b)).symm.trans (flatPt_flatCoord _)

/-- The germ at an end: anticlockwise. -/
def endVec (b : Bool) : TangentSpace (𝓡∂ 2) (rimPath (endAngle b)) :=
  show EuclideanSpace ℝ (Fin 2) from -rimVel (endAngle b)

theorem endVec_zero (b : Bool) : tangentCoord (endVec b) 0 = 0 := by
  simp [endVec, tangentCoord, rimVel_zero]

theorem endVec_ne_zero (b : Bool) : endVec b ≠ 0 :=
  neg_ne_zero.2 (rimVel_ne_zero _)

theorem flatDeriv_endVec (b : Bool) : flatDeriv (endVec b) = (-heightSign b, 0) := by
  have h : flatDeriv (endVec b) = -flatDeriv (x := rimPath (endAngle b)) (rimVel (endAngle b)) :=
    map_neg _ _
  rw [h, flatDeriv_rimVel]
  cases b <;> simp [endAngle, heightSign]

theorem isBoundaryPositive_endVec (b : Bool) :
    IsBoundaryPositive planarDisc.orientation (rimPath (endAngle b)) (endVec b) := by
  rw [isBoundaryPositive_iff (rimPath_mem_boundary _) (endVec_zero b), flatCoord_end,
    flatDeriv_endVec]
  cases b <;> norm_num [heightSign]

theorem flatCoord_fst_ne_zero {x : Carrier} (hx : x ∈ (𝓡∂ 2).boundary Carrier)
    (hx' : x ∉ range fun b => rimPath (endAngle b)) : (flatCoord x).1 ≠ 0 := by
  intro h
  have h2 : (flatCoord x).2 ^ 2 = 1 := by
    have := (mem_boundary_iff x).1 hx
    rw [h] at this
    linarith
  have key : ∀ b, (flatCoord x).2 = heightSign b → False := fun b hb => hx' ⟨b,
    flatCoord_injective ((flatCoord_end b).trans (Prod.ext h.symm hb.symm))⟩
  rcases sq_eq_one_iff.1 h2 with h2 | h2
  · exact key true (by simpa [heightSign] using h2)
  · exact key false (by simpa [heightSign] using h2)

/-- Near an end the boundary points after it, for the boundary orientation, are on the left for
the upper and on the right for the lower end. -/
theorem eventually_side (b : Bool) {v : TangentSpace (𝓡∂ 2) (rimPath (endAngle b))}
    (hv : IsBoundaryPositive planarDisc.orientation (rimPath (endAngle b)) v) :
    ∀ᶠ x in 𝓝 (rimPath (endAngle b)), x ∈ (𝓡∂ 2).boundary Carrier → x ≠ rimPath (endAngle b) →
      (0 < (extChartAt (𝓡∂ 2) (rimPath (endAngle b)) x 1 -
          extChartAt (𝓡∂ 2) (rimPath (endAngle b)) (rimPath (endAngle b)) 1) * tangentCoord v 1 →
        heightSign b * (flatCoord x).1 < 0) ∧
      ((extChartAt (𝓡∂ 2) (rimPath (endAngle b)) x 1 -
          extChartAt (𝓡∂ 2) (rimPath (endAngle b)) (rimPath (endAngle b)) 1) * tangentCoord v 1 < 0 →
        0 < heightSign b * (flatCoord x).1) := by
  have hend : IsBoundaryPositive planarDisc.orientation (rimPath (endAngle b))
      (show EuclideanSpace ℝ (Fin 2) from -rimVel (endAngle b)) := isBoundaryPositive_endVec b
  revert v hend
  generalize hs : endAngle b = s
  intro v hv hend
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive planarDisc.orientation (rimPath s)
  have h1 := ((hσ v).1 hv).2
  have h2 : 0 < σ * -rimVel s 1 := by
    have := ((hσ _).1 hend).2
    simpa [tangentCoord] using this
  have hvr : tangentCoord v 1 * rimVel s 1 < 0 := by
    by_contra hc
    nlinarith [mul_pos h1 h2, mul_nonneg (sq_nonneg σ) (not_lt.1 hc)]
  filter_upwards [eventually_rimPath s (half_pos Real.pi_pos)] with x hx hb hne
  obtain ⟨u, hu, rfl, hpos⟩ := hx hb hne
  have hcoord : heightSign b * (flatCoord (rimPath (s + u))).1 = Real.sin u := by
    rw [flatCoord_rimPath]
    cases b <;> simp [← hs, endAngle, heightSign, Real.cos_add]
  rw [hcoord]
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  set d := extChartAt (𝓡∂ 2) (rimPath s) (rimPath (s + u)) 1 -
    extChartAt (𝓡∂ 2) (rimPath s) (rimPath s) 1
  have key : d * tangentCoord v 1 * u < 0 := by
    have h3 : d * tangentCoord v 1 * u * rimVel s 1 ^ 2 =
        (d * rimVel s 1 * u) * (tangentCoord v 1 * rimVel s 1) := by ring
    have := sq_pos_of_ne_zero (rimVel_one_ne_zero s)
    nlinarith [mul_neg_of_pos_of_neg hpos hvr]
  constructor
  · intro h
    have : u < 0 := by nlinarith
    exact Real.sin_neg_of_neg_of_neg_pi_lt this (by linarith [Real.pi_pos])
  · intro h
    have : 0 < u := by nlinarith
    exact Real.sin_pos_of_pos_of_lt_pi this (by linarith [Real.pi_pos])

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

section

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The module of a point of the circle: `ms true` on the left, `ms false` on the right. -/
def sideLabel (ms : Bool → Mod C A) (x : Carrier) : Mod C A :=
  if (flatCoord x).1 < 0 then ms true else ms false

theorem eventually_sideLabel_eq (ms : Bool → Mod C A) {x : Carrier} (hx : (flatCoord x).1 ≠ 0) :
    ∀ᶠ y in 𝓝 x, sideLabel ms y = sideLabel ms x := by
  have hc : Continuous fun y => (flatCoord y).1 := continuous_fst.comp contMDiff_flatCoord.continuous
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [sideLabel, sideLabel, if_pos hy, if_pos h]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [sideLabel, sideLabel, if_neg (not_lt.2 hy.le), if_neg (not_lt.2 h.le)]

theorem sideLabel_near (ms : Bool → Mod C A) (b : Bool)
    {v : TangentSpace (𝓡∂ 2) (rimPath (endAngle b))}
    (hv : IsBoundaryPositive planarDisc.orientation (rimPath (endAngle b)) v) :
    ∀ᶠ x in 𝓝 (rimPath (endAngle b)), x ∈ (𝓡∂ 2).boundary Carrier → x ≠ rimPath (endAngle b) →
      (0 < (extChartAt (𝓡∂ 2) (rimPath (endAngle b)) x 1 -
          extChartAt (𝓡∂ 2) (rimPath (endAngle b)) (rimPath (endAngle b)) 1) * tangentCoord v 1 →
        sideLabel ms x = ms b) ∧
      ((extChartAt (𝓡∂ 2) (rimPath (endAngle b)) x 1 -
          extChartAt (𝓡∂ 2) (rimPath (endAngle b)) (rimPath (endAngle b)) 1) * tangentCoord v 1 < 0 →
        sideLabel ms x = ms (!b)) := by
  filter_upwards [eventually_side b hv] with x hx hb hne
  obtain ⟨hp, hn⟩ := hx hb hne
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hp h
    cases b <;> simp [heightSign] at this
    · exact if_neg (not_lt.2 this.le)
    · exact if_pos this
  · have := hn h
    cases b <;> simp [heightSign] at this
    · exact if_pos this
    · exact if_neg (not_lt.2 this.le)

end

/-- The disc with the boundary field `ψ b` at `(0, 1)` for `b = true` and at `(0, -1)`. -/
def discPair (ms : Bool → Mod C A) {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
    (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b)) : WorldSheet k A where
  carrier := Carrier
  orientation := planarDisc.orientation
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Bool
  bdryPt b := rimPath (endAngle b)
  bdryPt_boundary b := rimPath_mem_boundary _
  bdryPt_injective := endAngle_injective
  bdryVec := endVec
  bdryVec_ne_zero := endVec_ne_zero
  bdryVec_tangent := endVec_zero
  bdryColour := c
  bdrySource := ms
  bdryTarget b := ms (!b)
  bdryField := ψ
  bdryField_mem := hψ
  segmentLabel x := sideLabel ms x.1
  isLocallyConstant_segmentLabel := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (continuous_subtype_val.tendsto x).eventually
      (eventually_sideLabel_eq ms (flatCoord_fst_ne_zero x.2.1 x.2.2))
  segmentLabel_near b v hv := ⟨_, sideLabel_near ms b hv, fun x hx =>
    hx x.2.1 fun h => x.2.2 ⟨b, h.symm⟩⟩

/-- The inclusion of the first (`a = true`) or second disc. -/
def discComp : Bool → Carrier → Carrier ⊕ Carrier
  | true => Sum.inl
  | false => Sum.inr

/-- The two discs, oriented clockwise. -/
def discsOrientation : Manifold.Orientation (𝓡∂ 2) (Carrier ⊕ Carrier) :=
  planarDisc.orientation.sum planarDisc.orientation

theorem discComp_injective {a a' : Bool} {x x' : Carrier} (h : discComp a x = discComp a' x') :
    a = a' ∧ x = x' := by
  cases a <;> cases a' <;> simp [discComp] at h ⊢ <;> exact h

theorem exists_discComp (y : Carrier ⊕ Carrier) : ∃ a x, discComp a x = y := by
  rcases y with x | x
  · exact ⟨true, x, rfl⟩
  · exact ⟨false, x, rfl⟩

theorem isOpenEmbedding_discComp (a : Bool) : Topology.IsOpenEmbedding (discComp a) := by
  cases a
  · exact Topology.IsOpenEmbedding.inr
  · exact Topology.IsOpenEmbedding.inl

theorem discComp_mem_boundary_iff (a : Bool) (x : Carrier) :
    discComp a x ∈ (𝓡∂ 2).boundary (Carrier ⊕ Carrier) ↔ x ∈ (𝓡∂ 2).boundary Carrier := by
  rw [ModelWithCorners.boundary_disjointUnion]
  cases a <;> simp [discComp]

theorem extChartAt_discComp (a : Bool) (x y : Carrier) :
    extChartAt (𝓡∂ 2) (discComp a x) (discComp a y) = extChartAt (𝓡∂ 2) x y := by
  cases a
  · exact extChartAt_inr_apply
  · exact extChartAt_inl_apply

theorem isPositivePair_discComp_iff (a : Bool) {x : Carrier} {u v : EuclideanSpace ℝ (Fin 2)} :
    IsPositivePair discsOrientation (discComp a x) u v ↔
      IsPositivePair planarDisc.orientation x u v := by
  cases a <;> exact Iff.rfl

theorem isBoundaryPositive_discComp_iff (a : Bool) {x : Carrier} {v : EuclideanSpace ℝ (Fin 2)} :
    IsBoundaryPositive discsOrientation (discComp a x) v ↔
      IsBoundaryPositive planarDisc.orientation x v := by
  cases a <;> exact Iff.rfl

/-- A germ at an end of one of the two discs. -/
def endVecs (c : Bool × Bool) : TangentSpace (𝓡∂ 2) (discComp c.1 (rimPath (endAngle c.2))) :=
  show EuclideanSpace ℝ (Fin 2) from endVec c.2

/-- The module of a boundary point of the two discs. -/
def sidesLabel (ms : Bool → Mod C A) : Carrier ⊕ Carrier → Mod C A :=
  Sum.elim (sideLabel ms) (sideLabel ms)

theorem sidesLabel_discComp (ms : Bool → Mod C A) (a : Bool) (x : Carrier) :
    sidesLabel ms (discComp a x) = sideLabel ms x := by
  cases a <;> rfl

/-- Two discs, with the boundary field `ψ (a, b)` at the end `b` of the disc `a`. -/
def discPairs (ms : Bool → Mod C A) {c : Bool × Bool → C}
    (ψ : ∀ p : Bool × Bool, (ms p.2).X ⊗ c p ⟶ (ms (!p.2)).X)
    (hψ : ∀ p, ψ p ∈ boundaryFields k (ms p.2) (ms (!p.2)) (c p)) : WorldSheet k A where
  carrier := Carrier ⊕ Carrier
  orientation := discsOrientation
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Bool × Bool
  bdryPt p := discComp p.1 (rimPath (endAngle p.2))
  bdryPt_boundary p := (discComp_mem_boundary_iff p.1 _).2 (rimPath_mem_boundary _)
  bdryPt_injective := fun p q h => Prod.ext (discComp_injective h).1
    (endAngle_injective (discComp_injective h).2)
  bdryVec := endVecs
  bdryVec_ne_zero p := endVec_ne_zero p.2
  bdryVec_tangent p := endVec_zero p.2
  bdryColour := c
  bdrySource p := ms p.2
  bdryTarget p := ms (!p.2)
  bdryField := ψ
  bdryField_mem := hψ
  segmentLabel x := sidesLabel ms x.1
  isLocallyConstant_segmentLabel := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨a, y, hy⟩ := exists_discComp x.1
    have hyb : y ∈ (𝓡∂ 2).boundary Carrier := (discComp_mem_boundary_iff a y).1 (hy ▸ x.2.1)
    have hne : (flatCoord y).1 ≠ 0 := flatCoord_fst_ne_zero hyb
      fun ⟨b, hb⟩ => x.2.2 ⟨(a, b), (congrArg (discComp a) hb).trans hy⟩
    refine (continuous_subtype_val.tendsto x).eventually
      (p := fun z => sidesLabel ms z = sidesLabel ms x.1) ?_
    rw [← hy, ← (isOpenEmbedding_discComp a).map_nhds_eq, eventually_map]
    filter_upwards [eventually_sideLabel_eq ms hne] with z hz
    rw [sidesLabel_discComp, sidesLabel_discComp, hz]
  segmentLabel_near p v hv := by
    obtain ⟨a, b⟩ := p
    have h := sideLabel_near ms b ((isBoundaryPositive_discComp_iff a).1 hv)
    refine ⟨discComp a '' {x | _}, (isOpenEmbedding_discComp a).isOpenMap.image_mem_nhds h, ?_⟩
    rintro ⟨z, hzb, hzr⟩ ⟨y, hy, rfl⟩
    have hy' := hy ((discComp_mem_boundary_iff a y).1 hzb)
      fun e => hzr ⟨(a, b), congrArg (discComp a) e.symm⟩
    rw [sidesLabel_discComp, extChartAt_discComp, extChartAt_discComp]
    exact hy'

end DefectTQFT.FlatDisc

end
