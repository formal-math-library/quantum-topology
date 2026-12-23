/-
A framed tangle presents one class of cobordisms, up to isotopy.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Moves
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# The class presented by a framed tangle

Two surgery presentations whose framed tangles are isotopic with free ends present one class of
cobordisms, whatever tubes and fillings they use: both are brought to the box of width and height
two and to normal tubes with the same speed at the ends, and these present equivalent cobordisms.

## Main results

* `FiniteTypeFoundations.IsPresentedClass.eq_of_freeEndIsotopic`
-/

open Set Filter Topology Metric

noncomputable section

namespace FiniteTypeFoundations

open RelativeKirby

variable {g f k : ℕ}

/-- A surgery presentation stays one when the box is rescaled affinely. -/
theorem exists_rescale_two {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    (h : IsSurgeryOn S B) :
    ∃ S₂ : FramedTangleB (g + f) k, S.IsRescaling S₂ ∧ S₂.width = 2 ∧ S₂.height = 2 ∧
      IsSurgeryOn S₂ B := by
  have hw : 0 < 2 / S.width := div_pos two_pos S.width_pos
  have hh : 0 < 2 / S.height := div_pos two_pos S.height_pos
  have hf := FramedTangleB.isIncrDiffeo_const_mul hw
  have hg := FramedTangleB.isIncrDiffeo_const_mul hh
  set S₂ := S.rescale _ _ hf hg (mul_zero _) (mul_zero _)
  have ew : S₂.width = 2 := div_mul_cancel₀ 2 S.width_pos.ne'
  have eh : S₂.height = 2 := div_mul_cancel₀ 2 S.height_pos.ne'
  have hbox : ∀ q : ℝ × ℝ × ℝ, boxToCube S₂.toTangleB
      (2 / S.width * q.1, q.2.1, 2 / S.height * q.2.2) = boxToCube S.toTangleB q := fun q => by
    simp only [boxToCube, ew, eh]
    ring_nf
  have hlin : ∀ x v : ℝ × ℝ × ℝ, boxToCubeLinear S₂.toTangleB
      (deriv (fun r => 2 / S.width * r) x.1 * v.1, v.2.1,
        deriv (fun r => 2 / S.height * r) x.2.2 * v.2.2) = boxToCubeLinear S.toTangleB v :=
    fun x v => by
      have hd : ∀ c x : ℝ, deriv (fun r => c * r) x = c := fun c x => by simp
      simp only [boxToCubeLinear, ew, eh, hd]
      ring_nf
  obtain ⟨K, J, ⟨hK, hJ, hrest⟩, hfill⟩ := h
  refine ⟨S₂, S.isRescaling_rescale hf hg _ _, ew, eh, K, J,
    ⟨fun a => ⟨(hK a).1, fun t ht => ?_⟩, fun j => ⟨(hJ j).1, fun t ht => ?_⟩, hrest⟩, hfill⟩
  · have e1 : (fun s => boxToCube S₂.toTangleB (S₂.arc (finSumFinEquiv a) s)) =
        fun s => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) s) := funext fun s => hbox _
    show K a (t, 0) = _ ∧ _
    rw [e1]
    simp only [show boxToCubeLinear S₂.toTangleB (S₂.arcFrame (finSumFinEquiv a) t) =
      boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t) from hlin _ _]
    exact (hK a).2 t ht
  · have e1 : (fun s => boxToCube S₂.toTangleB (S₂.circle j s)) =
        fun s => boxToCube S.toTangleB (S.circle j s) := funext fun s => hbox _
    show J j (t, 0) = _ ∧ _
    rw [e1]
    simp only [show boxToCubeLinear S₂.toTangleB (S₂.circleFrame j t) =
      boxToCubeLinear S.toTangleB (S.circleFrame j t) from hlin _ _]
    exact (hJ j).2 t ht

namespace RelativeKirby

/-- Normal tubes are normal over shorter lengths. -/
private theorem IsNormalTubes.mono {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space} {c η η' : ℝ}
    (h : IsNormalTubes S B K J c η) (hη : 0 < η') (hle : η' ≤ η) :
    IsNormalTubes S B K J c η' :=
  { h with
    length_pos := hη
    length_le := hle.trans h.length_le
    length_lt := (mul_le_mul_of_nonneg_left hle h.speed_pos.le).trans_lt h.length_lt
    straight := fun a b t w ht hw => h.straight a b t w ⟨ht.1, ht.2.trans hle⟩ hw }

end RelativeKirby

/-- **A framed tangle presents one class, up to isotopy with free ends.** -/
theorem IsPresentedClass.eq_of_freeEndIsotopic {S S' : FramedTangleB (g + f) k}
    {x y : CobordismClass g f} (h : S.FreeEndIsotopic S') (hx : IsPresentedClass S x)
    (hy : IsPresentedClass S' y) : x = y := by
  obtain ⟨B, M, hS, hM, rfl⟩ := hx
  obtain ⟨B', M', hS', hM', rfl⟩ := hy
  refine Quot.sound ?_
  obtain ⟨T, hr, hw, hh, hT⟩ := exists_rescale_two hS
  obtain ⟨T', hr', hw', hh', hT'⟩ := exists_rescale_two hS'
  have hends : Set.range T.toTangleB.endPoint = Set.range T'.toTangleB.endPoint := by
    refine congrArg Set.range (funext fun e => ?_)
    obtain ⟨i, b⟩ := e
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    refine boxToCube_injective T.toTangleB ((hT.hasStandardEnds a b).trans ?_)
    rw [← hT'.hasStandardEnds a b]
    simp only [boxToCube, hw, hw', hh, hh']
  have hfix : T.FixedEndIsotopic T' :=
    ((hr.isotopic.freeEndIsotopic.symm.trans h).trans
      hr'.isotopic.freeEndIsotopic).fixedEndIsotopic_of_endPoints_eq (hw.trans hw'.symm)
      (hh.trans hh'.symm) hends
  obtain ⟨c₀, hc₀, hn⟩ := exists_normalTubes hT hw hh
  obtain ⟨c₁, hc₁, hn'⟩ := exists_normalTubes hT' hw' hh'
  have hc : 0 < min c₀ c₁ := lt_min hc₀ hc₁
  obtain ⟨T₁, K, J, η, hi, hN⟩ := hn (min c₀ c₁ / 2)
    ⟨half_pos hc, (half_lt_self hc).trans_le (min_le_left _ _)⟩
  obtain ⟨T₁', K', J', η', hi', hN'⟩ := hn' (min c₀ c₁ / 2)
    ⟨half_pos hc, (half_lt_self hc).trans_le (min_le_right _ _)⟩
  have hiso : T₁.FixedEndIsotopic T₁' := (hi.symm.trans hfix).trans hi'
  exact (hN.mono (lt_min hN.length_pos hN'.length_pos) (min_le_left _ _)).cobordism_equivalent
    (hN'.mono (lt_min hN.length_pos hN'.length_pos) (min_le_right _ _))
    (FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic hiso hN.vertical hN'.vertical hN.blackboard
      hN'.blackboard) hM hM'

end FiniteTypeFoundations

end
