/-
Charts of signed pairs of points on the picture of the sphere around a surface.
-/
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.FurtherNotions.ChartOrientation
import Mathlib.Topology.Separation.Basic

/-!
# The pair of points around a surface

The negative point of a signed pair goes to the front of the picture of a surface, whose source
is there, and the positive one to the back.

## Main results

* `DefectTQFT.StratifiedComplex.IsSignedPair.nonempty_chart`
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 3} {a b : L 3}

/-- The point of the picture for a sign. -/
def pairPoint (σ : ℤˣ) : pointPair :=
  if σ = 1 then ⟨![0, 1 / 2, 1 / 2], Or.inl rfl⟩ else ⟨![1, 1 / 2, 1 / 2], Or.inr rfl⟩

theorem pairPoint_bijective : Function.Bijective pairPoint := by
  constructor
  · intro σ τ h
    have h0 := congrArg (fun q : pointPair => q.1 0) h
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      first | rfl | simp [pairPoint] at h0
  · rintro ⟨q, rfl | hq⟩
    · exact ⟨1, by simp [pairPoint]⟩
    · obtain rfl : q = _ := hq
      exact ⟨-1, by simp [pairPoint]⟩

/-- A signed pair with `a` negative and `b` positive has a chart on the picture of a surface from
`a` to `b`. -/
theorem IsSignedPair.nonempty_chart
    (h : IsSignedPair P fun σ => ⟨3, if σ = 1 then b else a⟩) :
    Nonempty (P.PictureIso pointPair (pairMark a b)
      fun q => [cubeOutward q, Pi.single 2 1, Pi.single 1 1]) := by
  classical
  have hv : ∀ x : P.Space, ∃ v ∈ P.vertices, P.support x.1 = {v} ∧ x.1 = Pi.single v 1 := by
    intro x
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    obtain ⟨⟨v, hv, hs⟩, -, -⟩ := eq_singleton_of_label hy
    exact ⟨v, hv, hs, eq_single_of_support_subset_singleton x hs.le⟩
  choose vtx hvtx hsupp hsingle using hv
  let sgn : P.Space → ℤˣ := fun x => P.orient {vtx x}
  have hsgn : Function.Bijective sgn := by
    constructor
    · intro x y hxy
      obtain ⟨v, -, -, huniq⟩ := h (sgn x)
      refine Subtype.ext ?_
      rw [hsingle x, hsingle y, huniq _ (hvtx x) rfl, huniq _ (hvtx y) hxy.symm]
    · intro σ
      obtain ⟨v, hl, ho, -⟩ := h σ
      let x : P.Space := ⟨Pi.single v 1, mem_points_of_mem_faces (s := {v})
        (Option.isSome_iff_exists.2 ⟨_, hl⟩)
        (fun u => by rcases eq_or_ne u v with rfl | hu <;> simp [*])
        (fun u hu => Pi.single_eq_of_ne (by simpa using hu) _) (by simp)⟩
      refine ⟨x, ?_⟩
      have hx : (Pi.single v 1 : ℕ → ℝ) = Pi.single (vtx x) 1 := hsingle x
      have := congrFun hx v
      rw [Pi.single_eq_same] at this
      have hvx : v = vtx x := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at this
        exact one_ne_zero this
      change P.orient {vtx x} = σ
      rw [← hvx]
      exact ho
  let E : P.Space ≃ pointPair :=
    (Equiv.ofBijective sgn hsgn).trans (Equiv.ofBijective pairPoint pairPoint_bijective)
  have hP : Finite P.Space := Finite.of_equiv _ (Equiv.ofBijective sgn hsgn).symm
  have hQ : Finite pointPair := Finite.of_equiv _ E
  have := Fintype.ofFinite P.Space
  have := Fintype.ofFinite pointPair
  refine ⟨.ofBarycentres
    { E with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    (fun x => ⟨Set.univ, Filter.univ_mem, Finset.univ.image fun q : pointPair =>
      AffineMap.const ℝ (ℕ → ℝ) q.1, fun y _ => ⟨AffineMap.const ℝ _ (E y).1,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩⟩)
    (fun x => ?_) fun s k hs p htop hp _ hd x hx => ?_⟩
  · change P.labelAt x = some (pairMark a b (pairPoint (sgn x)).1).stratum
    rw [labelAt, hsupp x, h.label_eq (hvtx x)]
    rcases Int.units_eq_one_or (P.orient {vtx x}) with ho | ho <;>
      simp [sgn, pairPoint, pairMark, Mark.stratum, ho]
  · obtain ⟨y, hy, -⟩ := htop
    obtain ⟨⟨v, -, rfl⟩, -, -⟩ := eq_singleton_of_label hy
    obtain rfl : k = 0 := by simpa using hs
    obtain rfl : x = p 0 := Subtype.ext (by simpa using hx)
    have hvv : v = vtx (p 0) := by
      have := hp 0
      rw [hsupp, Finset.singleton_subset_iff, Finset.mem_singleton] at this
      exact this.symm
    subst hvv
    have hone : ∀ j, (p j).1 (vtx (p 0)) = 1 := fun j => by
      rw [eq_single_of_support_subset_singleton _ (hp j), Pi.single_eq_same]
    change 0 < _ * _ * (pairMark a b (pairPoint (sgn (p 0))).1).orientValue
      (_ ++ [cubeOutward (pairPoint (sgn (p 0))).1, Pi.single 2 1, Pi.single 1 1])
    rcases Int.units_eq_one_or (P.orient {vtx (p 0)}) with ho | ho <;>
      simp [sgn, pairPoint, pairMark, Mark.orientValue, cubeOutward, Matrix.det_fin_three,
        frameDet, ho, hone]

end DefectTQFT.StratifiedComplex

end
