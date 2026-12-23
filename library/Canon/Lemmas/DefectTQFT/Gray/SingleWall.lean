/-
A reading of the defect data of a single wall.
-/
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.FurtherNotions.ChartOrientation
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The reading of a single wall

A wall between two phases is the simplest example of defect data: the sphere around its surface
is the pair of the two phases, with a chart on the two face centres of the cube.

## Main statements

* `DefectTQFT.SingleWall.exists_reading`: the data are read with source `false` and target `true`.
-/

noncomputable section

namespace DefectTQFT.SingleWall

open Matrix StratifiedComplex

/-- The vectors that complete a point of the pair to a frame of space. -/
def pairNormal (q : Fin 3 → ℝ) : List (Fin 3 → ℝ) :=
  [cubeOutward q, Pi.single 2 1, Pi.single 1 1]

/-- The back point of the pair around a surface. -/
def back : pointPair :=
  ⟨![0, 1 / 2, 1 / 2], Or.inl rfl⟩

/-- The front point of the pair around a surface. -/
def front : pointPair :=
  ⟨![1, 1 / 2, 1 / 2], Or.inr rfl⟩

/-- The labels of a wall between two phases: no lines and no points. -/
abbrev WallLabels : Fin 4 → Type
  | 3 => Bool
  | 2 => Unit
  | _ => Empty

/-- The sphere of the wall, from `false` to `true`, for either sign. -/
def wallSphere : ∀ i : Fin 3, WallLabels i.castSucc → ℤˣ → Class WallLabels (i + 1)
  | 2, _, ε => if ε = 1 then Class.mk (twoPointSphere false true)
      else (Class.mk (twoPointSphere false true)).reverse
  | 1, x, _ => x.elim
  | 0, x, _ => x.elim

/-- The defect data of a single wall. -/
def wall : DefectData.{0} 3 where
  Label := WallLabels
  adjacency := wallSphere
  adjacency_neg
    | 2, _ => rfl
    | 1, x => x.elim
    | 0, x => x.elim
  exists_isDefectSphere
    | 2, _, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_twoPointSphere wallSphere false true⟩
      · exact ⟨(twoPointSphere false true).reverse, rfl,
          (isDefectSphere_twoPointSphere wallSphere false true).reverse⟩
    | 1, x, _ => x.elim
    | 0, x, _ => x.elim

/-- A point of the pair `twoPointSphere`. -/
theorem pair_point (x : (twoPointSphere (L := WallLabels) false true).Space) :
    (twoPointSphere (L := WallLabels) false true).support x.1 = {0} ∧ x.1 = Pi.single 0 1 ∨
      (twoPointSphere (L := WallLabels) false true).support x.1 = {1} ∧ x.1 = Pi.single 1 1 := by
  have h := mem_faces.1 x.2.2.2.1
  simp only [twoPointSphere] at h
  split_ifs at h with h0 h1
  · exact Or.inl ⟨h0, eq_single_of_support_subset_singleton x h0.le⟩
  · exact Or.inr ⟨h1, eq_single_of_support_subset_singleton x h1.le⟩
  · simp at h

/-- A vertex of the pair as a point of its realisation. -/
theorem pair_vertex {v : ℕ} (hv : v = 0 ∨ v = 1) :
    (Pi.single v 1 : ℕ → ℝ) ∈ (twoPointSphere (L := WallLabels) false true).points :=
  mem_points_of_mem_faces (s := {v}) (by
      rcases hv with rfl | rfl <;> simp [mem_faces, twoPointSphere])
    (fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*])
    (fun w hw => Pi.single_eq_of_ne (by simpa using hw) _) (by simp)

/-- The negative vertex goes to the front point and the positive one to the back. -/
def pairEquiv :
    (twoPointSphere (L := WallLabels) false true).Space ≃
      pointPair where
  toFun x := if x.1 0 = 1 then front else back
  invFun r := if r.1 0 = 1 then ⟨_, pair_vertex (Or.inl rfl)⟩ else ⟨_, pair_vertex (Or.inr rfl)⟩
  left_inv x := Subtype.ext (by
    rcases pair_point x with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h, front, back])
  right_inv r := by
    rcases r with ⟨r, h | h⟩ <;>
    · obtain rfl : r = _ := h
      exact Subtype.ext (by simp [front, back])

/-- The images of the two vertices. -/
theorem pairEquiv_apply (x : (twoPointSphere (L := WallLabels) false true).Space) :
    (x.1 = Pi.single 0 1 → (pairEquiv x).1 = ![1, 1 / 2, 1 / 2]) ∧
      (x.1 = Pi.single 1 1 → (pairEquiv x).1 = ![0, 1 / 2, 1 / 2]) := by
  constructor <;> intro h <;> simp [pairEquiv, h, front, back]

/-- The pair is charted on the picture of a surface from `false` to `true`. -/
theorem nonempty_pairChart : Nonempty
    ((twoPointSphere (L := WallLabels) false true).PictureIso pointPair (pairMark false true)
      pairNormal) := by
  have hQ : Finite pointPair :=
    ((Set.finite_singleton (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ)).insert ![0, 1 / 2, 1 / 2]).to_subtype
  have hP : Finite (twoPointSphere (L := WallLabels) false true).Space :=
    Finite.of_equiv _ pairEquiv.symm
  classical
  have := Fintype.ofFinite (twoPointSphere (L := WallLabels) false true).Space
  have := Fintype.ofFinite pointPair
  refine ⟨.ofBarycentres
    { pairEquiv with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    (fun x => ⟨Set.univ, Filter.univ_mem,
      Finset.univ.image fun r : pointPair =>
        AffineMap.const ℝ (ℕ → ℝ) r.1, fun y _ => ⟨AffineMap.const ℝ _ (pairEquiv y).1,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩⟩)
    (fun x => ?_) fun s k hs p htop hp ha hd x hx => ?_⟩
  · change _ = some (pairMark (L := WallLabels) false true (pairEquiv x).1).stratum
    rcases pair_point x with ⟨hs, h⟩ | ⟨hs, h⟩
    · rw [labelAt, hs, (pairEquiv_apply x).1 h]
      simp [twoPointSphere, pairMark, Mark.stratum]
    · rw [labelAt, hs, (pairEquiv_apply x).2 h]
      simp [twoPointSphere, pairMark, Mark.stratum]
  · obtain ⟨y, hy, hc⟩ := htop
    have h2 := (twoPointSphere (L := WallLabels) false true).card_le hy
    have h3 := y.1.is_le
    obtain rfl : k = 0 := by omega
    obtain rfl : x = p 0 := Subtype.ext (by simpa using hx)
    change 0 < _ * _ * (pairMark (L := WallLabels) false true (pairEquiv (p 0)).1).orientValue
      (_ ++ pairNormal (pairEquiv (p 0)).1)
    have hsp := hp 0
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hs
    rw [frameDet, Matrix.det_fin_one]
    rcases pair_point (p 0) with ⟨hs', h⟩ | ⟨hs', h⟩
    · rw [hs', Finset.singleton_subset_iff, Finset.mem_singleton] at hsp
      subst hsp
      rw [(pairEquiv_apply (p 0)).1 h]
      simp [h, twoPointSphere, pairMark, pairNormal, Mark.orientValue, cubeOutward,
        det_fin_three]
    · rw [hs', Finset.singleton_subset_iff, Finset.mem_singleton] at hsp
      subst hsp
      rw [(pairEquiv_apply (p 0)).2 h]
      simp [h, twoPointSphere, pairMark, pairNormal, Mark.orientValue, cubeOutward,
        det_fin_three]

/-- The data of a single wall are read with source `false` and target `true`. -/
theorem exists_reading :
    ∃ A : AdjacencyReading wall, A.source () = false ∧ A.target () = true :=
  ⟨{  source := fun _ => false
      target := fun _ => true
      fold := fun x => (x : Empty).elim
      fold_chain := fun x => (x : Empty).elim
      surface_sphere := fun _ => ⟨_, rfl, nonempty_pairChart⟩
      line_sphere := fun x => (x : Empty).elim }, rfl, rfl⟩

end DefectTQFT.SingleWall

end
