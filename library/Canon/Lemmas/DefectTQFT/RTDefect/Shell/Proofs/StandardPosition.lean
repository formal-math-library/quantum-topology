/-
The standard position of the punctures of a decorated sphere.
-/
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# The standard position of punctures

The surface `R(S, τ)` of a decorated sphere `S` is some closed surface that is triangulated by `S`.
A Reshetikhin–Turaev theory reads its states on the sphere with a row of punctures.  In the standard
position the equator is the line of the row and the tangent vectors are turned to the front, from
the right at the upper punctures and from the left at the lower ones.

## Main definitions

* `DefectTQFT.RTDefect.punctureSphere d`: the sphere with the punctures of `d` in a row.
* `DefectTQFT.RTDefect.IsMarkedBy d τ`: the triangulation `τ` of the surface of `d`.
* `DefectTQFT.RTDefect.IsStandardPosition h τ F`: the standard position.

## Main results

* `DefectTQFT.RTDefect.marks_punctureSphere`: the punctures in a row.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR RibbonGraphB Set TensorCat
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Row

/-- The points of a row of signed colours. -/
theorem boundary_orderedTensor_pts {C : Type u} : ∀ {n : ℕ} (a : Fin n → C × Bool),
    (RibbonDiagramB.boundary (orderedTensor fun i => FreeMonoidalCategory.of (a i))).pts =
      range fun i : Fin n => ((((1 / 2 : ℝ), wordPos i + 1 / 2), ((1 : ℝ), (0 : ℝ)), a i) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
  | 0, _ => (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).symm
  | n + 1, a => by
    show Boundary.movePt Block.lHalf '' (RibbonDiagramB.point (a 0)).pts ∪
      Boundary.movePt Block.rHalf '' (RibbonDiagramB.boundary
        (orderedTensor fun i : Fin n => FreeMonoidalCategory.of (a i.succ))).pts = _
    rw [boundary_orderedTensor_pts fun i => a i.succ, RibbonDiagramB.point, image_singleton,
      ← range_comp]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_range, Fin.exists_fin_succ]
    refine or_congr ?_ (exists_congr fun i => ?_)
    · rw [eq_comm]
      refine Eq.congr_left ?_
      simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, wordPos]
      norm_num
    · refine Eq.congr_left ?_
      simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, wordPos_succ]
      ring

/-- The points of a row on the sphere are `0, 1, …` in its chart. -/
theorem facePoint_eq_rowChart {N : ℕ} (i : Fin N) :
    facePoint (1 / 2, wordPos i + 1 / 2) = rowChart N (i : ℂ) := by
  have hpos : wordPos i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := (wordPlacement N).pos_mem i i.2
  have h₀ : faceCoord (1 / 2, wordPos i + 1 / 2) = (wordPos i : ℂ) := by
    apply Complex.ext <;> simp [faceCoord]
  have h₂ : ‖faceCoord (1 / 2, wordPos i + 1 / 2)‖ ≤ 2 := by
    rw [h₀, Complex.norm_real]
    exact (abs_lt.2 ⟨by linarith [hpos.1], by linarith [hpos.2]⟩ : |wordPos i| < 1).le.trans
      (by norm_num)
  have h := (wordPlacement N).planeHomeo_disc i.2 (w := 0) (by simp)
  rw [zero_div, add_zero] at h
  refine (facePoint_eq_spherePoint h₂).trans (congrArg spherePoint (h₀.trans (Eq.trans ?_ h.symm)))
  apply Complex.ext <;> simp [Placement.discMap_apply, wordPlacement]

/-- Every place on the equator is that of a puncture. -/
theorem surjective_place {marks : Bool → List ℕ} :
    Function.Surjective (place : Puncture marks → Fin (size marks)) := fun i => by
  induction i using Fin.addCases with
  | left i => exact ⟨⟨false, i.rev⟩, congrArg (Fin.castAdd _) i.rev_rev⟩
  | right i => exact ⟨⟨true, i⟩, rfl⟩

end Row

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Sphere

variable (d : SphereDrawing P E)

/-- The row of the punctures of `d` with their signs, in their order on the equator. -/
def punctureRow : FreeMonoidalCategory ((regionProduct E d.regions).carrier × Bool) :=
  orderedTensor fun i => .of ((MappingCylinder.ends d i).2.obj, (MappingCylinder.ends d i).1)

/-- The sphere with the punctures of `d` in a row. -/
def punctureSphere : DecoratedSurface (regionProduct E d.regions).carrier :=
  faceSphere (RibbonDiagramB.boundary (punctureRow d))

/-- The points of the row. -/
theorem boundary_punctureRow_pts : (RibbonDiagramB.boundary (punctureRow d)).pts =
    range fun q : Puncture d.marks => ((((1 / 2 : ℝ), wordPos (place q) + 1 / 2),
      ((1 : ℝ), (0 : ℝ)), (d.strand q.1 q.2).obj, q.1) :
        (ℝ × ℝ) × (ℝ × ℝ) × (regionProduct E d.regions).carrier × Bool) := by
  refine (boundary_orderedTensor_pts _).trans (Subset.antisymm ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨q, rfl⟩ := surjective_place i
    exact ⟨q, by simp only [MappingCylinder.ends_place]⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨place q, by simp only [MappingCylinder.ends_place]⟩

/-- The puncture `q` on this sphere. -/
def punctureMark (q : Puncture d.marks) :
    MarkedPoint (regionProduct E d.regions).carrier (punctureSphere d).surface :=
  faceMark (RibbonDiagramB.boundary (punctureRow d))
    ⟨_, (boundary_punctureRow_pts d).symm ▸ mem_range_self q⟩

/-- The marks of this sphere are the punctures. -/
theorem marks_punctureSphere : (punctureSphere d).marks = range (punctureMark d) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    have ha' := ha
    rw [boundary_punctureRow_pts] at ha'
    obtain ⟨q, rfl⟩ := ha'
    exact ⟨q, rfl⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩

theorem punctureMark_pt (q : Puncture d.marks) :
    (punctureMark d q).pt = rowChart (size d.marks) (place q : ℂ) :=
  facePoint_eq_rowChart (place q)

/-- `τ` is a triangulation of the surface of `d` by the decorated sphere: the marked points are the
punctures, with the tangent vectors along the edges to the next vertices. -/
def IsMarkedBy (τ : d.sphere.Space ≃ₜ d.surface.surface.carrier) : Prop :=
  ∃ T name, ∃ hT : IsRealisation d.sphere T name d.surface.surface.orientation 2,
    τ = FieldTheoryResults.RTDefect.realise hT ∧ ∀ m, m ∈ d.surface.marks ↔
      ∃ a b, (name a, m.colour, name b, m.positive) ∈ range (fun q : Puncture d.marks =>
        ((d.marks q.1)[q.2], (d.strand q.1 q.2).obj, d.tangent q.1 q.2, q.1)) ∧
          Supplements.PointsAlong T m a b

/-- The surface of a decorated sphere has such a triangulation. -/
theorem exists_isMarkedBy : ∃ τ, IsMarkedBy d τ := by
  obtain ⟨T, name, hT, hm⟩ := d.isPunctured
  exact ⟨_, T, name, hT, rfl, hm⟩

end Sphere

variable {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- The isomorphism `F` brings the surface of `d` in the **standard position**.  It is isotopic to a
chart of the decorated sphere in which the equator is the line of the row.  The isotopy keeps the
punctures, and the tangent vectors there stay on the right at the upper punctures and on the left at
the lower ones, up to a turn to the front. -/
def IsStandardPosition (h : IsEquator d left right back)
    (τ : d.sphere.Space ≃ₜ d.surface.surface.carrier)
    (F : SurfaceIso d.surface (punctureSphere d)) : Prop :=
  let N := size d.marks
  0 < N → ∃ (c : d.sphere.Space ≃ₜ OnePoint ℂ)
    (H : C(unitInterval × d.sphere.Space, OnePoint ℂ)),
    IsEquatorChart h c ∧ (∀ s, Function.Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = c x) ∧
      (∀ x, rowChart N (H (1, x)) = F.toDiffeomorph (τ x)) ∧
      ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
        (∀ s, H (s, x₀) = (((place q : ℕ) : ℂ) : OnePoint ℂ)) ∧
          ∀ᶠ x in 𝓝 x₀, d.sphere.support x.1 = {(d.marks q.1)[q.2], d.tangent q.1 q.2} →
            ∀ (a b : Unmarked N) (γ : Path a b), (∀ s, (γ s : OnePoint ℂ) = H (s, x)) →
              IsThrough (if q.1 then place q + 1 else place q) (.mk γ)

end DefectTQFT.RTDefect

end
