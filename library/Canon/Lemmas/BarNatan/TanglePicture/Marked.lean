/-
The marked points of a tangle diagram without its crossings.
-/
import Canon.Lemmas.BarNatan.TanglePicture.Drawing

/-!
# Tangle diagrams without their crossings

The ends of a tangle diagram are numbered counterclockwise from the base point of the disc. The
strands off small discs about the crossings are the arcs of a planar arc diagram.

## Main results

* `BarNatan.TanglePicture.exists_angles`: the numbering of the ends.
* `BarNatan.TanglePicture.exists_arcPicture_of_arcs`: the planar arc diagram.
-/

open Set Metric Topology
open scoped Real

namespace BarNatan.TanglePicture

variable {k : ℕ}

/-- The ends of a tangle diagram are numbered counterclockwise from the base point. -/
theorem exists_angles (D : TanglePicture k) : ∃ θ : Fin k → ℝ, StrictMono θ ∧
    (∀ q, θ q ∈ Ioo 0 (2 * π)) ∧ D.curve ∩ sphere 0 1 = range fun q => (Circle.exp (θ q) : ℂ) := by
  let T : Set ℝ := {θ ∈ Ioo 0 (2 * π) | (Circle.exp θ : ℂ) ∈ D.curve}
  have hT : (fun θ => (Circle.exp θ : ℂ)) '' T = D.curve ∩ sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨hθ.2, by simp⟩
    · rintro z ⟨hz, hz1⟩
      obtain ⟨z, rfl⟩ : ∃ u : Circle, (u : ℂ) = z := ⟨⟨z, hz1⟩, rfl⟩
      obtain ⟨θ, hθ, h⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (Complex.arg z) 0
      rw [Circle.exp_arg] at h
      refine ⟨θ, ⟨⟨hθ.1.lt_of_ne fun h0 => D.one_notMem_curve ?_, by linarith [hθ.2]⟩, h ▸ hz⟩,
        congrArg _ h.symm⟩
      rwa [h, ← h0, Circle.exp_zero] at hz
  have hinj : InjOn (fun θ => (Circle.exp θ : ℂ)) T := fun s hs t ht h =>
    Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) (Ioo_subset_Ico_self hs.1)
      (Ioo_subset_Ico_self ht.1) (Circle.coe_injective h)
  have hcard : T.encard = k := by rw [← hinj.encard_image, hT, D.encard_ends]
  obtain ⟨F, hF⟩ := (finite_of_encard_eq_coe hcard).exists_finset_coe
  rw [← hF, encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hcard
  refine ⟨F.orderEmbOfFin hcard, OrderEmbedding.strictMono _, fun q => ?_, ?_⟩
  · exact (hF.subset (F.orderEmbOfFin_mem hcard q)).1
  · rw [← hT, ← hF, ← F.range_orderEmbOfFin hcard, ← range_comp]
    rfl

/-- **The strands off the crossings** are the arcs of a planar arc diagram. -/
theorem exists_arcPicture_of_arcs (D : TanglePicture k) {n : ℕ} {H : HoledDisc (Fin n)}
    (h1 : H.start none = 1)
    (hD : ∀ i w, ‖w‖ = 1 → (H.coord i w ∈ D.curve ↔ w.re = w.im ∨ w.re = -w.im))
    {𝒜 : Set (Set ℂ)} (hfin : 𝒜.Finite) (hdisj : 𝒜.PairwiseDisjoint id)
    (hun : ⋃₀ 𝒜 = D.curve ∩ H.surface)
    (h : ∀ A ∈ 𝒜, Jordan.IsJordanCurve A ∧ A ⊆ H.inner ∨
      ∃ x ∈ D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i)),
        ∃ y ∈ D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i)),
          Jordan.IsArc A x y ∧ A \ {x, y} ⊆ H.inner) :
    ∃ Q : ArcPicture (Fin n) (fun _ => 4) k, Q.toHoledDisc = H ∧
      (∀ i p, Q.angle (.inr ⟨i, p⟩) = markAngle 4 p) ∧ ⋃₀ Q.arcs = D.curve ∩ H.surface := by
  obtain ⟨θ, hθ, hθ', hθD⟩ := D.exists_angles
  let α : ArcEnd (Fin n) (fun _ => 4) k → ℝ := Sum.elim θ fun y => markAngle 4 (y.2 : Fin 4)
  have hpoint : D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i)) =
      range fun x => H.point (ArcDiagram.circle x) (α x) := by
    have hnone (t : ℝ) : H.point none t = Circle.exp t := by simp [HoledDisc.point, h1]
    have hsome (i) (u : Circle) : H.coord i u ∈ D.curve ↔ (u : ℂ) ∈ circlePoints 4 := by
      rw [hD i u u.norm_coe, ← div_norm_mem_circlePoints_four u.coe_ne_zero, u.norm_coe,
        Complex.ofReal_one, div_one]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hz1 | hzi⟩
      · obtain ⟨q, rfl⟩ := hθD.subset ⟨hz, hz1⟩
        exact ⟨.inl q, hnone _⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hzi
        rw [← H.range_circleMap_some, ← H.range_point] at hi
        obtain ⟨t, rfl⟩ := hi
        rw [H.point_eq_coord, hsome] at hz
        obtain ⟨p, hp⟩ := hz
        exact ⟨.inr ⟨i, p⟩, by rw [H.point_eq_coord, ← hp]; exact H.point_eq_coord _ _⟩
    · rintro _ ⟨q | ⟨i, p⟩, rfl⟩
      · have : (Circle.exp (θ q) : ℂ) ∈ D.curve ∩ sphere 0 1 := hθD.superset ⟨q, rfl⟩
        rw [← hnone] at this
        exact ⟨this.1, .inl this.2⟩
      · refine ⟨?_, .inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
        · have := (hsome i (Circle.exp (markAngle 4 p))).2 ⟨p, rfl⟩
          rwa [← H.point_eq_coord] at this
        · rw [← H.range_circleMap_some, ← H.range_point]
          exact mem_range_self _
  rw [hpoint] at h
  refine ⟨{ H with
    angle := α
    angle_mem := ?_
    angle_outer := hθ
    angle_hole := fun _ => strictMono_markAngle 4
    arcs := 𝒜
    finite_arcs := hfin
    disjoint_arcs := hdisj
    closed_or_ends := fun A hA => ?_
    exists_arc := fun x => ?_ }, rfl, fun _ _ => rfl, hun⟩
  · rintro (q | ⟨i, p⟩)
    exacts [hθ' q, markAngle_mem p]
  · refine (h A hA).imp_right ?_
    rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩
    exact ⟨x, y, h⟩
  · have hx : H.point (ArcDiagram.circle x) (α x) ∈ ⋃₀ 𝒜 := by
      rw [hun]
      exact ⟨(hpoint.ge ⟨x, rfl⟩).1,
        H.range_circleMap_subset_surface _ (H.range_point _ ▸ mem_range_self _)⟩
    obtain ⟨A, hA, h⟩ := hx
    exact ⟨A, hA, h⟩

end BarNatan.TanglePicture
