/-
A disc system with thinner slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Stretch

/-!
# Thinner slabs

A square crosses a disc straight only in a thin part of its slab.  The slabs of a disc system are
scaled down by a factor `ε`; a homeomorphism that keeps `P` carries the new balls onto the old, so
the faces and the primeness carry over, and the product of a set with an interval in an old slab
extends beyond the new sides.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.thin`: the system with slabs scaled by `ε`.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_homeomorph_thin`.
* `SkeinStructure.Guts.DiscSystem.IsPrime.thin`: primeness carries over.
* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.thin_slab_mem_iff`: the product reaches past the
  new sides.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.Guts

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

variable [CompactSpace X]

/-- A homeomorphism keeping `P` stretches all slabs and carries the thin cut onto the cut. -/
theorem exists_homeomorph_thin {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ h : X ≃ₜ X, h '' P = P ∧ (∀ i p, h (D.slab i p) = D.slab i (p.1, stretch ε 1 p.2)) ∧
      h '' {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} = D.cut := by
  obtain ⟨g, hg, hslab, -⟩ := D.exists_stretch h0 h1
  refine ⟨g 1, hg.2.2 1, fun i p => hslab i p.1 p.2, ?_⟩
  have key : ∀ x i, g 1 x ∈ D.slab i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔
      x ∈ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε} := by
    intro x i
    constructor
    · rintro ⟨⟨z, t⟩, ht, e⟩
      obtain ⟨u, rfl⟩ := surjective_stretch h0 h1 1 t
      exact ⟨(z, u), abs_lt.1 ((abs_stretch_lt_one_iff h0 h1).1 (abs_lt.2 ht)),
        (g 1).injective ((hslab i z u).trans e)⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨(z, stretch ε 1 t), abs_lt.1 ((abs_stretch_lt_one_iff h0 h1).2 (abs_lt.2 ht)),
        (hslab i z t).symm⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i hi
    exact hx i ((key x i).1 hi)
  · intro hy
    refine ⟨(g 1).symm y, fun i hi => hy i ?_, (g 1).apply_symm_apply y⟩
    have := (key _ i).2 hi
    rwa [(g 1).apply_symm_apply] at this

omit [T2Space X] [CompactSpace X] in
/-- The open slabs of height `ε` are those of height `1` of the scaled slabs. -/
theorem image_scaled_slab {ε : ℝ} (h0 : 0 < ε) (i : Fin m) :
    (fun p : closedBall (0 : ℂ) 1 × ℝ => D.slab i (p.1, ε * p.2)) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      D.slab i '' {p | p.2 ∈ Ioo (-ε) ε} := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨(p.1, ε * p.2), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨(p.1, p.2 / ε), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ h0]; linarith
    · rw [div_lt_iff₀ h0]; linarith
    · show D.slab i (p.1, ε * (p.2 / ε)) = D.slab i p
      rw [mul_div_cancel₀ _ h0.ne']

/-- The system whose slabs are those of `D` scaled by `ε`. -/
def thin {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : DiscSystem P m where
  slab i p := D.slab i (p.1, ε * p.2)
  sides := D.sides
  isOpenEmbedding_slab i := (D.isOpenEmbedding_slab i).comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ ε h0.ne').isOpenEmbedding)
  disjoint_range i j hij := (D.disjoint_range hij).mono
    (range_subset_iff.2 fun p => mem_range_self _) (range_subset_iff.2 fun p => mem_range_self _)
  slab_mem_boundary_iff i p := D.slab_mem_boundary_iff i _
  slab_mem_iff i p := D.slab_mem_iff i _
  nonempty_homeomorph_ball x hx := by
    have hS : {y | ∀ i, y ∉ (fun p : closedBall (0 : ℂ) 1 × ℝ => D.slab i (p.1, ε * p.2)) ''
        {p | p.2 ∈ Ioo (-1 : ℝ) 1}} = {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} :=
      Set.ext fun y => forall_congr' fun i => by rw [D.image_scaled_slab h0]
    rw [hS]
    replace hx : x ∈ {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} := hS ▸ hx
    obtain ⟨h, -, -, hcut⟩ := D.exists_homeomorph_thin h0 h1
    obtain ⟨a⟩ := D.nonempty_homeomorph_ball (h x)
      (show h x ∈ D.cut from hcut ▸ mem_image_of_mem h hx)
    have e := h.image_connectedComponentIn
      (s := {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}}) hx
    rw [hcut] at e
    exact ⟨(h.image _).trans ((Homeomorph.setCongr e).trans a)⟩
  face_mem_nhdsWithin x hx hx' := by
    have hS : {y | ∀ i, y ∉ (fun p : closedBall (0 : ℂ) 1 × ℝ => D.slab i (p.1, ε * p.2)) ''
        {p | p.2 ∈ Ioo (-1 : ℝ) 1}} = {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} :=
      Set.ext fun y => forall_congr' fun i => by rw [D.image_scaled_slab h0]
    rw [hS]
    replace hx' : x ∈ {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} := hS ▸ hx'
    obtain ⟨h, hP, -, hcut⟩ := D.exists_homeomorph_thin h0 h1
    have himg : h '' (P ∩ {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}}) = P ∩ D.cut := by
      rw [image_inter h.injective, hP, hcut]
    have hxS : h x ∈ P ∩ D.cut := himg ▸ mem_image_of_mem h ⟨hx, hx'⟩
    have h2 := D.face_mem_nhdsWithin (h x) hxS.1 hxS.2
    change connectedComponentIn (P ∩ D.cut) (h x) ∈ 𝓝[P ∩ D.cut] h x at h2
    rw [← himg, ← h.image_connectedComponentIn
        (show x ∈ P ∩ {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} from ⟨hx, hx'⟩),
      ← h.isEmbedding.map_nhdsWithin_eq, Filter.mem_map,
      preimage_image_eq _ h.injective] at h2
    exact h2

variable {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)

/-- The sides of the thin system. -/
theorem thin_side (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) :
    (D.thin h0 h1).side i b z = D.slab i (z, ε * height b) :=
  rfl

/-- The balls of the thin system. -/
theorem thin_cut :
    (D.thin h0 h1).cut = {y | ∀ i, y ∉ D.slab i '' {p | p.2 ∈ Ioo (-ε) ε}} := by
  simp only [cut, thin, D.image_scaled_slab h0]

variable {D}

/-- Thinner slabs keep a system prime. -/
theorem IsPrime.thin (hD : D.IsPrime) : (D.thin h0 h1).IsPrime where
  two_le_sides := hD.two_le_sides
  edge_eq i b z hz z' hz' e := by
    obtain ⟨h, hP, hkey, hcut⟩ := D.exists_homeomorph_thin h0 h1
    have hside : ∀ w, h ((D.thin h0 h1).side i b w) = D.side i b w := fun w => by
      rw [thin_side, hkey]
      refine congrArg (D.slab i) (Prod.ext rfl ?_)
      obtain ⟨he1, he2⟩ := stretch_width h0 h1
      cases b <;> simp [height, he1, he2]
    have hface : ∀ w ∈ D.edges i,
        h '' (D.thin h0 h1).face ((D.thin h0 h1).side i b w) = D.face (D.side i b w) := by
      intro w hw
      have hmem : (D.thin h0 h1).side i b w ∈ P ∩ (D.thin h0 h1).cut :=
        (D.thin h0 h1).side_mem b hw
      unfold face
      rw [h.image_connectedComponentIn hmem, image_inter h.injective, hP, D.thin_cut h0 h1, hcut,
        hside]
    exact hD.edge_eq i b z hz z' hz' (by rw [← hface z hz, ← hface z' hz', e])

/-- A set that is a product in the slabs is one past the sides of thin slabs. -/
theorem IsNormalFibred.thin_slab_mem_iff {C : Set X} (hC : D.IsNormalFibred C) (i : Fin m)
    (z : closedBall (0 : ℂ) 1) {t : ℝ} (ht : ε * |t| ≤ 1) :
    (D.thin h0 h1).slab i (z, t) ∈ C ↔ z ∈ D.middleTrace C i :=
  hC.slab_mem_iff i z (ε * t) (by rwa [abs_mul, abs_of_pos h0])

end DiscSystem

end SkeinStructure.Guts

end
