/-
Cylinders on a compact manifold.
-/
import Canon.BlobComplex.Manifold
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner

/-!
# Cylinders

For a compact `k`-manifold `Y` and `s < t` the cylinder `Y × [s, t]` is a compact manifold; its
boundary points are those over an end of `[s, t]` or over the boundary of `Y`.

## Main definitions

* `BlobComplex.Manifold.rim Y`: the boundary points of `Y`, in any dimension.
* `BlobComplex.Manifold.cylinder Y h`: the cylinder `Y × [s, t]`.
* `BlobComplex.Manifold.cylinderHeight Y h`: the height of a point of the cylinder.
-/

open Set Topology

noncomputable section

namespace BlobComplex

namespace Manifold

variable {k : ℕ} {s t : ℝ}

/-- The boundary points of a compact manifold; none in dimension `0`. -/
def rim : ∀ {k : ℕ} (Y : Manifold k), Set Y
  | 0, _ => ∅
  | _ + 1, Y => Y.boundarySet

theorem isClosed_rim : ∀ {k : ℕ} (Y : Manifold k), IsClosed Y.rim
  | 0, _ => isClosed_empty
  | _ + 1, Y => Y.isClosed_boundarySet

theorem rim_eq_empty_of_zero (Y : Manifold 0) : Y.rim = ∅ := rfl

instance (Y : Manifold 0) : IsEmpty Y.rim := Set.isEmpty_coe_sort.2 rfl

theorem isTopologicalManifold_Icc (h : s < t) : TopManifold.IsTopologicalManifold 1 (Icc s t) :=
  TopManifold.isTopologicalManifold_unitInterval.of_homeomorph (iccHomeoI s t h).symm

/-- The **cylinder** `Y × [s, t]` on a compact manifold `Y`, which may have boundary.

See more: morrison-walker-blob-complex p.98
See more: morrison-walker-blob-complex p.67
Convention: the interval is a nondegenerate closed interval of real numbers. -/
def cylinder (Y : Manifold k) (h : s < t) : Manifold (k + 1) where
  carrier := Y × Icc s t
  isTopologicalManifold :=
    Y.prodInterval.isTopologicalManifold.of_homeomorph
      ((Homeomorph.refl Y).prodCongr (iccHomeoI s t h).symm)

/-- The height in `[s, t]` of a point of the cylinder, as a real number. -/
def cylinderHeight (Y : Manifold k) (h : s < t) : C(Y.cylinder h, ℝ) :=
  ⟨fun q => (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩

/-- The parametrisation of the cylinder by `Y × [0, 1]`. -/
def cylinderHomeo (Y : Manifold k) (h : s < t) : Y.prodInterval ≃ₜ Y.cylinder h :=
  (Homeomorph.refl Y).prodCongr (iccHomeoI s t h).symm

theorem boundary_Icc (h : s < t) :
    TopManifold.boundary 1 ↥(Icc s t) = {x : ↥(Icc s t) | (x : ℝ) = s ∨ (x : ℝ) = t} := by
  ext x
  rw [← TopManifold.preimage_boundary (n := 1) (iccHomeoI s t h), mem_preimage,
    TopManifold.boundary_unitInterval, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    Subtype.ext_iff, iccHomeoI_apply_coe, mem_ofPred_eq]
  have := sub_pos.2 h
  rw [div_eq_iff this.ne', div_eq_iff this.ne', Icc.coe_zero, Icc.coe_one, zero_mul, one_mul,
    sub_eq_zero, sub_left_inj]

/-- The boundary points of a cylinder: the two ends and the side. -/
theorem mem_boundarySet_cylinder : ∀ {k : ℕ} (Y : Manifold k) (h : s < t) (p : Y.cylinder h),
    p ∈ (Y.cylinder h).boundarySet ↔ p.1 ∈ Y.rim ∨ (p.2 : ℝ) = s ∨ (p.2 : ℝ) = t
  | 0, Y, h, (y, x) => by
    have := Y.isTopologicalManifold.discreteTopology
    have he : IsOpenEmbedding fun x : Icc s t => (y, x) :=
      ⟨Topology.IsEmbedding.of_leftInverse (fun _ => rfl) continuous_snd (by fun_prop), by
        rw [show range (fun x : Icc s t => (y, x)) = Prod.fst ⁻¹' {y} by
          ext ⟨z, x⟩; simp [eq_comm]]
        exact (isOpen_discrete _).preimage continuous_fst⟩
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 1) he x).trans ?_
    rw [boundary_Icc h, rim_eq_empty_of_zero]
    simp
  | m + 1, Y, h, (y, x) => by
    refine (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := m + 1)
      (Y.isTopologicalManifold.exists_halfSpace_chart y)
      ((isTopologicalManifold_Icc h).exists_halfSpace_chart x)).trans ?_
    rw [boundary_Icc h]
    exact Iff.rfl

end Manifold

end BlobComplex

end
