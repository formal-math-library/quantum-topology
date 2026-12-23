import Canon.Geometry.Manifold.Bordism.Haloed.Sanity

/-!
# The square with the halation of one side read in another scale

The unit square is a haloed 2-bordism from the interval to itself. The halation of its side
`{0} × I` is identified with that of `pt × {0} × I` in `pt × ℝ²`. Here this identification is
`(x, t) ↦ (r x, t)`, for any `r > 0`. All these 2-bordisms have the same surface, the same
halation and the same boundary parametrisations.

* `ComplementaryLemmas.ScaledSquare.sideGerm`: the identification in the scale `r`;
* `ComplementaryLemmas.ScaledSquare.mfderiv_side`: its differential;
* `ComplementaryLemmas.ScaledSquare.square`: the 2-bordism.
-/

open Set Topology Manifold CategoryTheory Module TopologicalSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.ScaledSquare

open HaloedObject SmoothManifoldCat SmoothManifoldCat.CoorientedHalation
open HaloedBordism.PointInterval HaloedBordism.IdSquare

/-- The model space of the point. -/
abbrev E₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- The scaling `(x, t) ↦ (r x, t)` of the plane. -/
def scaleL (r : ℝˣ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ r).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The scaling `(a, (x, t)) ↦ (r x, t)` of `pt × ℝ²`. -/
def sideL (r : ℝˣ) : ((E₀ × (ℝ × ℝ)) × E₀) ≃L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearEquiv.prodUnique ℝ (E₀ × (ℝ × ℝ)) E₀).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀)).trans (scaleL r)

/-- The scaling `(a, (x, t)) ↦ (r x, t)` is a smooth embedding of every open subset. -/
theorem isSmoothEmbedding_side (r : ℝˣ) (U : Opens (E₀ × (ℝ × ℝ))) :
    IsSmoothEmbedding (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : U => ((p.1.2.1 * r, p.1.2.2) : ℝ × ℝ)) := by
  have h := isSmoothEmbedding_opens_affine (F := E₀) U (sideL r) 0
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  have e : (fun p : U => sideL r ((p : E₀ × (ℝ × ℝ)), (0 : E₀)) + 0) =
      fun p : U => ((p.1.2.1 * r, p.1.2.2) : ℝ × ℝ) := funext fun p => add_zero _
  rwa [e] at h

/-- The differential of `(a, (x, t)) ↦ (r x, t)`. -/
theorem mfderiv_side (r : ℝˣ) (U : Opens (E₀ × (ℝ × ℝ))) (p : U) (v : E₀ × (ℝ × ℝ)) :
    (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun p : U => ((p.1.2.1 * r, p.1.2.2) : ℝ × ℝ)) p v : ℝ × ℝ) = (v.2.1 * r, v.2.2) := by
  have h := mfderiv_opens_affine (F := E₀) U (sideL r) 0 p v
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  have e : (fun p : U => sideL r ((p : E₀ × (ℝ × ℝ)), (0 : E₀)) + 0) =
      fun p : U => ((p.1.2.1 * r, p.1.2.2) : ℝ × ℝ) := funext fun p => add_zero _
  rw [e] at h
  exact h

/-- The differential of a translation `(a, v) ↦ v + c` of `pt × ℝ²`. -/
theorem mfderiv_snd_add (U : Opens (E₀ × (ℝ × ℝ))) (c : ℝ × ℝ) (p : U) (v : E₀ × (ℝ × ℝ)) :
    (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun p : U => p.1.2 + c) p v : ℝ × ℝ) =
      v.2 := by
  have h := mfderiv_opens_affine (F := E₀) U
    ((ContinuousLinearEquiv.prodUnique ℝ (E₀ × (ℝ × ℝ)) E₀).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀)) c p v
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  exact h

/-- The map `(x, t) ↦ (0, (r x, t))` into `pt × ℝ²` is a smooth embedding of every open subset. -/
theorem isSmoothEmbedding_corner (r : ℝˣ) (U : Opens (ℝ × ℝ)) :
    IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun y : U => ((0 : E₀), ((y : ℝ × ℝ).1 * r, (y : ℝ × ℝ).2))) := by
  have h := isSmoothEmbedding_opens_affine (F := E₀) U
    (((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans (scaleL r)).trans
      (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀).symm) 0
  rw [modelWithCornersSelf_prod (E := E₀) (F := ℝ × ℝ),
    ← chartedSpaceSelf_prod (H := E₀) (H' := ℝ × ℝ)] at h
  have e : (fun y : U => ((0 : E₀), ((y : ℝ × ℝ).1 * r, (y : ℝ × ℝ).2))) = fun y : U =>
      (((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀).trans (scaleL r)).trans
        (ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀).symm) ((y : ℝ × ℝ), (0 : E₀)) + 0 :=
    funext fun y => Prod.ext (Subsingleton.elim _ _) (add_zero _).symm
  rw [e]
  exact h

/-- The identification `(pt, (x, t)) ↦ (r x, t)` of the halation of the side `{0} × I` of the
square. -/
def sideGerm (r : ℝˣ) (hr : 0 < (r : ℝ)) : point.VerticalGerm squareHalo.Y
    (squareHalo.emb.toFun ∘ fun p : E₀ × unitInterval => (i₀, p.2))
    (range squareHalo.emb.toFun) 1 where
  nbhd := ⊤
  mem_nbhd _ _ := trivial
  toEmb := ⟨fun p => (p.1.2.1 * r, p.1.2.2), isSmoothEmbedding_side r ⊤,
    fun x _ => (Set.ext_iff.1 (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ × ℝ))
      (M := ℝ × ℝ)) x).2 trivial⟩
  apply_zero _ t := Prod.ext (zero_mul _) rfl
  mem _ t := ⟨(r : ℝ)⁻¹, inv_pos.2 hr, fun s hs _ => ⟨(⟨s * r, mul_nonneg hs.1.le hr.le, by
    have := mul_le_mul_of_nonneg_right hs.2.le hr.le
    rwa [inv_mul_cancel₀ hr.ne'] at this⟩, t), by
    rw [one_mul]; rfl⟩⟩

/-- The germ `(x, t) ↦ (pt, (x / r, t))` of the halation of the point into `pt × ℝ²`. -/
def cornerGerm (r : ℝˣ) : pointHalo.top.Germ
    ⟨_, _, 𝓘(ℝ, E₀).prod 𝓘(ℝ, ℝ × ℝ), E₀ × (ℝ × ℝ)⟩ (fun a => (a, ((0 : ℝ), (0 : ℝ)))) where
  nbhd := topNbhd pointTopEmb
  toEmb := ⟨fun y => ((0 : E₀), (y.1.1 * (r⁻¹ : ℝˣ), y.1.2)), isSmoothEmbedding_corner r⁻¹ ⊤,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩
  apply_emb x := Prod.ext (Subsingleton.elim _ _) (by
    change (((0 : ℝ × ℝ) + 0).1 * ((r⁻¹ : ℝˣ) : ℝ), ((0 : ℝ × ℝ) + 0).2) = (0, 0)
    simp)

/-- The square as a 2-bordism from the interval to itself, with the halation of its side `{0} × I`
read in the scale `r`. -/
def square (r : ℝˣ) (hr : 0 < (r : ℝ)) :
    interval.TwoBordism interval (HaloDiffeo.refl point) (HaloDiffeo.refl point) :=
  { idSquareBord_prepWitness with
    germA := sideGerm r hr
    germ_corner_A := ⟨cornerGerm r,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
        show (y.1 * ((r⁻¹ : ℝˣ) : ℝ) * r, y.2) =
          y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ))
        refine Prod.ext ?_ ?_ <;> simp⟩,
      ⟨univ, Filter.univ_mem, fun (y : ℝ × ℝ) _ _ _ _ _ _ => by
        show (y.1 * ((r⁻¹ : ℝˣ) : ℝ) * r, y.2 + 1) =
          y + ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
        refine Prod.ext ?_ ?_ <;> simp⟩⟩ }

end ComplementaryLemmas.ScaledSquare
