import Canon.CobordismSingularities.Proofs.Excision.Product.Equation

/-!
# The equation of a map which is split near a point

When, near a point, each component of a map along the fibre depends only on the component of the
point in the same piece, the map is there the product of its pieces through the point, so its
projected equation and the projection onto the tangent space are those of the pieces.

## Main definitions

* `CobordismSingularities.Product.slicePiece`: a piece through a point.

## Main results

* `CobordismSingularities.Product.IsSplitting.eqMap_of_slices`, `eqProj_of_slices`
* `CobordismSingularities.Product.fibreJet_congr_slice`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Product

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P P' : Type*}

/-- Maps with slices equal near a point have the same jet there. -/
theorem fibreJet_congr_slice {f : E × P → G} {f' : E × P' → G} {e : E} {p : P} {p' : P'}
    (h : (fun x ↦ f (x, p)) =ᶠ[𝓝 e] fun x ↦ f' (x, p')) :
    fibreJet f (e, p) = fibreJet f' (e, p') := by
  have h1 : (fun x ↦ fibreDeriv f (x, p)) =ᶠ[𝓝 e] fun x ↦ fibreDeriv f' (x, p') :=
    h.eventuallyEq_nhds.mono fun x hx ↦ hx.fderiv_eq
  exact Prod.ext h.self_of_nhds (Prod.ext h1.self_of_nhds h1.fderiv_eq)

variable {ι : Type} {F : ι → Type} [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a}

variable (i π) in
/-- The piece through the point `z` of a map, constant in the parameter. -/
def slicePiece (f : E × P → E) (z : E × P) (a : ι) (y : F a × P) : F a :=
  π a (f (z.1 + i a (y.1 - π a z.1), z.2))

variable [TopologicalSpace P] {f : E × P → E} {U : Set (E × P)} {z : E × P}

/-- The pieces are smooth along fibres on open sets round the components of the point. -/
theorem isSmoothAlongFibres_slicePiece (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (a : ι) :
    IsOpen {y : F a × P | (z.1 + i a (y.1 - π a z.1), z.2) ∈ U} ∧
      IsSmoothAlongFibres (slicePiece i π f z a)
        {y : F a × P | (z.1 + i a (y.1 - π a z.1), z.2) ∈ U} := by
  let O : Set (F a) := {x | (z.1 + i a (x - π a z.1), z.2) ∈ U}
  have hO : IsOpen O := hU.preimage (by fun_prop)
  refine ⟨hO.preimage continuous_fst, IsSmoothAlongFibres.of_contDiffOn_fst (P := P)
    (g := fun x ↦ π a (f (z.1 + i a (x - π a z.1), z.2))) hO
    (fun x hx ↦ ?_) fun y hy ↦ hy⟩
  exact ((π a).contDiff.contDiffAt.comp x (ContDiffAt.comp (g := fun e ↦ f (e, z.2)) x (hf.1 _ hx)
    (contDiff_const.add ((i a).contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt))
      |>.contDiffWithinAt

/-- The derivative of a piece is the block of the derivative. -/
theorem fibreDeriv_slicePiece (hf : IsSmoothAlongFibres f U) (hz : z ∈ U) (a : ι) :
    fibreDeriv (slicePiece i π f z a) (π a z.1, z.2) =
      (π a).comp ((fibreDeriv f z).comp (i a)) := by
  have h₁ : HasFDerivAt (fun e ↦ f (e, z.2)) (fibreDeriv f z)
      (z.1 + i a (π a z.1 - π a z.1)) := by simpa using hf.hasFDerivAt hz
  exact ((π a).hasFDerivAt.comp (π a z.1) (h₁.comp (π a z.1)
    (((i a).hasFDerivAt.comp (π a z.1) ((hasFDerivAt_id _).sub_const (π a z.1))).const_add
      z.1))).fderiv.trans (ContinuousLinearMap.ext fun x ↦ rfl)

variable [Fintype ι] {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
  {O' : ∀ a, Set (F a →L[ℝ] F a)} {Q' : ∀ a, (F a →L[ℝ] F a) → F a →L[ℝ] F a}

omit [TopologicalSpace P] in
/-- Where the components depend only on the components of the point, the jet is that of the
product of the pieces. -/
theorem IsSplitting.fibreJet_of_slices (h : IsSplitting i π)
    (hloc : ∀ a, ∀ᶠ e in 𝓝 z.1,
      π a (f (e, z.2)) = π a (f (z.1 + i a (π a (e - z.1)), z.2))) :
    fibreJet f z = fibreJet (productMap i π (slicePiece i π f z)) z :=
  fibreJet_congr_slice (e := z.1) (p := z.2) (p' := z.2) <| (eventually_all.2 hloc).mono
    fun e he ↦ by
      refine (h.sum_eq (f (e, z.2))).symm.trans (Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_)
      rw [he a, map_sub]
      rfl

/-- The projected equation of a map split near a point is taken piece by piece. -/
theorem IsSplitting.eqMap_of_slices (h : IsSplitting i π) (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) (hz : z ∈ U)
    (hloc : ∀ a, ∀ᶠ e in 𝓝 z.1,
      π a (f (e, z.2)) = π a (f (z.1 + i a (π a (e - z.1)), z.2)))
    (hzO : fibreDeriv f z ∈ O) (hzO' : ∀ a, (π a).comp ((fibreDeriv f z).comp (i a)) ∈ O' a) :
    eqMap Q (fibreJet f z) =
      ∑ a, i a (eqMap (Q' a) (fibreJet (slicePiece i π f z a) (π a z.1, z.2))) := by
  have hJ := h.fibreJet_of_slices hloc
  have hd : fibreDeriv f z = fibreDeriv (productMap i π (slicePiece i π f z)) z :=
    congrArg (fun J ↦ J.2.1) hJ
  rw [hJ]
  exact h.eqMap_productMap hQ hQ' (fun a ↦ (isSmoothAlongFibres_slicePiece hU hf a).1)
    (fun a ↦ (isSmoothAlongFibres_slicePiece hU hf a).2) (fun a ↦ by simpa using hz)
    (hd ▸ hzO) fun a ↦ by rw [fibreDeriv_slicePiece hf hz]; exact hzO' a

/-- The projection onto the tangent space of a map split near a point is taken piece by piece,
and the completed derivatives of the pieces are invertible. -/
theorem IsSplitting.eqProj_of_slices (h : IsSplitting i π) (hQ : IsSpectralRetraction O Q)
    (hQ' : ∀ a, IsSpectralRetraction (O' a) (Q' a)) (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) (hz : z ∈ U)
    (hloc : ∀ a, ∀ᶠ e in 𝓝 z.1,
      π a (f (e, z.2)) = π a (f (z.1 + i a (π a (e - z.1)), z.2)))
    (hzO : fibreDeriv f z ∈ O) (hzO' : ∀ a, (π a).comp ((fibreDeriv f z).comp (i a)) ∈ O' a)
    (hu : IsUnit (eqFrame Q (fibreJet f z))) :
    eqProj Q (fibreJet f z) = blockMap i π
      fun a ↦ eqProj (Q' a) (fibreJet (slicePiece i π f z a) (π a z.1, z.2)) := by
  have hJ := h.fibreJet_of_slices hloc
  have hd : fibreDeriv f z = fibreDeriv (productMap i π (slicePiece i π f z)) z :=
    congrArg (fun J ↦ J.2.1) hJ
  have hV := fun a ↦ (isSmoothAlongFibres_slicePiece (i := i) (π := π) (z := z) hU hf a)
  have hq : ∀ a, (π a z.1, z.2) ∈ {y : F a × P | (z.1 + i a (y.1 - π a z.1), z.2) ∈ U} :=
    fun a ↦ by simpa using hz
  have hO' : ∀ a, fibreDeriv (slicePiece i π f z a) (π a z.1, z.2) ∈ O' a := fun a ↦ by
    rw [fibreDeriv_slicePiece hf hz]
    exact hzO' a
  rw [hJ] at hu ⊢
  refine h.eqProj_productMap hQ hQ' (fun a ↦ (hV a).1) (fun a ↦ (hV a).2) hq (hd ▸ hzO) hO' ?_
  rw [h.eqFrame_productMap hQ hQ' (fun a ↦ (hV a).1) (fun a ↦ (hV a).2) hq (hd ▸ hzO) hO',
    h.isUnit_blockMap_iff] at hu
  exact hu

end CobordismSingularities.Product
