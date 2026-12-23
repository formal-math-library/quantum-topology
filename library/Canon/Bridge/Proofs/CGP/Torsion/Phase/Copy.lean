/-
Charge structures and presentations carried along diffeomorphisms.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Transfer
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.CGP.Torsion.ValueField
import Canon.CGP.QuadraticLinking
import Canon.EulerStructure.Opposite
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Charge structures on a copy

An orientation-preserving diffeomorphism carries a surgery presentation of an Euler structure
by a charge to one of the image structure, for the same tube and charge.

## Main results

* `SmoothEulerStructure.mk_pushField_congr`: structures are carried to structures.
* `Manifold3.IsChargeStructure.map`: charge structures are carried to charge structures.
* `CGP.IsQuadraticLinkingValue.IsPresentation.isChargeStructure_copy`: presentations of the
  conjugate structure give charge structures of the negated field on a copy.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold3.IsChargeStructure

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') {u v : ∀ x : Y, TangentSpace (𝓡 3) x}

namespace SmoothEulerStructure

/-- A carried relative vector field is a relative vector field. -/
theorem IsRelativeVectorField.pushField (hu : IsRelativeVectorField (𝓡 3) u) :
    IsRelativeVectorField (𝓡 3) (Manifold3.IsChargeStructure.pushField Φ u) := by
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((Φ.contMDiff.continuous_tangentMap (by simp)).comp
      (hu.1.comp Φ.symm.continuous)).congr fun y =>
        Bundle.TotalSpace.ext (Φ.apply_symm_apply y) HEq.rfl
  · obtain ⟨x, rfl⟩ := Φ.surjective y
    exact hu.2.1 x ((pushField_eq_zero_iff Φ x).1 hy)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)

/-- Fields of one structure are carried to fields of one structure. -/
theorem mk_pushField_congr (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (h : mk u hu = mk v hv) :
    mk (Manifold3.IsChargeStructure.pushField Φ u) (hu.pushField Φ) =
      mk (Manifold3.IsChargeStructure.pushField Φ v) (hv.pushField Φ) := by
  refine Quotient.sound fun y => ?_
  obtain ⟨x, rfl⟩ := Φ.surjective y
  obtain ⟨F, hF, hne, h01⟩ := Quotient.exact h x
  have hmem : ∀ z ∈ connectedComponent (Φ x) \ {Φ x},
      Φ.symm z ∈ connectedComponent x \ {x} := fun z hz => by
    refine ⟨?_, fun e => hz.2 (by simpa using congrArg Φ e)⟩
    have := Φ.symm.continuous.image_connectedComponent_subset (Φ x) ⟨z, hz.1, rfl⟩
    rwa [Φ.symm_apply_apply] at this
  refine ⟨fun t => Manifold3.IsChargeStructure.pushField Φ (F t), ?_, fun t ht z hz => ?_,
    fun z hz => ?_⟩
  · refine (((Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn hF).comp
      ((continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)).continuousOn)
      fun p hp => ⟨hp.1, hmem _ hp.2⟩).congr fun p _ =>
        Bundle.TotalSpace.ext (Φ.apply_symm_apply p.2).symm HEq.rfl
  · refine ⟨fun e => (hne t ht _ (hmem z hz)).1
      ((Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm z)).map_eq_zero_iff.1 e),
      fun hb => absurd hb ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty _
  · obtain ⟨h0, h1⟩ := h01 _ (hmem z hz)
    exact ⟨congrArg (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm z)) h0,
      congrArg (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm z)) h1⟩

end SmoothEulerStructure

namespace Manifold3

/-- **Charge structures on a copy.**  An orientation-preserving diffeomorphism carries a
presentation by a charge to one of the image structure for the same tube and charge. -/
theorem IsChargeStructure.map {o : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation (𝓡 3) Y'} (hΦ : o.Preserves o' Φ) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y} {k : Fin n → ℤ}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (h : IsChargeStructure o Tb φ k (SmoothEulerStructure.mk u hu)) :
    IsChargeStructure o' Tb (fun y => Φ (φ y)) k
      (SmoothEulerStructure.mk (pushField Φ u) (hu.pushField Φ)) := by
  obtain ⟨hs, hk, x, K, Tb', u₀, u₁, G, hG, hx, ⟨s, hs'⟩, h0, h1, hgl, he⟩ := h
  have : T2Space Y := hs.1
  have : T2Space Y' := Φ.toHomeomorph.t2Space
  refine ⟨hs.comp_diffeomorph Φ hΦ, hk, x, K.mapDiffeo Φ, Tb'.mapDiffeo Φ, pushField Φ u₀,
    pushField Φ u₁, pushField Φ G, hG.pushField Φ, hx,
    ⟨s, fun j t a θ => congrArg Φ (hs' j t a θ)⟩, fun y hy => ?_,
    fun j => (h1 j).pushField Φ Tb', hgl.pushField Φ Tb',
    SmoothEulerStructure.mk_pushField_congr Φ hG hu he⟩
  obtain ⟨-, -, -, -, -, -, hgs, -⟩ := hs
  have hd := ((contMDiffAt_subtype_iff (U := L.complement)
    (x := ⟨y, SurgeryData.exterior_subset_complement Tb hy⟩)).1 (hgs _)).mdifferentiableAt
      (by simp)
  show (pushField Φ u₀ (Φ (φ y)) : EuclideanSpace ℝ (Fin 3)) = _
  rw [pushField_apply, h0 y hy,
    show (fun y => Φ (φ y)) = Φ ∘ φ from rfl, mfderiv_comp y (Φ.mdifferentiable (by simp) _) hd]
  rfl

end Manifold3

namespace CGP.IsQuadraticLinkingValue

open AlgebraicTopology SmoothEulerStructure Manifold3

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) {u : ∀ x : M, TangentSpace (𝓡 3) x}

private theorem mk_eq_mk_of_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {a b : ∀ x : X, TangentSpace (𝓡 3) x} {ha : IsRelativeVectorField (𝓡 3) a}
    {hb : IsRelativeVectorField (𝓡 3) b} (h : a = b) : mk a ha = mk b hb := by
  subst h; rfl

/-- Without boundary the conjugate of the class of `u` is the class of `-u`. -/
private theorem conj_mk_neg {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace.MetrizableSpace X] {u : ∀ x : X, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) : (mk u hu).conj = mk (fun x => -u x) hu.neg := by
  have hb : ∀ x : X, x ∉ (𝓡 3).boundary X := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  have hv : IsOppositeField (𝓡 3) u fun x => -u x :=
    ⟨fun _ => 0, fun _ x => -u x, fun x hx => absurd hx (hb x),
      Manifold.continuousOn_tangent_neg (p := fun z : ℝ × X => z.2)
        (hu.1.comp continuous_snd).continuousOn,
      fun _ _ x => neg_ne_zero.2 (hu.2.1 x), fun _ => ⟨rfl, rfl⟩,
      fun _ _ x hx => absurd hx (hb x)⟩
  exact Quotient.sound ((Classical.choose_spec (exists_isOppositeField hu)).homologous hv
    (Homologous.of_isRelativeVectorField hu))

/-- The negated field pulled back to a copy is relative. -/
theorem isRelativeVectorField_neg_pullField (hu : IsRelativeVectorField (𝓡 3) u) :
    IsRelativeVectorField (𝓡 3) fun x : N => -pullField e u hu x := by
  refine IsRelativeVectorField.neg ⟨(pullField e u hu).continuous_toFun,
    (pullField e u hu).ne_zero, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- A presentation of the conjugate structure gives on a copy a charge structure of the negated
field, for the same tube and charge. -/
theorem IsPresentation.isChargeStructure_copy [T2Space M] [SigmaCompactSpace M]
    (he : oN.Preserves o e) (hu : IsRelativeVectorField (𝓡 3) u)
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1} {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {β : Fin n → ℂ} {c : Fin n → ℤ}
    (h : haveI := Manifold.metrizableSpace (𝓡 3) M
      IsPresentation o (mk u hu).conj w Tb φ β c) :
    IsChargeStructure oN Tb (fun y => e.symm (φ y))
      (fun j => 1 - c j + ∑ i, framedLinkingMatrix Tb j i)
      (mk (fun x => -pullField e u hu x) (isRelativeVectorField_neg_pullField e hu)) := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have h1 := h.1
  rw [conj_mk_neg] at h1
  refine Eq.mp ?_ (IsChargeStructure.map e.symm he.diffeomorph_symm hu.neg h1)
  congr 1
  refine mk_eq_mk_of_eq ?_
  funext x
  exact map_neg (mfderiv (𝓡 3) (𝓡 3) e.symm (e x)) (u (e x))

end CGP.IsQuadraticLinkingValue
