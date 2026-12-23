/-
The opposite of a smooth Euler structure, for manifolds bounded by tori (Turaev).
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.EulerStructure.BoundaryFields
import Canon.Lemmas.EulerStructure.OppositeHomotopy
import Canon.Lemmas.EulerStructure.TorusEmbedding
import Canon.Lemmas.Manifold.BoundaryLocallyConnected

/-!
# The opposite of a smooth Euler structure

Let `M` be a manifold whose boundary, which may be empty, consists of tori.  A relative vector
field `u` cannot simply be negated, since `-u` points into `M` along the boundary.  Near the
boundary the negated field is therefore turned back to `u` through a tangent field of the tori
whose flow lines are the circles of a splitting `S¹ × S¹` of each torus.

## Main definitions

* `SmoothEulerStructure.IsTorusParametrisation I c`: `c` parametrises a torus which is open in
  the boundary, by a `C¹` immersion of the plane with the fibres `p + ℤ × ℤ`.
* `SmoothEulerStructure.HasTorusBoundary I M`: each component of the boundary of `M` is the
  image of a `C¹` embedding of `S¹ × S¹`.
* `SmoothEulerStructure.IsCanonicalField I w`: on each boundary torus `w` is the coordinate field
  of the first parameter of a parametrisation.
* `SmoothEulerStructure.IsOppositeField I u v`: `v` ends a homotopy from `-u` without zeros
  which, on the boundary, turns from `-u` to `u` through a canonical field.
* `SmoothEulerStructure.conj e`: the opposite, or conjugate, structure `e⁻¹`.  It does not depend
  on the representing field, on the canonical field or on the homotopy; on a manifold without
  boundary it is the class of `-u`.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `c` of the plane parametrises a torus of the boundary of `M`: it is `C¹` with
injective differential, two parameters have the same image exactly when their difference has
integer coordinates, and the image lies in the boundary and is open in it.  The curves
`x ↦ c (x, y)` are the circles of a splitting `S¹ × S¹` of the torus. -/
def IsTorusParametrisation (c : ℝ × ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧ (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
    (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
    (∀ p, c p ∈ I.boundary M) ∧ ∀ p, range c ∈ 𝓝[I.boundary M] c p

namespace IsTorusParametrisation

variable {I} {c : ℝ × ℝ → M} (h : IsTorusParametrisation I c)
include h

/-- The parametrisation is continuously differentiable. -/
theorem contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c := h.1

/-- Its differential is injective at every point. -/
theorem injective_mfderiv (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p) := h.2.1 p

/-- Its fibres are the cosets of `ℤ × ℤ`. -/
theorem apply_eq_iff (p q : ℝ × ℝ) :
    c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)) := h.2.2.1 p q

/-- Its image lies in the boundary. -/
theorem mem_boundary (p : ℝ × ℝ) : c p ∈ I.boundary M := h.2.2.2.1 p

/-- Its image is open in the boundary. -/
theorem range_mem_nhdsWithin (p : ℝ × ℝ) : range c ∈ 𝓝[I.boundary M] c p := h.2.2.2.2 p

end IsTorusParametrisation

variable (M) in
/-- The boundary of the Hausdorff `C¹` manifold `M`, which may be empty, consists of tori: each
connected component of the boundary is the image of a `C¹` embedding of the torus `S¹ × S¹`.

See more: turaev-surgery-formula-torsions-sw p.4
Convention: compactness and dimension three of `M` are not asked; `M` is a Hausdorff `C¹` manifold and its boundary tori are `C¹` embedded. -/
class HasTorusBoundary [IsManifold I 1 M] [T2Space M] : Prop where
  /-- The connected component of each boundary point in the boundary is an embedded torus. -/
  exists_embedding : ∀ x ∈ I.boundary M, ∃ e : Circle × Circle → M,
    ContMDiff ((𝓡 1).prod (𝓡 1)) I 1 e ∧
      (∀ z, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) I e z)) ∧
      Topology.IsEmbedding e ∧ range e = connectedComponentIn (I.boundary M) x

/-- A manifold without boundary is bounded by tori: by none. -/
instance [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M] : HasTorusBoundary I M where
  exists_embedding x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- The field `w` is canonical on the boundary tori: each boundary point lies on a parametrised
torus `c` along which `w` is `∂c/∂x`, the field whose flow lines are the circles
`x ↦ c (x, y)`.  Its values away from the boundary are arbitrary. -/
def IsCanonicalField (w : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ x ∈ I.boundary M, ∃ c, IsTorusParametrisation I c ∧ x ∈ range c ∧
    ∀ p, w (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0)

variable [IsManifold I 1 M]

/-- The field `v` is opposite to the field `u`: there are a canonical field `w` on the boundary
tori and a homotopy `G t`, `0 ≤ t ≤ 1`, of fields without zeros on `M` from `-u` to `v` which at
each boundary point is `-cos (π t) u + sin (π t) w`.  So the direction turns from `-u` through
`w` to `u` on the boundary. -/
def IsOppositeField (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ (w : ∀ x : M, TangentSpace I x) (G : ℝ → ∀ x : M, TangentSpace I x),
    IsCanonicalField I w ∧
    ContinuousOn (fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x ≠ 0) ∧ (∀ x, G 0 x = -u x ∧ G 1 x = v x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ I.boundary M,
      G t x = -Real.cos (Real.pi * t) • u x + Real.sin (Real.pi * t) • w x

variable {I}

/-- An opposite of a relative vector field is a relative vector field: along the boundary it
equals the field. -/
theorem IsOppositeField.isRelativeVectorField {u v : ∀ x : M, TangentSpace I x}
    (h : IsOppositeField I u v) (hu : IsRelativeVectorField I u) :
    IsRelativeVectorField I v := by
  obtain ⟨w, G, -, hG, hne, h01, hb⟩ := h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨?_, fun x => by simpa [(h01 x).2] using hne 1 h1 x, fun x hx => ?_⟩
  · refine (hG.comp_continuous (f := fun x : M => ((1 : ℝ), x)) (by fun_prop)
      fun x => ⟨h1, mem_univ x⟩).congr fun x => ?_
    simp [(h01 x).2]
  · have := hb 1 h1 x hx
    rw [(h01 x).2] at this
    simpa [this] using hu.2.2 x hx

/-- On a manifold bounded by tori every boundary point lies on a torus, open in the boundary,
which is parametrised by the plane. -/
theorem HasTorusBoundary.exists_parametrisation [T2Space M] [HasTorusBoundary I M] :
    ∀ x ∈ I.boundary M, ∃ c, IsTorusParametrisation I c ∧ x ∈ range c := by
  intro x hx
  obtain ⟨e, h1, h2, h3, hr⟩ := exists_embedding x hx
  obtain ⟨c, hc1, hc2, hc3, hce⟩ := exists_parametrisation_of_embedding h1 h2 h3.injective
  have hmem : ∀ p, c p ∈ connectedComponentIn (I.boundary M) x := fun p =>
    hr ▸ hce ▸ mem_range_self p
  refine ⟨c, ⟨hc1, hc2, hc3, fun p => connectedComponentIn_subset _ _ (hmem p), fun p => ?_⟩,
    hce.symm ▸ hr.symm ▸ mem_connectedComponentIn hx⟩
  rw [hce, hr]
  exact Manifold.connectedComponentIn_boundary_mem_nhdsWithin (hmem p)

variable [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M]

/-- Every relative vector field of a manifold bounded by tori has an opposite. -/
theorem exists_isOppositeField [HasTorusBoundary I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) : ∃ v, IsOppositeField I u v := by
  obtain ⟨w, hwc, hw⟩ := exists_circleField (I := I) (M := M) (P := IsTorusParametrisation I)
    (fun _ h => h) HasTorusBoundary.exists_parametrisation
  obtain ⟨G, hG, hne, h0, hb⟩ := exists_turn hu hwc fun x hx Z hZ a b hab => by
    obtain ⟨c, hc, ⟨p, rfl⟩, hwp⟩ := hw x hx
    rw [hwp p]
    exact smul_outward_add_smul_mfderiv_ne_zero ((hc.contMDiff p).mdifferentiableAt one_ne_zero)
      hc.mem_boundary (hc.injective_mfderiv p) hZ (by simp) hab
  exact ⟨G 1, w, G, hw, hG.continuousOn, hne, fun x => ⟨h0 x, rfl⟩, fun t _ => hb t⟩

/-- Opposites of homologous fields are homologous, whatever canonical fields and homotopies are
used. -/
theorem IsOppositeField.homologous {u u' v v' : ∀ x : M, TangentSpace I x}
    (h : IsOppositeField I u v) (h' : IsOppositeField I u' v') (huu' : Homologous I u u') :
    Homologous I v v' := by
  obtain ⟨w, G, hw, hG, hne, h01, hb⟩ := h
  obtain ⟨w', G', hw', hG', hne', h01', hb'⟩ := h'
  obtain ⟨W, hW, hW01, hWt⟩ := exists_circleField_homotopy
    (P := IsTorusParametrisation I) (fun _ hc => hc) hw hw'
  exact homologous_of_turns huu' hG hG' hne hne' h01 h01' hb hb' hW hW01 hWt

/-- The opposite `e⁻¹` of a smooth Euler structure `e` on a manifold bounded by tori, also called
the conjugate structure: the class of a field opposite to a relative vector field `u` representing
`e` (`SmoothEulerStructure.IsOppositeField`), that is of the field obtained from `-u` by turning
it near the boundary through a canonical field of the tori back to the outward direction.  Any
choice of `u`, of the canonical field and of the homotopy gives the same class.  On a manifold
without boundary it is the class of `-u`; for a closed oriented three-manifold this is the
conjugation of spin-c structures, read on classes of nowhere vanishing vector fields.

See more: turaev-surgery-formula-torsions-sw p.4; ozsvath-szabo-holomorphic-disks p.18
Convention: dimension, compactness and orientation are not asked; `M` is metrisable and its boundary tori come with `C¹` parametrisations; the field is turned by a homotopy prescribed on the boundary instead of inside a chosen collar. -/
def conj [HasTorusBoundary I M] : SmoothEulerStructure I M → SmoothEulerStructure I M :=
  Quotient.map
    (fun u => ⟨Classical.choose (exists_isOppositeField u.2),
      (Classical.choose_spec (exists_isOppositeField u.2)).isRelativeVectorField u.2⟩)
    fun u u' h => (Classical.choose_spec (exists_isOppositeField u.2)).homologous
      (Classical.choose_spec (exists_isOppositeField u'.2)) h

end SmoothEulerStructure
