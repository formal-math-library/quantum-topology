import Canon.CobordismProgram.Submanifolds.Proofs.Confined
import Canon.CobordismProgram.Submanifolds.Proofs.Translate

/-!
# Submanifolds of a larger space

A member of a space is carried into a larger one along a linear embedding, its values moved by a
map of values.  Families stay families.  Adding a last coordinate carries the submanifolds of
`ℝ^N` confined from the coordinate `k` on into those of `ℝ^(N + 1)` confined from `k` on.

## Main definitions

* `CobordismProgram.Submanifolds.pushMember`: the member carried into the larger space.
* `CobordismProgram.Submanifolds.inclSucc`: adding a last coordinate, with left inverse
  `CobordismProgram.Submanifolds.projSucc`.
* `CobordismProgram.Submanifolds.confinedStabilise`: stabilisation of the spaces of confined
  submanifolds.

## Main results

* `CobordismProgram.Submanifolds.tangentSpan_image`: tangent spaces of a carried submanifold.
* `CobordismProgram.Submanifolds.IsFamily.pushMember`: carried families are families.
-/

open Set Filter Canon.Bordism CategoryTheory
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {D : FieldKind E} {D' : FieldKind E'} {ι : E →L[ℝ] E'} {r : E' →L[ℝ] E}

/-- The tangent spaces of the image of a set under a split linear embedding. -/
theorem tangentSpan_image (hr : ∀ e, r (ι e) = e) (S : Set E) (e : E) :
    tangentSpan (ι '' S) (ι e) = (tangentSpan S e).map ι.toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 fun y hy ↦ ?_) ((Submodule.map_span_le _ _ _).2
    fun y hy ↦ Submodule.subset_span
      ((ι.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hy)))
  have hry : r y ∈ tangentConeAt ℝ S e := by
    have h : r y ∈ tangentConeAt ℝ (r '' (ι '' S)) (r (ι e)) :=
      r.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hy
    rwa [hr, image_image, funext hr, image_id'] at h
  refine ⟨r y, Submodule.subset_span hry, ?_⟩
  have hs : ι '' S ⊆ {z | (ContinuousLinearMap.id ℝ E' - ι.comp r) z = 0} := by
    rintro _ ⟨x, -, rfl⟩
    simp [hr]
  have h0 : (ContinuousLinearMap.id ℝ E' - ι.comp r) y ∈
      tangentConeAt ℝ ((ContinuousLinearMap.id ℝ E' - ι.comp r) '' (ι '' S))
        ((ContinuousLinearMap.id ℝ E' - ι.comp r) (ι e)) :=
    (ContinuousLinearMap.id ℝ E' - ι.comp r).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hy
  have h1 : (ContinuousLinearMap.id ℝ E' - ι.comp r) y ∈ tangentConeAt ℝ ({0} : Set E') 0 := by
    have h2 := tangentConeAt_mono (t := ({0} : Set E')) ?_ h0
    · rwa [show (ContinuousLinearMap.id ℝ E' - ι.comp r) (ι e) = 0 by simp [hr]] at h2
    · rintro _ ⟨z, hz, rfl⟩
      exact hs hz
  have h3 : (ContinuousLinearMap.id ℝ E' - ι.comp r) y = 0 :=
    tangentConeAt_subset_zero (fun hacc ↦ by
      obtain ⟨z, ⟨-, hz⟩, hne⟩ := accPt_iff_nhds.1 hacc univ univ_mem
      exact hne hz) h1
  exact (sub_eq_zero.1 h3).symm

/-- The member carried along `ι`, with left inverse `r`, its values moved by `j`. -/
def pushMember (ι : E →L[ℝ] E') (r : E' →L[ℝ] E) (j : D.Value → D'.Value) (μ : Member D) :
    Member D' := fun e ↦ open Classical in if ι (r e) = e then (μ (r e)).map j else none

variable {j : D.Value → D'.Value}

/-- The value of a pushed member at an included point. -/
theorem pushMember_apply_incl (hr : ∀ e, r (ι e) = e) (μ : Member D) (e : E) :
    pushMember ι r j μ (ι e) = (μ e).map j := by
  simp [pushMember, hr]

/-- The points of a pushed member, by the retraction. -/
theorem mem_carrier_pushMember {μ : Member D} {e : E'} :
    e ∈ carrier (pushMember ι r j μ) ↔ ι (r e) = e ∧ r e ∈ carrier μ := by
  by_cases h : ι (r e) = e <;> simp [carrier, pushMember, h]

/-- The points of a pushed member are the images. -/
theorem carrier_pushMember (hr : ∀ e, r (ι e) = e) (μ : Member D) :
    carrier (pushMember ι r j μ) = ι '' carrier μ := by
  ext e
  rw [mem_carrier_pushMember]
  refine ⟨fun h ↦ ⟨r e, h.2, h.1⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa [hr] using hx

/-- The empty member pushes to the empty one. -/
theorem pushMember_emptyMember : pushMember ι r j (emptyMember D) = emptyMember D' :=
  funext fun e ↦ by simp [pushMember, emptyMember]

/-- Carrying commutes with translations. -/
theorem translate_pushMember (hr : ∀ e, r (ι e) = e) (c : E) (μ : Member D) :
    translate (ι c) (pushMember ι r j μ) = pushMember ι r j (translate c μ) := by
  funext e
  by_cases he : ι (r e) = e
  · simp [translate, pushMember, hr, he]
  · simp [translate, pushMember, hr, he]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {P : Type*} [TopologicalSpace P] {d : ℕ}
  {v : P → Member D}

/-- A family carried along a split linear embedding is a family. -/
theorem IsFamily.pushMember (hv : IsFamily D d univ v) (hr : ∀ e, r (ι e) = e) (hjc : Continuous j)
    (hj : ∀ W y, D.IsAdmissible W y → D'.IsAdmissible (W.map ι.toLinearMap) (j y)) :
    IsFamily D' d univ fun s ↦ Submanifolds.pushMember ι r j (v s) := by
  have hgraph : (familyGraph fun s ↦ Submanifolds.pushMember ι r j (v s)) =
      Prod.map ι id '' familyGraph v := by
    ext ⟨e, s⟩
    show e ∈ carrier (Submanifolds.pushMember ι r j (v s)) ↔ _
    rw [carrier_pushMember hr]
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨(x, s), hx, Prod.ext h rfl⟩, ?_⟩
    rintro ⟨⟨x, t⟩, hx, h⟩
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    exact ⟨x, hx, h₁⟩
  refine ⟨fun _ ↦ subset_univ _, hgraph ▸ hv.isSubmanifold.image_of_retraction ι r hr,
    fun p hp _ ↦ ?_, ?_, fun p ↦ ?_⟩
  · have hc : IsClosed {q : E' × P | ι (r q.1) = q.1 ∧ (r q.1, q.2) ∈ familyGraph v} :=
      (isClosed_eq ((ι.continuous.comp r.continuous).comp continuous_fst) continuous_fst).inter
        ((isClosed_of_closure_subset fun q hq ↦ hv.isClosed q hq trivial).preimage
          ((r.continuous.comp continuous_fst).prodMk continuous_snd))
    exact mem_carrier_pushMember.2
      (closure_minimal (fun q hq ↦ (mem_carrier_pushMember (μ := v q.2)).1 hq) hc hp)
  · let f : (familyGraph fun s ↦ Submanifolds.pushMember ι r j (v s)) → familyGraph v :=
      fun q ↦ ⟨(r q.1.1, q.1.2), (mem_carrier_pushMember.1 q.2).2⟩
    have hf : Continuous f := ((r.continuous.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    refine (hjc.comp (hv.continuous_value.comp hf)).congr fun q ↦ Option.some_injective _ ?_
    rw [some_fieldValue, Submanifolds.pushMember, if_pos (mem_carrier_pushMember.1 q.2).1]
    show (some (fieldValue v (f q))).map j = _
    rw [some_fieldValue]
  · obtain ⟨h₁, h₂⟩ := mem_carrier_pushMember.1 p.2
    have ha := hj _ _ (hv.isAdmissible ⟨(r p.1.1, p.1.2), h₂⟩)
    rw [← tangentSpan_image hr, ← carrier_pushMember hr (j := j) (v p.1.2), h₁] at ha
    convert ha using 1
    refine Option.some_injective _ ?_
    rw [some_fieldValue]
    show Submanifolds.pushMember ι r j (v p.1.2) p.1.1 = (some (fieldValue v _)).map j
    rw [some_fieldValue, Submanifolds.pushMember, if_pos h₁]

section Euclidean

variable {N k : ℕ}

/-- Adding a last coordinate. -/
def inclSucc (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm : (Fin (N + 1) → ℝ) →L[ℝ] _).comp
    (ContinuousLinearMap.pi (Fin.snoc (fun i ↦ EuclideanSpace.proj i) 0))

/-- Forgetting the last coordinate. -/
def projSucc (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((EuclideanSpace.equiv (Fin N) ℝ).symm : (Fin N → ℝ) →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj i.castSucc)

/-- The inclusion keeps the coordinates. -/
@[simp]
theorem inclSucc_castSucc (e : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    inclSucc N e i.castSucc = e i := by
  simp [inclSucc]

/-- The inclusion has last coordinate zero. -/
@[simp]
theorem inclSucc_last (e : EuclideanSpace ℝ (Fin N)) : inclSucc N e (Fin.last N) = 0 := by
  simp [inclSucc]

/-- The projection retracts the inclusion. -/
@[simp]
theorem projSucc_inclSucc (e : EuclideanSpace ℝ (Fin N)) : projSucc N (inclSucc N e) = e := by
  ext i
  simp [projSucc]

variable {D : FieldKind (EuclideanSpace ℝ (Fin N))}
  {D' : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} {j : D.Value → D'.Value} {v : P → Member D}

/-- Adding a last coordinate keeps families confined. -/
theorem IsConfined.pushMember (hv : IsConfined k v) :
    IsConfined k fun s ↦ Submanifolds.pushMember (inclSucc N) (projSucc N) j (v s) :=
  fun s₀ R ↦ by
    obtain ⟨C, hC⟩ := hv s₀ R
    refine ⟨max C 0, hC.mono fun s hs e he hR i hi ↦ ?_⟩
    rw [carrier_pushMember projSucc_inclSucc] at he
    obtain ⟨x, hx, rfl⟩ := he
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [inclSucc_castSucc]
      exact (hs x hx (fun l hl ↦ by simpa using hR l.castSucc hl) i hi).trans (le_max_left _ _)

/-- Stabilisation of the spaces of confined submanifolds by a last coordinate. -/
def confinedStabilise (d k : ℕ) (j : D.Value → D'.Value) (hjc : Continuous j)
    (hj : ∀ W y, D.IsAdmissible W y → D'.IsAdmissible (W.map (inclSucc N).toLinearMap) (j y)) :
    confinedSpace D d k ⟶ confinedSpace D' d k :=
  (confinedClass D d k).pushHom (confinedClass D' d k)
    (Submanifolds.pushMember (inclSucc N) (projSucc N) j) fun _ hv ↦
      ⟨hv.1.pushMember projSucc_inclSucc hjc hj, hv.2.pushMember⟩

end Euclidean

end CobordismProgram.Submanifolds
