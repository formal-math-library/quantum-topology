import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Other.Proofs.Manifold.SeifertFibration

/-!
# Seifert fibrations in the two parts of the library

The fibred solid torus of type `(p, q)` in the model `D² × S¹` is that of type `(-p, q)` in the
model `S¹ × D²` for `q > 0`, and of type `(p, -q)` for `q < 0`. So the two notions of a partition
into fibres with fibred solid tori for neighbourhoods agree, orientability aside.

## Main results

* `Manifold3.SeifertFibration.exists_isSeifertFibration`
* `Manifold3.SeifertFibration.isSeifertFibred`
* `Canon.IsSeifertFibration.nonempty_seifertFibration`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A point lies on the model fibre of type `(p, q)` through `x` exactly when, in the model
`D² × S¹`, it is related to `x` in the fibred solid torus of type `(-p, q)`. -/
theorem mem_fibredSolidTorusFiber_iff {p : ℤ} {q : ℕ} {x y : SolidTorus} :
    y ∈ fibredSolidTorusFiber p q x ↔
      (Manifold3.fibredSolidTorus (-p) q).r ((x.2, x.1) : Metric.closedBall (0 : ℂ) 1 × Circle)
        (y.2, y.1) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl, by simp⟩
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ, Prod.ext ?_ (Subtype.ext h₁.symm)⟩
    simpa using h₂.symm

end Canon

namespace Manifold3

/-- Changing the signs of both entries of the type does not change the fibred solid torus. -/
theorem fibredSolidTorus_neg_neg_le (p q : ℤ) {x y : Metric.closedBall (0 : ℂ) 1 × Circle}
    (h : (fibredSolidTorus p q).r x y) : (fibredSolidTorus (-p) (-q)).r x y := by
  obtain ⟨θ, h₁, h₂⟩ := h
  exact ⟨θ⁻¹, by simpa using h₁, by simpa using h₂⟩

variable {M : Type*} [TopologicalSpace M]

/-- The fibres of a Seifert fibration form a partition of the other part of the library's kind. -/
theorem SeifertFibration.exists_isSeifertFibration (S : SeifertFibration M) :
    ∃ F : Set (Set M), Canon.IsSeifertFibration F := by
  refine ⟨S.fibres.classes, S.fibres.isPartition_classes, S.isCircle, fun C hC => ?_⟩
  obtain ⟨a, rfl⟩ := hC
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds a
  -- the type with a positive second entry
  obtain ⟨p', q', hq', hco, hrel⟩ : ∃ (p' : ℤ) (q' : ℕ), 0 < q' ∧ IsCoprime p' (q' : ℤ) ∧
      ∀ v w, (fibredSolidTorus (-p') q').r v w ↔ (fibredSolidTorus p q).r v w := by
    rcases le_or_gt q 0 with h | h
    · refine ⟨p, q.natAbs, Int.natAbs_pos.2 hq, ?_, fun v w => ?_⟩
      · rw [Int.ofNat_natAbs_of_nonpos h]
        exact hpq.neg_right
      · rw [Int.ofNat_natAbs_of_nonpos h]
        exact ⟨fun hv => by
            have := fibredSolidTorus_neg_neg_le _ _ hv
            rwa [neg_neg, neg_neg] at this,
          fibredSolidTorus_neg_neg_le _ _⟩
    · refine ⟨-p, q.natAbs, Int.natAbs_pos.2 hq, ?_, fun v w => ?_⟩
      · rw [Int.natAbs_of_nonneg h.le]
        exact hpq.neg_left
      · rw [Int.natAbs_of_nonneg h.le, neg_neg]
  refine ⟨p', q', fun x => (e.symm (x.2, x.1)).1, hq', hco,
    IsEmbedding.subtypeVal.comp
      (e.symm.isEmbedding.comp (Homeomorph.prodComm Circle _).isEmbedding), ?_, fun x => ?_⟩
  · refine Filter.mem_of_superset hN fun y hy => ⟨((e ⟨y, hy⟩).2, (e ⟨y, hy⟩).1), ?_⟩
    show (e.symm (e ⟨y, hy⟩)).1 = y
    rw [e.symm_apply_apply]
  · refine ⟨(e.symm (x.2, x.1)).1, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      refine S.fibres.symm ((he (e.symm _) (e.symm _)).2 ?_)
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact (hrel _ _).1 (Canon.mem_fibredSolidTorusFiber_iff.1 hz)
    · have hyN : y ∈ N := hsat _ (e.symm (x.2, x.1)).2 y (S.fibres.symm hy)
      refine ⟨((e ⟨y, hyN⟩).2, (e ⟨y, hyN⟩).1), Canon.mem_fibredSolidTorusFiber_iff.2
        ((hrel _ _).2 ?_), ?_⟩
      · have := (he (e.symm (x.2, x.1)) ⟨y, hyN⟩).1 (S.fibres.symm hy)
        rwa [e.apply_symm_apply] at this
      · show (e.symm (e ⟨y, hyN⟩)).1 = y
        rw [e.symm_apply_apply]

/-- A Seifert fibration makes an orientable manifold Seifert fibred in the sense of the other
part of the library. -/
theorem SeifertFibration.isSeifertFibred (S : SeifertFibration M)
    (hM : Canon.IsOrientableManifold 3 M) : Canon.IsSeifertFibred M :=
  ⟨hM, S.exists_isSeifertFibration⟩

end Manifold3

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A partition of the other part of the library's kind on an orientable 3-manifold is the partition into
fibres of a Seifert fibration. -/
theorem IsSeifertFibration.nonempty_seifertFibration {F : Set (Set M)} (h : IsSeifertFibration F)
    (hM : Manifold3.IsOrientableManifold M) : Nonempty (Manifold3.SeifertFibration M) := by
  obtain ⟨hpart, -, hloc⟩ := h
  let r : Setoid M := Setoid.mkClasses F hpart.2
  refine ⟨Manifold3.SeifertFibration.ofLocalModels hM r fun x => ?_⟩
  obtain ⟨C, ⟨hC, hxC⟩, -⟩ := hpart.2 x
  obtain ⟨p, q, φ, hq, hco, hφ, hN, himg⟩ := hloc C hC
  have hclass : {y | r.r y x} = C := (Setoid.eq_eqv_class_of_mem hpart.2 hC hxC).symm
  have heq : ∀ {D : Set M}, D ∈ F → ∀ {a : M}, a ∈ D → ∀ b, r.r b a ↔ b ∈ D :=
    fun {D} hD {a} ha b =>
      (Set.ext_iff.1 (Setoid.eq_eqv_class_of_mem hpart.2 hD ha) b).symm
  have hself : ∀ v : SolidTorus, v ∈ fibredSolidTorusFiber p q v := fun v =>
    ⟨1, Prod.ext (by simp) (Subtype.ext (by simp [rotateDisc]))⟩
  let e : range φ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
    hφ.toHomeomorph.symm.trans (Homeomorph.prodComm Circle _)
  refine ⟨range φ, -p, q, e, hclass ▸ hN, ?_, hco.neg_left, by exact_mod_cast hq.ne', ?_⟩
  · rintro _ ⟨v, rfl⟩ b hab
    exact (image_subset_range φ _)
      ((heq (himg v) ⟨v, hself v, rfl⟩ b).1 (r.symm hab))
  · rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩
    have hev : ∀ u : SolidTorus, e ⟨φ u, u, rfl⟩ = (u.2, u.1) := fun u => by
      show Prod.swap (hφ.toHomeomorph.symm ⟨φ u, u, rfl⟩) = Prod.swap u
      exact congrArg _ (hφ.toHomeomorph.symm_apply_apply u)
    rw [hev, hev, ← mem_fibredSolidTorusFiber_iff]
    refine (r.comm' ..).trans ((heq (himg v) ⟨v, hself v, rfl⟩ (φ w)).trans ?_)
    exact hφ.injective.mem_set_image

end Canon

end
