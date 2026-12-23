/-
Embedded solid tori with a bicollared boundary are tubes.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Lemmas.TopManifold.SolidTorusGluing
import Canon.Lemmas.Topology.InteriorInvariance
import Canon.Manifold3.SolidTorusTheorem.Proofs
import Canon.FurtherTheorems.GraphKnot.Proofs.SphereCoords

/-!
# Embedded solid tori with a bicollared boundary

An embedded solid torus whose boundary has a bicollar is the closed unit part of an embedded open
solid torus.  With Alexander's theorem, every bicollared torus of the 3-sphere bounds such a solid
torus.

## Main results

* `FurtherTheorems.GraphKnot.isTube_of_side`
* `FurtherTheorems.GraphKnot.exists_extension_subset`
* `FurtherTheorems.GraphKnot.exists_tube_of_bicollar`
-/

noncomputable section

open Set Topology Metric Function
open Canon

namespace FurtherTheorems.GraphKnot

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- The points inside an embedded solid torus are those inside the model. -/
theorem mem_interior_range_iff {σ : SolidTorus → X} (hσ : IsEmbedding σ) (q : SolidTorus) :
    σ q ∈ interior (range σ) ↔ ‖(q.2 : ℂ)‖ < 1 := by
  let A : Set (Circle × ℂ) := univ ×ˢ closedBall 0 1
  let h : A ≃ₜ SolidTorus :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1, q.2), ⟨trivial, q.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := Brouwer.mem_interior_iff_of_homeomorph (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) rfl
    TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex
    (fun y : X => ⟨chartAt _ y, mem_chart_source _ y⟩) (h.trans hσ.toHomeomorph) (h.symm q)
  rw [interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero] at this
  refine Iff.trans (Eq.to_iff ?_) (this.trans ⟨fun h => mem_ball_zero_iff.1 h.2,
    fun h => ⟨trivial, mem_ball_zero_iff.2 h⟩⟩)
  simp

/-- **Embedded solid tori with a bicollared boundary.**  An embedded solid torus that holds the
lower half of a bicollar of its frontier extends into the bicollar to an embedded open solid
torus. -/
theorem exists_extension_of_side {e : Torus × ℝ → X} (he : IsOpenEmbedding e) {σ : SolidTorus → X}
    (hσ : IsEmbedding σ) (hfr : frontier (range σ) ⊆ range fun y => e (y, 0))
    (hs : ∀ p, e p ∈ range σ ↔ p.2 ≤ 0) :
    ∃ f : Circle × ℂ → X, IsOpenEmbedding f ∧ range f ⊆ range σ ∪ range e ∧
      ∀ q : SolidTorus, σ q = f (q.1, q.2) := by
  -- the radial retraction onto the solid torus
  let r : ℂ → ClosedDisc := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun w => ?_).smul
      continuous_id) _
    positivity
  have hr1 (w : ClosedDisc) : r w = w := Subtype.ext (by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 w.2)])
  have hr2 {w : ℂ} (hw : 1 ≤ ‖w‖) : (r w : ℂ) = ‖w‖⁻¹ • w := by simp [r, max_eq_right hw]
  have hr3 {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖(r w : ℂ)‖ = 1 := by
    rw [hr2 hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]
  let g : Circle × ℂ → X := fun p => σ (p.1, r p.2)
  have hg : Continuous g := hσ.continuous.comp (by fun_prop)
  have hgf {p : Circle × ℂ} (hp : 1 ≤ ‖p.2‖) : ∃ y, e (y, 0) = g p :=
    hfr ⟨subset_closure (mem_range_self _), fun h =>
      ((mem_interior_range_iff hσ _).1 h).ne (hr3 hp)⟩
  -- the bicollar continues the solid torus
  let P := he.toOpenPartialHomeomorph e
  have hP (q) : P.symm (e q) = q := P.left_inv (x := q) trivial
  let f : Circle × ℂ → X := fun p => if ‖p.2‖ ≤ 1 then g p else e ((P.symm (g p)).1, ‖p.2‖ - 1)
  have hf : Continuous f := by
    refine continuous_if_le (by fun_prop) continuous_const hg.continuousOn
      (he.continuous.comp_continuousOn (ContinuousOn.prodMk (continuous_fst.comp_continuousOn
        (P.continuousOn_symm.comp hg.continuousOn fun p hp => ?_)) (by fun_prop))) fun p hp => ?_
    · obtain ⟨y, hy⟩ := hgf hp
      exact ⟨(y, 0), trivial, hy⟩
    · obtain ⟨y, hy⟩ := hgf hp.ge
      rw [← hy, hP, hp, sub_self]
  have hin {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) : f p = g p := if_pos hp
  have hout {p : Circle × ℂ} (hp : ¬ ‖p.2‖ ≤ 1) : f p = e ((P.symm (g p)).1, ‖p.2‖ - 1) := if_neg hp
  have hmeet {p q : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) (hq : ¬ ‖q.2‖ ≤ 1) : f p ≠ f q := fun h => by
    rw [hin hp, hout hq] at h
    have := (hs _).1 (h ▸ mem_range_self _ : e ((P.symm (g q)).1, ‖q.2‖ - 1) ∈ range σ)
    simp only at this
    exact hq (by linarith)
  have hinj : Injective f := fun p q h => by
    by_cases hp : ‖p.2‖ ≤ 1 <;> by_cases hq : ‖q.2‖ ≤ 1
    · rw [hin hp, hin hq] at h
      have h1 := hσ.injective h
      simp only [Prod.mk.injEq] at h1
      have h2 := hr1 ⟨p.2, mem_closedBall_zero_iff.2 hp⟩
      have h3 := hr1 ⟨q.2, mem_closedBall_zero_iff.2 hq⟩
      exact Prod.ext h1.1 (congrArg Subtype.val (h2.symm.trans (h1.2.trans h3)))
    · exact (hmeet hp hq h).elim
    · exact (hmeet hq hp h.symm).elim
    · obtain ⟨y, hy⟩ := hgf (not_le.1 hp).le
      obtain ⟨z, hz⟩ := hgf (not_le.1 hq).le
      rw [hout hp, hout hq, ← hy, ← hz, hP, hP] at h
      have h1 := he.injective h
      simp only [Prod.mk.injEq, sub_left_inj] at h1
      have h2 := hσ.injective (hy.symm.trans ((congrArg (fun y => e (y, 0)) h1.1).trans hz))
      simp only [Prod.mk.injEq] at h2
      have h3 := congrArg Subtype.val h2.2
      rw [hr2 (not_le.1 hp).le, hr2 (not_le.1 hq).le, h1.2] at h3
      exact Prod.ext h2.1 (smul_right_injective ℂ (inv_ne_zero
        (zero_lt_one.trans (not_le.1 hq)).ne') h3)
  refine ⟨f, .of_continuous_injective_isOpenMap hf hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id injective_id
      TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hf hinj), ?_, fun q => ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖p.2‖ ≤ 1
    · exact Or.inl (hin hp ▸ mem_range_self _)
    · exact Or.inr (hout hp ▸ mem_range_self _)
  · rw [hin (mem_closedBall_zero_iff.1 q.2.2)]
    exact congrArg (fun w => σ (q.1, w)) (hr1 q.2).symm

/-- An embedded solid torus that holds the lower half of a bicollar of its frontier extends to an
embedded open solid torus. -/
theorem isTube_of_side {e : Torus × ℝ → X} (he : IsOpenEmbedding e) {σ : SolidTorus → X}
    (hσ : IsEmbedding σ) (hfr : frontier (range σ) ⊆ range fun y => e (y, 0))
    (hs : ∀ p, e p ∈ range σ ↔ p.2 ≤ 0) : IsTube σ :=
  let ⟨f, hf, _, hfσ⟩ := exists_extension_of_side he hσ hfr hs
  ⟨f, hf, hfσ⟩

/-- The open solid torus that extends a tube may be chosen in a given open set around the tube. -/
theorem exists_extension_subset [T2Space X] {τ : SolidTorus → X} (hτ : IsTube τ) {O : Set X}
    (hO : IsOpen O) (hτO : range τ ⊆ O) :
    ∃ f : Circle × ℂ → X, IsOpenEmbedding f ∧ range f ⊆ O ∧
      ∀ q : SolidTorus, τ q = f (q.1, q.2) := by
  obtain ⟨-, -, hfr, -, -⟩ := Manifold3.CompressibleTorus.tube_region hτ
  obtain ⟨g, hg, hgτ⟩ := id hτ
  -- the polar coordinates of the open solid torus, read inwards
  let n : Torus × ℝ ≃ₜ Torus × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
  let e : Torus × ℝ → X := fun p => g (Manifold3.TubeTorus.unpolar (n p))
  have he : IsOpenEmbedding e :=
    hg.comp (Manifold3.TubeTorus.isOpenEmbedding_unpolar.comp n.isOpenEmbedding)
  have he0 (y) : e (y, 0) = τ (SolidTorus.boundaryMap y) := by
    rw [hgτ]
    simp [e, n, Manifold3.TubeTorus.unpolar, SolidTorus.boundaryMap]
  have hside (p) : e p ∈ range τ ↔ 0 ≤ p.2 := by
    have h1 : ‖(Manifold3.TubeTorus.unpolar (n p)).2‖ ≤ 1 ↔ 0 ≤ p.2 := by
      rw [Manifold3.TubeTorus.norm_unpolar_snd, Real.exp_le_one_iff]
      exact neg_nonpos
    rw [← h1]
    constructor
    · rintro ⟨q, hq⟩
      rw [← hg.injective ((hgτ q).symm.trans hq)]
      exact mem_closedBall_zero_iff.1 q.2.2
    · exact fun h => ⟨(_, ⟨_, mem_closedBall_zero_iff.2 h⟩), hgτ _⟩
  obtain ⟨e₁, he₁, he₁O, he₁0, he₁s⟩ := Manifold3.TubeTorus.exists_thin_collar he hO
    fun y => hτO (he0 y ▸ mem_range_self _)
  obtain ⟨f, hf, hfr, hfτ⟩ := exists_extension_of_side (he₁.comp n.isOpenEmbedding)
    (isEmbedding_of_isTube hτ)
    (fun x hx => by
      obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hfr hx
      exact ⟨y, by simp [n, he₁0, he0]⟩) fun p => by
      obtain ⟨s, hs, hs0⟩ := he₁s p.1 (-p.2)
      exact (hs ▸ hside _ : e₁ (p.1, -p.2) ∈ range τ ↔ _).trans (hs0.trans neg_nonneg)
  exact ⟨f, hf, hfr.trans (union_subset hτO ((range_comp_subset_range _ _).trans he₁O)), hfτ⟩

end

/-- **Alexander's solid torus theorem.**  Every bicollared torus of the 3-sphere bounds the closed
unit part of an embedded open solid torus. -/
theorem exists_tube_of_bicollar {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e) :
    ∃ τ : SolidTorus → SphereThree, IsTube τ ∧
      τ '' range SolidTorus.boundaryMap = range fun x => e (x, 0) := by
  obtain ⟨τ, hτ, hτb⟩ := Manifold3.exists_solidTorus_of_bicollared_torus_proved e he
  have hb : range SolidTorus.boundaryMap = {p : SolidTorus | ‖(p.2 : ℂ)‖ = 1} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact Circle.norm_coe x.2
    · exact fun hp => ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩
  have hcl : IsClosed (range τ) := (isCompact_range hτ.continuous).isClosed
  have hfr : frontier (range τ) ⊆ range fun x => e (x, 0) := fun y hy => by
    obtain ⟨q, rfl⟩ := hcl.frontier_subset hy
    exact hτb.subset ⟨q, le_antisymm (mem_closedBall_zero_iff.1 q.2.2)
      (not_lt.1 fun h => hy.2 ((mem_interior_range_iff hτ q).2 h)), rfl⟩
  have : PreconnectedSpace SphereThree :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 1)
  refine ⟨τ, ?_, (congrArg (τ '' ·) hb).trans hτb⟩
  rcases Manifold3.CompressibleTorus.side_or_side he hcl hfr
    ⟨τ (1, ⟨0, by simp⟩), (mem_interior_range_iff hτ _).2 (by simp)⟩ (fun h => by
      have := (mem_interior_range_iff hτ (1, ⟨1, by simp⟩)).1 (by simp [h])
      simp at this) with h | h
  · exact isTube_of_side he hτ hfr h
  · let n : Torus × ℝ ≃ₜ Torus × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
    refine isTube_of_side (he.comp n.isOpenEmbedding) hτ (by simpa [n] using hfr) fun p => ?_
    exact (h _).trans (by simp [n])

end FurtherTheorems.GraphKnot
