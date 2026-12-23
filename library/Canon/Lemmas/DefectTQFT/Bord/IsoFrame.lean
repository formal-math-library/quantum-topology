/-
Isomorphisms of labelled complexes on small frames.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Gray.Engine.DrawnComplex

/-!
# Isomorphisms on small frames

An isomorphism of labelled complexes is piecewise linear, so every simplex contains a small frame on
which it is affine.  There the signs of the simplices say how it turns the frame.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.exists_frame`: such a frame in a top simplex.
* `DefectTQFT.StratifiedComplex.frameDet_triple`: the determinant of a frame in a triangle in any
  order of the vertices.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {c : ℕ} {L : Fin 4 → Type u} {P Q : StratifiedComplex L c}

/-- Every top simplex contains a frame on which an isomorphism is affine, with images in one top
simplex. -/
theorem Iso.exists_frame (e : Iso P Q) {s : Finset ℕ} {k : ℕ} (hs : s.card = k + 1)
    (hsT : P.IsTop s) :
    ∃ (q : Fin (k + 1) → P.Space) (t : Finset ℕ) (ht : t.card = k + 1), Q.IsTop t ∧
      (∀ i, P.support (q i).1 ⊆ s) ∧ (∀ i, Q.support (e.toHomeomorph (q i)).1 ⊆ t) ∧
      IsAffineOnHull e.toHomeomorph q ∧
      0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (q i).1) *
        (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun i => (e.toHomeomorph (q i)).1) := by
  obtain ⟨p, hps, hp⟩ := exists_vertexFrame hs hsT.mem_faces
  let ψ : stdSimplex ℝ (Fin (k + 1)) → P.Space := fun w =>
    ⟨_, mean_mem_points hsT.mem_faces p hps w.2⟩
  let a : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => (p i).1
  have ha (w) : (ψ w).1 = a w.1 := rfl
  have hψ : Continuous ψ :=
    (a.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  obtain ⟨W, t, hD, hr⟩ := exists_affine_piece k.succ_pos (fun w => (e.toHomeomorph (ψ w)).1)
    Q.vertexFinset (fun w v hv => (e.toHomeomorph (ψ w)).2.2.1 v hv)
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hψ)) fun w =>
      (e.isPL _).comp (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (.of_forall ha)) hψ.continuousAt
  let q : Fin (k + 1) → P.Space := fun i => ψ (W i)
  have mean (w) (hw : w ∈ stdSimplex ℝ (Fin (k + 1))) : ∃ x : P.Space,
      x.1 = ∑ i, w i • (q i).1 ∧ (e.toHomeomorph x).1 = ∑ i, w i • (e.toHomeomorph (q i)).1 ∧
        Q.support (e.toHomeomorph x).1 = t ∧ P.support x.1 = s := by
    obtain ⟨m, hm0, hm, hme, hmt⟩ := hr w hw
    refine ⟨ψ m, ?_, hme, Finset.ext fun v => (ne_zero_iff_mem_support _ v).symm.trans (hmt v),
      support_eq_of_pos hps (hp ▸ one_ne_zero) hm0 rfl⟩
    simp only [q, ha, hm, map_sum, map_smul]
  have hq (i) : Q.support (e.toHomeomorph (q i)).1 = t ∧ P.support (q i).1 = s := by
    obtain ⟨x, hx, -, h⟩ := mean _ (single_mem_stdSimplex ℝ i)
    obtain rfl : x = q i := Subtype.ext (hx.trans (by simp [Pi.single_apply, ite_smul]))
    exact h
  have hq0 : frameDet s hs (fun i => (q i).1) ≠ 0 := by
    rw [show (fun i => (q i).1) = fun i => ∑ l, (W i).1 l • (p l).1 from rfl,
      frameDet_sum_smul s hs _ fun i l => (W i).1 l, hp, mul_one]
    exact hD
  obtain ⟨σ, hσ, hσc⟩ := id hsT
  have hlab : Q.label t = some σ := by
    have h := e.labelAt_eq (q 0)
    rwa [labelAt, labelAt, (hq 0).1, (hq 0).2, hσ] at h
  have hli : LinearIndependent ℝ fun i => (e.toHomeomorph (q i)).1 := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    refine Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero hq0) b
      (sum_smul_eq_zero_of_affine k.succ_pos _ _ (fun w hw w' hw' h => ?_) hb)
    obtain ⟨x, hx1, hx2, -⟩ := mean w hw
    obtain ⟨x', hx1', hx2', -⟩ := mean w' hw'
    rw [← hx1, ← hx1', e.toHomeomorph.injective (Subtype.ext (hx2.trans (h.trans hx2'.symm)))]
  have htsub (i) : ∀ v ∉ t, (e.toHomeomorph (q i)).1 v = 0 := fun v hv =>
    eq_zero_of_support_subset _ (hq i).1.le hv
  have ht : t.card = k + 1 :=
    le_antisymm (by have := Q.card_le hlab; omega) (card_le_of_linearIndependent htsub hli)
  have haff : IsAffineOnHull e.toHomeomorph q := fun w hw =>
    let ⟨x, h1, h2, _⟩ := mean w hw
    ⟨x, h1, h2⟩
  exact ⟨q, t, ht, ⟨σ, hlab, by omega⟩, fun i => (hq i).2.le, fun i => (hq i).1.le, haff,
    e.orientation_eq s t (k + 1) hs ht q hsT ⟨σ, hlab, by omega⟩ (fun i => (hq i).2.le)
      (fun i => (hq i).1.le) haff hq0 (frameDet_ne_zero ht htsub hli)⟩

/-- The determinant of points in a triangle with respect to its vertices in any order. -/
theorem frameDet_triple {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ({x, y, z} : Finset ℕ).card = 3) (p : Fin 3 → ℕ → ℝ) :
    ((shuffleSign {x} {y} * shuffleSign {x, y} {z} : ℤˣ) : ℝ) * frameDet {x, y, z} h p =
      (Matrix.of fun i j => p i (![x, y, z] j)).det := by
  have h₁ (x z : ℕ) : shuffleSign {x} {z} = if z < x then -1 else 1 := by
    rw [shuffleSign, singleton_product_singleton, filter_singleton]
    split_ifs <;> simp
  have key {a b c : ℕ} (hab : a < b) (hbc : b < c) (hs : ({a, b, c} : Finset ℕ) = {x, y, z}) :
      frameDet {x, y, z} h p = (Matrix.of fun i j => p i (![a, b, c] j)).det := by
    rw [frameDet, ← orderEmbOfFin_unique h (f := ![a, b, c])
      (fun i => hs ▸ by fin_cases i <;> simp) (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> assumption)]
  rw [shuffleSign_insert_left (by simpa using hxy), h₁, h₁, h₁]
  rcases hxy.lt_or_gt with h₂ | h₂ <;> rcases hxz.lt_or_gt with h₃ | h₃ <;>
    rcases hyz.lt_or_gt with h₄ | h₄
  · simp [key h₂ h₄ rfl, h₂.not_gt, h₃.not_gt, h₄.not_gt]
  · simp [key h₃ h₄ (by ext; simp; tauto), h₂.not_gt, h₃.not_gt, h₄, Matrix.det_fin_three]
    ring
  · omega
  · simp [key h₃ h₂ (by ext; simp; tauto), h₂.not_gt, h₃, h₄, Matrix.det_fin_three]
    ring
  · simp [key h₂ h₃ (by ext; simp; tauto), h₂, h₃.not_gt, h₄.not_gt, Matrix.det_fin_three]
    ring
  · omega
  · simp [key h₄ h₃ (by ext; simp; tauto), h₂, h₃, h₄.not_gt, Matrix.det_fin_three]
    ring
  · simp [key h₄ h₂ (by ext; simp; tauto), h₂, h₃, h₄, Matrix.det_fin_three]
    ring

end DefectTQFT.StratifiedComplex
