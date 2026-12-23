/-
Piecewise linear charts of decorated complexes in space.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Decorated complexes drawn in space

A drawing in `ι → ℝ` is given by a set of points, a label at each point and a signed volume of
tuples of points inside a stratum, the orientation test. A chart of a complex in a
drawing is a piecewise linear homeomorphism that keeps labels and orientations. Complexes with
charts in the same drawing are isomorphic over it, and a piecewise affine homeomorphism of space
carries charts along.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.SpaceChart`.
* `DefectTQFT.StratifiedComplex.SpaceChart.exists_iso`: isomorphism over the drawing.
* `DefectTQFT.StratifiedComplex.SpaceChart.exists_push`: transport along a homeomorphism.
* `DefectTQFT.Prebordism.isoRelEnds_of_charts`.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

/-- A test of orientations is multiplied by the determinant when a tuple whose open hull lies in
one stratum is replaced by means of itself with positive weights. -/
def IsVolume {ι α : Type*} (X : Set (ι → ℝ)) (lab : (ι → ℝ) → Option α)
    (vol : ∀ k, (Fin k → ι → ℝ) → ℝ) : Prop :=
  ∀ (x : α) (k : ℕ) (q : Fin k → ι → ℝ) (W : Matrix (Fin k) (Fin k) ℝ),
    (∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ lab (∑ a, w a • q a) = some x) →
    (∀ i, ∑ j, W i j = 1) → (∀ i j, 0 < W i j) →
    vol k (fun i => ∑ j, W i j • q j) = W.det * vol k q

/-- Weighted means of means have the composite weights. -/
theorem sum_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} (w : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (p : Fin k → V) :
    ∑ i, w i • ∑ l, W i l • p l = ∑ l, (∑ i, w i • W i) l • p l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- A mean of weights that are positive in a slot is positive in this slot. -/
theorem weights_pos {k : ℕ} {w : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k)) {W : Fin k → Fin k → ℝ}
    {a : Fin k} (h : ∀ i, 0 < W i a) : 0 < (∑ i, w i • W i) a := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hn i
    linarith [hw.2]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw.1 j) (h j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (h i)⟩

/-- The determinant of weights with row sums one is that of their change of differences from the
first row. -/
theorem det_eq_det_differences {k : ℕ} (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hW : ∀ i, ∑ j, W i j = 1) :
    W.det = (Matrix.of fun i j : Fin k => W i.succ j.succ - W 0 j.succ).det := by
  have h1 : W.det = (W.updateCol 0 fun i => ∑ j, (1 : Fin (k + 1) → ℝ) j • W i j).det := by
    rw [Matrix.det_updateCol_sum]; simp
  simp only [Pi.one_apply, one_smul, hW] at h1
  set A := W.updateCol 0 fun _ => (1 : ℝ)
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i j => if i = 0 then A 0 j else A i j - A 0 j
  have h2 : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0
        (by simp)
      fun i j => ?_
    by_cases hi : i = 0 <;> simp [B, hi]
  rw [h1, h2, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero fun i _ => by simp [B, A, Fin.succ_ne_zero], add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, B, A, if_true, Matrix.updateCol_self,
      Fin.succAbove_zero]
  congr 1

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*}

/-- The map `f` into space is affine on the convex hull of the points `p`. -/
def IsAffineOnHullInto {P : StratifiedComplex L c} (f : P.Space → ι → ℝ) {k : ℕ}
    (p : Fin k → P.Space) : Prop :=
  ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x : P.Space,
    x.1 = ∑ a, w a • (p a).1 ∧ f x = ∑ a, w a • f (p a)

/-- A chart of a complex in the drawing with points `X`, labels `lab` and orientation tests
`vol`. -/
structure SpaceChart (P : StratifiedComplex L c) (X : Set (ι → ℝ))
    (lab : (ι → ℝ) → Option (Σ i, L i)) (vol : ∀ k, (Fin k → ι → ℝ) → ℝ) where
  /-- The homeomorphism onto the points of the drawing. -/
  toHomeomorph : P.Space ≃ₜ X
  isPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (fun y => (toHomeomorph y).1) x
  isPL_symm : ∀ y, PL.IsAffineSelectionAt Subtype.val (fun z => (toHomeomorph.symm z).1) y
  labelAt_eq : ∀ x, P.labelAt x = lab (toHomeomorph x).1
  pos : ∀ (s : Finset ℕ) (σ : Σ i, L i) (k : ℕ) (hs : s.card = k) (p : Fin k → P.Space),
    P.IsTop s → P.label s = some σ → (∀ a, P.support (p a).1 = s) →
    IsAffineOnHullInto (fun y => (toHomeomorph y).1) p →
    frameDet s hs (fun a => (p a).1) ≠ 0 →
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      vol k fun a => (toHomeomorph (p a)).1

/-- The determinant of weighted means of points. -/
theorem frameDet_sum_smul {k : ℕ} (s : Finset ℕ) (hs : s.card = k) (p : Fin k → ℕ → ℝ)
    (W : Fin k → Fin k → ℝ) :
    frameDet s hs (fun i => ∑ l, W i l • p l) = (Matrix.of W).det * frameDet s hs p := by
  simp only [frameDet, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Finset.sum_apply]

/-- A mean with positive weights of a non-degenerate tuple of a simplex lies inside the simplex. -/
theorem support_eq_of_pos {P : StratifiedComplex L c} {s : Finset ℕ} {k : ℕ} {hs : s.card = k}
    {p : Fin k → P.Space} (hps : ∀ a, P.support (p a).1 ⊆ s)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) {x : P.Space} {w : Fin k → ℝ}
    (hw : ∀ a, 0 < w a) (hx : x.1 = ∑ a, w a • (p a).1) : P.support x.1 = s := by
  ext v
  rw [← ne_zero_iff_mem_support, hx, Finset.sum_apply]
  refine ⟨fun hv => ?_, fun hv hsum => ?_⟩
  · by_contra hvs
    exact hv (Finset.sum_eq_zero fun l _ => by
      simp [eq_zero_of_support_subset (p l) (hps l) hvs])
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_frameDet_ne_zero h0 hv
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (hw l).le ((p l).2.1 _))).1 hsum i (Finset.mem_univ i)
    exact hi ((mul_eq_zero.1 this).resolve_left (hw i).ne')

/-- A piecewise linear map on the hull of a tuple is affine on the hull of a smaller one with
positive weights. -/
theorem exists_subtuple [Fintype ι] {P : StratifiedComplex L c} {f : P.Space → ι → ℝ}
    (hf : ∀ x, PL.IsAffineSelectionAt Subtype.val f x) (hfc : Continuous f) {k : ℕ}
    (hk : 0 < k) (p : Fin k → P.Space) (φ : ∀ w ∈ stdSimplex ℝ (Fin k), P.Space)
    (hφ : ∀ w hw, (φ w hw).1 = ∑ a, w a • (p a).1) :
    ∃ r : Fin k → stdSimplex ℝ (Fin k),
      (Matrix.of fun i j => (r i).1 j).det ≠ 0 ∧ (∀ i a, 0 < (r i).1 a) ∧
      IsAffineOnHullInto f (fun i => φ _ (r i).2) := by
  let ψ : stdSimplex ℝ (Fin k) → P.Space := fun w => φ w.1 w.2
  let a : (Fin k → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => (p i).1
  have ha : ∀ w : stdSimplex ℝ (Fin k), (ψ w).1 = a w.1 := fun w => by
    rw [Fintype.linearCombination_apply]
    exact hφ _ w.2
  have hψ : Continuous ψ := continuous_induced_rng.2 (continuous_pi fun v =>
    ((((LinearMap.proj v).comp a).continuous_of_finiteDimensional.comp
      continuous_subtype_val).congr fun w => (congrFun (ha w) v).symm))
  obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece hk (fun w => f (ψ w)) Finset.univ
    (fun _ v hv => absurd (Finset.mem_univ v) hv) (hfc.comp hψ) fun w =>
      (hf _).comp (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (Eventually.of_forall ha)) hψ.continuousAt
  refine ⟨r, hdet, fun i => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx, hx1, -, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
    obtain rfl : x = r i := Subtype.ext (by
      rw [hx1, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp)
    exact hx
  · obtain ⟨x, -, hx1, hx2, -⟩ := hr w hw
    refine ⟨ψ x, ?_, hx2⟩
    rw [ha, hx1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← ha]

namespace SpaceChart

variable [Fintype ι] {X X' : Set (ι → ℝ)} {lab lab' : (ι → ℝ) → Option (Σ i, L i)}
  {vol vol' : ∀ k, (Fin k → ι → ℝ) → ℝ} {P Q : StratifiedComplex L c}

omit [Fintype ι] in
/-- A chart is continuous into space. -/
theorem continuous_val (C : SpaceChart P X lab vol) :
    Continuous fun y => (C.toHomeomorph y).1 :=
  continuous_subtype_val.comp C.toHomeomorph.continuous

/-- Two complexes with charts in one drawing are isomorphic over it. -/
theorem exists_iso (C : SpaceChart P X lab vol) (C' : SpaceChart Q X lab vol) :
    ∃ e : Iso P Q, ∀ x, (C'.toHomeomorph (e.toHomeomorph x)).1 = (C.toHomeomorph x).1 := by
  let e := C.toHomeomorph.trans C'.toHomeomorph.symm
  have over : ∀ x, C'.toHomeomorph (e x) = C.toHomeomorph x :=
    fun x => C'.toHomeomorph.apply_symm_apply _
  refine ⟨{ toHomeomorph := e
            isPL := fun x =>
              (C'.isPL_symm _).comp (C.isPL x) C.toHomeomorph.continuous.continuousAt
            isPL_symm := fun y =>
              (C.isPL_symm _).comp (C'.isPL y) C'.toHomeomorph.continuous.continuousAt
            labelAt_eq := fun x => by rw [C'.labelAt_eq, over, C.labelAt_eq]
            orientation_eq := ?_ }, fun x => congrArg Subtype.val (over x)⟩
  intro s t k hs ht p hsT htT hps hpt hp h0 h0'
  obtain ⟨σ, hσ, hσc⟩ := id hsT
  have hk : 0 < k :=
    hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl)))
  choose φ hφ hφg using hp
  obtain ⟨r, hD, hr0, hra⟩ := exists_subtuple C.isPL C.continuous_val hk p φ hφ
  set q : Fin k → P.Space := fun i => φ _ (r i).2
  have hgw : ∀ i, (e (q i)).1 = ∑ l, (r i).1 l • (e (p l)).1 := fun i => hφg _ (r i).2
  have hqs : ∀ i, P.support (q i).1 = s :=
    fun i => support_eq_of_pos hps h0 (hr0 i) (hφ _ (r i).2)
  have hqt : ∀ i, Q.support (e (q i)).1 = t :=
    fun i => support_eq_of_pos hpt h0' (hr0 i) (hgw i)
  have hσt : Q.label t = some σ := by
    have h1 := C'.labelAt_eq (e (q ⟨0, hk⟩))
    rw [over, ← C.labelAt_eq] at h1
    simp only [labelAt, hqt, hqs, hσ] at h1
    exact h1
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [q, hφ]
    exact frameDet_sum_smul s hs _ _
  have hdg : frameDet t ht (fun i => (e (q i)).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet t ht (fun i => (e (p i)).1) := by
    simp only [hgw]
    exact frameDet_sum_smul t ht _ _
  have hQaff : IsAffineOnHullInto (fun y => (C'.toHomeomorph y).1) fun i => e (q i) := by
    intro w hw
    obtain ⟨x, hx1, hx2⟩ := hra w hw
    refine ⟨e x, ?_, by simpa only [over] using hx2⟩
    have hmem : (∑ i, w i • (r i).1) ∈ stdSimplex ℝ (Fin k) :=
      (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => (r i).2
    obtain rfl : x = φ _ hmem := Subtype.ext (by
      rw [hx1, hφ]
      simp only [q, hφ]
      exact sum_smul_sum w (fun i => (r i).1) fun l => (p l).1)
    rw [show (e (φ _ hmem)).1 = _ from hφg _ hmem]
    simp only [hgw]
    exact (sum_smul_sum w (fun i => (r i).1) fun l => (e (p l)).1).symm
  have h1 := C.pos s σ k hs q hsT hσ hqs hra (hdq ▸ mul_ne_zero hD h0)
  have h2 := C'.pos t σ k ht (fun i => e (q i)) htT hσt hqt hQaff (hdg ▸ mul_ne_zero hD h0')
  simp only [over, hdg] at h2
  rw [hdq] at h1
  refine pos_of_two_products hD rfl rfl (o' := vol k fun a => (C.toHomeomorph (q a)).1)
    (b := 1) ?_ ?_
  · simpa using h1
  · calc (0 : ℝ) < _ := h2
      _ = _ := by ring

/-- A piecewise affine homeomorphism of space that carries labels and, on tuples along which it is
affine, orientation tests of one drawing to those of another carries charts along. -/
theorem exists_push (C : SpaceChart P X lab vol) (T : (ι → ℝ) ≃ₜ (ι → ℝ))
    (hT : IsPiecewiseAffine T) (hT' : IsPiecewiseAffine T.symm) (hX : T '' X = X')
    (hlab : ∀ v ∈ X, lab' (T v) = lab v) (hvol : IsVolume X' lab' vol')
    (hpos : ∀ (σ : Σ i, L i) (k : ℕ) (q : Fin k → ι → ℝ), (∀ a, q a ∈ X ∧ lab (q a) = some σ) →
      (∀ w ∈ stdSimplex ℝ (Fin k), (∑ a, w a • q a) ∈ X ∧ lab (∑ a, w a • q a) = some σ ∧
        T (∑ a, w a • q a) = ∑ a, w a • T (q a)) →
      vol k q ≠ 0 → 0 < vol k q * vol' k (fun a => T (q a))) :
    ∃ C' : SpaceChart P X' lab' vol', ∀ x, (C'.toHomeomorph x).1 = T (C.toHomeomorph x).1 := by
  let τ : X ≃ₜ X' := (T.image X).trans (Homeomorph.setCongr hX)
  let f := C.toHomeomorph.trans τ
  have hf : ∀ x, (f x).1 = T (C.toHomeomorph x).1 := fun x => rfl
  have hτ : ∀ z : X', (τ.symm z).1 = T.symm z.1 := fun z => by
    have h : T (τ.symm z).1 = z.1 := congrArg Subtype.val (τ.apply_symm_apply z)
    rw [← h, T.symm_apply_apply]
  refine ⟨{ toHomeomorph := f
            isPL := fun x =>
              (hT.isAffineSelectionAt _).comp (C.isPL x) C.continuous_val.continuousAt
            isPL_symm := fun y =>
              (C.isPL_symm (τ.symm y)).comp
                (((hT'.isAffineSelectionAt y.1).comp (f' := Subtype.val)
                  (PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
                    (Eventually.of_forall fun _ => rfl))
                  continuous_subtype_val.continuousAt).congr_of_eventuallyEq
                  (Eventually.of_forall hτ))
                τ.symm.continuous.continuousAt
            labelAt_eq := fun x => by rw [C.labelAt_eq, hf, hlab _ (C.toHomeomorph x).2]
            pos := ?_ }, hf⟩
  intro s σ k hs p hsT hσ hps hp h0
  have hk : 0 < k :=
    hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl)))
  choose φ hφ hφg using hp
  obtain ⟨r, hD, hr0, hra⟩ := exists_subtuple C.isPL C.continuous_val hk p φ hφ
  set q : Fin k → P.Space := fun i => φ _ (r i).2
  have hqs : ∀ i, P.support (q i).1 = s :=
    fun i => support_eq_of_pos (fun a => (hps a).le) h0 (hr0 i) (hφ _ (r i).2)
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [q, hφ]
    exact frameDet_sum_smul s hs _ _
  have hTq : (fun i => T (C.toHomeomorph (q i)).1) =
      fun i => ∑ l, (r i).1 l • T (C.toHomeomorph (p l)).1 := funext fun i => hφg _ (r i).2
  have hvq := hvol σ k (fun l => T (C.toHomeomorph (p l)).1) (Matrix.of fun i j => (r i).1 j)
    (fun w hw hw0 => by
      have hs' : P.support (φ w hw).1 = s :=
        support_eq_of_pos (fun a => (hps a).le) h0 hw0 (hφ w hw)
      rw [show ∑ a, w a • T (C.toHomeomorph (p a)).1 = (f (φ w hw)).1 from (hφg w hw).symm]
      refine ⟨(f (φ w hw)).2, ?_⟩
      rw [hf, hlab _ (C.toHomeomorph _).2, ← C.labelAt_eq, labelAt, hs', hσ])
    (fun i => (r i).2.2) hr0
  simp only [Matrix.of_apply, ← hTq] at hvq
  have h1 := C.pos s σ k hs q hsT hσ hqs hra (hdq ▸ mul_ne_zero hD h0)
  have h2 := hpos σ k (fun i => (C.toHomeomorph (q i)).1)
    (fun i => ⟨(C.toHomeomorph (q i)).2, by rw [← C.labelAt_eq, labelAt, hqs, hσ]⟩)
    (fun w hw => by
      obtain ⟨x, hx1, hx2⟩ := hra w hw
      have hmem : (∑ i, w i • (r i).1) ∈ stdSimplex ℝ (Fin k) :=
        (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => (r i).2
      obtain rfl : x = φ _ hmem := Subtype.ext (by
        rw [hx1, hφ]
        simp only [q, hφ]
        exact sum_smul_sum w (fun i => (r i).1) fun l => (p l).1)
      refine ⟨hx2 ▸ (C.toHomeomorph _).2, ?_, ?_⟩
      · rw [← hx2, ← C.labelAt_eq, labelAt,
          support_eq_of_pos (fun a => (hps a).le) h0
            (fun a => weights_pos hw (fun i => hr0 i a)) (hφ _ hmem), hσ]
      rw [← hx2]
      refine (hφg _ hmem).trans ?_
      simp only [congrFun hTq]
      exact (sum_smul_sum w (fun i => (r i).1) fun l => T (C.toHomeomorph (p l)).1).symm)
    fun h => by rw [h, mul_zero] at h1; exact h1.false
  simp only [hf]
  rw [hdq] at h1
  rw [hvq] at h2
  have h12 := mul_pos h1 h2
  refine pos_of_mul_pos_right (a := ((Matrix.of fun i j => (r i).1 j).det *
    vol k fun a => (C.toHomeomorph (q a)).1) ^ 2) ?_ (sq_nonneg _)
  calc (0 : ℝ) < _ := h12
    _ = _ := by ring

end SpaceChart

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {ι : Type*} [Fintype ι]

/-- Bordisms with charts in one drawing that put the ends at the same points are isomorphic
relative to the ends. -/
theorem Prebordism.isoRelEnds_of_charts {X : Set (ι → ℝ)}
    {lab : (ι → ℝ) → Option (Σ i, D.Label i)}
    {vol : ∀ k, (Fin k → ι → ℝ) → ℝ} {W W' : Prebordism M N}
    (C : SpaceChart W.complex X lab vol) (C' : SpaceChart W'.complex X lab vol)
    (hin : ∀ s ∈ M.complex.faces, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      ∃ x y, x.1 = markPoint W.inMap s w ∧ y.1 = markPoint W'.inMap s w ∧
        (C.toHomeomorph x).1 = (C'.toHomeomorph y).1)
    (hout : ∀ s ∈ N.complex.faces, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      ∃ x y, x.1 = markPoint W.outMap s w ∧ y.1 = markPoint W'.outMap s w ∧
        (C.toHomeomorph x).1 = (C'.toHomeomorph y).1) :
    W.IsoRelEnds W' := by
  obtain ⟨e, he⟩ := C.exists_iso C'
  have key : ∀ x y, (C.toHomeomorph x).1 = (C'.toHomeomorph y).1 → e.toHomeomorph x = y :=
    fun x y h => C'.toHomeomorph.injective (Subtype.ext ((he x).trans h))
  refine ⟨e, fun s hs w h0 h1 => ?_, fun s hs w h0 h1 => ?_⟩
  · obtain ⟨x, y, hx, hy, h⟩ := hin s hs w h0 h1
    exact ⟨x, hx, by rw [key x y h, hy]⟩
  · obtain ⟨x, y, hx, hy, h⟩ := hout s hs w h0 h1
    exact ⟨x, hx, by rw [key x y h, hy]⟩

end DefectTQFT

end
