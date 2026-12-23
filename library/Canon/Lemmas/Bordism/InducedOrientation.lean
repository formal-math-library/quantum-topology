import Canon.Lemmas.Bordism.Inward

/-!
# The orientation induced on a face

Let a manifold `M` be mapped to the boundary of `W`.  One basis of a tangent space of `W`, made of a
vector off `M` and the images of a positive basis of `M`, tells whether the orientation of `M` is
the one induced by that of `W`.

## Main results

* `Bordism.orientation_eq_iff_of_succ`: how such bases compare.
* `Bordism.inducesAt_of_basis`: the criterion.
-/

open Module
open scoped Manifold

noncomputable section

namespace Bordism

section Linear

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] {n m : ℕ}

/-- The determinant of two bases, each made of a vector and the image of a basis of another
space. -/
theorem det_eq_mul_of_succ (h : n + 1 = m) {b b' : Basis (Fin n) ℝ U} {c c' : Basis (Fin m) ℝ V}
    {T : U →ₗ[ℝ] V} (hc : ∀ i : Fin n, c (Fin.cast h i.succ) = T (b i))
    (hc' : ∀ i : Fin n, c' (Fin.cast h i.succ) = T (b' i)) :
    c.det c' = c.repr (c' (Fin.cast h 0)) (Fin.cast h 0) * b.det b' := by
  subst h
  simp only [Fin.cast_eq_self] at hc hc' ⊢
  have hT : ∀ u, c.repr (T u) = (b.repr u).mapDomain Fin.succ := fun u => by
    refine DFunLike.congr_fun (b.ext (f₁ := c.repr.toLinearMap.comp T)
      (f₂ := (Finsupp.lmapDomain ℝ ℝ Fin.succ).comp b.repr.toLinearMap) fun i => ?_) u
    simp [← hc]
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => ?_]
  · have h1 : (c.toMatrix c').submatrix Fin.succ (Fin.succAbove 0) = b.toMatrix b' := by
      ext i j
      simp [Basis.toMatrix_apply, hc', hT, Finsupp.mapDomain_apply (Fin.succ_injective n)]
    rw [h1]
    simp [Basis.toMatrix_apply]
  · have h1 := Finsupp.mapDomain_of_notMem_range (b.repr (b' i)) (0 : Fin (n + 1))
      fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
    simp [Basis.toMatrix_apply, hc', hT, h1]

/-- Two bases, each made of a vector and the image of a basis of another space, compare as those
bases do if the two vectors lie on one side of the image, and in the opposite way otherwise. -/
theorem orientation_eq_iff_of_succ (h : n + 1 = m) {b b' : Basis (Fin n) ℝ U}
    {c c' : Basis (Fin m) ℝ V} {T : U →ₗ[ℝ] V} (hc : ∀ i : Fin n, c (Fin.cast h i.succ) = T (b i))
    (hc' : ∀ i : Fin n, c' (Fin.cast h i.succ) = T (b' i)) {φ : V →ₗ[ℝ] ℝ} (hφ : ∀ u, φ (T u) = 0)
    (h0 : φ (c (Fin.cast h 0)) ≠ 0) (h0' : φ (c' (Fin.cast h 0)) ≠ 0) :
    c.orientation = c'.orientation ↔
      (0 < φ (c (Fin.cast h 0)) * φ (c' (Fin.cast h 0)) ↔ b.orientation = b'.orientation) := by
  have h1 : φ (c' (Fin.cast h 0)) =
      c.repr (c' (Fin.cast h 0)) (Fin.cast h 0) * φ (c (Fin.cast h 0)) := by
    subst h
    conv_lhs => rw [← c.sum_repr (c' _), map_sum, Fin.sum_univ_succ]
    simp_all
  have hd := (b.isUnit_det b').ne_zero
  have ha := left_ne_zero_of_mul (h1 ▸ h0')
  rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos,
    det_eq_mul_of_succ h hc hc', h1, mul_left_comm, mul_pos_iff_of_pos_right (mul_self_pos.2 h0),
    mul_pos_iff]
  rcases ha.lt_or_gt with ha | ha <;> rcases hd.lt_or_gt with hd | hd <;>
    simp [ha, hd, ha.not_gt, hd.not_gt]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H' W] [IsManifold J 1 W] {o : Manifold.Orientation I M} {k : M → W}
  {oW : Manifold.Orientation J W} {x : M} {f : W → ℝ}

/-- Let a function on `W` have its least value at the points of `M`, and let a positive basis of a
tangent space of `W` be made of a vector and the images of a positive basis of `M`.  If the function
decreases along the vector the orientation of `M` is the induced one, and if it increases the
opposite one is. -/
theorem inducesAt_of_basis (h : finrank ℝ E + 1 = finrank ℝ E')
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (k x)) (hmin : ∀ w, f (k x) ≤ f w)
    (hk : ∀ v, @id ℝ (mfderiv J 𝓘(ℝ, ℝ) f (k x) (mfderiv I J k x v)) = 0)
    {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)}
    {c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (k x))} (hb : b.orientation = o.toFun x)
    (hc : c.orientation = oW.toFun (k x))
    (hbc : ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J k x (b i)) :
    (@id ℝ (mfderiv J 𝓘(ℝ, ℝ) f (k x) (c (Fin.cast h 0))) < 0 → InducesAt o k oW x) ∧
      (0 < @id ℝ (mfderiv J 𝓘(ℝ, ℝ) f (k x) (c (Fin.cast h 0))) → InducesAt (-o) k oW x) := by
  let φ : TangentSpace J (k x) →ₗ[ℝ] ℝ := (mfderiv J 𝓘(ℝ, ℝ) f (k x)).toLinearMap
  have hout : φ (c (Fin.cast h 0)) ≠ 0 → ∀ v, Manifold.IsOutwardPointing J (k x) v → φ v < 0 :=
    fun h0 v hv => hv.mfderiv_neg_of_corners hf hmin fun h1 => h0 (DFunLike.congr_fun h1 _)
  refine ⟨fun h0 => ⟨h, fun b' c' hc'0 hc' => ?_⟩, fun (h0 : 0 < φ _) =>
    ⟨h, fun b' c' hc'0 hc' => ?_⟩⟩
  · have h1 := hout (ne_of_lt h0) _ hc'0
    rw [← hb, ← hc, eq_comm, eq_comm (a := c'.orientation), orientation_eq_iff_of_succ h
      (T := (mfderiv I J k x).toLinearMap) hbc hc' (φ := φ) hk (ne_of_lt h0) h1.ne]
    exact (iff_true_left (mul_pos_of_neg_of_neg h0 h1)).symm
  · have h1 := hout (ne_of_gt h0) _ hc'0
    rw [← hc, eq_comm (a := c'.orientation), orientation_eq_iff_of_succ h
      (T := (mfderiv I J k x).toLinearMap) hbc hc' (φ := φ) hk (ne_of_gt h0) h1.ne,
      iff_false_left (mul_neg_of_pos_of_neg h0 h1).not_gt, ← ne_eq, ne_comm,
      b.orientation_ne_iff_eq_neg, hb]
    rfl

end Bordism
