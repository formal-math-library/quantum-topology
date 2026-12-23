/-
Decorated simplices with given potentials at their vertices.
-/
import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.ExtendedBloch.Decorated.Scale
import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration

/-!
# Decorated simplices with given potentials

Let `F` be a flattening of the shape of four points at infinity. Any numbers `c a` at the vertices
and a sign determine vectors over the four points and a decoration of them with the flattening `F`.
If the potentials of two tetrahedra differ along a common side by numbers at its corners, the faces
of the two decorated simplices differ by the multiplication of the vectors by their exponentials.

## Main definitions and results

* `StrongFlattening.HasPotentials`.
* `StrongFlattening.exists_hasPotentials`.
* `StrongFlattening.HasPotentials.face_eq_scale`.
-/

noncomputable section

open Complex CrossRatioCocycle DecoratedSimplex FlattenedBloch RogersSheets
open scoped MatrixGroups

namespace StrongFlattening

/-- The decorated simplex `σ` has the flattening `F`, and the numbers `c` at its vertices are its
potentials with the sign `s`: in each side the corner ratios and the numbers of the edges are given
by the pair logarithms at the corners plus these numbers. -/
structure HasPotentials (F : Flattening) (c : Fin 4 → ℂ) (s : ℂ) (σ : Simplex 4) : Prop where
  /-- The shape is that of the flattening. -/
  shape : σ.shape = F.z.1
  /-- So is the first integer. -/
  flatP : σ.flatP = F.p
  /-- So is the second integer. -/
  flatQ : σ.flatQ = F.q
  /-- The numbers of the edges. -/
  len : ∀ i a b, a ≠ b → a ≠ i → b ≠ i →
    σ.len a b = -((sideLog F a i + c a) + (sideLog F b i + c b)) / 2
  /-- The corner ratios. -/
  corner : ∀ i a, a ≠ i →
    exp (sideLog F a i + c a) * (cornerRatio (repDet σ.vertex) i a * (s * sideSign F.p F.q i)) = 1

/-- **Every choice of potentials is that of a decorated simplex** over the same points. -/
theorem exists_hasPotentials {F : Flattening} {v : Fin 4 → SignedVec}
    (hv : ∀ a b, a ≠ b → areaSq (v a) (v b) ≠ 0)
    (hz : F.z.1 = ratio (v 0).rep (v 1).rep (v 2).rep (v 3).rep) (c : Fin 4 → ℂ) {s : ℂ}
    (hs : s * s = 1) :
    ∃ σ : Simplex 4, (∀ a, ∃ r, σ.vertex a = (v a).scale r) ∧ HasPotentials F c s σ := by
  set τ : Simplex 4 := .ofVertices v hv
  have hτ : τ.shape = F.z.1 := hz.symm
  have hd : ∀ a b, a ≠ b → repDet v a b ≠ 0 := fun a b h h0 =>
    hv a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  have h₀ := (exp_flat τ.shape_ne_zero τ.shape_ne_one F.p F.q).1
  have h₁ := (exp_flat τ.shape_ne_zero τ.shape_ne_one F.p F.q).2
  rw [(shape_eq_repDet τ).2, hτ] at h₁
  nth_rewrite 2 [(shape_eq_repDet τ).1] at h₀
  rw [hτ] at h₀
  set K : Fin 4 → ℂ := fun a =>
    exp (c a) * starProd (repDet v) a * s * vertexSign F.p F.q a / pairProd (repDet v) 0
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hK0 : ∀ a, K a ≠ 0 := fun a => div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (exp_ne_zero _) (starProd_ne_zero hd a)) hs0) (vertexSign_ne_zero _ _ a))
    (pairProd_ne_zero hd 0)
  set v' : Fin 4 → SignedVec := fun a => (v a).scale (-log (K a) / 2)
  have hv' : ∀ a b, a ≠ b → areaSq (v' a) (v' b) ≠ 0 := fun a b h => by
    rw [areaSq_scale]
    exact mul_ne_zero (exp_ne_zero _) (hv a b h)
  have hd' : ∀ a b, a ≠ b → repDet v' a b ≠ 0 := fun a b h h0 =>
    hv' a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  choose r hr hrv using fun a => SignedVec.rep_mk (exp (-log (K a) / 2) • (v a).rep)
    (smul_ne_zero (exp_ne_zero _) (v a).rep_ne_zero)
  have hc : ∀ i a, a ≠ i → exp (sideLog F a i + c a) *
      (cornerRatio (repDet v') i a * (s * sideSign F.p F.q i)) = 1 := fun i a h => by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    rw [cornerRatio_of_rep_eq hv hv' (i := i) (i' := i) 1 (r := fun k =>
      r (i.succAbove k) * exp (-log (K (i.succAbove k)) / 2)) fun k => by
        rw [act_one, mul_smul]
        exact hrv _]
    have e := exp_mul_cornerRatio hd h₀ h₁ (c (i.succAbove k)) s h
    have hr' : r (i.succAbove k) * r (i.succAbove k) = 1 := by
      rcases hr (i.succAbove k) with h | h <;> rw [h] <;> norm_num
    have hx : exp (-log (K (i.succAbove k)) / 2) * exp (-log (K (i.succAbove k)) / 2) =
        (K (i.succAbove k))⁻¹ := by
      rw [← exp_add, add_halves, exp_neg, exp_log (hK0 _)]
    rw [show ∀ x y : ℂ, r (i.succAbove k) * x * (r (i.succAbove k) * x) * y =
      r (i.succAbove k) * r (i.succAbove k) * (x * x) * y from fun x y => by ring, hr', hx, one_mul]
    have e' := mul_inv_cancel₀ (hK0 (i.succAbove k))
    linear_combination (K (i.succAbove k))⁻¹ * e + e'
  obtain ⟨l, hls, hl0, hlexp, hlw₀, hlw₁, hl⟩ :=
    exists_len hd' (repDet_comm v') hs hc
  let σ : Simplex 4 :=
    { vertex := v'
      len := l
      len_comm := hls
      len_self := hl0
      exp_len := fun a b h => (hlexp a b h).trans (repDet_sq v' a b) }
  have hσ : σ.shape = F.z.1 := hz ▸ σ.shape_eq_ratio (fun a => (v a).rep) fun a =>
    ⟨r a * exp (-log (K a) / 2), mul_ne_zero (by rcases hr a with h | h <;> rw [h] <;> norm_num)
      (exp_ne_zero _), (hrv a).trans (smul_smul _ _ _)⟩
  refine ⟨σ, fun a => ⟨_, rfl⟩, hσ, ?_, ?_, hl, hc⟩
  · refine Simplex.flatFst_injective F.z.1 ?_
    conv_lhs => rw [← hσ, Simplex.flatFst_flatP]
    exact hlw₀.symm
  · refine Simplex.flatSnd_injective F.z.1 ?_
    conv_lhs => rw [← hσ, Simplex.flatSnd_flatQ]
    exact hlw₁.symm

/-- Vectors over the same point are multiples. -/
theorem exists_rep_eq_smul {u v : SignedVec} (h : u.point = v.point) :
    ∃ r : ℂ, u.rep = r • v.rep := by
  obtain ⟨a, -, ha⟩ := exists_smul_coord u.rep_ne_zero
  obtain ⟨b, hb, hb'⟩ := exists_smul_coord v.rep_ne_zero
  refine ⟨a * b⁻¹, ?_⟩
  rw [ha, show pointOf u.rep = pointOf v.rep from h]
  nth_rewrite 2 [hb']
  rw [smul_smul, inv_mul_cancel_right₀ hb]

/-- **Faces with potentials.** If a matrix carries the points of a side of `σ` to those of a side of
`σ'` and the potentials differ by `2 * u`, the vectors are multiplied by the exponentials of `u`. -/
theorem HasPotentials.face_eq_scale {F F' : Flattening} {c c' : Fin 4 → ℂ} {s s' : ℂ}
    {σ σ' : Simplex 4} (h : HasPotentials F c s σ) (h' : HasPotentials F' c' s' σ') {i i' : Fin 4}
    (A : SL(2, ℂ))
    (hA : ∀ k : Fin 3, (A • σ.vertex (i.succAbove k)).point = (σ'.vertex (i'.succAbove k)).point)
    {u : Fin 3 → ℂ} (hu : ∀ k, sideLog F (i.succAbove k) i + c (i.succAbove k) =
      sideLog F' (i'.succAbove k) i' + c' (i'.succAbove k) + 2 * u k)
    (hs : s * sideSign F.p F.q i = s' * sideSign F'.p F'.q i') :
    σ'.face i' = (A • σ.face i).scale u := by
  have hne : ∀ (σ : Simplex 4) a b, a ≠ b → areaSq (σ.vertex a) (σ.vertex b) ≠ 0 :=
    fun σ a b h => by
      rw [← σ.exp_len a b h]
      exact exp_ne_zero _
  choose r hr using fun k => exists_rep_eq_smul (hA k).symm
  choose t ht htv using fun k => SignedVec.rep_mk (act A (σ.vertex (i.succAbove k)).rep)
    (act_ne_zero A (σ.vertex (i.succAbove k)).rep_ne_zero)
  have hr' : ∀ k, (σ'.vertex (i'.succAbove k)).rep =
      (r k * t k) • act A (σ.vertex (i.succAbove k)).rep := fun k => by
    rw [hr k, mul_smul, ← htv k, ← smul_mk A _ (σ.vertex (i.succAbove k)).rep_ne_zero,
      SignedVec.mk_rep]
  have hx : ∀ k, (r k * t k) * (r k * t k) = exp (u k) * exp (u k) := fun k => by
    have e := h.corner i _ (Fin.succAbove_ne i k)
    have e' := h'.corner i' _ (Fin.succAbove_ne i' k)
    rw [cornerRatio_of_rep_eq (hne σ) (hne σ') A hr' k, ← hs] at e'
    rw [hu k, exp_add _ (2 * u k), two_mul, exp_add (u k)] at e
    have h0 := right_ne_zero_of_mul_eq_one e
    refine mul_left_cancel₀ (exp_ne_zero (sideLog F' (i'.succAbove k) i' + c' (i'.succAbove k)))
      (mul_right_cancel₀ h0 ?_)
    linear_combination e' - e
  refine Simplex.ext (funext fun k => ?_) fun k k' hk => ?_
  · rw [Simplex.scale_vertex, Simplex.smul_vertex, Simplex.face_vertex, Simplex.face_vertex,
      ← (σ'.vertex _).mk_rep, ← (σ.vertex (i.succAbove k)).mk_rep, smul_mk, SignedVec.scale_mk,
      SignedVec.mk_eq_mk, hr' k]
    rcases mul_self_eq_mul_self_iff.1 (hx k) with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr (neg_smul _ _)
  · have hk' : i.succAbove k ≠ i.succAbove k' := Fin.succAbove_right_injective.ne hk
    have hk'' : i'.succAbove k ≠ i'.succAbove k' := Fin.succAbove_right_injective.ne hk
    rw [Simplex.scale_len _ _ hk, Simplex.smul_len, Simplex.face_len, Simplex.face_len,
      h.len i _ _ hk' (Fin.succAbove_ne i k) (Fin.succAbove_ne i k'),
      h'.len i' _ _ hk'' (Fin.succAbove_ne i' k) (Fin.succAbove_ne i' k'), hu k, hu k']
    ring

end StrongFlattening

end
