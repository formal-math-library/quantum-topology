/-
Piecewise linear homeomorphisms that keep labels and orientations are isomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation

/-!
# Piecewise linear homeomorphisms are isomorphisms

A piecewise linear homeomorphism of labelled complexes that keeps the labels and has the local
degrees that the signs of the top simplices ask for is an isomorphism: on frames where it is affine
the local degree is the sign of a determinant.

## Main result

* `DefectTQFT.StratifiedComplex.IsTopIso.exists_iso`
-/

open Set Topology Filter SignedModel Matrix

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

theorem simplexCoords_sum_smul {m : ℕ} {s : Finset ℕ} (hs : s.card = m + 1) {ι : Type*}
    [Fintype ι] (w : ι → ℝ) (q : ι → ℕ → ℝ) :
    simplexCoords hs (∑ a, w a • q a) = ∑ a, w a • simplexCoords hs (q a) := by
  funext i
  simp [simplexCoords]

/-- The differences of the coordinates of the points of a frame. -/
theorem frameDet_eq_det_simplexCoords {m : ℕ} {s : Finset ℕ} (hs : s.card = m + 1)
    (hsP : s ∈ P.faces) {p : Fin (m + 1) → P.Space} (hp : ∀ a, P.support (p a).1 ⊆ s) :
    frameDet s hs (fun a => (p a).1) = (Matrix.of fun a b : Fin m =>
      simplexCoords hs (p a.succ).1 b - simplexCoords hs (p 0).1 b).det := by
  refine det_eq_det_sub fun a => ?_
  rw [← sum_eq_one P (p a) (subset_vertexFinset hsP) (hp a)]
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
  rfl

/-- A map that keeps orientations at the points of a frame on which it is affine has there the
determinants that the signs ask for. -/
theorem IsAffineOnHull.frameDet_pos {g : P.Space → Q.Space} {m : ℕ} {s t : Finset ℕ}
    (hs : s.card = m + 1) (ht : t.card = m + 1) {p : Fin (m + 1) → P.Space} (hsT : P.IsTop s)
    (htT : Q.IsTop t) (hps : ∀ a, P.support (p a).1 ⊆ s) (hpt : ∀ a, Q.support (g (p a)).1 ⊆ t)
    (hp : IsAffineOnHull g p) (h0 : frameDet s hs (fun a => (p a).1) ≠ 0)
    (h0' : frameDet t ht (fun a => (g (p a)).1) ≠ 0)
    (hg : ∀ w ∈ stdSimplex ℝ (Fin (m + 1)), ∀ x : P.Space, x.1 = ∑ a, w a • (p a).1 →
      P.support x.1 = s → Q.support (g x).1 = t →
        ∃ f, HasLocalDegree (P.orient s * Q.orient t) f (simplexCoords hs x.1) ∧
          ∀ᶠ y in 𝓝 x, P.support y.1 = s →
            simplexCoords ht (g y).1 = f (simplexCoords hs y.1)) :
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1) := by
  have hN := frameDet_eq_det_simplexCoords hs hsT.mem_faces hps
  have hN' := frameDet_eq_det_simplexCoords ht htT.mem_faces hpt
  set q := fun a => simplexCoords hs (p a).1 with hq
  set q' := fun a => simplexCoords ht (g (p a)).1 with hq'
  set N : Matrix (Fin m) (Fin m) ℝ := .of fun a b => q a.succ b - q 0 b with hNdef
  set N' : Matrix (Fin m) (Fin m) ℝ := .of fun a b => q' a.succ b - q' 0 b with hN'def
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.2 (hN ▸ h0)
  -- weights of sum one
  have hz : ∀ z : Fin (m + 1) → ℝ, ∑ a, z a = 1 → ∀ d : Fin (m + 1) → Fin m → ℝ,
      ∑ a, z a • d a = d 0 + Fin.tail z ᵥ* Matrix.of fun a b => d a.succ b - d 0 b := by
    intro z hz d
    rw [Fin.sum_univ_succ] at hz
    funext b
    simp only [Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Fin.tail, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    linear_combination d 0 b * hz
  -- the weights of the point with given coordinates
  let w : (Fin m → ℝ) → Fin (m + 1) → ℝ := fun v =>
    Fin.cons (1 - ∑ i, ((v - q 0) ᵥ* N⁻¹) i) ((v - q 0) ᵥ* N⁻¹)
  have hw1 : ∀ v, ∑ a, w v a = 1 := fun v => by simp [w, Fin.sum_univ_succ]
  have hwq : ∀ v, ∑ a, w v a • q a = v := fun v => by
    rw [hz _ (hw1 v), Fin.tail_cons, vecMul_vecMul, N.nonsing_inv_mul hNu, vecMul_one,
      add_sub_cancel]
  have hwq' : ∀ v, ∑ a, w v a • q' a = (N⁻¹ * N')ᵀ *ᵥ v + (q' 0 - (N⁻¹ * N')ᵀ *ᵥ q 0) :=
    fun v => by
      rw [hz _ (hw1 v), Fin.tail_cons, vecMul_vecMul, ← mulVec_transpose, mulVec_sub]
      abel
  have hwc : Continuous w := continuous_pi (Fin.cases
    (by simp only [w, Fin.cons_zero]; fun_prop) fun i => by simp only [w, Fin.cons_succ]; fun_prop)
  -- the centre of the frame
  let e : Fin (m + 1) → ℝ := fun _ => ((m : ℝ) + 1)⁻¹
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he : e ∈ stdSimplex ℝ (Fin (m + 1)) := ⟨fun _ => (inv_pos.2 hm).le, by
    simp [e, mul_inv_cancel₀ hm.ne']⟩
  obtain ⟨x, hx, hgx⟩ := hp e he
  set v₀ := simplexCoords hs x.1 with hv₀
  have hwe : w v₀ = e := by
    have h1 : (v₀ - q 0) ᵥ* N⁻¹ = Fin.tail e := by
      rw [hv₀, hx, simplexCoords_sum_smul, hz e he.2, add_sub_cancel_left, vecMul_vecMul,
        N.mul_nonsing_inv hNu, vecMul_one]
    have h2 := he.2
    rw [Fin.sum_univ_succ] at h2
    refine funext (Fin.cases ?_ fun i => congrFun h1 i)
    simp only [w, Fin.cons_zero, h1]
    exact (eq_sub_of_add_eq h2).symm
  have hpos : ∀ᶠ v in 𝓝 v₀, ∀ a, 0 < w v a := eventually_all.2 fun a =>
    ((continuous_apply a).comp hwc).continuousAt.eventually (lt_mem_nhds (by
      show 0 < w v₀ a
      rw [hwe]
      exact inv_pos.2 hm))
  -- points with positive weights lie inside the top simplices
  have hsupp : ∀ {K : StratifiedComplex L c} {r : Finset ℕ} {hr : r.card = m + 1}
      {y : Fin (m + 1) → K.Space}, (∀ a, K.support (y a).1 ⊆ r) →
      frameDet r hr (fun a => (y a).1) ≠ 0 → ∀ z : Fin (m + 1) → ℝ, (∀ a, 0 < z a) →
        K.support (∑ a, z a • (y a).1) = r := fun {K r hr y} hy hy0 z hz => by
    rw [support_sum_smul (fun a _ => hz a) fun a _ => (y a).2]
    refine subset_antisymm (Finset.biUnion_subset.2 fun a _ => hy a) fun l hl => ?_
    obtain ⟨a, ha⟩ := exists_ne_zero_of_frameDet_ne_zero hy0 hl
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, (ne_zero_iff_mem_support _ _).1 ha⟩
  obtain ⟨f, hf, hfy⟩ := hg e he x hx (hx ▸ hsupp hps h0 e fun _ => inv_pos.2 hm)
    (hgx ▸ hsupp hpt h0' e fun _ => inv_pos.2 hm)
  obtain ⟨U, hU, hUy⟩ := mem_nhds_subtype _ _ _ |>.1 hfy
  have hcont : Tendsto (fun v => ∑ a, w v a • (p a).1) (𝓝 v₀) (𝓝 x.1) := by
    rw [hx, ← hwe]
    exact (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp hwc).smul continuous_const).continuousAt
  have key : f =ᶠ[𝓝 v₀] fun v => (N⁻¹ * N')ᵀ *ᵥ v + (q' 0 - (N⁻¹ * N')ᵀ *ᵥ q 0) := by
    filter_upwards [hpos, hcont.eventually hU] with v hv hvU
    obtain ⟨y, hy, hgy⟩ := hp (w v) ⟨fun a => (hv a).le, hw1 v⟩
    have h1 := hUy (a := y) (by rw [mem_preimage, hy]; exact hvU) (hy ▸ hsupp hps h0 _ hv)
    rwa [hy, hgy, simplexCoords_sum_smul, simplexCoords_sum_smul, hwq v, hwq' v, eq_comm] at h1
  have hdet : (N⁻¹ * N')ᵀ.det = N'.det / N.det := by
    rw [det_transpose, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]
  have hd0 : (N⁻¹ * N')ᵀ.det ≠ 0 := hdet ▸ div_ne_zero (hN' ▸ h0') (hN ▸ h0)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < sign σ * (N⁻¹ * N')ᵀ.det := by
    rcases hd0.lt_or_gt with h | h
    · exact ⟨-1, by simpa [sign] using h⟩
    · exact ⟨1, by simpa [sign] using h⟩
  obtain rfl : σ = P.orient s * Q.orient t :=
    (hasLocalDegree_affine hσ _ v₀).unique (hf.congr key)
  have h1 : N.det ≠ 0 := hN ▸ h0
  refine (mul_pos hσ (mul_self_pos.2 h1)).trans_eq ?_
  rw [hN, hN', hdet, SignedModel.sign_mul, sign, sign]
  field_simp

/-- A homeomorphism that keeps orientations has on frames where it is affine the determinants that
the signs ask for. -/
theorem IsTopIso.frameDet_pos {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) {m : ℕ} {s t : Finset ℕ}
    (hs : s.card = m + 1) (ht : t.card = m + 1) {p : Fin (m + 1) → P.Space} (hsT : P.IsTop s)
    (htT : Q.IsTop t) (hps : ∀ a, P.support (p a).1 ⊆ s) (hpt : ∀ a, Q.support (g (p a)).1 ⊆ t)
    (hp : IsAffineOnHull g p) (h0 : frameDet s hs (fun a => (p a).1) ≠ 0)
    (h0' : frameDet t ht (fun a => (g (p a)).1) ≠ 0) :
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun a => (g (p a)).1) :=
  IsAffineOnHull.frameDet_pos hs ht hsT htT hps hpt hp h0 h0' fun _ _ x _ =>
    hg.orientation hs ht hsT htT x

/-- The inverse of a piecewise linear homeomorphism is piecewise linear. -/
theorem isPLAt_symm {g : P.Space ≃ₜ Q.Space} (h : ∀ x, IsPLAt g x) (y : Q.Space) :
    IsPLAt g.symm y := by
  classical
  choose U hU A hA using h
  obtain ⟨K, -, hK⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  obtain ⟨R, q, C, hC, -, -, hpiece, -⟩ := exists_linear_subdivision P
    (fun z => (g z).1) (continuous_subtype_val.comp g.continuous) Q.vertexFinset
    (fun z k hk => (g z).2.2.1 k hk) (K.biUnion A) fun z => by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hK (mem_univ z))
      obtain ⟨a, ha, hza⟩ := hA x z hzx
      exact ⟨a, Finset.mem_biUnion.2 ⟨x, hx, ha⟩, hza⟩
  let q' : ℕ → ℕ → ℝ := fun i => if hi : q i ∈ P.points then (g ⟨q i, hi⟩).1 else 0
  have hq' : ∀ z, evalAt R q' z = (g (C z)).1 := fun z => by
    rw [evalAt_eq_sum R q' z (subset_vertexFinset z.2.2.2.1) subset_rfl]
    refine (hpiece _ z.2.2.2.1 z subset_rfl q' fun i _ x hx => ?_).symm
    simp only [q', dif_pos (hx ▸ x.2 : q i ∈ P.points)]
    exact congrArg (fun y => (g y).1) (Subtype.ext hx)
  have hinj : Function.Injective (evalAt R q') := fun x y h =>
    C.injective (g.injective (Subtype.ext ((hq' x).symm.trans (h.trans (hq' y)))))
  have h1 := isAffineSelectionAt_of_evalAt_eq (P := Q) (g := fun k => Pi.single k 1) hinj
    (C.trans g).symm (fun y => by
      rw [hq', evalAt_single]
      exact congrArg Subtype.val ((C.trans g).apply_symm_apply y)) y
  have h2 := isAffineSelectionAt_of_evalAt_eq (P := R) (Q := P) (g := q)
    (g' := fun k => Pi.single k 1) (fun x y h => Subtype.ext ((evalAt_single x).symm.trans
      (h.trans (evalAt_single y)))) C (fun z => (evalAt_single _).trans (hC z))
    ((C.trans g).symm y)
  refine (h2.comp h1 (C.trans g).symm.continuous.continuousAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  exact congrArg Subtype.val (C.apply_symm_apply (g.symm z)).symm

/-- **Piecewise linear homeomorphisms are isomorphisms** if they keep labels and orientations. -/
theorem IsTopIso.exists_iso {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) (h : ∀ x, IsPLAt g x) :
    ∃ e : Iso P Q, e.toHomeomorph = g :=
  ⟨{ toHomeomorph := g
     isPL := h
     isPL_symm := isPLAt_symm h
     labelAt_eq := hg.labelAt_eq
     orientation_eq := fun s t k hs ht p hsT htT hps hpt hp h0 h0' => by
       obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hk =>
         (nonempty_of_mem_faces hsT.mem_faces).card_pos.ne' (hs.trans hk)
       exact hg.frameDet_pos hs ht hsT htT hps hpt hp h0 h0' }, rfl⟩

end DefectTQFT.StratifiedComplex
