/-
Whitney's normal form of the umbrella.
-/
import Canon.Lemmas.Checks.BrokenSurface.Fold

/-!
# The normal form of Whitney's umbrella

A smooth map of a plane to three-space satisfies Whitney's condition at a point when its
differential has a kernel, spanned by `v`, and the image of another vector `w` and the second
derivatives along `(v, v)` and `(v, w)` are independent.  Such a map is `(s, t) ↦ (s, t², s t)` in
suitable smooth coordinates of the plane and of space near the point (Whitney 1944).

## Main definitions

* `Checks.BrokenSurface.IsUmbrellaAt`: Whitney's condition.

## Main results

* `Checks.BrokenSurface.IsUmbrellaAt.of_becomes`: it does not depend on the coordinates.
* `Checks.BrokenSurface.IsUmbrellaAt.becomes_umbrella`: the normal form.
* `Checks.BrokenSurface.isUmbrellaAt_umbrella`: the normal form satisfies the condition.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Checks.BrokenSurface

section Condition

variable {E E' V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Whitney's condition on the derivatives of a map at a point: for some vector `v` in the kernel of
the differential and some vector `w`, the image of `w` and the second derivatives along `(v, v)`
and along `(v, w)` are linearly independent. -/
def IsUmbrellaAt (f : E → V) (p : E) : Prop :=
  ∃ v w, fderiv ℝ f p v = 0 ∧ LinearIndependent ℝ
    ![fderiv ℝ f p w, fderiv ℝ (fderiv ℝ f) p v v, fderiv ℝ (fderiv ℝ f) p v w]

/-- The second derivative of a composite. -/
theorem fderiv_fderiv_comp {f : E → E'} {g : E' → V} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g (f p)) (v w : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w =
      fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) +
        fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hf2 := hf.of_le h2
  have hg2 := hg.of_le h2
  have h1 : fderiv ℝ (g ∘ f) =ᶠ[𝓝 p] fun q => (fderiv ℝ g (f q)).comp (fderiv ℝ f q) := by
    filter_upwards [hf2.eventually (by simp),
      hf2.continuousAt.eventually (hg2.eventually (by simp))] with q hq hq'
    exact fderiv_comp q (hq'.differentiableAt two_ne_zero) (hq.differentiableAt two_ne_zero)
  have h2 := ((hf2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun q => fderiv ℝ g (f q)) _ p :=
    ((hg2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp p
      (hf2.differentiableAt two_ne_zero).hasFDerivAt
  rw [h1.fderiv_eq, (h3.clm_comp h2).fderiv]
  simp [add_comm]

/-- Adding multiples of the first vector of a triple to the others keeps it independent. -/
theorem linearIndependent_add_smul {a b c : V} (h : LinearIndependent ℝ ![a, b, c]) (r s : ℝ) :
    LinearIndependent ℝ ![a, b + r • a, c + s • a] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro k hk
  have h1 := h ![k 0 + k 1 * r + k 2 * s, k 1, k 2] (by
    rw [← hk, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module)
  have h2 : k 1 = 0 := h1 1
  have h3 : k 2 = 0 := h1 2
  have h4 : k 0 + k 1 * r + k 2 * s = 0 := h1 0
  rw [h2, h3, zero_mul, zero_mul, add_zero, add_zero] at h4
  intro i
  fin_cases i
  exacts [h4, h2, h3]

/-- In the plane the two vectors of Whitney's condition span. -/
theorem exists_eq_smul_add_smul (hE : finrank ℝ E = 2) {f : E → V} {p v w : E}
    (hv : fderiv ℝ f p v = 0) (h : LinearIndependent ℝ
      ![fderiv ℝ f p w, fderiv ℝ (fderiv ℝ f) p v v, fderiv ℝ (fderiv ℝ f) p v w]) :
    LinearIndependent ℝ ![v, w] ∧ ∀ z, ∃ r s : ℝ, r • v + s • w = z := by
  have h0 : fderiv ℝ f p w ≠ 0 := h.ne_zero 0
  have h1 : v ≠ 0 := fun hv0 => h.ne_zero 1 (by simp [hv0])
  have hli : LinearIndependent ℝ ![v, w] := by
    refine (LinearIndependent.pair_iff' h1).2 fun r hr => h0 ?_
    rw [← hr, map_smul, hv, smul_zero]
  refine ⟨hli, fun z => Submodule.mem_span_pair.1 ?_⟩
  have := hli.span_eq_top_of_card_eq_finrank (by simp [hE])
  rw [Matrix.range_cons_cons_empty] at this
  rw [this]
  exact Submodule.mem_top

/-- Whitney's condition does not depend on the coordinates. -/
theorem IsUmbrellaAt.of_becomes (hE : finrank ℝ E = 2) {f : E → V} {g : E' → V'} {p : E} {q : E'}
    (h : IsUmbrellaAt f p) (hfg : Becomes f p g q) (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g q) : IsUmbrellaAt g q := by
  obtain ⟨v, w, hv, hli⟩ := h
  obtain ⟨-, hspan⟩ := exists_eq_smul_add_smul hE hv hli
  obtain ⟨χ, Ψ, rfl, hχ, hΨ, he⟩ := hfg
  have hχs : ContDiffAt ℝ ∞ χ p := hχ.contMDiffAt.contDiffAt
  have hΨs : ContDiffAt ℝ ∞ Ψ (f p) := hΨ.contMDiffAt.contDiffAt
  have hχb : Surjective (fderiv ℝ χ p) := by
    rw [← mfderiv_eq_fderiv]
    exact (hχ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hΨb : Injective (fderiv ℝ Ψ (f p)) := by
    rw [← mfderiv_eq_fderiv]
    exact (hΨ.mfderivToContinuousLinearEquiv (by simp)).injective
  set A := fderiv ℝ χ p
  set B := fderiv ℝ Ψ (f p)
  have h1 : ∀ z, fderiv ℝ g (χ p) (A z) = B (fderiv ℝ f p z) := fun z => by
    have e1 := fderiv_comp p (hΨs.differentiableAt (by simp)) (hf.differentiableAt (by simp))
    have e2 := fderiv_comp p (hg.differentiableAt (by simp)) (hχs.differentiableAt (by simp))
    rw [he.fderiv_eq, e2] at e1
    exact DFunLike.congr_fun e1 z
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ g) (χ p) (A v) (A z) +
      fderiv ℝ g (χ p) (fderiv ℝ (fderiv ℝ χ) p v z) = B (fderiv ℝ (fderiv ℝ f) p v z) := by
    intro z
    have e1 := fderiv_fderiv_comp hf hΨs v z
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_fderiv_comp hχs hg, hv] at e1
    simpa using e1
  have h3 : ∀ z, ∃ r : ℝ, fderiv ℝ g (χ p) z = r • B (fderiv ℝ f p w) := fun z => by
    obtain ⟨z, rfl⟩ := hχb z
    obtain ⟨r, s, rfl⟩ := hspan z
    exact ⟨s, by rw [h1, map_add, map_smul, map_smul, hv, smul_zero, zero_add, map_smul]⟩
  obtain ⟨r, hr⟩ := h3 (fderiv ℝ (fderiv ℝ χ) p v v)
  obtain ⟨s, hs⟩ := h3 (fderiv ℝ (fderiv ℝ χ) p v w)
  refine ⟨A v, A w, by rw [h1, hv, map_zero], ?_⟩
  have h4 := hli.map' (B : V →ₗ[ℝ] V') (LinearMap.ker_eq_bot.2 hΨb)
  have e1 : fderiv ℝ (fderiv ℝ g) (χ p) (A v) (A v) = B (fderiv ℝ (fderiv ℝ f) p v v) +
      (-r) • B (fderiv ℝ f p w) := by
    rw [← h2, hr]
    module
  have e2 : fderiv ℝ (fderiv ℝ g) (χ p) (A v) (A w) = B (fderiv ℝ (fderiv ℝ f) p v w) +
      (-s) • B (fderiv ℝ f p w) := by
    rw [← h2, hs]
    module
  rw [h1, e1, e2]
  refine linearIndependent_add_smul ?_ _ _
  have e3 : ![B (fderiv ℝ f p w), B (fderiv ℝ (fderiv ℝ f) p v v),
      B (fderiv ℝ (fderiv ℝ f) p v w)] = (B : V →ₗ[ℝ] V') ∘ ![fderiv ℝ f p w,
        fderiv ℝ (fderiv ℝ f) p v v, fderiv ℝ (fderiv ℝ f) p v w] := by
    funext i
    fin_cases i <;> rfl
  rw [e3]
  exact h4

/-- The second derivative of a map followed by a linear one. -/
theorem fderiv_fderiv_clm_comp {f : E → V} {p : E} (hf : ContDiffAt ℝ ∞ f p) (L : V →L[ℝ] V')
    (v w : E) : fderiv ℝ (fderiv ℝ (L ∘ f)) p v w = L (fderiv ℝ (fderiv ℝ f) p v w) := by
  have h := fderiv_fderiv_comp hf (L.contDiff.contDiffAt (n := ∞)) v w
  have h1 : fderiv ℝ L = fun _ => L := funext fun q => L.fderiv
  rw [h1] at h
  simpa using h

/-- **The first coordinate.**  A map of a plane to a space with an umbrella at a point becomes one
that keeps the first coordinate. -/
theorem exists_becomes_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hE : finrank ℝ E = 2) (hV : finrank ℝ V = 3) {f : E → V} {p : E}
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (h : IsUmbrellaAt f p) :
    ∃ g₁ g₂ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      Becomes f p (fun q => (q.1, g₁ q, g₂ q)) 0 := by
  obtain ⟨v, w, hv, hli⟩ := h
  obtain ⟨hvw, hspan⟩ := exists_eq_smul_add_smul hE hv hli
  obtain ⟨m, hm⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (hvw.ne_zero 0)
  change m v ≠ 0 at hm
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  let β : Fin 3 → V →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hβ : ∀ x, (∀ i, β i x = 0) → x = 0 := fun x hx => b.ext_elem fun i => by
    rw [map_zero]
    exact hx i
  have hw : β 0 (fderiv ℝ f p w) = 1 := by
    have h0 : b 0 = fderiv ℝ f p w := by simp [b]
    show b.coord 0 _ = 1
    rw [← h0]
    simp
  have hfd := hf.self_of_nhds.differentiableAt (by simp)
  let χ : E → ℝ × ℝ := fun z => (β 0 (f z - f p), m (z - p))
  have hχ0 : χ p = 0 := by simp [χ]
  have hχ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ χ p := by
    refine isLocalDiffeomorphAt_of_injective (by simp [hE]) ?_
      (((β 0).hasFDerivAt.comp p (hfd.hasFDerivAt.sub_const _)).prodMk
        (m.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const _))) fun z hz => ?_
    · filter_upwards [hf] with q hq
      exact ((β 0).contDiff.contDiffAt.comp q (hq.sub contDiffAt_const)).prodMk
        (m.contDiff.contDiffAt.comp q (contDiffAt_id.sub contDiffAt_const))
    · obtain ⟨h2, h3⟩ := Prod.mk_eq_zero.1 hz
      obtain ⟨r, s, rfl⟩ := hspan z
      have h4 : s = 0 := by
        have : β 0 (fderiv ℝ f p (r • v + s • w)) = 0 := h2
        rwa [map_add, map_smul, map_smul, hv, smul_zero, zero_add, map_smul, hw, smul_eq_mul,
          mul_one] at this
      rw [h4, zero_smul, add_zero] at h3 ⊢
      have h5 : r * m v = 0 := by rwa [map_smul] at h3
      rw [(mul_eq_zero.1 h5).resolve_right hm, zero_smul]
  have hφ : hχ.localInverse 0 = p := by
    have := hχ.localInverse_left_inv hχ.localInverse_mem_target
    rwa [hχ0] at this
  have hsm : ∀ i, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      ContDiffAt ℝ ∞ (fun q => β i (f (hχ.localInverse q))) q := by
    intro i
    have h1 := hχ.localInverse_isLocalDiffeomorphAt
    rw [hχ0] at h1
    have h2 : Tendsto hχ.localInverse (𝓝 0) (𝓝 p) := by
      have := h1.contMDiffAt.continuousAt.tendsto
      rwa [hφ] at this
    filter_upwards [eventually_contDiffAt h1, h2.eventually hf] with q hq hq'
    exact (β i).contDiff.contDiffAt.comp q (hq'.comp q hq)
  obtain ⟨g₁, hg₁, he₁⟩ := MorseLemma.exists_contDiff_eventuallyEq (hsm 1)
  obtain ⟨g₂, hg₂, he₂⟩ := MorseLemma.exists_contDiff_eventuallyEq (hsm 2)
  refine ⟨g₁, g₂, hg₁, hg₂, χ, fun x => (β 0 (x - f p), β 1 x, β 2 x), hχ0, hχ, ?_, ?_⟩
  · refine isLocalDiffeomorphAt_of_injective (by simp [hV]) (Eventually.of_forall fun x => ?_)
      (((β 0).hasFDerivAt.comp (f p) ((hasFDerivAt_id (f p)).sub_const _)).prodMk
        ((β 1).hasFDerivAt.prodMk (β 2).hasFDerivAt)) fun z hz => hβ z ?_
    · exact ((β 0).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).prodMk
        ((β 1).contDiff.contDiffAt.prodMk (β 2).contDiff.contDiffAt)
    · obtain ⟨h2, h3⟩ := Prod.mk_eq_zero.1 hz
      obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 h3
      intro i
      fin_cases i
      exacts [h2, h3, h4]
  · have h1 : Tendsto χ (𝓝 p) (𝓝 0) := by
      have := hχ.contMDiffAt.continuousAt.tendsto
      rwa [hχ0] at this
    filter_upwards [h1.eventually he₁, h1.eventually he₂, hχ.localInverse_eventuallyEq_left]
      with z h2 h3 h4
    simp only [comp_apply, id] at h4 ⊢
    rw [h2, h3, h4]

end Condition

section Plane

variable {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂)
include h₁ h₂

/-- The differential of a map that keeps the first coordinate. -/
theorem fderiv_graph (q z : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) q z =
      (z.1, fderiv ℝ g₁ q z, fderiv ℝ g₂ q z) := by
  have : HasFDerivAt (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((fderiv ℝ g₁ q).prod (fderiv ℝ g₂ q))) q :=
    hasFDerivAt_fst.prodMk ((h₁.differentiable (by simp) q).hasFDerivAt.prodMk
      (h₂.differentiable (by simp) q).hasFDerivAt)
  rw [this.fderiv]
  rfl

/-- The second differential of a map that keeps the first coordinate. -/
theorem fderiv_fderiv_graph (q x y : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) q x y =
      (0, fderiv ℝ (fderiv ℝ g₁) q x y, fderiv ℝ (fderiv ℝ g₂) q x y) := by
  have h0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) q :=
    (contDiff_fst.prodMk (h₁.prodMk h₂)).contDiffAt
  have e1 := fderiv_fderiv_clm_comp h0 (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x y
  have e2 := fderiv_fderiv_clm_comp h0 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x y
  have e3 := fderiv_fderiv_clm_comp h0 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x y
  refine Prod.ext ?_ (Prod.ext e2.symm e3.symm)
  refine e1.symm.trans ?_
  have e4 : fderiv ℝ (⇑(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘
      fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
    funext fun q => hasFDerivAt_fst.fderiv
  rw [e4]
  simp

/-- Whitney's condition for a map that keeps the first coordinate. -/
theorem IsUmbrellaAt.graph (h : IsUmbrellaAt (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) 0) :
    fderiv ℝ g₁ 0 (0, 1) = 0 ∧ fderiv ℝ g₂ 0 (0, 1) = 0 ∧
      fderiv ℝ (fderiv ℝ g₁) 0 (0, 1) (0, 1) * fderiv ℝ (fderiv ℝ g₂) 0 (0, 1) (1, 0) -
        fderiv ℝ (fderiv ℝ g₂) 0 (0, 1) (0, 1) * fderiv ℝ (fderiv ℝ g₁) 0 (0, 1) (1, 0) ≠ 0 := by
  obtain ⟨v, w, hv, hli⟩ := h
  have hd := fderiv_graph h₁ h₂ 0
  have hdd := fderiv_fderiv_graph h₁ h₂ 0
  rw [hd] at hv
  obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
  obtain ⟨hv2, hv3⟩ := Prod.mk_eq_zero.1 hv2
  have hve : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [hv1]) (by simp)
  have hwe : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  have hc : v.2 ≠ 0 := fun h => hli.ne_zero 1 (by
    have : v = 0 := Prod.ext hv1 h
    simp [this])
  have hvv : ∀ g : ℝ × ℝ → ℝ, fderiv ℝ (fderiv ℝ g) 0 v v =
      v.2 ^ 2 * fderiv ℝ (fderiv ℝ g) 0 (0, 1) (0, 1) := fun g => by
    rw [hve]
    simp only [map_smul, smul_apply, smul_eq_mul, Prod.smul_snd, mul_one]
    ring
  have hvw : ∀ g : ℝ × ℝ → ℝ, fderiv ℝ (fderiv ℝ g) 0 v w =
      v.2 * (w.1 * fderiv ℝ (fderiv ℝ g) 0 (0, 1) (1, 0) +
        w.2 * fderiv ℝ (fderiv ℝ g) 0 (0, 1) (0, 1)) := fun g => by
    rw [hve, hwe]
    simp only [map_smul, map_add, smul_apply, smul_eq_mul, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, mul_one, mul_zero, add_zero, zero_add]
    ring
  refine ⟨?_, ?_, fun hdet => ?_⟩
  · rw [hve, map_smul] at hv2
    exact (smul_eq_zero.1 hv2).resolve_left hc
  · rw [hve, map_smul] at hv3
    exact (smul_eq_zero.1 hv3).resolve_left hc
  · rw [hd, hdd, hdd, hvv, hvv, hvw, hvw] at hli
    set T₁ := fderiv ℝ (fderiv ℝ g₁) 0 (0, 1) (0, 1)
    set T₂ := fderiv ℝ (fderiv ℝ g₂) 0 (0, 1) (0, 1)
    set S₁ := fderiv ℝ (fderiv ℝ g₁) 0 (0, 1) (1, 0)
    set S₂ := fderiv ℝ (fderiv ℝ g₂) 0 (0, 1) (1, 0)
    rw [Fintype.linearIndependent_iff] at hli
    have e1 := hli ![0, -(w.1 * S₁ + w.2 * T₁), v.2 * T₁] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.smul_mk, smul_eq_mul, mul_zero, zero_mul, Prod.mk_add_mk, add_zero, zero_add,
        Prod.mk_eq_zero]
      refine ⟨trivial, by ring, ?_⟩
      linear_combination v.2 ^ 2 * w.1 * hdet) 2
    have e2 := hli ![0, -(w.1 * S₂ + w.2 * T₂), v.2 * T₂] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Prod.smul_mk, smul_eq_mul, mul_zero, zero_mul, Prod.mk_add_mk, add_zero, zero_add,
        Prod.mk_eq_zero]
      refine ⟨trivial, ?_, by ring⟩
      linear_combination -v.2 ^ 2 * w.1 * hdet) 2
    have e3 : T₁ = 0 := (mul_eq_zero.1 (show v.2 * T₁ = 0 from e1)).resolve_left hc
    have e4 : T₂ = 0 := (mul_eq_zero.1 (show v.2 * T₂ = 0 from e2)).resolve_left hc
    have e5 := hli ![0, 1, 0] (by simp [Fin.sum_univ_three, e3, e4]) 1
    exact one_ne_zero (show (1 : ℝ) = 0 from e5)

/-- **The fold.**  A map that keeps the first coordinate and has an umbrella at the origin becomes
one whose second coordinate is the square of the second variable. -/
theorem IsUmbrellaAt.exists_becomes_sq (h : IsUmbrellaAt (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) 0) :
    ∃ k : ℝ × ℝ → ℝ, ContDiff ℝ ∞ k ∧
      Becomes (fun q : ℝ × ℝ => (q.1, g₁ q, g₂ q)) 0 (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, k q)) 0 := by
  obtain ⟨hd₁, hd₂, hdet⟩ := h.graph h₁ h₂
  set a := fderiv ℝ (fderiv ℝ g₁) 0 (0, 1) (0, 1) with ha
  set b := fderiv ℝ (fderiv ℝ g₂) 0 (0, 1) (0, 1) with hb
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hn
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hdet (by rw [h1, h2]; ring)
  have hH : ContDiff ℝ ∞ fun q => a * g₁ q + b * g₂ q :=
    (contDiff_const.mul h₁).add (contDiff_const.mul h₂)
  have hHd : fderiv ℝ (fun q => a * g₁ q + b * g₂ q) =
      fun q => a • fderiv ℝ g₁ q + b • fderiv ℝ g₂ q := funext fun q =>
    (((h₁.differentiable (by simp) q).hasFDerivAt.const_mul a).add
      ((h₂.differentiable (by simp) q).hasFDerivAt.const_mul b)).fderiv
  have hHdd : fderiv ℝ (fderiv ℝ fun q => a * g₁ q + b * g₂ q) 0 (0, 1) (0, 1) =
      a ^ 2 + b ^ 2 := by
    have e1 := ((h₁.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt
    have e2 := ((h₂.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt
    have e3 : HasFDerivAt (fun q => a • fderiv ℝ g₁ q + b • fderiv ℝ g₂ q) _ 0 :=
      (e1.const_smul a).add (e2.const_smul b)
    rw [hHd, e3.fderiv]
    show a * a + b * b = _
    ring
  obtain ⟨α, τ, hα, hτ, hτ0, hτ1, hfold⟩ := exists_fold hH (by
    rw [hHd]
    show a * fderiv ℝ g₁ 0 (0, 1) + b * fderiv ℝ g₂ 0 (0, 1) = 0
    rw [hd₁, hd₂]
    ring) (hHdd ▸ hab)
  let χ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, τ q)
  have hχ0 : χ 0 = 0 := by simp [χ, hτ0]
  have hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ χ 0 := by
    refine isLocalDiffeomorphAt_of_injective rfl (hτ.mono fun q hq => contDiffAt_fst.prodMk hq)
      (hasFDerivAt_fst.prodMk (hτ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
      fun z hz => ?_
    obtain ⟨e2, e3⟩ := Prod.mk_eq_zero.1 hz
    have e4 : z = z.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simpa using e2) (by simp)
    have e5 : fderiv ℝ τ 0 z = 0 := e3
    rw [e4, map_smul, smul_eq_mul] at e5
    rw [e4, (mul_eq_zero.1 e5).resolve_right hτ1, zero_smul]
  have hφ := hχ.localInverse_isLocalDiffeomorphAt
  rw [hχ0] at hφ
  obtain ⟨k, hk, hke⟩ := MorseLemma.exists_contDiff_eventuallyEq
    (g := fun q => -b * g₁ (hχ.localInverse q) + a * g₂ (hχ.localInverse q))
    ((eventually_contDiffAt hφ).mono fun q hq =>
      (contDiffAt_const.mul (h₁.contDiffAt.comp q hq)).add
        (contDiffAt_const.mul (h₂.contDiffAt.comp q hq)))
  refine ⟨k, hk, χ, fun x => (x.1, a * x.2.1 + b * x.2.2 - α x.1, -b * x.2.1 + a * x.2.2), hχ0, hχ,
    ?_, ?_⟩
  · refine isLocalDiffeomorphAt_of_injective rfl
      (Eventually.of_forall fun x => ContDiff.contDiffAt ?_)
      (hasFDerivAt_fst.prodMk ((((hasFDerivAt_snd.fst.const_mul a).add
        (hasFDerivAt_snd.snd.const_mul b)).sub ((hα.differentiable (by simp) _).hasFDerivAt.comp _
          hasFDerivAt_fst)).prodMk ((hasFDerivAt_snd.fst.const_mul (-b)).add
            (hasFDerivAt_snd.snd.const_mul a)))) fun z hz => ?_
    · exact contDiff_fst.prodMk ((((contDiff_const.mul contDiff_snd.fst).add
        (contDiff_const.mul contDiff_snd.snd)).sub (hα.comp contDiff_fst)).prodMk
        ((contDiff_const.mul contDiff_snd.fst).add (contDiff_const.mul contDiff_snd.snd)))
    · obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hz
      obtain ⟨e2, e3⟩ := Prod.mk_eq_zero.1 e2
      have e4 : z.1 = 0 := e1
      have e5 : a * z.2.1 + b * z.2.2 - fderiv ℝ α 0 z.1 = 0 := e2
      have e6 : -b * z.2.1 + a * z.2.2 = 0 := e3
      rw [e4, map_zero, sub_zero] at e5
      refine Prod.ext e4 (Prod.ext ?_ ?_)
      · refine (mul_eq_zero.1 (?_ : (a ^ 2 + b ^ 2) * z.2.1 = 0)).resolve_left hab.ne'
        linear_combination a * e5 - b * e6
      · refine (mul_eq_zero.1 (?_ : (a ^ 2 + b ^ 2) * z.2.2 = 0)).resolve_left hab.ne'
        linear_combination b * e5 + a * e6
  · have h1 : Tendsto χ (𝓝 0) (𝓝 0) := by
      have := hχ.contMDiffAt.continuousAt.tendsto
      rwa [hχ0] at this
    filter_upwards [hfold, h1.eventually hke, hχ.localInverse_eventuallyEq_left] with q h2 h3 h4
    simp only [comp_apply, id] at h4 ⊢
    rw [h3, h4, h2]
    simp [χ]

omit h₁ h₂

/-- The derivative at `t = 0` of `a (s, t²) + t b (s, t²)`. -/
theorem hasDerivAt_comp_sq {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (s : ℝ) :
    HasDerivAt (fun t => a (s, t ^ 2) + t * b (s, t ^ 2)) (b (s, 0)) 0 := by
  have h1 : ∀ {c : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ c → HasDerivAt (fun t => c (s, t ^ 2)) 0 0 := by
    intro c hc
    have := (hasDerivAt_snd hc s (0 ^ 2)).comp 0 (hasDerivAt_pow 2 (0 : ℝ))
    exact this.congr_deriv (by simp)
  have := (h1 ha).add ((hasDerivAt_id (0 : ℝ)).mul (h1 hb))
  exact this.congr_deriv (by simp)

/-- **The last coordinate.**  A map `(s, t², k)` whose derivative in `t` vanishes at the origin and
has a non-zero derivative in `s` becomes the umbrella `(s, t², s t)`. -/
theorem becomes_umbrella_of_sq {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (h0 : fderiv ℝ k 0 (0, 1) = 0) (h1 : fderiv ℝ (fderiv ℝ k) 0 (0, 1) (1, 0) ≠ 0) :
    Becomes (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, k q)) 0
      (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, q.1 * q.2)) 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_eq_comp_sq_add_mul hk
  have hb0 : b 0 = 0 := by
    have e1 := hasDerivAt_snd hk 0 0
    simp only [hab] at e1
    exact ((hasDerivAt_comp_sq ha hb 0).unique e1).trans h0
  have hb1 : fderiv ℝ b 0 (1, 0) ≠ 0 := by
    have e1 : ∀ t, fderiv ℝ k (0, t) (1, 0) =
        fderiv ℝ a (0, t ^ 2) (1, 0) + t * fderiv ℝ b (0, t ^ 2) (1, 0) := fun t => by
      have e2 : ∀ {c : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ c → ∀ y,
          HasDerivAt (fun s => c (s, y)) (fderiv ℝ c (0, y) (1, 0)) 0 := fun hc y =>
        (hc.differentiable (by simp) (0, y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
      have e3 := e2 hk t
      simp only [hab] at e3
      exact e3.unique ((e2 ha (t ^ 2)).add ((e2 hb (t ^ 2)).const_mul t))
    have e4 := hasDerivAt_snd (contDiff_fderiv_apply hk (1, 0)) 0 0
    simp only [e1] at e4
    have e5 := (hasDerivAt_comp_sq (contDiff_fderiv_apply ha (1, 0))
      (contDiff_fderiv_apply hb (1, 0)) 0).unique e4
    have e6 : fderiv ℝ b 0 (1, 0) = fderiv ℝ (fderiv ℝ k) 0 (0, 1) (1, 0) :=
      e5.trans (fderiv_fderiv_apply hk 0 _ _)
    rwa [e6]
  have hsq : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.pow 2)
  have hsqd : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2 ^ 2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) 0 :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.pow 2).congr_fderiv (by simp))
  have hbd : HasFDerivAt (fun q : ℝ × ℝ => b (q.1, q.2 ^ 2))
      ((fderiv ℝ b 0).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)) 0 := by
    refine HasFDerivAt.comp (g := b) 0 ?_ hsqd
    rw [show (((0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2 ^ 2) : ℝ × ℝ) = 0 from Prod.ext rfl (by simp)]
    exact (hb.differentiable (by simp) 0).hasFDerivAt
  have hz1 : ∀ x : ℝ, fderiv ℝ b 0 (x, 0) = 0 → x = 0 := fun x hx => by
    rw [show ((x, 0) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) by simp, map_smul] at hx
    exact (smul_eq_zero.1 hx).resolve_right hb1
  refine ⟨fun q => (b (q.1, q.2 ^ 2), q.2),
    fun x => (b (x.1, x.2.1), x.2.1, x.2.2 - a (x.1, x.2.1)), ?_, ?_, ?_,
    Eventually.of_forall fun q => ?_⟩
  · refine Prod.ext ?_ rfl
    show b (0, 0 ^ 2) = 0
    rwa [zero_pow two_ne_zero]
  · refine isLocalDiffeomorphAt_of_injective rfl
      (Eventually.of_forall fun q => ((hb.comp hsq).prodMk contDiff_snd).contDiffAt)
      (hbd.prodMk hasFDerivAt_snd) fun z hz => ?_
    obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hz
    exact Prod.ext (hz1 _ e1) e2
  · have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((x.1, x.2.1) : ℝ × ℝ) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have h3 : ∀ {c : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ c → HasFDerivAt (fun x : ℝ × ℝ × ℝ => c (x.1, x.2.1))
        ((fderiv ℝ c 0).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        ((0 : ℝ), (0 : ℝ) ^ 2, k 0) := fun {c} hc => by
      refine HasFDerivAt.comp (g := c) _ ?_ (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)
      rw [show ((0 : ℝ), (0 : ℝ) ^ 2) = 0 from Prod.ext rfl (by simp)]
      exact (hc.differentiable (by simp) 0).hasFDerivAt
    refine isLocalDiffeomorphAt_of_injective rfl
      (Eventually.of_forall fun x => ((hb.comp h2).prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.sub (ha.comp h2)))).contDiffAt)
      ((h3 hb).prodMk (hasFDerivAt_snd.fst.prodMk (hasFDerivAt_snd.snd.sub (h3 ha)))) fun z hz => ?_
    obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hz
    obtain ⟨e2, e3⟩ := Prod.mk_eq_zero.1 e2
    have e4 : z.2.1 = 0 := e2
    have e5 : fderiv ℝ b 0 (z.1, z.2.1) = 0 := e1
    have e6 : z.2.2 - fderiv ℝ a 0 (z.1, z.2.1) = 0 := e3
    rw [e4] at e5 e6
    have e7 := hz1 _ e5
    rw [e7, show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero, sub_zero] at e6
    exact Prod.ext e7 (Prod.ext e4 e6)
  · simp only [comp_apply, hab]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring

/-- The umbrella `(s, t², s t)` satisfies Whitney's condition at the origin. -/
theorem isUmbrellaAt_umbrella : IsUmbrellaAt (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, q.1 * q.2)) 0 := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 ^ 2 := contDiff_snd.pow 2
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * q.2 := contDiff_fst.mul contDiff_snd
  have e₁ : ∀ q y : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 ^ 2) q y = 2 * y.2 * q.2 := fun q y => by
    rw [(hasFDerivAt_snd.pow 2).fderiv]
    simp
    ring
  have e₂ : ∀ q y : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.1 * q.2) q y = y.2 * q.1 + y.1 * q.2 :=
    fun q y => by
      have h : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2) (q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst.mul hasFDerivAt_snd
      rw [h.fderiv]
      simp
      ring
  have d₁ : ∀ x y : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => q.2 ^ 2) 0 x y = 2 * y.2 * x.2 :=
    fun x y => by
      rw [← fderiv_fderiv_apply h₁]
      simp only [e₁]
      rw [(hasFDerivAt_snd.const_mul (2 * y.2)).fderiv]
      rfl
  have d₂ : ∀ x y : ℝ × ℝ, fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => q.1 * q.2) 0 x y =
      y.2 * x.1 + y.1 * x.2 := fun x y => by
    rw [← fderiv_fderiv_apply h₂]
    simp only [e₂]
    have h : HasFDerivAt (fun q : ℝ × ℝ => y.2 * q.1 + y.1 * q.2) (y.2 •
        ContinuousLinearMap.fst ℝ ℝ ℝ + y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_fst.const_mul y.2).add (hasFDerivAt_snd.const_mul y.1)
    rw [h.fderiv]
    rfl
  refine ⟨(0, 1), (1, 0), ?_, ?_⟩
  · rw [fderiv_graph h₁ h₂, e₁, e₂]
    simp
  · rw [fderiv_graph h₁ h₂, fderiv_fderiv_graph h₁ h₂, fderiv_fderiv_graph h₁ h₂, e₁, e₂, d₁, d₁,
      d₂, d₂, Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk_eq_zero, Prod.fst_zero, Prod.snd_zero] at hc
    obtain ⟨h0, h1, h2⟩ := hc
    intro i
    fin_cases i
    exacts [h0, by simpa using h1, h2]

/-- **Whitney's umbrella.**  A smooth map of a plane to three-space that satisfies Whitney's
condition at a point is `(s, t) ↦ (s, t², s t)` near this point in suitable coordinates. -/
theorem IsUmbrellaAt.becomes_umbrella {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hE : finrank ℝ E = 2) (hV : finrank ℝ V = 3) {f : E → V} {p : E}
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (h : IsUmbrellaAt f p) :
    Becomes f p (fun q : ℝ × ℝ => (q.1, q.2 ^ 2, q.1 * q.2)) 0 := by
  obtain ⟨g₁, g₂, h₁, h₂, hfg⟩ := exists_becomes_graph hE hV hf h
  have hg := h.of_becomes hE hfg hf.self_of_nhds
    (contDiff_fst.prodMk (h₁.prodMk h₂)).contDiffAt
  obtain ⟨k, hk, hgk⟩ := hg.exists_becomes_sq h₁ h₂
  have hsq : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 ^ 2 := contDiff_snd.pow 2
  have hu := hg.of_becomes (by simp) hgk (contDiff_fst.prodMk (h₁.prodMk h₂)).contDiffAt
    (contDiff_fst.prodMk (hsq.prodMk hk)).contDiffAt
  obtain ⟨-, hk0, hdet⟩ := hu.graph hsq hk
  refine (hfg.trans hgk).trans (becomes_umbrella_of_sq hk hk0 fun h0 => hdet ?_)
  have h1 : ∀ q : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 ^ 2) q (1, 0) = 0 := fun q => by
    rw [(hasFDerivAt_snd.pow 2).fderiv]
    simp
  have h2 := fderiv_fderiv_apply hsq 0 (1, 0) (0, 1)
  simp only [h1, fderiv_fun_const, Pi.zero_apply, zero_apply] at h2
  rw [h0, ← h2]
  ring

end Plane

end Checks.BrokenSurface
