/-
The covector of the sewing argument on a maximal torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.ConjugationSlice
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RootFamily
import Canon.Lemmas.Goldman.LieGroup.Velocity

/-!
# A vector orthogonal to the fixed vectors along a family through a torus

Let `η` be a family of group elements whose value at `p` fixes a maximal abelian subspace `t`,
with velocities at `p` filling the Lie algebra modulo `t`, and let `w` be orthogonal to `t` and to
the fixed vectors of a set of members that is dense near `p`.  Writing the family as
`exp X · η p · exp Z · exp (-X)` with `Z` in the fixed algebra `l` of `η p`, the vectors
`Ad (exp X) Z` and `Ad (exp X) c`, `c` central in `l`, are fixed.  To second and first order this
says that `w` commutes with a vector over each element of `l` modulo `t` and with the centre of
`l`.  The vectors of `l` commuting with `w` are
closed under the bracket, and on each plane of `l` the bracket of two of them has a positive
value of the root, so they contain `t` and `w` is zero.  No regularity of `η p` is needed.

## Main results

* `Goldman.CompactErgodicity.eq_zero_of_bracket_graph`: the algebraic step.
* `Goldman.CompactErgodicity.eq_zero_of_forall_orthogonal_fixed`: the vector is zero.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hsym hpos habel hmax in
/-- **The algebraic step.** If `w` is orthogonal to a subspace `L ⊇ t` kept by the brackets with
`t`, commutes with a vector over each element of `L` modulo `t`, and with the vectors of `t` that
commute with `L`, then `w = 0`. -/
theorem eq_zero_of_bracket_graph {L : Submodule ℝ E} (htL : t ≤ L)
    (hLt : ∀ x ∈ t, ∀ y ∈ L, structureForm 𝓘(ℝ, E) G x y ∈ L) {w : E}
    (hw : ∀ y ∈ L, Bc w y = 0)
    (hgraph : ∀ p ∈ L, ∃ τ ∈ t, structureForm 𝓘(ℝ, E) G (p + τ) w = 0)
    (hcentral : ∀ x ∈ t, (∀ y ∈ L, structureForm 𝓘(ℝ, E) G x y = 0) →
      structureForm 𝓘(ℝ, E) G x w = 0) : w = 0 := by
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hcl : ∀ a b, structureForm 𝓘(ℝ, E) G a w = 0 → structureForm 𝓘(ℝ, E) G b w = 0 →
      structureForm 𝓘(ℝ, E) G (structureForm 𝓘(ℝ, E) G a b) w = 0 := fun a b ha hb => by
    have h := structureForm_derivation (G := G) a b w
    rw [hb, ha, map_zero, map_zero, add_zero] at h
    exact h.symm
  let S : Submodule ℝ E := t ⊓ LinearMap.ker ((structureForm 𝓘(ℝ, E) G).flip w).toLinearMap
  have hS : ∀ {x}, x ∈ S ↔ x ∈ t ∧ structureForm 𝓘(ℝ, E) G x w = 0 := fun {x} => by simp [S]
  -- a vector of `t` orthogonal to `S` commutes with `L`
  have hkey : ∀ x ∈ t, (∀ s ∈ S, Bc s x = 0) → ∀ y ∈ L, structureForm 𝓘(ℝ, E) G x y = 0 := by
    intro x hx hxS
    have hcomm : ∀ a ∈ t, ∀ b ∈ t, ∀ e, structureForm 𝓘(ℝ, E) G a (structureForm 𝓘(ℝ, E) G b e) =
        structureForm 𝓘(ℝ, E) G b (structureForm 𝓘(ℝ, E) G a e) := fun a ha b hb e => by
      rw [structureForm_derivation a b e, habel a ha b hb]
      simp
    let T : t × t → L →ₗ[ℝ] L := fun i =>
      (structureForm 𝓘(ℝ, E) G (i.1 : E) ∘L structureForm 𝓘(ℝ, E) G
          (i.2 : E)).toLinearMap.restrict fun u hu =>
        hLt _ i.1.2 _ (hLt _ i.2.2 u hu)
    have hTapply : ∀ i (e : L), (T i e : E) = structureForm 𝓘(ℝ, E) G (i.1 : E)
        (structureForm 𝓘(ℝ, E) G (i.2 : E) (e : E)) := fun i e => rfl
    have hspan := span_jointEigenvectors_eq_top
      ((Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).compl₁₂ L.subtype L.subtype)
      (fun u v => hsym u v) (fun u hu => hpos u fun h => hu (Subtype.ext h)) T
      (fun i u v => by
        change Bc (T i u : E) v = Bc (u : E) (T i v : E)
        rw [hTapply, hTapply, hcomm _ i.1.2 _ i.2.2 v]
        linarith [hinv i.1.1 (structureForm 𝓘(ℝ, E) G (i.2 : E) (u : E)) v,
            hinv i.2.1 u (structureForm 𝓘(ℝ, E) G (i.1 : E) (v : E))])
      (fun i j => LinearMap.ext fun e => Subtype.ext <| by
        change (T i (T j e) : E) = T j (T i e)
        simp only [hTapply]
        rw [hcomm _ i.2.2 _ j.1.2, hcomm _ i.2.2 _ j.2.2, hcomm _ i.1.2 _ j.1.2,
          hcomm _ i.1.2 _ j.2.2])
    have hle : (⊤ : Submodule ℝ L) ≤ ((structureForm 𝓘(ℝ, E) G x).toLinearMap ∘ₗ
        L.subtype).ker := by
      rw [← hspan, Submodule.span_le]
      intro z hz
      refine LinearMap.mem_ker.2 ?_
      change structureForm 𝓘(ℝ, E) G x z = 0
      by_cases hall : ∀ a ∈ t, structureForm 𝓘(ℝ, E) G a z = 0
      · exact hall x hx
      push Not at hall
      obtain ⟨x₀, hx₀, hne⟩ := hall
      obtain ⟨ψ, c, hψ₁, hfst, hsnd⟩ :=
        exists_rotation_of_eigenvector Bc hB hpos habel (fun a ha b hb => by
          obtain ⟨c, hc⟩ := hz (⟨a, ha⟩, ⟨b, hb⟩)
          exact ⟨c, congrArg Subtype.val hc⟩) hx₀ hne
      obtain ⟨q, hqdef⟩ : ∃ q, q = c • structureForm 𝓘(ℝ, E) G x₀ (z : E) := ⟨_, rfl⟩
      have hq : q ∈ L := hqdef ▸ L.smul_mem c (hLt x₀ hx₀ z z.2)
      have hrot : IsRotated (structureForm 𝓘(ℝ, E) G) t ψ (z : E) q :=
        hqdef ▸ ⟨hfst, hsnd⟩
      have hz0 : (z : E) ≠ 0 := fun h => hne (by rw [h, map_zero])
      obtain ⟨hh, hhpos⟩ := hrot.coroot Bc hB hsym hpos hmax hx₀ hψ₁ hz0
      obtain ⟨τ₁, hτ₁, h1⟩ := hgraph z z.2
      obtain ⟨τ₂, hτ₂, h2⟩ := hgraph q hq
      set h := structureForm 𝓘(ℝ, E) G (z : E) q
      set τ := h + ψ τ₁ • τ₁ + ψ τ₂ • τ₂
      have hτt : τ ∈ t := t.add_mem (t.add_mem hh (t.smul_mem _ hτ₁)) (t.smul_mem _ hτ₂)
      have hτw : (structureForm 𝓘(ℝ, E) G) τ w = 0 := by
        have he : τ = structureForm 𝓘(ℝ, E) G ((z : E) + τ₁) (q + τ₂) + ψ τ₁ • ((z : E) + τ₁) +
            ψ τ₂ • (q + τ₂) := by
          simp only [map_add, add_apply, hrot.snd τ₁ hτ₁, structureForm_swap 𝓘(ℝ, E) G (z : E) τ₂,
            hrot.fst τ₂ hτ₂, habel τ₁ hτ₁ τ₂ hτ₂, τ, h]
          module
        rw [he, map_add, map_add, map_smul, map_smul, add_apply, add_apply, smul_apply, smul_apply,
          hcl _ _ h1 h2, h1, h2, smul_zero, smul_zero, add_zero, add_zero]
      -- the root as a functional on `t`
      have hform : ∀ a ∈ t, Bc h a = ψ a * Bc z z := fun a ha => by
        obtain ⟨-, hqq, -⟩ := rotation_pair_orthogonal Bc hB hsym hψ₁ (hrot.fst x₀ hx₀)
          (hrot.snd x₀ hx₀)
        have h' := hinv (z : E) q a
        rw [structureForm_swap 𝓘(ℝ, E) G (z : E) a, hrot.fst a ha, map_neg, map_smul, smul_eq_mul,
          hqq] at h'
        change Bc (structureForm 𝓘(ℝ, E) G (z : E) q) a = _
        linarith
      have hzz := hpos _ hz0
      have hψτ : 0 < ψ τ := by
        refine pos_of_mul_pos_left (b := Bc z z) ?_ hzz.le
        rw [← hform _ hτt]
        simp only [τ, map_add, map_smul, smul_eq_mul]
        rw [hform _ hh, hform _ hτ₁, hform _ hτ₂]
        nlinarith [mul_pos hhpos hzz, mul_nonneg (mul_self_nonneg (ψ τ₁)) hzz.le,
          mul_nonneg (mul_self_nonneg (ψ τ₂)) hzz.le]
      have hq : (structureForm 𝓘(ℝ, E) G) q w = 0 := by
        have h' := hcl τ _ hτw h1
        rw [map_add, hrot.fst τ hτt,
          habel τ hτt τ₁ hτ₁, add_zero, map_smul,
          smul_apply] at h'
        exact (smul_eq_zero.1 h').resolve_left hψτ.ne'
      have hzw : (structureForm 𝓘(ℝ, E) G) (z : E) w = 0 := by
        have h' := hcl τ _ hτw hq
        rw [hrot.snd τ hτt, map_neg, map_smul, neg_apply, smul_apply, neg_eq_zero] at h'
        exact (smul_eq_zero.1 h').resolve_left hψτ.ne'
      have hψx : ψ x = 0 := by
        have h' := hxS h (hS.2 ⟨hh, hcl _ _ hzw hq⟩)
        rw [hform x hx] at h'
        exact (mul_eq_zero.1 h').resolve_right hzz.ne'
      rw [hrot.fst x hx, hψx, zero_smul]
    exact fun y hy => LinearMap.mem_ker.1 (hle (Submodule.mem_top : (⟨y, hy⟩ : L) ∈ ⊤))
  -- so `w` commutes with all of `t`
  have hall : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x w = 0 := fun x hx => by
    let Ψ : E →ₗ[ℝ] S →ₗ[ℝ] ℝ := ((Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).compl₂ S.subtype)
    have hinj : Injective (Ψ ∘ₗ S.subtype) :=
      (injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext <| by_contra fun hne =>
        (hpos _ hne).ne' (DFunLike.congr_fun hs s)
    obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).1 hinj (Ψ x)
    have hxs : x - (s : E) ∈ t := t.sub_mem hx (hS.1 s.2).1
    have h0 := hcentral _ hxs (hkey _ hxs fun s' hs' => by
      have h' := DFunLike.congr_fun hs ⟨s', hs'⟩
      change Bc (s : E) s' = Bc x s' at h'
      rw [hsym, map_sub, sub_apply, h', sub_self])
    rw [map_sub, sub_apply, (hS.1 s.2).2, sub_zero] at h0
    exact h0
  exact by_contra fun hne => (hpos w hne).ne' (hw w (htL (hmax w hall)))

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The derivative of the adjoint action along a map. -/
private theorem fderiv_chartAd_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → G} {p : P} (hx : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ x q) (u : P) (a : E) :
    fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (x q)) p u a =
      -structureForm 𝓘(ℝ, E) G (rightLogDeriv 𝓘(ℝ, E) x p u) (chartAd 𝓘(ℝ, E) (x p) a) := by
  have h1 := fderiv_chartAd_inv 𝓘(ℝ, E) (y := fun q => (x q)⁻¹) (hx.mono fun q hq => hq.inv) u a
  simp only [inv_inv] at h1
  rw [h1, rightLogDeriv_eq_neg 𝓘(ℝ, E) hx.self_of_nhds]
  simp

include hB hsym hpos habel hmax in
/-- **The sewing covector.** If the value `η p` of a smooth family fixes `t`, the velocities of
the family at `p` fill everything modulo `t`, and `w` is orthogonal to `t` and to the fixed
vectors of members that are dense near `p`, then `w = 0`. -/
theorem eq_zero_of_forall_orthogonal_fixed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {η : P → G} {p : P} (hη : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ η q)
    (hfix : ∀ x ∈ t, chartAd 𝓘(ℝ, E) (η p) x = x)
    (hcov : ∀ x : E, ∃ u, rightLogDeriv 𝓘(ℝ, E) η p u - x ∈ t) {w : E}
    (hwt : ∀ y ∈ t, Bc w y = 0)
    (hw : ∀ᶠ q in 𝓝 p,
      q ∈ closure {r | ∀ y, chartAd 𝓘(ℝ, E) (η r) y = y → Bc w y = 0}) : w = 0 := by
  obtain ⟨N, ι, hι, hιinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexvel⟩ :=
    exists_smooth_exponential (E := E) (φ := ι) hι hιinj
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set u₀ := η p
  have hAd : ∀ (g h : G) y, chartAd 𝓘(ℝ, E) (g * h) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) h y) := fun g h y => by rw [chartAd_mul]; rfl
  -- the fixed algebra and the image of `1 - Ad`
  let D₁ : E →ₗ[ℝ] E := LinearMap.id - (chartAd 𝓘(ℝ, E) u₀).toLinearMap
  let L := D₁.ker
  let R := D₁.range
  have hD₁ : ∀ y, D₁ y = y - chartAd 𝓘(ℝ, E) u₀ y := fun y => rfl
  have hL : ∀ {y}, y ∈ L ↔ chartAd 𝓘(ℝ, E) u₀ y = y := fun {y} => by
    simp [L, D₁, sub_eq_zero, eq_comm (a := y)]
  have hRL : ∀ {y}, y ∈ R → y ∈ L → y = 0 := by
    rintro _ ⟨a, rfl⟩ hy
    refine by_contra fun hne => (hpos _ hne).ne' ?_
    have h := hB u₀ a (D₁ a)
    rw [hL.1 hy] at h
    rw [hD₁] at h ⊢
    simp only [map_sub, sub_apply] at h ⊢
    linarith
  have hdisj : Disjoint L R :=
    disjoint_iff_inf_le.2 fun y hy => (Submodule.mem_bot ℝ).2 (hRL hy.2 hy.1)
  have hcompl : IsCompl L R := ⟨hdisj, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _
    (by rw [← D₁.finrank_range_add_finrank_ker, add_comm]) hdisj)⟩
  have hexd := rightLogDeriv_exp_zero hexs hexvel
  obtain ⟨π₀, e, hπL, -, hπa, he, hep, hev', hvel'⟩ :=
    exists_conjugationSlice hexs hex0 Bc hB hpos hexd hη.self_of_nhds
  let π₁ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - π₀
  have hπ₁ : ∀ y, π₁ y ∈ R := fun y => by
    obtain ⟨a, ha⟩ := hπa y
    exact ⟨a, ha.symm⟩
  have hev : ∀ᶠ q in 𝓝 p,
      η q = ex (π₁ (e q)) * (u₀ * ex (π₀ (e q))) * (ex (π₁ (e q)))⁻¹ := hev'
  have hvel : ∀ u, rightLogDeriv 𝓘(ℝ, E) η p u = π₀ (fderiv ℝ e p u) +
      (π₁ (fderiv ℝ e p u) - chartAd 𝓘(ℝ, E) u₀ (π₁ (fderiv ℝ e p u))) := hvel'
  have hexl : ∀ (M : E →L[ℝ] E) v, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun r => ex (M r)) v :=
    fun M v => (hexs _).comp v M.contDiff.contDiffAt.contMDiffAt
  have hexld : ∀ M : E →L[ℝ] E, rightLogDeriv 𝓘(ℝ, E) (fun r => ex (M r)) 0 = M := fun M => by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (hexs _) M.differentiableAt, M.fderiv, map_zero, hexd,
      ContinuousLinearMap.id_comp]
  have hde : DifferentiableAt ℝ e p := he.differentiableAt (by simp)
  -- first and second order along the slice
  let x : P → G := fun q => ex (π₁ (e q))
  have hK : DifferentiableAt ℝ (fun r => chartAd 𝓘(ℝ, E) (ex (π₁ r))) (e p) :=
    (contDiffAt_chartAd 𝓘(ℝ, E) (hexl π₁ _)).differentiableAt (by simp)
  have hxd : ∀ u a, fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (x q)) p u a =
      -(structureForm 𝓘(ℝ, E) G) (π₁ (fderiv ℝ e p u)) a := fun u a => by
    rw [show (fun q => chartAd 𝓘(ℝ, E) (x q)) = (fun r => chartAd 𝓘(ℝ, E) (ex (π₁ r))) ∘ e from rfl,
      fderiv_comp p hK hde, hep, ContinuousLinearMap.comp_apply,
      fderiv_chartAd_apply (x := fun r => ex (π₁ r)) (Eventually.of_forall fun r => hexl π₁ r),
      hexld, map_zero, hex0, chartAd_one, ContinuousLinearMap.id_apply]
  have hxdiff : DifferentiableAt ℝ (fun q => chartAd 𝓘(ℝ, E) (x q)) p := hK.comp p hde
  -- on a dense part, and so by continuity everywhere
  have hzero : ∀ y : P → E, (∀ᶠ q in 𝓝 p, ContinuousAt y q) →
      (∀ᶠ q in 𝓝 p, chartAd 𝓘(ℝ, E) u₀ (y q) = y q ∧ structureForm 𝓘(ℝ, E) G (π₀ (e q)) (y q) = 0) →
      ∀ᶠ q in 𝓝 p, Bc w (chartAd 𝓘(ℝ, E) (x q) (y q)) = 0 := by
    intro y hyc hy
    have hec : ∀ᶠ q in 𝓝 p, ContinuousAt e q :=
      ((he.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq => hq.continuousAt
    obtain ⟨U, hU, hUo, hpU⟩ :=
      mem_nhds_iff.1 (((hyc.and hy).and (hev.and hec)).and hw)
    refine mem_of_superset (hUo.mem_nhds hpU) fun q hq => by_contra fun hne => ?_
    obtain ⟨⟨⟨hyq, -⟩, -, heq⟩, hwq⟩ := hU hq
    have hcont : ContinuousAt (fun r => Bc w (chartAd 𝓘(ℝ, E) (x r) (y r))) q :=
      (Bc w).continuous.continuousAt.comp
        ((((contDiffAt_chartAd 𝓘(ℝ, E) (hexl π₁ (e q))).continuousAt).comp heq).clm_apply hyq)
    obtain ⟨r, ⟨hrne, hrU⟩, hrw⟩ := mem_closure_iff_nhds.1 hwq _
      (inter_mem (hcont (isOpen_compl_singleton.mem_nhds hne)) (hUo.mem_nhds hq))
    obtain ⟨⟨⟨-, hy1, hy2⟩, hη', -⟩, -⟩ := hU hrU
    refine hrne (hrw _ ?_)
    rw [hη', ← hAd]
    show chartAd 𝓘(ℝ, E) (x r * (u₀ * ex (π₀ (e r))) * (x r)⁻¹ * x r) (y r) = _
    rw [mul_assoc, inv_mul_cancel, mul_one, hAd, hAd, chartAd_exp_eq_self hι hιinj hex hy2, hy1]
  have hcont : ∀ᶠ q in 𝓝 p, ContinuousAt (fun r => π₀ (e r)) q :=
    ((he.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq =>
      π₀.continuous.continuousAt.comp hq.continuousAt
  have hZ0 : ∀ᶠ q in 𝓝 p, Bc w (chartAd 𝓘(ℝ, E) (x q) (π₀ (e q))) = 0 :=
    hzero _ hcont (Eventually.of_forall fun q => ⟨hπL _, structureForm_self _⟩)
  have hLu : ∀ y ∈ L, ∃ u, π₁ (fderiv ℝ e p u) = 0 ∧ π₀ (fderiv ℝ e p u) - y ∈ t := fun y hy => by
    obtain ⟨u, hu⟩ := hcov y
    rw [hvel] at hu
    set X := π₁ (fderiv ℝ e p u)
    have hd : D₁ X = 0 := hRL ⟨X, rfl⟩ <| by
      have hm := L.sub_mem (L.add_mem (hL.2 (hfix _ hu)) hy) (hL.2 (hπL (fderiv ℝ e p u)))
      convert hm using 1
      simp only [hD₁, X]
      abel
    refine ⟨u, hRL (hπ₁ _) (LinearMap.mem_ker.2 hd), ?_⟩
    rwa [← hD₁, hd, add_zero] at hu
  have hwL : ∀ y ∈ L, Bc w y = 0 := fun y hy => by
    obtain ⟨u, -, hu⟩ := hLu y hy
    have hd0 := (hxdiff.hasFDerivAt.clm_apply (π₀.hasFDerivAt.comp p hde.hasFDerivAt))
    have h := DFunLike.congr_fun ((((Bc w).hasFDerivAt.comp p hd0).congr_of_eventuallyEq
      (EventuallyEq.symm hZ0)).unique (hasFDerivAt_const (0 : ℝ) p)) u
    simp [x, hep, hex0, chartAd_one] at h
    have h' := hwt _ hu
    rw [map_sub, h] at h'
    linarith
  have hquad : ∀ u, Bc w (structureForm 𝓘(ℝ, E) G (π₁ (fderiv ℝ e p u)) (π₀ (fderiv ℝ e p u))) =
      0 := fun u => by
    have hline : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have h0 : p = p + (0 : ℝ) • u := by simp
    have hZ : HasDerivAt (fun s : ℝ => π₀ (e (p + s • u))) (π₀ (fderiv ℝ e p u)) 0 :=
      π₀.hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt (l := e) 0 (by rw [← h0]; exact hde.hasFDerivAt) hline)
    have hM : HasDerivAt (fun s : ℝ => chartAd 𝓘(ℝ, E) (x (p + s • u)))
        (fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (x q)) p u) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun q => chartAd 𝓘(ℝ, E) (x q)) 0
        (by rw [← h0]; exact hxdiff.hasFDerivAt) hline
    have hlim := ((Bc w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ E).continuous₂.tendsto (π₀ (fderiv ℝ e p u),
        fderiv ℝ (fun q => chartAd 𝓘(ℝ, E) (x q)) p u)).comp
        (hZ.tendsto_slope_zero.prodMk_nhds hM.tendsto_slope_zero))
    have heq : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Bc w
        ((s⁻¹ • (chartAd 𝓘(ℝ, E) (x (p + (0 + s) • u)) - chartAd 𝓘(ℝ, E) (x (p + (0 : ℝ) • u))))
          (s⁻¹ • (π₀ (e (p + (0 + s) • u)) - π₀ (e (p + (0 : ℝ) • u))))) = 0 := by
      have hz' : ∀ᶠ r in 𝓝 (p + (0 : ℝ) • u), _ := h0 ▸ hZ0
      filter_upwards [(hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hz']
        with s hs
      simp only [zero_add, zero_smul, add_zero, hep, map_zero, sub_zero, x, hex0, chartAd_one,
        smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub]
      rw [hs, hwL _ (hL.2 (hπL _))]
      simp
    have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heq.mono fun s hs => hs.symm))
    simpa [hxd, hwL _ (hL.2 (hπL _))] using h
  have hlin : ∀ c ∈ t, (∀ y ∈ L, structureForm 𝓘(ℝ, E) G c y = 0) → ∀ u,
      Bc w (structureForm 𝓘(ℝ, E) G (π₁ (fderiv ℝ e p u)) c) = 0 := by
    intro c hc hcL u
    have heq : (fun q => Bc w (chartAd 𝓘(ℝ, E) (x q) c)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      hzero (fun _ => c) (Eventually.of_forall fun q => continuousAt_const)
        (Eventually.of_forall fun q => ⟨hfix c hc, by
          rw [structureForm_swap, hcL _ (hL.2 (hπL _)), neg_zero]⟩)
    have h := DFunLike.congr_fun ((((Bc w).hasFDerivAt.comp p (hxdiff.hasFDerivAt.clm_apply
      (hasFDerivAt_const c p))).congr_of_eventuallyEq heq.symm).unique
        (hasFDerivAt_const (0 : ℝ) p)) u
    simpa [hxd] using h
  -- velocities with given parts in `R` and in `L`
  have hR : ∀ a ∈ R, ∃ u, π₁ (fderiv ℝ e p u) = a := fun a ha => by
    obtain ⟨u, hu⟩ := hcov (a - chartAd 𝓘(ℝ, E) u₀ a)
    refine ⟨u, ?_⟩
    rw [hvel] at hu
    set X := π₁ (fderiv ℝ e p u)
    have hd : D₁ (X - a) = 0 := hRL ⟨X - a, rfl⟩ <| by
      have hm := L.sub_mem (hL.2 (hfix _ hu)) (hL.2 (hπL (fderiv ℝ e p u)))
      convert hm using 1
      simp only [hD₁, map_sub, X]
      abel
    exact sub_eq_zero.1 (hRL (R.sub_mem (hπ₁ _) ha) (LinearMap.mem_ker.2 hd))
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  -- a vector orthogonal to all brackets with `ξ` commutes with it
  have hcomm : ∀ ξ ∈ L, (∀ a ∈ R, Bc w (structureForm 𝓘(ℝ, E) G a ξ) = 0) →
      structureForm 𝓘(ℝ, E) G ξ w = 0 := fun ξ hξ hξR => by
    refine by_contra fun hne => (hpos _ hne).ne' ?_
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hcompl.sup_eq_top.symm ▸ Submodule.mem_top :
        structureForm 𝓘(ℝ, E) G ξ w ∈ L ⊔ R)
    have h1 : Bc w (structureForm 𝓘(ℝ, E) G a ξ) = 0 := hwL _ (hL.2 (by
      rw [chartAd_structureForm, hL.1 ha, hL.1 hξ]))
    have h2 := hinv ξ w (structureForm 𝓘(ℝ, E) G ξ w)
    rw [← hab] at h2 ⊢
    simp only [map_add, add_apply, structureForm_swap 𝓘(ℝ, E) G ξ a,
      structureForm_swap 𝓘(ℝ, E) G ξ b, map_neg] at h2 ⊢
    linarith [hξR b hb, h1]
  refine eq_zero_of_bracket_graph Bc hB hsym hpos habel hmax (L := L)
    (fun x hx => hL.2 (hfix x hx))
    (fun x hx y hy => hL.2 (by rw [chartAd_structureForm, hfix x hx, hL.1 hy])) hwL
    (fun y hy => ?_) fun c hc hcL => hcomm c (hL.2 (hfix c hc)) fun a ha => ?_
  · obtain ⟨ul, hul1, hul0⟩ := hLu y hy
    refine ⟨_, hul0, ?_⟩
    rw [add_sub_cancel]
    refine hcomm _ (hL.2 (hπL _)) fun a ha => ?_
    obtain ⟨uo, huo⟩ := hR a ha
    have h := hquad (uo + ul)
    simp only [map_add, hul1, huo, add_zero] at h
    have h' := hquad uo
    rw [huo] at h'
    rwa [h', zero_add] at h
  · obtain ⟨uo, huo⟩ := hR a ha
    simpa [huo] using hlin c hc hcL uo

end Goldman.CompactErgodicity
