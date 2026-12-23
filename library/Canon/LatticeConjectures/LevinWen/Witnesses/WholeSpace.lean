/-
The plaquette operators on all configurations.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.Compression
import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceStep
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LabelKeeping
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LoopNetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NormalisedGauge

/-!
# The plaquette operators on all configurations

A plaquette operator keeps admissibility at every vertex and vanishes on the configurations that
are not admissible at a vertex of its face. So products of two of them have the entries of their
products on the states of a region that contains both faces, whatever the configurations are
elsewhere. Hence they are idempotent and commute on all configurations.

## Main results

* `LatticeConjectures.LevinWenNet.commute_vertexProj_plaquetteOp`: vertex projections
  and plaquette operators commute.
* `LatticeConjectures.LevinWenNet.plaquetteOp_mul_plaquetteOp_apply`: the entries of a
  product of two plaquette operators are those on the states of a region.
* `LatticeConjectures.LevinWenNet.commute_plaquetteOp`, `plaquetteOp_mul_self`: they
  commute and are idempotent.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq F] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
include hΓ

/-- A loop operator keeps admissibility at every vertex, and where it does not vanish both
configurations are admissible at the vertices of its face. -/
theorem isAdmissibleAt_of_loopOp_ne_zero {p : F} {s : M} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ b.1 p s) c' c ≠ 0) :
    (∀ v, T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v) ∧
      ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ b.1 c (Γ.vert d) := by
  classical
  rw [loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply, ite_ne_right_iff] at h
  obtain ⟨hadm, h⟩ := h
  obtain ⟨Ψ, -, hΨ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ite_ne_right_iff, Finset.prod_ne_zero_iff] at hΨ
  obtain ⟨hfuse, hprod⟩ := hΨ
  refine ⟨fun v => ?_, hadm⟩
  obtain ⟨r, ⟨rfl, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  have hne := hprod r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
  by_cases hon : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
  · rw [if_pos hon] at hne
    obtain ⟨x', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨x, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [ite_ne_right_iff] at hne
    simp only [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ]
    exact iff_of_true ⟨x', (isStateAt_iff_localConfig_eq b.2 hΓ hr c' x').1 hne.1.1⟩
      ⟨x, (isStateAt_iff_localConfig_eq b.2 hΓ hr c x).1 hne.1.2⟩
  · rw [if_neg hon, ite_ne_right_iff] at hne
    have hlocal : localConfig Γ b.1 c' (Γ.vert r) = localConfig Γ b.1 c (Γ.vert r) := by
      refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) hne.1
      have hd₁ : Γ.face d ≠ p := fun h => hon ⟨d, h, hd⟩
      have hd₂ : Γ.face (Γ.flip d) ≠ p := fun h => hon
        ⟨Γ.rot.symm d, by rwa [← face_flip_eq], by
          rw [← hd, ← vert_rot_eq Γ (Γ.rot.symm d), Equiv.apply_symm_apply]⟩
      have hsides : Γ.face (b.1 (Γ.edge d)) ≠ p ∧ Γ.face (Γ.flip (b.1 (Γ.edge d))) ≠ p := by
        by_cases ho : b.1 (Γ.edge d) = d
        · rw [ho]
          exact ⟨hd₁, hd₂⟩
        · rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]
          exact ⟨hd₂, hd₁⟩
      obtain ⟨h₁, h₂, h₃⟩ := hfuse (Γ.edge d)
      have e₁ : (Ψ (Γ.edge d)).1 = none := by
        rw [← Option.not_isSome_iff_eq_none, h₁]
        exact hsides.1
      have e₂ : (Ψ (Γ.edge d)).2 = none := by
        rw [← Option.not_isSome_iff_eq_none, h₂]
        exact hsides.2
      rw [e₁, e₂] at h₃
      exact h₃.symm
    simp only [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ, hlocal]

omit hΓ in
/-- An entry of a plaquette operator is the weighted sum of those of its loop operators. -/
theorem plaquetteOp_entry_eq_sum (p : F) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' c =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ *
        ∑ s : M, (T.qdim s : ℂ) *
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ b.1 p s) c' c := by
  simp only [plaquetteOp, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- A plaquette operator keeps admissibility at every vertex, and where it does not vanish both
configurations are admissible at the vertices of its face. -/
theorem isAdmissibleAt_of_plaquetteOp_ne_zero {p : F} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' c ≠ 0) :
    (∀ v, T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v) ∧
      ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ b.1 c (Γ.vert d) := by
  rw [plaquetteOp_entry_eq_sum] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact isAdmissibleAt_of_loopOp_ne_zero hΓ b (right_ne_zero_of_mul hs)

/-- A vertex projection commutes with every plaquette operator. -/
theorem commute_vertexProj_plaquetteOp (v : V) (p : F) :
    Commute (T.vertexProj Γ b v) (T.plaquetteOp Γ b p) := by
  rw [Commute, SemiconjBy]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  ext c' c
  simp only [map_mul, vertexProj, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' c = 0
  · rw [h, mul_zero, zero_mul]
  · rw [if_congr ((isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b h).1 v) rfl rfl, mul_comm]

section Transfer

variable {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
include hR

/-- Between configurations admissible on a region with the sides of the face glued, a plaquette
operator keeps what is outside and has the entry of the plaquette operator of the region between
their states. -/
theorem plaquetteOp_apply_eq_netPlaquette {p : F} (hp : ∀ d, Γ.face d = p → d ∈ gl)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc' : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c' v)
    (hc : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c v) (y₀ : V → State T)
    [Decidable ((∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v))] :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' c =
      if (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
          ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v) then
        netPlaquette T Γ b.1 W gl p (W.piecewise (stateOf T Γ b.1 c') y₀)
          (W.piecewise (stateOf T Γ b.1 c) y₀)
      else 0 := by
  rw [plaquetteOp_entry_eq_sum]
  simp only [loopOp_apply_eq_loopNet hΓ b.2 p _ hR hp hc' hc
    (fun v hv => W.piecewise_eq_of_mem _ y₀ hv) (fun v hv => W.piecewise_eq_of_mem _ y₀ hv)
    fun v hv => by rw [W.piecewise_eq_of_notMem _ _ hv, W.piecewise_eq_of_notMem _ _ hv]]
  split_ifs
  · simp only [netPlaquette, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq F] in
/-- States on a region that agree across its glued edges and show the labels of a configuration on
its other darts are those of a configuration that is the given one off the region. -/
theorem exists_config_of_regionStates {c : (x : E ⊕ V) → T.SiteBasis Γ x} {y : V → State T}
    (hglue : ∀ d ∈ gl, stateLabel Γ b.1 (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
      stateLabel Γ b.1 (y (Γ.vert d)) d)
    (hkeep : ∀ d, d ∉ gl → Γ.vert d ∈ W →
      stateLabel Γ b.1 (y (Γ.vert d)) d = T.dartLabel Γ c (b.1 (Γ.edge d))) :
    ∃ x, (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v ∧ stateOf T Γ b.1 x v = y v) ∧
      (∀ d, d ∉ gl → T.dartLabel Γ x d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → x (Sum.inr v) = c (Sum.inr v) := by
  classical
  let ℓ : ∀ v, T.LocalConfig Γ v := fun v =>
    if v ∈ W then stateConfig Γ b.1 v (y v) else localConfig Γ b.1 c v
  have hℓout : ∀ d, d ∉ gl →
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = T.dartLabel Γ c (b.1 (Γ.edge d)) := by
    intro d hd
    by_cases hdW : Γ.vert d ∈ W
    · simp only [ℓ, if_pos hdW]
      exact hkeep d hd hdW
    · simp only [ℓ, if_neg hdW]
      rfl
  have hdir : ∀ d, d ∉ gl → b.1 (Γ.edge d) ∉ gl := fun d hd h => hd (by
    by_cases ho : b.1 (Γ.edge d) = d
    · rwa [ho] at h
    · rw [b.2.dir_edge_eq_flip ho] at h
      simpa [Γ.flip_flip] using hR.flip_mem _ h)
  obtain ⟨x, hx⟩ := exists_localConfig_eq b.2 T.dual_dual ℓ fun d => by
    by_cases hd : d ∈ gl
    · by_cases ho : b.1 (Γ.edge d) = d
      · rw! [ho]
        rfl
      · rw! [b.2.dir_edge_eq_flip ho]
        simp only [ℓ, if_pos (hR.vert_mem d hd), if_pos (hR.vert_mem _ (hR.flip_mem d hd))]
        exact hglue d hd
    · rw [hℓout d hd, hℓout _ (hdir d hd), b.2.1]
  have hxW : ∀ v ∈ W, localConfig Γ b.1 x v = stateConfig Γ b.1 v (y v) := fun v hv =>
    (hx v).trans (if_pos hv)
  have hadm : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v := fun v hv =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ x v).2 ⟨_, hxW v hv⟩
  refine ⟨x, fun v hv => ⟨hadm v hv, stateConfig_injective b.2 hΓ v
    ((localConfig_eq_stateConfig_stateOf hΓ b.2 (hadm v hv)).symm.trans (hxW v hv))⟩,
    fun d hd => ?_, fun v hv => congrArg Prod.snd ((hx v).trans (if_neg hv))⟩
  have hside : T.dartLabel Γ x (b.1 (Γ.edge d)) = T.dartLabel Γ c (b.1 (Γ.edge d)) :=
    (congrFun (congrArg Prod.fst (hx (Γ.vert d))) ⟨d, rfl⟩).trans (hℓout d hd)
  by_cases ho : b.1 (Γ.edge d) = d
  · simpa [ho] using hside
  · have e : Γ.flip (b.1 (Γ.edge d)) = d := by rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]
    rw [← e, dartLabel_flip, dartLabel_flip, hside]

/-- Between configurations admissible on a region with the sides of two faces glued, the product
of their plaquette operators keeps what is outside and has the entry of the product of those of
the region between their states. -/
theorem plaquetteOp_mul_plaquetteOp_apply {p q : F} (hp : ∀ d, Γ.face d = p → d ∈ gl)
    (hq : ∀ d, Γ.face d = q → d ∈ gl) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc' : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c' v) (hc : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c v)
    (y₀ : V → State T)
    [Decidable ((∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v))] :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b q)) c' c =
      if (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
          ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v) then
        (netPlaquette T Γ b.1 W gl p * netPlaquette T Γ b.1 W gl q)
          (W.piecewise (stateOf T Γ b.1 c') y₀) (W.piecewise (stateOf T Γ b.1 c) y₀)
      else 0 := by
  classical
  have hmid : ∀ x, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b q) x c ≠ 0 →
      ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v := fun x hx v hv =>
    ((isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b hx).1 v).2 (hc v hv)
  -- the terms of a configuration between the two
  have hterm : ∀ x, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' x *
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b q) x c ≠ 0 →
      (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v) ∧
      ((∀ d, d ∉ gl → T.dartLabel Γ x d = T.dartLabel Γ c d) ∧
        ∀ v, v ∉ W → x (Sum.inr v) = c (Sum.inr v)) ∧
      ((∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ x d) ∧
        ∀ v, v ∉ W → c' (Sum.inr v) = x (Sum.inr v)) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) c' x *
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b q) x c =
        netPlaquette T Γ b.1 W gl p (W.piecewise (stateOf T Γ b.1 c') y₀)
          (W.piecewise (stateOf T Γ b.1 x) y₀) *
        netPlaquette T Γ b.1 W gl q (W.piecewise (stateOf T Γ b.1 x) y₀)
          (W.piecewise (stateOf T Γ b.1 c) y₀) := by
    intro x hne
    obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hne
    have hx := hmid x hB
    rw [plaquetteOp_apply_eq_netPlaquette hΓ b hR hp hc' hx y₀, ite_ne_right_iff] at hA
    rw [plaquetteOp_apply_eq_netPlaquette hΓ b hR hq hx hc y₀, ite_ne_right_iff] at hB
    exact ⟨hx, hB.1, hA.1, by rw [plaquetteOp_apply_eq_netPlaquette hΓ b hR hp hc' hx y₀,
      plaquetteOp_apply_eq_netPlaquette hΓ b hR hq hx hc y₀, if_pos hA.1, if_pos hB.1]⟩
  by_cases hsame : (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ c d) ∧
      ∀ v, v ∉ W → c' (Sum.inr v) = c (Sum.inr v)
  swap
  · rw [if_neg hsame, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => by_contra fun hne => hsame ?_
    obtain ⟨-, hB, hA, -⟩ := hterm x hne
    exact ⟨fun d hd => (hA.1 d hd).trans (hB.1 d hd), fun v hv => (hA.2 v hv).trans (hB.2 v hv)⟩
  rw [if_pos hsame, Matrix.mul_apply, Matrix.mul_apply]
  have hlab : ∀ {x : (x : E ⊕ V) → T.SiteBasis Γ x}, (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v) →
      ∀ d, Γ.vert d ∈ W →
        stateLabel Γ b.1 (W.piecewise (stateOf T Γ b.1 x) y₀ (Γ.vert d)) d =
          T.dartLabel Γ x (b.1 (Γ.edge d)) := fun hx d hd => by
    rw [W.piecewise_eq_of_mem _ y₀ hd]
    exact stateLabel_stateOf hΓ b.2 (hx _ hd)
  refine Finset.sum_bij_ne_zero (fun x _ _ => W.piecewise (stateOf T Γ b.1 x) y₀)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun x _ hne => (hterm x hne).2.2.2)
  · intro x _ hx z _ hz heq
    obtain ⟨hx₁, ⟨hx₂, hx₃⟩, -⟩ := hterm x hx
    obtain ⟨hz₁, ⟨hz₂, hz₃⟩, -⟩ := hterm z hz
    refine localConfig_injective b.2 (funext fun v => ?_)
    by_cases hv : v ∈ W
    · have h := congrFun heq v
      rw [W.piecewise_eq_of_mem _ y₀ hv, W.piecewise_eq_of_mem _ y₀ hv] at h
      change localConfig Γ b.1 x v = localConfig Γ b.1 z v
      rw [localConfig_eq_stateConfig_stateOf hΓ b.2 (hx₁ v hv),
        localConfig_eq_stateConfig_stateOf hΓ b.2 (hz₁ v hv), h]
    · refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) ((hx₃ v hv).trans (hz₃ v hv).symm)
      have hd' : b.1 (Γ.edge d) ∉ gl := fun h =>
        hv (hd ▸ hR.vert_mem _ ((hR.dir_edge_mem_iff b.2 d).1 h))
      exact (hx₂ _ hd').trans (hz₂ _ hd').symm
  · intro y _ hy
    set y₁ := W.piecewise (stateOf T Γ b.1 c) y₀ with hy₁
    obtain ⟨hyp, hyq⟩ := mul_ne_zero_iff.1 hy
    have hkeep : ∀ d, d ∉ gl → Γ.vert d ∈ W →
        stateLabel Γ b.1 (y (Γ.vert d)) d = T.dartLabel Γ c (b.1 (Γ.edge d)) := by
      intro d hd hdW
      rw [← hlab hc d hdW]
      exact keepsLabels_netPlaquette hΓ b.2 W gl q y y₁ hyq d
        ⟨hdW, fun e => hd (hq d e), fun e => hd (hR.flip_mem_iff.1 (hq _ e))⟩
    have hglue : ∀ d ∈ gl, stateLabel Γ b.1 (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
        stateLabel Γ b.1 (y (Γ.vert d)) d := by
      intro d hd
      simp only [netPlaquette, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hyq
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hyq)
      exact regionLabel_flip_of_loopNet_ne_zero b.2 hΓ hR (right_ne_zero_of_mul hs) hd
    obtain ⟨x, hxW, hxc⟩ := exists_config_of_regionStates hΓ b hR hglue hkeep
    have hadm := fun v hv => (hxW v hv).1
    have hxy : W.piecewise (stateOf T Γ b.1 x) y₀ = y := funext fun v => by
      by_cases hv : v ∈ W
      · rw [W.piecewise_eq_of_mem _ y₀ hv, (hxW v hv).2]
      · rw [W.piecewise_eq_of_notMem _ _ hv,
          (isLocalOn_netPlaquette T Γ b.1 W gl q).1 _ _ hyq v hv, hy₁,
          W.piecewise_eq_of_notMem _ _ hv]
    refine ⟨x, Finset.mem_univ _, ?_, hxy⟩
    have hc'x : (∀ d, d ∉ gl → T.dartLabel Γ c' d = T.dartLabel Γ x d) ∧
        ∀ v, v ∉ W → c' (Sum.inr v) = x (Sum.inr v) :=
      ⟨fun d hd => (hsame.1 d hd).trans (hxc.1 d hd).symm,
        fun v hv => (hsame.2 v hv).trans (hxc.2 v hv).symm⟩
    rw [plaquetteOp_apply_eq_netPlaquette hΓ b hR hp hc' hadm y₀,
      plaquetteOp_apply_eq_netPlaquette hΓ b hR hq hadm hc y₀, if_pos hc'x, if_pos hxc, hxy]
    exact hy

end Transfer

/-- The plaquette operators commute on all configurations. -/
theorem commute_plaquetteOp (p q : F) :
    Commute (T.plaquetteOp Γ b p) (T.plaquetteOp Γ b q) := by
  classical
  rw [Commute, SemiconjBy]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  ext c' c
  simp only [map_mul]
  set W := regionVerts Γ {p, q}
  set gl := regionDarts Γ {p, q}
  have hR : IsRegion Γ W gl := isRegion_of_faces Γ _
  have hp : ∀ d, Γ.face d = p → d ∈ gl := fun d hd =>
    mem_regionDarts_of_mem Γ (by simp) (Or.inl hd)
  have hq : ∀ d, Γ.face d = q → d ∈ gl := fun d hd =>
    mem_regionDarts_of_mem Γ (by simp) (Or.inl hd)
  have hW : ∀ v ∈ W, ∃ d, (Γ.face d = p ∨ Γ.face d = q) ∧ Γ.vert d = v := fun v hv => by
    simpa [W, regionVerts] using hv
  by_cases hadm : (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c' v) ∧ ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c v
  · let y₀ : V → State T := fun _ => (unitBond T T.one).1
    rw [plaquetteOp_mul_plaquetteOp_apply hΓ b hR hp hq hadm.1 hadm.2 y₀,
      plaquetteOp_mul_plaquetteOp_apply hΓ b hR hq hp hadm.1 hadm.2 y₀]
    rw [(commute_netPlaquette (isNormalisedGauge_bondGauge T) hΓ b.2 hR hp).eq]
  · have hzero : ∀ {p' q' : F}, ({p', q'} : Finset F) = {p, q} →
        ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p') *
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b q')) c' c = 0 := by
      intro p' q' hpq
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => by_contra fun hne => hadm ?_
      obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨hA₁, hA₂⟩ := isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b hA
      obtain ⟨hB₁, hB₂⟩ := isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b hB
      have hc : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c v := fun v hv => by
        obtain ⟨d, hd, rfl⟩ := hW v hv
        have hd' : Γ.face d ∈ ({p', q'} : Finset F) := by
          rw [hpq]
          simpa using hd
        rcases Finset.mem_insert.1 hd' with e | e
        · exact (hB₁ _).1 (hA₂ d e)
        · exact hB₂ d (Finset.mem_singleton.1 e)
      exact ⟨fun v hv => (hA₁ v).2 ((hB₁ v).2 (hc v hv)), hc⟩
    rw [hzero rfl, hzero (Finset.pair_comm q p)]

/-- A plaquette operator is idempotent on all configurations. -/
theorem plaquetteOp_mul_self (p : F) :
    T.plaquetteOp Γ b p * T.plaquetteOp Γ b p = T.plaquetteOp Γ b p := by
  classical
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  ext c' c
  simp only [map_mul]
  set W := regionVerts Γ {p}
  set gl := regionDarts Γ {p}
  have hR : IsRegion Γ W gl := isRegion_of_faces Γ _
  have hp : ∀ d, Γ.face d = p → d ∈ gl := fun d hd =>
    mem_regionDarts_of_mem Γ (by simp) (Or.inl hd)
  by_cases hadm : (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c' v) ∧ ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 c v
  · let y₀ : V → State T := fun _ => (unitBond T T.one).1
    rw [plaquetteOp_mul_plaquetteOp_apply hΓ b hR hp hp hadm.1 hadm.2 y₀,
      plaquetteOp_apply_eq_netPlaquette hΓ b hR hp hadm.1 hadm.2 y₀]
    rw [netPlaquette_mul_self (isNormalisedGauge_bondGauge T) hΓ b.2 hR hp]
  · have hone : ∀ x x', (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) x' x ≠ 0 →
        (∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x' v) ∧ ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v := by
      intro x x' hne
      obtain ⟨h₁, h₂⟩ := isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b hne
      have hx : ∀ v ∈ W, T.IsAdmissibleAt Γ b.1 x v := fun v hv => by
        obtain ⟨d, hd, rfl⟩ : ∃ d, Γ.face d = p ∧ Γ.vert d = v := by
          simpa [W, regionVerts] using hv
        exact h₂ d hd
      exact ⟨fun v hv => (h₁ v).2 (hx v hv), hx⟩
    rw [by_contra fun hne => hadm (hone c c' hne), Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => by_contra fun hne => hadm ?_
    obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hne
    exact ⟨(hone x c' hA).1, (hone c x hB).2⟩

end LatticeConjectures.LevinWenNet
