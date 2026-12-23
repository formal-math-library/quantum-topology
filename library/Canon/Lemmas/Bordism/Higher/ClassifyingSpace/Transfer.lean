/-
Two reembeddings with the same image compare their families.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.ImageInverse

/-!
# Reembeddings with the same image

Two families of bordisms with reembeddings that have the same image are isomorphic: the comparison
map takes the reembeddings of one family to reembeddings of the other.

## Main results

* `HigherBord.IsReembedding.exists_transfer`: the comparison map.
-/

open Filter Topology Set
open scoped ContDiff

namespace HigherBord

variable {r s n d l : ℕ} {k : Fin d → ℕ}

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}
  {τ : PBordSimplex s n d k l} {ψ : Total s d l → PointInf d}
  {ψ' : Total s d l → (Fin s → ℝ) × (Fin d → ℝ) → PointInf d}

/-- The derivative of a reembedding takes zero to zero. -/
theorem deriv_zero (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) : φ' x 0 = 0 := by
  have key : ∀ {g : Total r d l → ℝ} {g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ},
      IsSmoothAlong σ.M g g' → g' x 0 = 0 := fun hg => by
    obtain ⟨G, -, hG⟩ := hg x hx
    exact ((hG.self_of_nhds x hx rfl).2 0 (zero_mem _)).trans (map_zero _)
  exact Prod.ext (funext fun i => key (h.smooth_fst i)) (funext fun a => key (h.smooth_snd a))

/-- The derivative of a reembedding is injective. -/
theorem injOn_deriv (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) :
    InjOn (φ' x) (verticalSpace σ.M x) := fun v hv w hw hvw => by
  obtain ⟨N, hN⟩ := h.finite
  exact h.injOn_truncate hN rfl hx hv hw (congrArg (PointInf.truncate _) hvw)

/-- A reembedding keeps the part of a family below an interval. -/
theorem lt_iff (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) (a : Fin d)
    (j : Fin (k a + 1)) : (φ x).2 a < (σ.I a).a j x.2.2 ↔ x.2.1 a < (σ.I a).a j x.2.2 := by
  refine ⟨fun h' => not_le.1 fun h₁ => ?_, h.below a j x hx⟩
  rcases le_or_gt (x.2.1 a) ((σ.I a).b j x.2.2) with h₂ | h₂
  · exact not_le.2 h' (h₁.trans_eq (h.cut a j x hx h₁ h₂ a le_rfl).1.symm)
  · exact lt_asymm h' (((σ.I a).lt j _).trans (h.above a j x hx h₂))

/-- A reembedding keeps the part of a family above an interval. -/
theorem gt_iff (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) (a : Fin d)
    (j : Fin (k a + 1)) : (σ.I a).b j x.2.2 < (φ x).2 a ↔ (σ.I a).b j x.2.2 < x.2.1 a := by
  refine ⟨fun h' => not_le.1 fun h₁ => ?_, h.above a j x hx⟩
  rcases lt_or_ge (x.2.1 a) ((σ.I a).a j x.2.2) with h₂ | h₂
  · exact lt_asymm h' ((h.below a j x hx h₂).trans ((σ.I a).lt j _))
  · exact not_le.2 h' ((h.cut a j x hx h₂ h₁ a le_rfl).1.trans_le h₁)

/-- **Reembeddings with the same image**: the point of one family with the same image as a point of
the other depends smoothly on it, and so does the vertical vector. -/
theorem exists_transfer (hφ : IsReembedding σ φ φ') (hψ : IsReembedding τ ψ ψ')
    (h : (fun x => (φ x, x.2.2)) '' σ.M = (fun y => (ψ y, y.2.2)) '' τ.M) :
    ∃ (θ : Total r d l → Total s d l)
      (θ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → (Fin s → ℝ) × (Fin d → ℝ)),
      (∀ x ∈ σ.M, θ x ∈ τ.M ∧ (θ x).2.2 = x.2.2 ∧ ψ (θ x) = φ x ∧ ∀ v ∈ verticalSpace σ.M x,
        θ' x v ∈ verticalSpace τ.M (θ x) ∧ ψ' (θ x) (θ' x v) = φ' x v) ∧
      ∀ {g : Total s d l → ℝ} {g' : Total s d l → (Fin s → ℝ) × (Fin d → ℝ) → ℝ},
        IsSmoothAlong τ.M g g' →
          IsSmoothAlong σ.M (fun x => g (θ x)) fun x v => g' (θ x) (θ' x v) := by
  classical
  obtain ⟨N₁, hN₁⟩ := hφ.finite
  obtain ⟨N₂, hN₂⟩ := hψ.finite
  obtain ⟨R, hR⟩ : ∃ R, R = N₁ + N₂ + (r + d + 1 - n) + (s + d + 1 - n) := ⟨_, rfl⟩
  have hR₁ : R = (N₁ + N₂ + (s + d + 1 - n)) + (r + d + 1 - n) := by omega
  have hR₂ : R = (N₁ + N₂ + (r + d + 1 - n)) + (s + d + 1 - n) := by omega
  replace hN₁ : ∀ i, N₁ + N₂ + (s + d + 1 - n) ≤ i → ∀ x ∈ σ.M,
    (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0 := fun i hi => hN₁ i (by omega)
  replace hN₂ : ∀ i, N₁ + N₂ + (r + d + 1 - n) ≤ i → ∀ x ∈ τ.M,
    (ψ x).1 i = 0 ∧ ∀ v ∈ verticalSpace τ.M x, (ψ' x v).1 i = 0 := fun i hi => hN₂ i (by omega)
  have hM : (hφ.image hN₁ hR₁).M = (hψ.image hN₂ hR₂).M := by
    exact (image_image (fun p : PointInf d × ExtSimplex l => (((p.1.truncate R).1,
      (p.1.truncate R).2, p.2) : Total R d l)) _ σ.M).symm.trans
        ((congrArg _ h).trans (image_image _ _ _))
  have hpt : ∀ x ∈ σ.M, ∃ y ∈ τ.M, y.2.2 = x.2.2 ∧ ψ y = φ x := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := h.subset ⟨x, hx, rfl⟩
    exact ⟨y, hy, (congrArg Prod.snd hyx :), (congrArg Prod.fst hyx :)⟩
  have : Nonempty (Total s d l) := ⟨0, 0, ExtSimplex.vertex 0⟩
  choose! θ hθ hθs hθφ using hpt
  have himg : ∀ x ∈ σ.M, imageMap R ψ (θ x) = imageMap R φ x := fun x hx => by
    simp only [imageMap, hθφ x hx, hθs x hx]
  have hvec : ∀ x ∈ σ.M, ∀ v ∈ verticalSpace σ.M x, ∃ w ∈ verticalSpace τ.M (θ x),
      ψ' (θ x) w = φ' x v := fun x hx v hv => by
    have h₁ := (hφ.mem_verticalSpace_image hN₁ hR₁ hx _).2 ⟨v, hv, rfl⟩
    rw [hM, ← himg x hx] at h₁
    obtain ⟨w, hw, hwv⟩ := (hψ.mem_verticalSpace_image hN₂ hR₂ (hθ x hx) _).1 h₁
    refine ⟨w, hw, Prod.ext (funext fun i => ?_) (congrArg Prod.snd hwv :)⟩
    by_cases hi : i < R
    · exact congrFun (congrArg Prod.fst hwv) ⟨i, hi⟩
    · rw [(hN₂ i (by omega) _ (hθ x hx)).2 w hw, (hN₁ i (by omega) x hx).2 v hv]
  choose! θ' hθ' hθ'φ using hvec
  refine ⟨θ, θ', fun x hx => ⟨hθ x hx, hθs x hx, hθφ x hx, fun v hv =>
    ⟨hθ' x hx v hv, hθ'φ x hx v hv⟩⟩, fun {g g'} hg x hx => ?_⟩
  obtain ⟨Φ, hΦ, -, -, hΦx, -⟩ := hφ.exists_immersion hN₁ hR₁ hx
  obtain ⟨Ψ, hΨ, hΨx⟩ := hψ.exists_inverse hN₂ hR₂ (hθ x hx)
  obtain ⟨G, hG, hGx⟩ := hg (θ x) (hθ x hx)
  refine ⟨G ∘ Ψ ∘ Φ, hG.comp (hΨ.comp hΦ), ?_⟩
  have h₀ : Φ x.toAmbient = (imageMap R ψ (θ x)).toAmbient :=
    (hΦx.self_of_nhds x hx rfl).1.trans (congrArg Total.toAmbient (himg x hx).symm)
  have h₁ : Ψ (Φ x.toAmbient) = (θ x).toAmbient := by
    rw [h₀]
    exact (hΨx.self_of_nhds _ (hθ x hx) rfl).1
  rw [← h₀] at hΨx
  rw [← h₁] at hGx
  filter_upwards [hΦx, hΦ.continuous.continuousAt.eventually hΨx,
    (hΨ.comp hΦ).continuous.continuousAt.eventually hGx] with e he₁ he₂ he₃ y hy hye
  obtain ⟨h₂, h₃⟩ := he₁ y hy hye
  obtain ⟨h₄, h₅⟩ := he₂ (θ y) (hθ y hy) ((congrArg Total.toAmbient (himg y hy)).trans h₂.symm)
  obtain ⟨h₆, h₇⟩ := he₃ (θ y) (hθ y hy) h₄.symm
  refine ⟨h₆, fun v hv => (h₇ _ (hθ' y hy v hv)).trans ?_⟩
  rw [fderiv_comp _ (hG.differentiable (by simp) _) ((hΨ.comp hΦ).differentiable (by simp) _),
    fderiv_comp _ (hΨ.differentiable (by simp) _) (hΦ.differentiable (by simp) _)]
  have h₈ := h₅ _ (hθ' y hy v hv)
  rw [hθ'φ y hy v hv, ← h₃ v hv] at h₈
  exact congrArg _ h₈.symm

/-- A reembedding of one of two families with a common image gives one of the other. -/
theorem transfer (hφ : IsReembedding σ φ φ') (hψ : IsReembedding τ ψ ψ') (hI : σ.I = τ.I)
    {θ : Total r d l → Total s d l}
    {θ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → (Fin s → ℝ) × (Fin d → ℝ)}
    (hθ : ∀ x ∈ σ.M, θ x ∈ τ.M ∧ (θ x).2.2 = x.2.2 ∧ ψ (θ x) = φ x ∧ ∀ v ∈ verticalSpace σ.M x,
      θ' x v ∈ verticalSpace τ.M (θ x) ∧ ψ' (θ x) (θ' x v) = φ' x v)
    (hs : ∀ {g : Total s d l → ℝ} {g' : Total s d l → (Fin s → ℝ) × (Fin d → ℝ) → ℝ},
      IsSmoothAlong τ.M g g' → IsSmoothAlong σ.M (fun x => g (θ x)) fun x v => g' (θ x) (θ' x v))
    {χ : Total s d l → PointInf d} {χ' : Total s d l → (Fin s → ℝ) × (Fin d → ℝ) → PointInf d}
    (hχ : IsReembedding τ χ χ') :
    IsReembedding σ (fun x => χ (θ x)) fun x v => χ' (θ x) (θ' x v) where
  smooth_fst i := hs (hχ.smooth_fst i)
  smooth_snd a := hs (hχ.smooth_snd a)
  finite := by
    obtain ⟨N, hN⟩ := hχ.finite
    exact ⟨N, fun i hi x hx => ⟨(hN i hi _ (hθ x hx).1).1, fun v hv =>
      (hN i hi _ (hθ x hx).1).2 _ ((hθ x hx).2.2.2 v hv).1⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := hχ.bounded
    exact ⟨C, fun x hx => hC _ (hθ x hx).1⟩
  injective x hx y hy hxy h := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hθ x hx
    obtain ⟨h₄, h₅, h₆, -⟩ := hθ y hy
    have := hχ.injective _ h₁ _ h₄ (h₂.trans (hxy.trans h₅.symm)) h
    exact hφ.injective x hx y hy hxy (h₃.symm.trans ((congrArg ψ this).trans h₆))
  immersive x hx v hv h := by
    obtain ⟨h₁, -, -, h₂⟩ := hθ x hx
    have h₃ := hχ.immersive _ h₁ _ (h₂ v hv).1 h
    refine hφ.immersive x hx v hv ((h₂ v hv).2.symm.trans ?_)
    rw [h₃, hψ.deriv_zero h₁]
  cut a j x hx h₁ h₂ b hb := by
    obtain ⟨h₃, h₄, h₅, h₆⟩ := hθ x hx
    have h₇ := hφ.cut a j x hx h₁ h₂
    have h₈ : (τ.I a).a j (θ x).2.2 ≤ (θ x).2.1 a := by
      refine not_lt.1 fun h' => ?_
      rw [← hψ.lt_iff h₃, h₄, h₅, (h₇ a le_rfl).1, ← hI] at h'
      exact not_le.2 h' h₁
    have h₉ : (θ x).2.1 a ≤ (τ.I a).b j (θ x).2.2 := by
      refine not_lt.1 fun h' => ?_
      rw [← hψ.gt_iff h₃, h₄, h₅, (h₇ a le_rfl).1, ← hI] at h'
      exact not_le.2 h' h₂
    have hc := hχ.cut a j _ h₃ h₈ h₉ b hb
    have hd := hψ.cut a j _ h₃ h₈ h₉ b hb
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hc.1, ← hd.1, h₅, (h₇ b hb).1]
    · rw [hc.2 _ (h₆ v hv).1, ← hd.2 _ (h₆ v hv).1, (h₆ v hv).2, (h₇ b hb).2 v hv]
  below a j x hx h := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hθ x hx
    rw [← hφ.lt_iff hx, ← h₃, ← h₂, hI, hψ.lt_iff h₁, ← hχ.lt_iff h₁] at h
    rwa [hI, ← h₂]
  above a j x hx h := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hθ x hx
    rw [← hφ.gt_iff hx, ← h₃, ← h₂, hI, hψ.gt_iff h₁, ← hχ.gt_iff h₁] at h
    rwa [hI, ← h₂]

end IsReembedding

end HigherBord
