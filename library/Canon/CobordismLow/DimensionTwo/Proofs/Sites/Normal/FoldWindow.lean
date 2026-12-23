import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldNear
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.PatchNear

/-!
# Fold forms pass from windows to neighbourhoods

A part with a fold form in a window of a family at one parameter carries, around each compact set
of its points, a part of the family with that form: the patch extends to the parameters nearby and
is there brought to the form again.

## Main results

* `CobordismLow.Sites.IsPatchOf.comp`: a patch in other coordinates.
* `CobordismLow.Sites.exists_fold_patch_near`: fold times at one parameter give fold patches.
* `CobordismLow.Sites.IsPatchOf.exists_fold_window`, `CobordismLow.Sites.IsFoldForm.exists_window`
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.Sites

variable {N l : ℕ} {M W : Set (Point 2 l)}
  {dom D : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- A patch read in other coordinates is a patch. -/
theorem IsPatchOf.comp (h : IsPatchOf M W D φ)
    {ξ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → Fin 2 → ℝ} (hdom : IsOpen dom)
    (hξ : IsSmoothAlongFibres ξ dom) (hbij : BijOn (fun q ↦ (ξ q, q.2)) dom D)
    (himm : ∀ q ∈ dom, Function.Injective (fibreDeriv ξ q)) :
    IsPatchOf M W dom fun q ↦ φ (ξ q, q.2) where
  isOpen := hdom
  smooth := h.smooth.comp hξ hdom h.isOpen hbij.mapsTo
  injOn a ha b hb hab := hbij.injOn ha hb (h.injOn (hbij.mapsTo ha) (hbij.mapsTo hb) hab)
  injective_fibreDeriv q hq := by
    rw [show fibreDeriv (fun q ↦ φ (ξ q, q.2)) q =
      (fibreDeriv φ (ξ q, q.2)).comp (fibreDeriv ξ q) from
      (HasFDerivAt.comp (g := fun e ↦ φ (e, q.2)) q.1 (h.smooth.hasFDerivAt (hbij.mapsTo hq))
        (hξ.hasFDerivAt hq)).fderiv]
    exact (h.injective_fibreDeriv _ (hbij.mapsTo hq)).comp (himm q hq)
  image_eq := by
    rw [← h.image_eq, ← hbij.image_eq, image_image]

/-- A parametrised part whose times at one parameter are a fold has, near a compact set of its
coordinates, a patch with fold times at the parameters nearby; at the parameter the points and
critical values stay. -/
theorem exists_fold_patch_near {x : Canon.TopologicalSimplex l}
    {U : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
    {ψ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)} (hU : IsOpen U)
    (hψ : IsSmoothAlongFibres ψ U)
    (hpatch : ∀ D ⊆ U, IsOpen D → ∃ W, IsOpen W ∧ IsPatchOf M W D ψ)
    {C : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hCU : ∀ e ∈ C, (e, x) ∈ U)
    {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) {ε κ : ℝ} (hε : ε = 1 ∨ ε = -1) {r : ℕ}
    (hm₀r : ∀ X, 0 < κ * iteratedDeriv r m₀ X)
    (ht : ∀ e, (e, x) ∈ U →
      (ψ (e, x)).2 0 = e 0 ∧ (ψ (e, x)).2 1 = m₀ (e 0) + ε * e 1 ^ 2) :
    ∃ (W : Set (Point 2 l)) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l))
      (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ))
      (μ : ℝ × Canon.TopologicalSimplex l → ℝ),
      IsOpen W ∧ IsPatchOf M W dom φ ∧ IsSmoothAlongFibres μ univ ∧
      (∀ s X, 0 < κ * iteratedDeriv r (fun X ↦ μ (X, s)) X) ∧
      (∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2) ∧
      (∀ X, μ (X, x) = m₀ X) ∧ (∀ e, (e, x) ∈ dom → (e, x) ∈ U ∧ φ (e, x) = ψ (e, x)) ∧
      ∀ e ∈ C, (e, x) ∈ dom := by
  -- the times in coordinates of pairs
  let u := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let pr : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (u : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  let U' := {q : (ℝ × ℝ) × Canon.TopologicalSimplex l | (u.symm q.1, q.2) ∈ U}
  have hT : IsSmoothAlongFibres (fun q ↦ pr (ψ (u.symm q.1, q.2))) U' :=
    (hψ.comp_right hU (u.symm : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ))).comp_left pr
  obtain ⟨H, μ, hHU, hCH, hH2, hHs, hHimm, hμ, hμr, hμx, hHx, hHeq⟩ :=
    DimensionTwo.exists_fold_near (T := fun q ↦ pr (ψ (u.symm q.1, q.2))) (U := U')
      (hU.preimage (by fun_prop)) hT (hC.image u.continuous) (x := x)
      (by rintro _ ⟨e, he, rfl⟩; simpa [U'] using hCU e he)
      hm₀ hε (fun e he ↦ Prod.ext (ht (u.symm e) he).1 (ht (u.symm e) he).2) hm₀r
  -- the patch in the new coordinates
  let D := {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l | (u q.1, q.2) ∈ H.source}
  let dom := {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l | (u q.1, q.2) ∈ H.target}
  let ξ := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l ↦
    u.symm (H.symm (u q.1, q.2)).1
  have hdom : IsOpen dom := H.open_target.preimage (by fun_prop)
  have hξ : IsSmoothAlongFibres ξ dom :=
    (hHs.comp_right H.open_target (u : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ)).comp_left
      (u.symm : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ))
  have hback : ∀ y ∈ H.target, H.symm y = ((H.symm y).1, y.2) := fun y hy ↦
    Prod.ext rfl (by rw [← hH2 _ (H.map_target hy), H.right_inv hy])
  have hDU : D ⊆ U := fun q hq ↦ by simpa [U'] using hHU hq
  obtain ⟨W', hW', hWp⟩ := hpatch D hDU (H.open_source.preimage (by fun_prop))
  have hbij : BijOn (fun q ↦ (ξ q, q.2)) dom D := by
    refine ⟨fun q hq ↦ ?_, fun q hq q' hq' he ↦ ?_, fun q hq ↦ ?_⟩
    · show (u (u.symm (H.symm (u q.1, q.2)).1), q.2) ∈ H.source
      rw [ContinuousLinearEquiv.apply_symm_apply, ← hback _ hq]
      exact H.map_target hq
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 he
      refine Prod.ext (u.injective ?_) e₂
      exact congrArg Prod.fst (H.symm.injOn hq hq' (by
        rw [hback _ hq, hback _ hq', u.symm.injective e₁, show q.2 = q'.2 from e₂]))
    · have hm := H.map_source hq
      have e : H (u q.1, q.2) = ((H (u q.1, q.2)).1, q.2) := Prod.ext rfl (hH2 _ hq)
      refine ⟨(u.symm (H (u q.1, q.2)).1, q.2), ?_, Prod.ext ?_ rfl⟩
      · show (u (u.symm _), q.2) ∈ H.target
        rwa [ContinuousLinearEquiv.apply_symm_apply, ← e]
      · show u.symm (H.symm (u (u.symm _), q.2)).1 = q.1
        rw [ContinuousLinearEquiv.apply_symm_apply, ← e, H.left_inv hq,
          ContinuousLinearEquiv.symm_apply_apply]
  have himm : ∀ q ∈ dom, Function.Injective (fibreDeriv ξ q) := fun q hq ↦ by
    have hd : fibreDeriv ξ q = (u.symm : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ)).comp
        ((fibreDeriv (fun y ↦ (H.symm y).1) (u q.1, q.2)).comp
          (u : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ)) :=
      ((u.symm : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ)).hasFDerivAt.comp q.1
        (HasFDerivAt.comp (g := fun e ↦ (H.symm (e, q.2)).1) q.1
          (hHs.hasFDerivAt (q := (u q.1, q.2)) hq)
          (u : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ).hasFDerivAt)).fderiv
    rw [hd]
    exact u.symm.injective.comp ((hHimm _ hq).comp u.injective)
  have hsame : ∀ e, (e, x) ∈ dom → (e, x) ∈ D ∧ ξ (e, x) = e := fun e he ↦ by
    have hm := H.map_target he
    rw [hback _ he] at hm
    have h₁ := hHx _ hm
    rw [← hback _ he, H.right_inv he] at h₁
    have h₂ : H.symm (u e, x) = (u e, x) := h₁.symm
    refine ⟨?_, ?_⟩
    · show (u e, x) ∈ H.source
      exact h₂ ▸ H.map_target he
    · show u.symm (H.symm (u e, x)).1 = e
      rw [h₂, ContinuousLinearEquiv.symm_apply_apply]
  have hCD : ∀ e ∈ C, (e, x) ∈ dom := fun e he ↦ by
    have hm := hCH _ (mem_image_of_mem _ he)
    show (u e, x) ∈ H.target
    rw [← hHx _ hm]
    exact H.map_source hm
  refine ⟨W', dom, _, μ, hW', hWp.comp hdom hξ hbij himm, hμ, hμr, fun q hq ↦ ?_, hμx,
    fun e he ↦ ?_, hCD⟩
  · have e := hHeq (u q.1, q.2) hq
    rw [hback _ hq] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · obtain ⟨hD', hξe⟩ := hsame e he
    exact ⟨hDU hD', congrArg (fun z ↦ ψ (z, x)) hξe⟩

variable {F : FieldType 2} {m m' : ℕ} {k k' : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure F) m k a} {x : Canon.TopologicalSimplex a.len}
  {c : Tower.Scale 0} {j : ℕ}
  {ρ : StructuredFamily (fieldStructure F) m' k' (SimplexCategory.mk 0)}

variable {N₀ : ℕ} {V : Set (Point 2 0)}
  {dom₀ : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex 0)}
  {φ₀ : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 → (Fin N₀ → ℝ) × (Fin 2 → ℝ)}
  {μ₀ : ℝ × Canon.TopologicalSimplex 0 → ℝ} {ε κ : ℝ} {r : ℕ}

/-- A fold in a window carries, around a compact set of its points, to a fold in the family: at
the parameter the coordinates, points and critical values are the same, and a derivative of the
critical values with a sign keeps it at all parameters. -/
theorem IsPatchOf.exists_fold_window (hε : ε = 1 ∨ ε = -1)
    (hw : Tower.IsWindowAt σ x c j ρ) (pt : Canon.TopologicalSimplex 0)
    (hφ₀ : IsPatchOf ρ.family.total V dom₀ φ₀) (hμ₀ : IsSmoothAlongFibres μ₀ univ)
    (hμR : ∀ X, 0 < κ * iteratedDeriv r (fun X ↦ μ₀ (X, pt)) X)
    (ht : ∀ q ∈ dom₀, (φ₀ q).2 0 = q.1 0 ∧ (φ₀ q).2 1 = μ₀ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {K : Set (Point 2 a.len)} (hK : IsCompact K)
    (hKV : ∀ z ∈ K, z.2 = x ∧ ((z.1, pt) : Point 2 0) ∈ V ∩ ρ.family.total) :
    ∃ (N : ℕ) (W' : Set (Point 2 a.len))
      (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
      (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ))
      (μ : ℝ × Canon.TopologicalSimplex a.len → ℝ) (C : Set (Fin 2 → ℝ)),
      IsOpen W' ∧ K ⊆ W' ∧ IsPatchOf σ.family.total W' dom φ ∧ IsSmoothAlongFibres μ univ ∧
      (∀ s X, 0 < κ * iteratedDeriv r (fun X ↦ μ (X, s)) X) ∧
      (∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2) ∧
      (∀ X, μ (X, x) = μ₀ (X, pt)) ∧
      (∀ e, (e, x) ∈ dom →
        (e, pt) ∈ dom₀ ∧ inclLinear 2 N (φ (e, x)) = inclLinear 2 N₀ (φ₀ (e, pt))) ∧
      IsCompact C ∧ (∀ e ∈ C, (e, x) ∈ dom) ∧
        ∀ z ∈ K, ∃ e ∈ C, inclPoint N (φ (e, x), x) = z := by
  obtain ⟨N, U, ψ, C, hU, hC, hCU, hψ, -, -, hψx, hKC, hpatch⟩ :=
    hφ₀.exists_near hw pt hK hKV
  obtain ⟨W', dom, φ, μ, hW', hφ, hμ, hμr, ht', hμx, hφx, hCd⟩ :=
    exists_fold_patch_near hU hψ hpatch hC hCU (m₀ := fun X ↦ μ₀ (X, pt))
      (contDiff_iff_contDiffAt.2 fun X ↦ hμ₀.1 (X, pt) trivial) hε hμR fun e he ↦ by
        obtain ⟨hdom, htime⟩ := hψx e he
        rw [show (ψ (e, x)).2 = (φ₀ (e, pt)).2 from (congrArg Prod.snd htime :)]
        exact ht (e, pt) hdom
  refine ⟨N, W', dom, φ, μ, C, hW', fun z hz ↦ ?_, hφ, hμ, hμr, ht', hμx, fun e he ↦ ?_, hC,
    hCd, fun z hz ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := hKC z hz
    rw [← (hφx e (hCd e he)).2]
    exact (hφ.image_eq.subset (mem_image_of_mem _ (hCd e he))).1
  · rw [(hφx e he).2]
    exact hψx e (hφx e he).1
  · obtain ⟨e, he, rfl⟩ := hKC z hz
    exact ⟨e, he, by rw [(hφx e (hCd e he)).2]⟩

/-- A part with a fold form in a window has, around each compact set of its points, a part of
the family with that form, when the class of critical values asks the sign of one derivative. -/
theorem IsFoldForm.exists_window (hε : ε = 1 ∨ ε = -1) {R : (ℝ → ℝ) → Prop}
    (hR : ∀ f, R f ↔ ∀ X, 0 < κ * iteratedDeriv r f X)
    (hw : Tower.IsWindowAt σ x c j ρ) (pt : Canon.TopologicalSimplex 0)
    (h : IsFoldForm ε R ρ.family.total V) {K : Set (Point 2 a.len)} (hK : IsCompact K)
    (hKV : ∀ z ∈ K, z.2 = x ∧ ((z.1, pt) : Point 2 0) ∈ V ∩ ρ.family.total) :
    ∃ W', IsOpen W' ∧ K ⊆ W' ∧ IsFoldForm ε R σ.family.total W' := by
  obtain ⟨N₀, dom₀, φ₀, μ₀, hφ₀, hμ₀, hμR, ht⟩ := h
  obtain ⟨N, W', dom, φ, μ, -, hW', hKW', hφ, hμ, hμr, ht', -⟩ :=
    hφ₀.exists_fold_window hε hw pt hμ₀ (fun X ↦ (hR _).1 (hμR pt) X) ht hK hKV
  exact ⟨W', hW', hKW', N, dom, φ, μ, hφ, hμ, fun s ↦ (hR _).2 (hμr s), ht'⟩

end CobordismLow.Sites
