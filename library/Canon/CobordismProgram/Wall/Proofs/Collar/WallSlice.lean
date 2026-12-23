import Canon.CobordismProgram.Wall.Proofs.Collar.BlendJets
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SubmanifoldFamily

/-!
# The wall of a collared submanifold

The wall `x₀ = 0` of `ℝ^(M+1) × ℝ^(n+1)` is read in `ℝ^(M+1) × ℝ^n` by putting one of the times in
the place of the first position.  The wall of a submanifold of dimension `n + 1` which is, near
the wall, the product of its wall with the collar is there a submanifold of dimension `n`, and a
tangent vector of the wall and the direction of the collar give tangent vectors all along the
collar.

## Main definitions

* `CobordismProgram.Collar.dropTime j`, `insertTime j`: reading the wall without the time `j`.
* `CobordismProgram.Collar.IsCollared a U X`: the product structure in an open set.

## Main results

* `CobordismProgram.Collar.IsCollared.isSubmanifold_slice`.
* `CobordismProgram.Collar.IsCollared.mem_tangentSpan`.
-/

open Set Function Filter Module
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

variable {M n : ℕ}

/-- A point read with the time `j` in the place of the first position. -/
def dropTimeMap (j : Fin (n + 1)) :
    ChartSpace M n →ₗ[ℝ] (Fin (M + 1) → ℝ) × (Fin n → ℝ) where
  toFun x := (update x.1 0 (x.2 j), fun s ↦ x.2 (j.succAbove s))
  map_add' x y := Prod.ext
    (funext fun k ↦ by rcases eq_or_ne k 0 with rfl | h <;> simp [*]) rfl
  map_smul' c x := Prod.ext
    (funext fun k ↦ by rcases eq_or_ne k 0 with rfl | h <;> simp [*]) rfl

/-- A point of the wall with the first position as its time `j`. -/
def insertTimeMap (j : Fin (n + 1)) :
    ((Fin (M + 1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ChartSpace M n where
  toFun z := (update z.1 0 0, Fin.insertNth j (z.1 0) z.2)
  map_add' x y := Prod.ext
    (funext fun k ↦ by rcases eq_or_ne k 0 with rfl | h <;> simp [*])
    (funext ((Fin.forall_iff_succAbove j).2 ⟨by simp, fun s ↦ by simp⟩))
  map_smul' c x := Prod.ext
    (funext fun k ↦ by rcases eq_or_ne k 0 with rfl | h <;> simp [*])
    (funext ((Fin.forall_iff_succAbove j).2 ⟨by simp, fun s ↦ by simp⟩))

/-- The reading of the wall without the time `j`. -/
def dropTime (j : Fin (n + 1)) : ChartSpace M n →L[ℝ] (Fin (M + 1) → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (dropTimeMap j)

/-- The inverse reading on the wall. -/
def insertTime (j : Fin (n + 1)) : ((Fin (M + 1) → ℝ) × (Fin n → ℝ)) →L[ℝ] ChartSpace M n :=
  LinearMap.toContinuousLinearMap (insertTimeMap j)

/-- The time `j` is the first position of the reading. -/
theorem dropTime_fst_zero (j : Fin (n + 1)) (x : ChartSpace M n) :
    (dropTime j x).1 0 = x.2 j := by
  simp [dropTime, dropTimeMap]

/-- The other positions are kept. -/
theorem dropTime_fst_ne (j : Fin (n + 1)) (x : ChartSpace M n) {k : Fin (M + 1)} (hk : k ≠ 0) :
    (dropTime j x).1 k = x.1 k := by
  simp [dropTime, dropTimeMap, hk]

/-- The other times are kept. -/
theorem dropTime_snd (j : Fin (n + 1)) (x : ChartSpace M n) (s : Fin n) :
    (dropTime j x).2 s = x.2 (j.succAbove s) :=
  rfl

/-- The inverse reading lies on the wall. -/
theorem insertTime_fst_zero (j : Fin (n + 1)) (z : (Fin (M + 1) → ℝ) × (Fin n → ℝ)) :
    (insertTime j z).1 0 = 0 := by
  simp [insertTime, insertTimeMap]

/-- Reading after the inverse reading changes nothing. -/
theorem dropTime_insertTime (j : Fin (n + 1)) (z : (Fin (M + 1) → ℝ) × (Fin n → ℝ)) :
    dropTime j (insertTime j z) = z := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun s ↦ ?_)
  · rcases eq_or_ne k 0 with rfl | h <;> simp [dropTime, dropTimeMap, insertTime, insertTimeMap, *]
  · simp [dropTime, dropTimeMap, insertTime, insertTimeMap]

/-- The inverse reading inverts the reading on the wall. -/
theorem insertTime_dropTime (j : Fin (n + 1)) (x : ChartSpace M n) :
    insertTime j (dropTime j x) = killFirst x := by
  rw [killFirst_eq]
  refine Prod.ext (funext fun k ↦ ?_) (funext ((Fin.forall_iff_succAbove j).2 ⟨?_, fun s ↦ ?_⟩))
  · rcases eq_or_ne k 0 with rfl | h <;> simp [dropTime, dropTimeMap, insertTime, insertTimeMap, *]
  · simp [dropTime, dropTimeMap, insertTime, insertTimeMap]
  · simp [dropTime, dropTimeMap, insertTime, insertTimeMap]

/-- In the open set the subset is, near the wall, the product of its wall with the collar. -/
structure IsCollared (a : ℝ) (U X : Set (ChartSpace M n)) : Prop where
  pos : 0 < a
  isOpen : IsOpen U
  collarPoint_mem : ∀ z ∈ U, |z.1 0| ≤ a → collarPoint z ∈ U
  mem_iff : ∀ z ∈ U, |z.1 0| < 2 * a → (z ∈ X ↔ collarPoint z ∈ X)

variable {a : ℝ} {U X : Set (ChartSpace M n)}

namespace IsCollared

/-- The collar point of a point of the collar is in the subset. -/
theorem collarPoint_mem_inter (h : IsCollared a U X) {x : ChartSpace M n} (hx : x ∈ X ∩ U)
    (hxa : |x.1 0| ≤ a) : collarPoint x ∈ X ∩ U :=
  ⟨(h.mem_iff x hx.2 (by linarith [h.pos])).1 hx.1, h.collarPoint_mem x hx.2 hxa⟩

/-- The direction of the collar is tangent along it. -/
theorem collarDir_mem (h : IsCollared a U X) {x : ChartSpace M n} (hx : x ∈ X ∩ U)
    (hxa : |x.1 0| ≤ a) :
    firstDir + (2 * x.1 0) • lastDir ∈ Submodule.span ℝ (tangentConeAt ℝ (X ∩ U) x) := by
  let c : ℝ → ChartSpace M n := fun s ↦ x + s • firstDir + (2 * x.1 0 * s + s ^ 2) • lastDir
  have hc0 : c 0 = x := by simp [c]
  have hfst : ∀ s, (c s).1 0 = x.1 0 + s := fun s ↦ by simp [c, firstDir, lastDir]
  have hpt : ∀ s, collarPoint (c s) = collarPoint x := fun s ↦ by
    rw [collarPoint_eq, collarPoint_eq, hfst, killFirst_eq_sub]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      firstPos_apply, hfst]
    simp only [c]
    module
  have hd : HasDerivAt c (firstDir + (2 * x.1 0) • lastDir) 0 := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ 2 * x.1 0 * s + s ^ 2) (2 * x.1 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * x.1 0)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const firstDir).const_add x).fun_add
      (h₁.smul_const lastDir)
  have hcont : Continuous c := by fun_prop
  let O : Set ℝ := c ⁻¹' (U ∩ {z | |z.1 0| < 2 * a})
  have hO : IsOpen O := (h.isOpen.inter (isOpen_lt (by fun_prop) continuous_const)).preimage hcont
  have hO0 : (0 : ℝ) ∈ O := by
    show c 0 ∈ U ∩ {z | |z.1 0| < 2 * a}
    rw [hc0]
    exact ⟨hx.2, show |x.1 0| < 2 * a by linarith [h.pos]⟩
  have hmaps : c '' O ⊆ X ∩ U := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(h.mem_iff _ hs.1 hs.2).2 ?_, hs.1⟩
    rw [hpt]
    exact (h.collarPoint_mem_inter hx hxa).1
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ O 0 := by
    rw [tangentConeAt_of_mem_nhds (hO.mem_nhds hO0)]
    trivial
  have := hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1
  rw [hc0] at this
  simpa using Submodule.subset_span (R := ℝ) (tangentConeAt_mono hmaps this)

/-- Tangent vectors of the wall are tangent along the collar. -/
theorem mem_tangentSpan (h : IsCollared a U X) (j : Fin (n + 1)) {x : ChartSpace M n}
    (hx : x ∈ X ∩ U) (hxa : |x.1 0| ≤ a) {u : (Fin (M + 1) → ℝ) × (Fin n → ℝ)}
    (hu : u ∈ Submodule.span ℝ
      (tangentConeAt ℝ (insertTime j ⁻¹' (X ∩ U)) (dropTime j (collarPoint x)))) (r : ℝ) :
    insertTime j u + r • (firstDir + (2 * x.1 0) • lastDir) ∈
      Submodule.span ℝ (tangentConeAt ℝ (X ∩ U) x) := by
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ r (h.collarDir_mem hx hxa))
  let c : ChartSpace M n := x.1 0 • firstDir + x.1 0 ^ 2 • lastDir
  let F : (Fin (M + 1) → ℝ) × (Fin n → ℝ) → ChartSpace M n := fun z ↦ insertTime j z + c
  set z := dropTime j (collarPoint x)
  have hfst : ∀ z', (F z').1 0 = x.1 0 := fun z' ↦ by
    simp [F, c, firstDir, lastDir, insertTime_fst_zero]
  have hpt : ∀ z', collarPoint (F z') = insertTime j z' := fun z' ↦ by
    rw [collarPoint_eq, hfst]
    simp only [F, c, killFirst_eq_sub, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, firstPos_apply, insertTime_fst_zero]
    simp [firstDir, lastDir]
  have hFz : F z = x := by
    simp only [F, z, insertTime_dropTime, c]
    have hk : killFirst (collarPoint x) = collarPoint x := by
      simp [killFirst_eq_sub, firstPos_apply, collarPoint_fst_zero]
    rw [hk, collarPoint_eq]
    simp only [killFirst_eq_sub, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, firstPos_apply]
    module
  let S := insertTime j ⁻¹' (X ∩ U)
  let O := F ⁻¹' U
  have hO : O ∈ 𝓝 z :=
    (h.isOpen.preimage (by fun_prop)).mem_nhds (show F z ∈ U by rw [hFz]; exact hx.2)
  have hmaps : F '' (S ∩ O) ⊆ X ∩ U := by
    rintro _ ⟨z', ⟨hz', hzU⟩, rfl⟩
    refine ⟨(h.mem_iff _ hzU (by rw [hfst]; linarith [h.pos])).2 ?_, hzU⟩
    rw [hpt]
    exact hz'.1
  have hd : HasFDerivWithinAt F (insertTime j) (S ∩ O) z :=
    ((insertTime j).hasFDerivAt.add_const c).hasFDerivWithinAt
  have hle : Submodule.span ℝ (tangentConeAt ℝ S z) ≤
      (Submodule.span ℝ (tangentConeAt ℝ (X ∩ U) x)).comap (insertTime j).toLinearMap := by
    refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span ?_
    have hw' : w ∈ tangentConeAt ℝ (S ∩ O) z := by
      rwa [tangentConeAt_congr (t := S) (nhdsWithin_inter_of_mem'
        (mem_nhdsWithin_of_mem_nhds hO))]
    have := tangentConeAt_mono hmaps (hd.mapsTo_tangent_cone hw')
    rwa [hFz] at this
  exact hle hu

/-- **The wall is a submanifold.** -/
theorem isSubmanifold_slice (h : IsCollared a U X) (hX : Canon.IsSubmanifold (n + 1) X)
    (j : Fin (n + 1)) : Canon.IsSubmanifold n (insertTime j ⁻¹' (X ∩ U)) := by
  let Ψ : ((Fin (M + 1) → ℝ) × (Fin n → ℝ)) × PUnit.{1} → ChartSpace M n := fun q ↦
    insertTime j q.1
  let V : Set (((Fin (M + 1) → ℝ) × (Fin n → ℝ)) × PUnit.{1}) := Ψ ⁻¹' U
  have hΨ : Canon.Bordism.IsSmoothAlongFibres Ψ univ :=
    Canon.Bordism.IsSmoothAlongFibres.of_contDiff (insertTime j).contDiff
  obtain ⟨hS, -⟩ := (hX.isFibrewiseSubmanifold (P := PUnit.{1})).preimage_transverse
    (Ψ := Ψ) (d' := n) continuous_id (h.isOpen.preimage (by fun_prop))
    (hΨ.mono (V := V) (subset_univ _)) (by simp; omega) fun q hqU hqX ↦ by
      refine eq_top_iff.2 fun v _ ↦ ?_
      have hd : Canon.Bordism.fibreDeriv Ψ q = insertTime j := (insertTime j).hasFDerivAt.fderiv
      have h0 : (Ψ q).1 0 = 0 := insertTime_fst_zero j q.1
      have he := h.collarDir_mem (x := Ψ q) ⟨hqX, hqU⟩ (by rw [h0, abs_zero]; exact h.pos.le)
      rw [h0, mul_zero, zero_smul, add_zero] at he
      refine Submodule.mem_sup.2 ⟨killFirst v, ⟨dropTime j v, ?_⟩, v.1 0 • firstDir,
        Submodule.smul_mem _ _ (Submodule.span_mono
          (tangentConeAt_mono (t := {e | (e, q.2) ∈ {p : ChartSpace M n × PUnit.{1} | p.1 ∈ X}})
            fun e he' ↦ he'.1) he), ?_⟩
      · rw [hd]
        exact insertTime_dropTime j v
      · simp [killFirst_eq_sub, firstPos]
  convert hS.isSubmanifold_fibre PUnit.unit using 1
  ext z
  exact ⟨fun hz ↦ ⟨hz.2, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1⟩⟩

end IsCollared

/-- The part of a submanifold in an open set is a submanifold. -/
theorem isSubmanifold_inter_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {X U : Set E} (hX : Canon.IsSubmanifold d X)
    (hU : IsOpen U) : Canon.IsSubmanifold d (X ∩ U) := by
  have h : Canon.Bordism.IsFibrewiseSubmanifold d {q : E × PUnit.{1} | q.1 ∈ X ∩ U} :=
    Canon.Bordism.IsFibrewiseSubmanifold.of_local fun q hq ↦
      ⟨{q | q.1 ∈ X}, Prod.fst ⁻¹' U, hX.isFibrewiseSubmanifold, hq.1,
        hU.preimage continuous_fst, hq.2, fun _ hp ↦ and_iff_left hp⟩
  exact h.isSubmanifold_fibre PUnit.unit

end CobordismProgram.Collar
