import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Values.Proofs.FrameChange.SpaceReflection
import Canon.CobordismGeneral.Values.Proofs.Reverse.Fields
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers

/-!
# The reflection of labelled bordisms

Reflecting a position coordinate, negating one vector of the frames and reading the labels in the
new frames is a symmetry of labelled bordisms. In frame coordinates it changes the sign of one
coordinate, which is an isometry, so it keeps each step of the filtration by index.

## Main definitions

* `CobordismGeneral.Values.frameReflection j r`: the symmetry.
* `CobordismGeneral.Values.criticalReflection j r`: its restriction to a critical class.

## Main results

* `CobordismGeneral.Values.isReflectionStable_isInFiltration`
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (value fieldBord fieldBordMap)
open CobordismGeneral.Generation (Coord filtration)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (r : Fin n)

/-- The change of sign of one coordinate. -/
def flipCoord : Coord n ≃L[ℝ] Coord n :=
  (LinearEquiv.ofInvolutive
    (LinearMap.pi fun i ↦ timeSign r i • (LinearMap.proj i : Coord n →ₗ[ℝ] ℝ))
    fun u ↦ funext fun i ↦ by simp [← mul_assoc, timeSign_mul_self]).toContinuousLinearEquiv

/-- The coordinates after a change of sign. -/
@[simp]
theorem flipCoord_apply (u : Coord n) (i : Fin n) : flipCoord r u i = timeSign r i * u i := rfl

/-- Changing the sign twice is the identity. -/
@[simp]
theorem flipCoord_flipCoord (u : Coord n) : flipCoord r (flipCoord r u) = u :=
  funext fun i ↦ by simp [← mul_assoc, timeSign_mul_self]

/-- The change of sign keeps the dot product. -/
theorem flipCoord_dotProduct (u w : Coord n) : flipCoord r u ⬝ᵥ w = u ⬝ᵥ flipCoord r w :=
  Finset.sum_congr rfl fun i _ ↦ by simp [mul_left_comm, mul_assoc]

/-- The data read in coordinates with one sign changed. -/
def flipData (J : CriticalData n) : CriticalData n where
  hessian v w := J.hessian (flipCoord r v) (flipCoord r w)
  cubic v := J.cubic (flipCoord r v)
  slope v := J.slope (flipCoord r v)
  label i := flipCoord r (J.label i)

/-- A condition on data which the change of sign of any coordinate keeps. -/
def IsReflectionStable (Q : CriticalData n → Prop) : Prop :=
  ∀ r J, Q J → Q (flipData r J)

variable {r}

/-- A splitting is carried to a splitting. -/
theorem isSplitting_flipData {J : CriticalData n} {k : ℕ} {P : Coord n →ₗ[ℝ] Coord n}
    (h : J.IsSplitting k P) :
    (flipData r J).IsSplitting k
      ((flipCoord r).toLinearEquiv.toLinearMap ∘ₗ P ∘ₗ
        (flipCoord r).toLinearEquiv.toLinearMap) where
  idempotent u := by simp [h.idempotent]
  symm u w := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, flipCoord_dotProduct, h.symm]
  finrank_range := by
    rw [LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearEquiv.finrank_map_eq, h.finrank_range]
  orth u w := by simpa [flipData] using h.orth (flipCoord r u) (flipCoord r w)
  neg u hu := by
    have h' : P (flipCoord r u) ≠ 0 := fun e ↦ hu (by simp [e])
    simpa [flipData] using h.neg _ h'

/-- Morse data stay Morse data of the same index. -/
theorem isMorse_flipData {J : CriticalData n} {k : ℕ} (h : J.IsMorse k) :
    (flipData r J).IsMorse k := by
  obtain ⟨hk, P, hP, hpos, hli⟩ := h
  refine ⟨hk, _, isSplitting_flipData hP, fun u hu hu0 ↦ ?_, ?_⟩
  · refine hpos (flipCoord r u) ((flipCoord r).injective ?_) fun e ↦
      hu0 ((flipCoord r).injective (by rw [e, map_zero]))
    rw [map_zero]
    exact hu
  · simpa [flipData, Function.comp_def] using
      hli.map' ((flipCoord r).toLinearEquiv : Coord n →ₗ[ℝ] Coord n) (LinearEquiv.ker _)

/-- Births stay births of the same indices. -/
theorem isBirth_flipData {J : CriticalData n} {k : ℕ} (h : J.IsBirth k) :
    (flipData r J).IsBirth k := by
  obtain ⟨hk, P, v, z, hP, hPv, hv, hker, hpos, hli, ⟨c, hc⟩, hlab, hlab', hcub⟩ := h
  refine ⟨hk, _, flipCoord r v, flipCoord r z, isSplitting_flipData hP, by simp [hPv],
    fun e ↦ hv ((flipCoord r).injective (by rw [e, map_zero])), fun w ↦ by
      simpa [flipData] using hker (flipCoord r w), fun u hu huv hu0 ↦ ?_, ?_, ⟨c, ?_⟩,
    fun i ↦ ?_, ?_, ?_⟩
  · refine hpos (flipCoord r u) ((flipCoord r).injective ?_) ?_ fun e ↦
      hu0 ((flipCoord r).injective (by rw [e, map_zero]))
    · rw [map_zero]
      exact hu
    · rwa [flipCoord_dotProduct]
  · simpa [flipData, Function.comp_def] using
      hli.map' ((flipCoord r).toLinearEquiv : Coord n →ₗ[ℝ] Coord n) (LinearEquiv.ker _)
  · simpa using congrArg (flipCoord r) hc
  · change flipCoord r (J.label _) ⬝ᵥ flipCoord r z = 0
    rw [flipCoord_dotProduct, flipCoord_flipCoord, hlab]
  · change flipCoord r (J.label _) ⬝ᵥ flipCoord r z = 1
    rw [flipCoord_dotProduct, flipCoord_flipCoord, hlab']
  · change 0 < (flipCoord r z ⬝ᵥ flipCoord r v) * J.cubic (flipCoord r (flipCoord r v))
    rwa [flipCoord_dotProduct, flipCoord_flipCoord]

/-- **The conditions of the filtration are stable.** -/
theorem isReflectionStable_isInFiltration (k : ℕ) :
    IsReflectionStable (CriticalData.IsInFiltration (n := n) k) := by
  rintro r J ⟨i, hi, h⟩
  exact ⟨i, hi, h.imp (fun ⟨l, hl, hm⟩ ↦ ⟨l, hl, isMorse_flipData hm⟩)
    fun ⟨l, hl, hb⟩ ↦ ⟨l, hl, isBirth_flipData hb⟩⟩

/-- Negating one vector of the frames and reading the labels in the new frames. -/
def flipLabelled (r : Fin n) : C((labelType n).Value, (labelType n).Value) :=
  (flipVector r).prodMap
    ⟨fun a i ↦ flipCoord r (a i), continuous_pi fun i ↦
      (flipCoord r).continuous.comp (continuous_apply i)⟩

/-- The new values are admissible. -/
theorem isAdmissible_flipLabelled (r : Fin n) (W : Submodule ℝ (Ambient n))
    (x : (labelType n).Value) (h : (labelType n).IsAdmissible W x) :
    (labelType n).IsAdmissible W (flipLabelled r x) :=
  isAdmissible_flipVector r W x.1 h

/-- **The reflection of labelled bordisms.** -/
def frameReflection (j : ℕ) (r : Fin n) : fieldBord (labelType n) ⟶ fieldBord (labelType n) :=
  spaceReflection (labelType n) j ≫ fieldBordMap (flipLabelled r) (isAdmissible_flipLabelled r)

/-- A frame chart, reflected and read in coordinates with one sign changed, is one of the
reflected member in the new frame. -/
theorem isFrameChart_reflect {S : Set (Ambient n)} {x : Ambient n} {v : Fin n → Ambient n}
    {c : Coord n → Ambient n} (h : IsFrameChart S x v c) (j : ℕ) (r : Fin n) :
    IsFrameChart (reflectSpace n j ⁻¹' S) (reflectSpace n j x)
      (flipVector r fun i ↦ reflectSpace n j (v i))
      (fun ξ ↦ reflectSpace n j (c (flipCoord r ξ))) where
  apply_zero := by simp [h.apply_zero]
  eventually_mem := by
    have h0 : Tendsto (flipCoord r) (𝓝 0) (𝓝 0) := by
      simpa using (flipCoord r).continuous.tendsto 0
    filter_upwards [h0.eventually h.eventually_mem] with ξ hξ
    simpa using hξ
  contDiffAt_fst l := by
    refine contDiffAt_const.mul (ContDiffAt.comp 0 (g := fun ξ ↦ (c ξ).1 l) ?_
      (flipCoord r).contDiff.contDiffAt)
    rw [map_zero]
    exact h.contDiffAt_fst l
  contDiffAt_snd := by
    refine ContDiffAt.comp 0 (g := fun ξ ↦ (c ξ).2) ?_ (flipCoord r).contDiff.contDiffAt
    rw [map_zero]
    exact h.contDiffAt_snd
  fderiv_fst l w := by
    have hd := (((h.contDiffAt_fst l).differentiableAt (by simp)).hasFDerivAt)
    rw [← map_zero (flipCoord r)] at hd
    have hd' := (hd.comp 0 (flipCoord r).hasFDerivAt).const_mul (spaceSign j l)
    refine (DFunLike.congr_fun hd'.fderiv w).trans ?_
    rw [smul_apply, ContinuousLinearMap.comp_apply, map_zero, h.fderiv_fst]
    simp only [ContinuousLinearEquiv.coe_coe, flipCoord_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = w i * (timeSign r i * (spaceSign j l * (v i).1 l))
    ring
  fderiv_snd w := by
    have hd := ((h.contDiffAt_snd).differentiableAt (by simp)).hasFDerivAt
    rw [← map_zero (flipCoord r)] at hd
    refine (DFunLike.congr_fun (hd.comp 0 (flipCoord r).hasFDerivAt).fderiv w).trans ?_
    rw [ContinuousLinearMap.comp_apply, map_zero, h.fderiv_snd]
    refine Finset.sum_congr rfl fun i _ ↦ funext fun i' ↦ ?_
    change timeSign r i * w i * (v i).2 i' = w i * (timeSign r i * (v i).2 i')
    ring

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- The data of a reflected chart. -/
theorem criticalData_reflect (c : Coord (n + 1) → Ambient (n + 1))
    (l : Fin (n + 1) → Coord (n + 1)) (j : ℕ) (r : Fin (n + 1)) :
    criticalData (fun ξ ↦ reflectSpace (n + 1) j (c (flipCoord r ξ)))
        (fun i ↦ flipCoord r (l i)) = flipData r (criticalData c l) := by
  simp only [criticalData, flipData, reflectSpace_snd]
  congr 1
  · funext v w
    have h₁ : (fun ξ ↦ fderiv ℝ (fun η ↦ (c (flipCoord r η)).2 (Fin.last n)) ξ w) =
        (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ (flipCoord r w)) ∘ flipCoord r :=
      funext fun ξ ↦ DFunLike.congr_fun ((flipCoord r).comp_right_fderiv
        (f := fun η ↦ (c η).2 (Fin.last n)) (x := ξ)) w
    rw [h₁, (flipCoord r).comp_right_fderiv, map_zero]
    rfl
  · funext v
    simp only [map_smul]
  · funext v
    refine (DFunLike.congr_fun ((flipCoord r).comp_right_fderiv
      (f := fun η ↦ (c η).2) (x := 0)) v).trans ?_
    rw [map_zero]
    rfl

/-- A reflected family keeps a stable condition on its critical points. -/
theorem hasCriticalPointsIn_frameReflection {Q : CriticalData (n + 1) → Prop}
    (hQ : IsReflectionStable Q) (j : ℕ) (r : Fin (n + 1))
    {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (labelType (n + 1))).obj d).obj L)
    (hz : (criticalSub Q).Mem z) :
    (criticalSub Q).Mem (((frameReflection j r).app d).app L z) := by
  intro p c hc hcrit
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  let q : σ.family.total := ⟨reflectPoint j p.1, (mem_total_reflectFamily j).1 p.2⟩
  have hv : value (((frameReflection j r).app d).app L z :
      StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
      flipLabelled r ((labelType (n + 1)).map
        (reflectSpace (n + 1) j : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) (value σ q)) := rfl
  rw [hv] at hc ⊢
  have hfib : reflectSpace (n + 1) j ⁻¹'
      fibre (((frameReflection j r).app d).app L z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.total p.1.2 =
      fibre σ.family.total q.1.2 := by
    ext e
    change (reflectSpace (n + 1) j e, p.1.2) ∈ (reflectFamily j σ.family).total ↔ _
    rw [mem_total_reflectFamily]
    simp [reflectPoint, q, fibre]
  have h₀ := isFrameChart_reflect hc j r
  have hframe : (flipVector r fun i ↦ reflectSpace (n + 1) j
      ((flipLabelled r ((labelType (n + 1)).map
        (reflectSpace (n + 1) j : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) (value σ q))).1 i)) =
      (value σ q).1 := by
    funext i
    change timeSign r i • reflectSpace (n + 1) j
      (timeSign r i • reflectSpace (n + 1) j ((value σ q).1 i)) = _
    simp [smul_smul, timeSign_mul_self]
  rw [hfib, hframe] at h₀
  have hcrit₀ : fderiv ℝ (fun ξ ↦ (reflectSpace (n + 1) j (c (flipCoord r ξ))).2 (Fin.last n)) 0
      = 0 := by
    refine ((flipCoord r).comp_right_fderiv (f := fun ξ ↦ (c ξ).2 (Fin.last n)) (x := 0)).trans ?_
    rw [map_zero, hcrit, ContinuousLinearMap.zero_comp]
  have h := hQ r _ (hz q _ h₀ hcrit₀)
  have e := criticalData_reflect (fun ξ ↦ reflectSpace (n + 1) j (c (flipCoord r ξ)))
    (value σ q).2 j r
  simp only [flipCoord_flipCoord, reflectSpace_reflectSpace] at e
  rw [← e] at h
  exact h

/-- **The reflection of a critical class with a stable condition.** -/
def criticalReflection {Q : CriticalData (n + 1) → Prop} (hQ : IsReflectionStable Q) (j : ℕ)
    (r : Fin (n + 1)) : (criticalSub Q).toDiagram ⟶ (criticalSub Q).toDiagram :=
  Local.Sub.restrictMap (frameReflection j r) _ _ fun z hz ↦
    hasCriticalPointsIn_frameReflection hQ j r z hz

/-- The reflection of a class is that of all labelled bordisms. -/
theorem criticalReflection_ι {Q : CriticalData (n + 1) → Prop} (hQ : IsReflectionStable Q)
    (j : ℕ) (r : Fin (n + 1)) :
    criticalReflection hQ j r ≫ (criticalSub Q).ι =
      (criticalSub Q).ι ≫ frameReflection j r :=
  rfl

end CobordismGeneral.Values
