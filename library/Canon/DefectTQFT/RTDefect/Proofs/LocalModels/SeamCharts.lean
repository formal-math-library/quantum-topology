/-
Charts at the seam between a room and the squeezed interior.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Charts at the seam between a room and the squeezed interior

Walls read through a collapse are, in the room at an end, the product of the curves on the end;
if below the seam they are also a product, in any continuous collar of the end, then there are
charts with the walls as planes across the seam, by invariance of domain.

## Main results

* `FieldTheoryResults.RTDefect.exists_chart_of_inverse`: a chart from its inverse.
* `FieldTheoryResults.RTDefect.exists_patternSeamChart`: the chart at the seam.
-/

open Set Filter Topology Function Manifold CategoryTheory MonoidalCategory
open DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- An injective continuous map of an open set of space into a manifold with boundary is the
inverse of a chart. -/
theorem exists_chart_of_inverse {n : ℕ} [NeZero n] {V : Type*} [TopologicalSpace V]
    (hV : Canon.IsTopologicalManifoldWithBoundary n V) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {ψ : EuclideanSpace ℝ (Fin n) → V} (hψ : ContinuousOn ψ U)
    (hinj : InjOn ψ U) :
    ∃ φ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin n)),
      φ.source = ψ '' U ∧ ∀ z ∈ U, φ (ψ z) = z := by
  have ho : ∀ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O → IsOpen (ψ '' (U ∩ O)) := fun O hO =>
    (Canon.isOpen_image_and_subset_manifoldInterior hV (hU.inter hO) (hψ.mono inter_subset_left)
      (hinj.mono inter_subset_left)).1
  have hsrc : IsOpen (ψ '' U) := by simpa using ho univ isOpen_univ
  refine ⟨{ toPartialEquiv := (hinj.toPartialEquiv ψ U).symm
            open_source := hsrc
            open_target := hU
            continuousOn_toFun := ?_
            continuousOn_invFun := hψ }, rfl, fun z hz => hinj.leftInvOn_invFunOn hz⟩
  refine (continuousOn_open_iff hsrc).2 fun O hO => ?_
  convert ho O hO using 1
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have hx' : Function.invFunOn ψ U (ψ z) ∈ O := hx
    rwa [hinj.leftInvOn_invFunOn hz] at hx'
  · rintro ⟨z, ⟨hz, hzO⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    show Function.invFunOn ψ U (ψ z) ∈ O
    rwa [hinj.leftInvOn_invFunOn hz]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {V Y : Type*} [TopologicalSpace V] [TopologicalSpace Y]

/-- **The chart at the seam.**  The walls `W` are read through the collapse `q`, which sends the
room of the collar `c` to the end and undoes the squeeze `j`; below the seam they are the product
of the curves `Wᵢ` in the collar `G`. -/
theorem exists_patternSeamChart (hV : Canon.IsTopologicalManifoldWithBoundary 3 V)
    {W : WallPattern θ V} {Wᵢ : WallPattern θ Y} (hWᵢ : Wᵢ.IsTameOn 2 univ) {q j : V → V}
    (hj : Continuous j) (hqj : ∀ x, q (j x) = x) {c : EuclideanHalfSpace 1 × Y → V}
    (hc : IsOpenEmbedding c) {G : Y × ℝ → V} (hG : ContinuousOn G (univ ×ˢ Icc 0 (1 / 2)))
    (hGinj : InjOn G (univ ×ˢ Icc 0 (1 / 2)))
    (hq : ∀ t p, halfLineCoord t ≤ 1 → q (c (t, p)) = G (p, 0))
    (hj0 : ∀ p, j (G (p, 0)) = c (halfLineMk 1, p))
    (hprod : ∀ x p, ∀ s ∈ Icc (0 : ℝ) (1 / 2), q x = G (p, s) →
      (x ∈ W.support ↔ p ∈ Wᵢ.support) ∧ (x ∈ W.front ↔ p ∈ Wᵢ.front))
    {t₀ : EuclideanHalfSpace 1} (h0 : 0 < halfLineCoord t₀) (h1 : halfLineCoord t₀ ≤ 1) {p₀ : Y}
    (hp₀ : p₀ ∈ Wᵢ.support) :
    ∃ φ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3)), c (t₀, p₀) ∈ φ.source ∧
      ∀ x ∈ φ.source, (x ∈ W.support ↔ φ x 0 = 0) ∧ (0 < φ x 0 → x ∈ W.front) ∧
        (φ x 0 < 0 → x ∉ W.front) := by
  obtain ⟨χ, hp₀χ, hχ⟩ := hWᵢ.exists_chart p₀ ⟨hp₀, mem_univ _⟩
  let pr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun z =>
    WithLp.toLp 2 ![z 0, z 1]
  have hpr : Continuous pr := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | pr z ∈ χ.target ∧ z 2 ∈ Ioo (-1 : ℝ) (1 / 2)}
  have hU : IsOpen U := (χ.open_target.preimage hpr).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))
  let p : EuclideanSpace ℝ (Fin 3) → Y := fun z => χ.symm (pr z)
  have hp : ContinuousOn p U := χ.continuousOn_symm.comp hpr.continuousOn fun z hz => hz.1
  let ψ : EuclideanSpace ℝ (Fin 3) → V := fun z =>
    if z 2 ≤ 0 then c (halfLineMk (1 + z 2), p z) else j (G (p z, z 2))
  have hs : ∀ z ∈ U, max (z 2) 0 ∈ Icc (0 : ℝ) (1 / 2) := fun z hz =>
    ⟨le_max_right _ _, max_le hz.2.2.le (by norm_num)⟩
  have hqψ : ∀ z ∈ U, q (ψ z) = G (p z, max (z 2) 0) := fun z hz => by
    simp only [ψ]
    split_ifs with h
    · rw [hq _ _ (by rw [halfLineCoord_mk]; exact max_le (by linarith) zero_le_one),
        max_eq_right h]
    · rw [hqj, max_eq_left (not_le.1 h).le]
  have hψ : ContinuousOn ψ U := by
    have h₁ : ContinuousOn (fun z => c (halfLineMk (1 + z 2), p z)) U :=
      hc.continuous.comp_continuousOn (ContinuousOn.prodMk
        (continuous_halfLineMk.comp
          (continuous_const.add (PiLp.continuous_apply 2 _ 2))).continuousOn
        hp)
    have h₂ : ContinuousOn (fun z => j (G (p z, max (z 2) 0))) U :=
      hj.comp_continuousOn (hG.comp (hp.prodMk
        ((PiLp.continuous_apply 2 _ 2).max continuous_const).continuousOn)
        fun z hz => ⟨mem_univ _, hs z hz⟩)
    have key : ContinuousOn (fun z => if z 2 ≤ 0 then c (halfLineMk (1 + z 2), p z)
        else j (G (p z, max (z 2) 0))) U := by
      refine ContinuousOn.if (fun z hz => ?_) (h₁.mono inter_subset_left)
        (h₂.mono inter_subset_left)
      have hz0 : z 2 = 0 :=
        frontier_le_subset_eq (PiLp.continuous_apply 2 _ 2) continuous_const hz.2
      rw [hz0, add_zero, max_self, hj0]
    refine key.congr fun z _ => ?_
    simp only [ψ]
    split_ifs with h
    · rfl
    · rw [max_eq_left (not_le.1 h).le]
  have hinj : InjOn ψ U := by
    intro z hz z' hz' he
    have hG' : (p z, max (z 2) 0) = (p z', max (z' 2) 0) :=
      hGinj ⟨mem_univ _, hs z hz⟩ ⟨mem_univ _, hs z' hz'⟩
        (by rw [← hqψ z hz, ← hqψ z' hz', he])
    obtain ⟨hpp, hmax⟩ := Prod.ext_iff.1 hG'
    have hprz : pr z = pr z' := χ.symm.injOn hz.1 hz'.1 hpp
    have h2 : z 2 = z' 2 := by
      simp only [ψ] at he
      split_ifs at he with ha hb hb
      · have := congrArg halfLineCoord (congrArg Prod.fst (hc.injective he))
        rw [halfLineCoord_mk_of_nonneg (by linarith [hz.2.1]),
          halfLineCoord_mk_of_nonneg (by linarith [hz'.2.1])] at this
        linarith
      · simp only [max_eq_right ha, max_eq_left (not_le.1 hb).le] at hmax
        exact absurd hmax (not_le.1 hb).ne
      · simp only [max_eq_left (not_le.1 ha).le, max_eq_right hb] at hmax
        exact absurd hmax.symm (not_le.1 ha).ne
      · simpa [max_eq_left (not_le.1 ha).le, max_eq_left (not_le.1 hb).le] using hmax
    ext i
    fin_cases i
    · simpa [pr] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hprz
    · simpa [pr] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hprz
    · exact h2
  obtain ⟨φ, hsrc, hφ⟩ := exists_chart_of_inverse hV hU hψ hinj
  set z₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![χ p₀ 0, χ p₀ 1, halfLineCoord t₀ - 1]
  have hpr₀ : pr z₀ = χ p₀ := by
    ext i
    fin_cases i <;> simp [pr, z₀]
  have hz₀ : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hpr₀]; exact χ.map_source hp₀χ
    · constructor <;> simp [z₀] <;> linarith
  have hψ₀ : ψ z₀ = c (t₀, p₀) := by
    simp only [ψ]
    rw [if_pos (by simp [z₀]; linarith)]
    simp only [p, hpr₀, χ.left_inv hp₀χ]
    simp [z₀]
  refine ⟨φ, hsrc ▸ ⟨z₀, hz₀, hψ₀⟩, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hsrc.subset hx
  rw [hφ z hz]
  obtain ⟨hsupp, hfront⟩ := hprod (ψ z) (p z) _ (hs z hz) (hqψ z hz)
  obtain ⟨hS, hpos, hneg⟩ := hχ (p z) (χ.map_target hz.1)
  have hcoord : χ (p z) 0 = z 0 := by
    simp only [p]
    rw [χ.right_inv hz.1]
    simp [pr]
  rw [hcoord] at hS hpos hneg
  exact ⟨hsupp.trans hS, fun h => hfront.2 (hpos h), fun h h' => hneg h (hfront.1 h')⟩

end FieldTheoryResults.RTDefect

end
