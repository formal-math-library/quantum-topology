/-
Null loops along three arcs.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Loop
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Null loops along three arcs

If the two loops made of an arc of one core and either arc between its ends of another core are
null in a set, so is the loop of the second core.

## Main results

* `WaldhausenSphere.Band.isNullIn_of_arcLoops`.
-/

open Set Metric Filter Function Topology unitInterval CategoryTheory FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

/-- A loop is trivial exactly when a circle map running along it is null. -/
theorem homotopic_refl_iff_nullhomotopic {X : Type*} [TopologicalSpace X] {P : X} (L : Path P P)
    (d : C(Circle, X)) (hL : ∀ t : I, d (Circle.exp (2 * π * t)) = L t) :
    L.Homotopic (Path.refl P) ↔ d.Nullhomotopic := by
  obtain rfl : d 1 = P := by simpa using hL 0
  rw [← circleLoop_homotopic_refl_iff, show L = circleLoop d from
    Path.ext (funext fun t => (hL t).symm)]

variable {N : Type*} [TopologicalSpace N]

/-- Homotopic periodic maps into a set give homotopic circle maps of it. -/
theorem PeriodicHomotopic.exists_homotopic {S A : Set N} {F G : ℝ → N}
    (hFG : PeriodicHomotopic S F G) (hSA : S ⊆ A) :
    ∃ c d : C(Circle, A), (∀ t : I, (c (Circle.exp (2 * π * t)) : N) = F t) ∧
      (∀ t : I, (d (Circle.exp (2 * π * t)) : N) = G t) ∧ c.Homotopic d := by
  obtain ⟨H, hH, hHp, hHS, hH0, hH1⟩ := hFG
  set H' : C(I × I, A) := ⟨fun q => ⟨H (q.1, q.2), hSA (hHS _)⟩, by fun_prop⟩
  have hfac : Function.FactorsThrough H' squareToCylinder := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    obtain rfl : s = s' := congrArg Prod.fst he
    have hs : H ((s : ℝ), 1) = H ((s : ℝ), 0) := by simpa using hHp (s : ℝ) 0
    rcases eq_or_of_exp_eq (congrArg Prod.snd he :) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Subtype.ext (by simpa [H'] using hs.symm)
    · exact Subtype.ext (by simpa [H'] using hs)
  set K : C(I × Circle, A) := isQuotientMap_squareToCylinder.lift H' hfac
  have hK : ∀ s t : I, K (s, Circle.exp (2 * π * t)) = H' (s, t) := fun s t =>
    congrFun (congrArg DFunLike.coe (isQuotientMap_squareToCylinder.lift_comp H' hfac)) (s, t)
  refine ⟨K.comp ⟨fun z => ((0 : I), z), by fun_prop⟩, K.comp ⟨fun z => ((1 : I), z), by fun_prop⟩,
    fun t => ?_, fun t => ?_, ⟨⟨K, fun z => rfl, fun z => rfl⟩⟩⟩
  · simpa [H', hH0] using congrArg Subtype.val (hK 0 t)
  · simpa [H', hH1] using congrArg Subtype.val (hK 1 t)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- A band is null in a set exactly when a circle map into it along the core is
null-homotopic. -/
theorem isNullIn_iff_circleMap (a : Band h) {A : Set N} (c : C(Circle, A))
    (hc : ∀ z : Circle, (c z : N) = a.toFun z) : a.IsNullIn A ↔ c.Nullhomotopic := by
  classical
  rw [Circle.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨F, hF, hFA, hFa⟩
    refine ⟨⟨fun z => ⟨F z, hFA z.2⟩, (hF.comp_continuous continuous_subtype_val fun z => z.2)
      |>.subtype_mk _⟩, fun u => Subtype.ext ?_⟩
    exact (hFa (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).trans (hc u).symm
  · rintro ⟨g, hg⟩
    refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g ⟨z, hz⟩ : N) else a.toFun z,
      ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp g.continuous).congr fun z => ?_
      simp [Set.domRestrict, z.2]
    · simp only [dif_pos hz]
      exact (g ⟨z, hz⟩).2
    · simp only [dif_pos (sphere_subset_closedBall hz)]
      exact (congrArg Subtype.val (hg ⟨z, hz⟩)).trans (hc _)

/-- A band whose loop is homotopic to a periodic map is null exactly when that loop is trivial. -/
theorem isNullIn_iff_homotopic_refl {S A : Set N} (hS : S ⊆ A)
    (l : Band h) {G : ℝ → N} (hH : PeriodicHomotopic S (fun t => l.strip (0, t)) G) {P : A}
    (L : Path P P) (hL : ∀ t : I, (L t : N) = G t) :
    l.IsNullIn A ↔ L.Homotopic (Path.refl P) := by
  obtain ⟨c, d, hc, hd, hcd⟩ := hH.exists_homotopic hS
  rw [homotopic_refl_iff_nullhomotopic L d fun t => Subtype.ext ((hd t).trans (hL t).symm),
    l.isNullIn_iff_circleMap c fun z => ?_]
  · exact ⟨fun ⟨y, hy⟩ => ⟨y, hcd.symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, hcd.trans hy⟩⟩
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hc t, l.strip_zero]

/-- A core is homotopic within itself to the loop along its two arcs between two of its points. -/
theorem periodicHomotopic_arcLoop_self (a : Band h) (y₀ y₁ : ℝ) :
    PeriodicHomotopic a.core (fun t => a.strip (0, t)) (arcLoop a a y₀ y₁ y₁ (y₀ + 1)) := by
  set φ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then y₀ + 2 * x * (y₁ - y₀)
    else y₁ + (2 * x - 1) * (y₀ + 1 - y₁) with hφ
  have hφc : Continuous φ := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun x hx => by rw [show x = 1 / 2 from hx]; ring
  have hl : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hα : Continuous fun y => a.strip (0, y) := continuous_iff_continuousAt.2 fun y =>
    (a.contMDiffAt_strip_line hl (g := fun u => u) contDiffAt_id).continuousAt (x := y)
  have hH := periodicHomotopic_of_continuousOn (S := a.core)
    (f := fun s x => a.strip (0, (1 - s) * x + s * φ x))
    (hα.comp (show Continuous fun q : ℝ × ℝ => (1 - q.1) * q.2 + q.1 * φ q.2 by
      fun_prop)).continuousOn
    (fun s _ => by
      rw [show (1 - s) * 1 + s * φ 1 = ((1 - s) * 0 + s * φ 0) + (1 : ℤ) by norm_num [φ]; ring,
        a.strip_add_int])
    fun s _ x _ => a.range_strip_zero ▸ mem_range_self _
  convert hH using 1
  · funext t
    have h := a.strip_add_int 0 (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at h
    simpa using h
  · funext t
    simp only [arcLoop, φ, sub_self, zero_mul, zero_add, one_mul]
    split_ifs <;> rfl

/-- **Null loops along three arcs.** -/
theorem isNullIn_of_arcLoops (a g l₁ l₂ : Band h) {S A : Set N} (hS : S ⊆ A) (haA : a.core ⊆ A)
    {y₀ y₁ v₀ v₁ : ℝ} (hgA : ∀ v ∈ uIcc v₀ v₁, g.strip (0, v) ∈ A)
    (h₀ : a.strip (0, y₀) = g.strip (0, v₀))
    (h₁ : a.strip (0, y₁) = g.strip (0, v₁))
    (H₁ : PeriodicHomotopic S (fun t => l₁.strip (0, t)) (arcLoop a g y₀ y₁ v₁ v₀))
    (H₂ : PeriodicHomotopic S (fun t => l₂.strip (0, t)) (arcLoop a g y₁ (y₀ + 1) v₀ v₁))
    (n₁ : l₁.IsNullIn A) (n₂ : l₂.IsNullIn A) : a.IsNullIn A := by
  have hl : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hmem : ∀ y : ℝ, a.strip (0, y) ∈ A := fun y =>
    haA (a.range_strip_zero ▸ mem_range_self y)
  have hc : ∀ (c : Band h) (u v : ℝ), Continuous fun t : I => c.strip (0, u + (t : ℝ) * (v - u)) :=
    fun c u v => (continuous_iff_continuousAt.2 fun t => (c.contMDiffAt_strip_line hl
      (g := fun s => u + s * (v - u)) (by fun_prop) (t := t)).continuousAt).comp
      continuous_subtype_val
  have hper : a.strip (0, y₀ + 1) = a.strip (0, y₀) := by simpa using a.strip_add_int 0 y₀ 1
  set P₀ : A := ⟨a.strip (0, y₀), hmem _⟩
  set P₁ : A := ⟨a.strip (0, y₁), hmem _⟩
  let β₁ : Path P₀ P₁ := ⟨⟨_, (hc a y₀ y₁).subtype_mk fun _ => hmem _⟩,
    Subtype.ext (by simp [P₀]), Subtype.ext (by simp [P₁])⟩
  let β₂ : Path P₁ P₀ := ⟨⟨_, (hc a y₁ (y₀ + 1)).subtype_mk fun _ => hmem _⟩,
    Subtype.ext (by simp [P₁]),
    Subtype.ext (by simp [P₀, hper])⟩
  let γ : Path P₀ P₁ := ⟨⟨_, (hc g v₀ v₁).subtype_mk fun t => hgA _ (by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, t.2, by simp [smul_eq_mul]⟩)⟩,
    Subtype.ext (by simp [P₀, h₀]),
    Subtype.ext (by simp [P₁, h₁])⟩
  have hfr : ∀ t : I, (t : ℝ) < 1 → Int.fract (t : ℝ) = t := fun t ht =>
    Int.fract_eq_self.2 ⟨t.2.1, ht⟩
  have e₁ : ∀ t : I, ((β₁.trans γ.symm) t : N) = arcLoop a g y₀ y₁ v₁ v₀ t := fun t => by
    rcases t.2.2.eq_or_lt with ht | ht
    · obtain rfl : t = 1 := Subtype.ext ht
      simp [arcLoop, P₀]
    simp only [Path.trans_apply, arcLoop, hfr t ht]
    split_ifs
    · rfl
    · show g.strip (0, v₀ + (1 - (2 * (t : ℝ) - 1)) * (v₁ - v₀)) = _
      congr 2
      ring
  have e₂ : ∀ t : I, ((β₂.trans γ) t : N) = arcLoop a g y₁ (y₀ + 1) v₀ v₁ t := fun t => by
    rcases t.2.2.eq_or_lt with ht | ht
    · obtain rfl : t = 1 := Subtype.ext ht
      simp [arcLoop, P₁]
    simp only [Path.trans_apply, arcLoop, hfr t ht]
    split_ifs <;> rfl
  have e₃ : ∀ t : I, ((β₁.trans β₂) t : N) = arcLoop a a y₀ y₁ y₁ (y₀ + 1) t := fun t => by
    rcases t.2.2.eq_or_lt with ht | ht
    · obtain rfl : t = 1 := Subtype.ext ht
      simp [arcLoop, P₀]
    simp only [Path.trans_apply, arcLoop, hfr t ht]
    split_ifs <;> rfl
  have q₁ := (l₁.isNullIn_iff_homotopic_refl hS H₁ _ e₁).1 n₁
  have q₂ := (l₂.isNullIn_iff_homotopic_refl hS H₂ _ e₂).1 n₂
  refine (a.isNullIn_iff_homotopic_refl haA
    (periodicHomotopic_arcLoop_self a y₀ y₁) _ e₃).2 ?_
  rw [← Path.Homotopic.Quotient.eq] at q₁ q₂ ⊢
  let hom : ∀ {x y : A}, Path x y → (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
    fun p => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)
  have k₁ : hom β₁ ≫ Groupoid.inv (hom γ) = 𝟙 _ := q₁
  have k₂ : hom β₂ ≫ hom γ = 𝟙 _ := q₂
  show hom β₁ ≫ hom β₂ = 𝟙 _
  rw [Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.id_comp] at k₁
  rw [← IsIso.eq_comp_inv, Category.id_comp] at k₂
  rw [k₁, k₂, IsIso.hom_inv_id]

end Band

end WaldhausenSphere
