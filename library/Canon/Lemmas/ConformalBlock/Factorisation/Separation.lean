/-
Functions with poles at given points separate any two other points.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarIndependence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries

/-!
# Separation of two points and the functions vanishing at both

On a compact connected Riemann surface with marked points and two further points `a`, `b` there is
a function holomorphic off the marked points, meromorphic at them, with the values `1` at `a` and
`0` at `b`.  Hence the expansions of the functions vanishing at `a` and `b`, the functions on the
nodal curve which vanish at the node, form an ideal of finite codimension modulo the power series,
with quotient `ℂ × ℂ` spanned by two idempotents.

## Main definitions

* `CFT.InsertionData.nodeExpansions`.

## Main results

* `CFT.InsertionData.exists_separating`.
* `CFT.InsertionData.exists_idempotents`.
* `CFT.InsertionData.finite_quotient_nodeExpansions_sup_powerTuples`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace LaurentSeries

/-- A meromorphic function has a Laurent expansion. -/
theorem exists_isExpansionAtZero_of_meromorphicAt {F : ℂ → ℂ} (hF : MeromorphicAt F 0) :
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero F := by
  obtain ⟨n, G, hG, hFG⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.1 hF
  obtain ⟨d, hd, -⟩ := exists_isExpansionAtZero_of_analyticAt hG
  refine ⟨HahnSeries.single n (1 : ℂ) * d, ?_⟩
  filter_upwards [hd, hFG, self_mem_nhdsWithin] with s hs hs' (hs0 : s ≠ 0)
  rw [hs', sub_zero, smul_eq_mul]
  refine ((Equiv.addRight n).hasSum_iff
    (f := fun m : ℤ => (HahnSeries.single n (1 : ℂ) * d).coeff m * s ^ m)).1 ?_
  refine (hs.mul_left (s ^ n)).congr_fun fun m => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, HahnSeries.coeff_single_mul_add, one_mul,
    zpow_add₀ hs0]
  ring

end LaurentSeries

namespace CFT.InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (P : InsertionData X ι)

/-- A function meromorphic on the surface has expansions at the points. -/
theorem exists_expansion {f : X → ℂ} (hf : ∀ z, RiemannSurface.MeromorphicAt f z) (i : ι) :
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (f ∘ (P.coord i).symm) := by
  obtain ⟨-, hsrc, hzero⟩ := P.2 i
  have hsymm0 : (P.coord i).symm 0 = P.point i := by
    rw [← hzero]; exact (P.coord i).left_inv hsrc
  refine LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt <|
    ((show _root_.MeromorphicAt (f ∘ (chartAt ℂ (P.point i)).symm)
      ((chartAt ℂ (P.point i) ∘ (P.coord i).symm) 0) by
        rw [Function.comp_apply, hsymm0]; exact hf (P.point i)).comp_analyticAt
      (P.analyticAt_chart_coord_symm i)).congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (((P.coord i).continuousAt_symm
      (hzero ▸ (P.coord i).map_source hsrc)).preimage_mem_nhds
    ((chartAt ℂ (P.point i)).open_source.mem_nhds (hsymm0.symm ▸ mem_chart_source ℂ _)))] with s hs
  exact congrArg f ((chartAt ℂ (P.point i)).left_inv hs)

variable [CompactSpace X] [ConnectedSpace X] [Nonempty ι] [Finite ι]

open StableMappingClass.Moduli in
/-- **Functions with poles at the marked points separate two other points.** -/
theorem exists_separating {a b : X} (hab : a ≠ b) (ha : a ∉ range P.point)
    (hb : b ∉ range P.point) :
    ∃ f : X → ℂ, (∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
      (∀ z, RiemannSurface.MeromorphicAt f z) ∧ f a = 1 ∧ f b = 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  set c : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1
  set D : X →₀ ℤ := Finsupp.single (P.point i) (c + 1) - Finsupp.single b 1 with hDdef
  have hD : ∀ y, D y = (if y = P.point i then c + 1 else 0) - if y = b then 1 else 0 := fun y => by
    rw [hDdef, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [eq_comm]
  have hdeg : c ≤ componentDegree a D := by
    simp [hDdef, componentDegree, PreconnectedSpace.connectedComponent_eq_univ]
  obtain ⟨f, hf, hfD, hfa⟩ := hasSharpSeries (X := X) a D hdeg
  obtain ⟨u, huo, hum, hud, -⟩ := exists_holomorphic_representative hf
  have hoff : ∀ y ∉ range P.point, 0 ≤ RiemannSurface.order f y := fun y hy => by
    refine le_trans ?_ (hfD y)
    rw [hD, if_neg fun (h : y = P.point i) => hy ⟨i, h.symm⟩]
    exact WithTop.coe_le_coe.2 (by split_ifs <;> simp)
  have hua : u a ≠ 0 := by
    have hs := mem_chart_source ℂ a
    have han : AnalyticAt ℂ (u ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) :=
      analyticAt_chart hs (eventually_of_mem ((finite_range P.point).isClosed.isOpen_compl.mem_nhds
        ha) fun y hy => hud y (hoff y hy))
    have h0 : RiemannSurface.order u a = 0 := by
      rw [huo, hfa, hD, if_neg fun (h : a = P.point i) => ha ⟨i, h.symm⟩, if_neg hab]
      simp
    have h1 := han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1 h0
    rwa [Function.comp_apply, (chartAt ℂ a).left_inv hs] at h1
  have hub : u b = 0 := by
    refine apply_eq_zero_of_order_pos (hud b (hoff b hb)) ?_
    rw [huo]
    refine lt_of_lt_of_le ?_ (hfD b)
    rw [hD, if_neg fun (h : b = P.point i) => hb ⟨i, h.symm⟩, if_pos rfl]
    exact WithTop.coe_lt_coe.2 (by simp)
  refine ⟨(u a)⁻¹ • u, fun p hp => (hud p (hoff p hp)).const_smul _, fun z => ?_, ?_, ?_⟩
  · exact (MeromorphicAt.const ((u a)⁻¹) _).smul (hum z)
  · simp [hua]
  · simp [hub]

/-- The expansions of the functions which vanish at two further points: functions on the nodal
curve vanishing at the node. -/
def nodeExpansions (a b : X) : Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {c | ∃ f : X → ℂ, (∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
    (∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm)) ∧ f a = 0 ∧ f b = 0}
  zero_mem' := ⟨0, fun _ _ => mdifferentiableAt_const, fun i => .of_forall fun s => by simp, rfl,
    rfl⟩
  add_mem' {c d} := fun ⟨f, hf, hc, hfa, hfb⟩ ⟨u, hu, hd, hua, hub⟩ =>
    ⟨f + u, fun p hp => (hf p hp).add (hu p hp), fun i => (hc i).add_series (hd i),
      by simp [hfa, hua], by simp [hfb, hub]⟩
  smul_mem' r c := fun ⟨f, hf, hc, hfa, hfb⟩ =>
    ⟨r • f, fun p hp => (hf p hp).const_smul r, fun i => (hc i).smul_series r, by simp [hfa],
      by simp [hfb]⟩

section Algebra

omit [CompactSpace X] [ConnectedSpace X] [Nonempty ι] [Finite ι]

/-- The expansions of the constant function `1`. -/
theorem isExpansionAtZero_one (i : ι) :
    (1 : LaurentSeries ℂ).IsExpansionAtZero ((1 : X → ℂ) ∘ (P.coord i).symm) := by
  have h := LaurentSeries.isExpansionAtZero_monomial 0 1
  simp only [zpow_zero, mul_one] at h
  exact h

/-- The constants are expansions of global functions. -/
theorem one_mem_expansions : (1 : ι → LaurentSeries ℂ) ∈ P.expansions :=
  ⟨1, fun _ _ => mdifferentiableAt_const, P.isExpansionAtZero_one⟩

/-- The functions vanishing at the two points are among all. -/
theorem nodeExpansions_le_expansions (a b : X) : P.nodeExpansions a b ≤ P.expansions :=
  fun _ ⟨f, hf, hc, _⟩ => ⟨f, hf, hc⟩

/-- The functions vanishing at the two points form an ideal. -/
theorem mul_mem_nodeExpansions {a b : X} {c d : ι → LaurentSeries ℂ} (hc : c ∈ P.expansions)
    (hd : d ∈ P.nodeExpansions a b) : c * d ∈ P.nodeExpansions a b := by
  obtain ⟨f, hf, hfc⟩ := hc
  obtain ⟨u, hu, hud, hua, hub⟩ := hd
  exact ⟨f * u, fun p hp => (hf p hp).mul (hu p hp), fun i => (hfc i).mul_series (hud i),
    by simp [hua], by simp [hub]⟩

end Algebra

/-- The quotient by the functions vanishing at two points is spanned by two idempotents. -/
theorem exists_idempotents {a b : X} (hab : a ≠ b) (ha : a ∉ range P.point)
    (hb : b ∉ range P.point) :
    ∃ c₁ c₂ : ι → LaurentSeries ℂ, c₁ ∈ P.expansions ∧ c₂ ∈ P.expansions ∧
      c₁ + c₂ - 1 ∈ P.nodeExpansions a b ∧ c₁ * c₁ - c₁ ∈ P.nodeExpansions a b ∧
      c₂ * c₂ - c₂ ∈ P.nodeExpansions a b ∧ c₁ * c₂ ∈ P.nodeExpansions a b ∧
      ∀ d ∈ P.expansions, ∃ s t : ℂ, d - (s • c₁ + t • c₂) ∈ P.nodeExpansions a b := by
  obtain ⟨u, hu, hum, hua, hub⟩ := P.exists_separating hab ha hb
  obtain ⟨v, hv, hvm, hvb, hva⟩ := P.exists_separating hab.symm hb ha
  choose c₁ hc₁ using fun i => P.exists_expansion hum i
  choose c₂ hc₂ using fun i => P.exists_expansion hvm i
  refine ⟨c₁, c₂, ⟨u, hu, hc₁⟩, ⟨v, hv, hc₂⟩, ?_, ?_, ?_, ?_, fun d hd => ?_⟩
  · refine ⟨u + v + (-1 : ℂ) • 1, fun p hp => ((hu p hp).add (hv p hp)).add
      (mdifferentiableAt_const.const_smul _), fun i => ?_, by simp [hua, hva], by simp [hub, hvb]⟩
    rw [show (c₁ + c₂ - 1) i = c₁ i + c₂ i + (-1 : ℂ) • (1 : LaurentSeries ℂ) by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]; module]
    exact ((hc₁ i).add_series (hc₂ i)).add_series ((P.isExpansionAtZero_one i).smul_series _)
  · refine ⟨u * u + (-1 : ℂ) • u, fun p hp => ((hu p hp).mul (hu p hp)).add
      ((hu p hp).const_smul _), fun i => ?_, by simp [hua], by simp [hub]⟩
    rw [show (c₁ * c₁ - c₁) i = c₁ i * c₁ i + (-1 : ℂ) • c₁ i by
      simp only [Pi.sub_apply, Pi.mul_apply]; module]
    exact ((hc₁ i).mul_series (hc₁ i)).add_series ((hc₁ i).smul_series _)
  · refine ⟨v * v + (-1 : ℂ) • v, fun p hp => ((hv p hp).mul (hv p hp)).add
      ((hv p hp).const_smul _), fun i => ?_, by simp [hva], by simp [hvb]⟩
    rw [show (c₂ * c₂ - c₂) i = c₂ i * c₂ i + (-1 : ℂ) • c₂ i by
      simp only [Pi.sub_apply, Pi.mul_apply]; module]
    exact ((hc₂ i).mul_series (hc₂ i)).add_series ((hc₂ i).smul_series _)
  · exact ⟨u * v, fun p hp => (hu p hp).mul (hv p hp), fun i => (hc₁ i).mul_series (hc₂ i),
      by simp [hva], by simp [hub]⟩
  · obtain ⟨f, hf, hexp⟩ := hd
    refine ⟨f a, f b, f + (-(f a)) • u + (-(f b)) • v, fun p hp =>
      ((hf p hp).add ((hu p hp).const_smul _)).add ((hv p hp).const_smul _), fun i => ?_,
      by simp [hua, hva], by simp [hub, hvb]⟩
    rw [show (d - (f a • c₁ + f b • c₂)) i = d i + (-(f a)) • c₁ i + (-(f b)) • c₂ i by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; module]
    exact ((hexp i).add_series ((hc₁ i).smul_series _)).add_series ((hc₂ i).smul_series _)

/-- The functions vanishing at two further points have finite codimension modulo power series. -/
theorem finite_quotient_nodeExpansions_sup_powerTuples {a b : X} (hab : a ≠ b)
    (ha : a ∉ range P.point) (hb : b ∉ range P.point) :
    Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸ (P.nodeExpansions a b ⊔ powerTuples ι)) := by
  classical
  have := Fintype.ofFinite ι
  have := P.finite_quotient_expansions_sup_powerTuples
  obtain ⟨c₁, c₂, -, -, -, -, -, -, hdec⟩ := P.exists_idempotents hab ha hb
  have hle : P.expansions ≤ P.nodeExpansions a b ⊔ Submodule.span ℂ {c₁, c₂} := fun d hd => by
    obtain ⟨s, t, h⟩ := hdec d hd
    rw [← sub_add_cancel d (s • c₁ + t • c₂)]
    exact Submodule.add_mem_sup h (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  set G := P.nodeExpansions a b ⊔ powerTuples ι
  set E := P.expansions ⊔ powerTuples ι
  obtain ⟨F, hF, -, hFtop⟩ := exists_fg_le_monomialTuples (G := E) le_sup_right
  have : Module.Finite ℂ ↥(Submodule.span ℂ {c₁, c₂} ⊔ F) :=
    Module.Finite.iff_fg.2 ((Submodule.fg_span (Set.toFinite _)).sup hF)
  refine Module.Finite.of_surjective
    (G.mkQ.comp (Submodule.span ℂ {c₁, c₂} ⊔ F).subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  have htop : G ⊔ (Submodule.span ℂ {c₁, c₂} ⊔ F) = ⊤ := by
    refine top_unique (hFtop.ge.trans (sup_le ?_ (le_sup_right.trans le_sup_right)))
    exact sup_le (hle.trans (sup_le_sup le_sup_left le_sup_left)) (le_sup_right.trans le_sup_left)
  have h := congrArg (Submodule.map G.mkQ) htop
  rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_top,
    Submodule.range_mkQ] at h

end CFT.InsertionData
