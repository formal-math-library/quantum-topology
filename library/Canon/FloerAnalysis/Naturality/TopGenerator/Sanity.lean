/-
Tests for top generators of two families of circles.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.BigonClasses
import Canon.Lemmas.FloerAnalysis.Diagram.BigonSymmetric
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneTransversalModels
import Canon.Lemmas.FloerTheory.TopGenerator.MinusShift
import Canon.Lemmas.FloerTheory.TopGenerator.Torsion
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Models.FloerAnalysis.CubicBigons
import Canon.Models.FloerAnalysis.SineBigon
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SineBigonShape

/-!
# Tests for `FloerAnalysis.IsTopGenerator`

* With no circles, as for two families of a connected sum of no copies of `S¹ × S²`, the one
  generator is torsion and `Θ` is `[x, 0]`; the cycle `U [x, 0] = [x, -1]` is not `Θ`.
* On the Riemann sphere, the diagram of genus zero, there is exactly one top generator.
* In the plane, between the real axis and the punctured unit circle, with the basepoint `i/2` in
  the bigon, the two crossings are torsion, `1` lies one degree above `-1`, and for the complex
  structure the one top generator is `[1, 0]`.
* With the basepoint beside the bigon the complex is acyclic and nothing represents `Θ`; the
  pair `[-1, 0]` there is no cycle.
* In the plane, between the real axis and the whole unit circle, the crossing `1` is torsion for
  the basepoint `i/2` and is not for the basepoint `-2i`, which the periodic disk misses.
* Two top generators differ by a boundary, and any lift of the relative grading serves.  For
  crossing circles being in one `Spin^c` structure says that `π₂` is not empty, and a lift of the
  grading is a relative grading of the torsion generators.
* For crossing circles torsion is a property of the `Spin^c` structure.  Moved down by one level
  the complex of `Θ` is the complex of the flavour `-`.
* Two generators that no class joins, of two torsion structures, leave no top generator; nor do
  two classes of top degree.
* Only cycles are compared with `Θ`: between the real axis and a cubic that bounds two bigons with
  it, with the basepoint in the left one, `[-1, 0] + [1, -1]` represents `Θ`, although `[-1, 0]` has
  its degree, `[1, 0]` has a higher one, and neither is a boundary.
* Generators that are not torsion may lie in other structures: between the real axis and the union
  of a circle and a line the crossing on the line represents `Θ`, and those on the circle, which
  no class joins to it, are not torsion.
* In the genus-one diagram of `S¹ × S²`, a meridian and a sine wave over it on the torus with the
  basepoint off both bigons, both crossings are torsion, and for the complex structure `Θ` is the
  upper crossing at level `0` and nothing else.
* With the basepoint inside one bigon of that diagram neither crossing's structure is the torsion
  one: the upper crossing is not torsion, as the two bigons together have index `0` and
  multiplicity `1` there.
* For crossing circles and a point off them the condition is not vacuous: every class has an
  index and a multiplicity, and the condition relates exactly these.
-/

noncomputable section

namespace FloerAnalysis

namespace TopGeneratorSanity

open scoped Manifold ContDiff
open HeegaardFloer

/-! ### The choices -/

section Choices

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θ θ' : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2}

/-- Two lifts of the grading differ by a constant on torsion generators in one structure. -/
theorem sub_eq_sub {M M' : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M)
    (hM' : IsTorsionDegree a b z M') {y y' : ↥(torus a ∩ torus b)}
    (hy : IsTorsionGenerator a b z y) (hy' : IsTorsionGenerator a b z y')
    (h : AreInOneSpinClass a b z y y') : M' y - M y = M' y' - M y' := by
  obtain ⟨φ, μ, n, hμ, hn⟩ := h
  have h1 := hM y y' hy hy' φ μ n hμ hn
  have h2 := hM' y y' hy hy' φ μ n hμ hn
  omega

/-- The choice of the lift does not matter: every lift has a degree in which a top generator is
homogeneous, with all cycles of higher degree boundaries. -/
theorem exists_degree_of_isTopGenerator (h : IsTopGenerator a b z J θ)
    {M' : ↥(torus a ∩ torus b) → ℤ} (hM' : IsTorsionDegree a b z M') :
    ∃ e', IsHomogeneousTorsion a b z M' e' θ ∧
      ∀ e'' v, e' < e'' → IsHomogeneousTorsion a b z M' e'' v →
        nonPositiveDifferential a b z J v = 0 →
          v ∈ LinearMap.range (nonPositiveDifferential a b z J) := by
  obtain ⟨hconn, M, e, hM, hhom, -, hne, -, hmax⟩ := h
  obtain ⟨p, hp⟩ : θ.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h0 => hne (h0 ▸ zero_mem _)
  have hy := (hhom p hp).1
  have key : ∀ q : ↥(torus a ∩ torus b), IsTorsionGenerator a b z q →
      M' q - M q = M' p.1 - M p.1 := fun q hq => sub_eq_sub hM hM' hq hy (hconn q p.1 hq hy)
  refine ⟨e + (M' p.1 - M p.1), fun q hq => ⟨(hhom q hq).1, ?_⟩, fun e'' v he hv hcyc => ?_⟩
  · have := key q.1 (hhom q hq).1
    have := (hhom q hq).2
    omega
  · refine hmax (e'' - (M' p.1 - M p.1)) v (by omega) (fun q hq => ⟨(hv q hq).1, ?_⟩) hcyc
    have := key q.1 (hv q hq).1
    have := (hv q hq).2
    omega

/-- `Θ` is one class: two top generators differ by a boundary. -/
theorem sub_mem_range_of_isTopGenerator (h : IsTopGenerator a b z J θ)
    (h' : IsTopGenerator a b z J θ') :
    θ' - θ ∈ LinearMap.range (nonPositiveDifferential a b z J) := by
  obtain ⟨-, M, e, hM, hhom, hcyc, hne, hgen, hmax⟩ := id h
  obtain ⟨e', hhom', hmax'⟩ := exists_degree_of_isTopGenerator h' hM
  obtain ⟨-, -, -, -, -, hcyc', hne', -, -⟩ := h'
  have hle : e' ≤ e := not_lt.1 fun hlt => hne' (hmax e' θ' hlt hhom' hcyc')
  have hge : e ≤ e' := not_lt.1 fun hlt => hne (hmax' e θ hlt hhom hcyc)
  obtain rfl : e' = e := le_antisymm hle hge
  exact (hgen θ' hhom' hcyc').resolve_left hne'

/-- For crossing circles and a point off them, two generators are in one structure exactly when
`π₂` between them is not empty. -/
theorem areInOneSpinClass_iff_nonempty {α β : Fin d → Circle → S} (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hza : ∀ k, z ∉ Set.range (α k)) (hzb : ∀ k, z ∉ Set.range (β k))
    (y y' : ↥((torus fun j => Set.range (α j)) ∩ torus fun j => Set.range (β j))) :
    AreInOneSpinClass (fun j => Set.range (α j)) (fun j => Set.range (β j)) z y y' ↔
      Nonempty (WhitneyClass (torus fun j => Set.range (α j)) (torus fun j => Set.range (β j))
        (y : SymmetricProductSpace S d) y') :=
  ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => by
    obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).exists
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    exact ⟨φ, μ, n, hμ, hn⟩⟩

/-- For crossing circles and a point off them torsion is a condition on every periodic class:
each has an index and a multiplicity, and the first is twice the second. -/
theorem isTorsionGenerator_iff_forall_exists {α β : Fin d → Circle → S}
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hza : ∀ k, z ∉ Set.range (α k))
    (hzb : ∀ k, z ∉ Set.range (β k))
    (y : ↥((torus fun j => Set.range (α j)) ∩ torus fun j => Set.range (β j))) :
    IsTorsionGenerator (fun j => Set.range (α j)) (fun j => Set.range (β j)) z y ↔
      ∀ φ : WhitneyClass (torus fun j => Set.range (α j)) (torus fun j => Set.range (β j))
          (y : SymmetricProductSpace S d) y,
        ∃ n : ℤ, IsMaslovIndex (fun j => Set.range (α j)) (fun j => Set.range (β j)) φ (2 * n) ∧
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => Set.range (α j))
            (fun j => Set.range (β j)) z φ n := by
  refine ⟨fun h φ => ?_, fun h φ μ n hμ hn => ?_⟩
  · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).exists
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    exact ⟨n, h φ μ n hμ hn ▸ hμ, hn⟩
  · obtain ⟨m, hμ', hn'⟩ := h φ
    rw [(DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique hμ hμ',
      DiagramClasses.hasClassMultiplicity_unique hza hzb hn hn']

variable (a b z) in
/-- A lift of the grading is a relative grading of the torsion generators, whose indeterminacy
is zero. -/
theorem isTorsionDegree_iff_isRelativeGradingModel (M : ↥(torus a ∩ torus b) → ℤ) :
    IsTorsionDegree a b z M ↔
      IsRelativeGradingModel SymmetricProductSpace.mk a b z
        {y | IsTorsionGenerator a b z y} M := by
  have h0 : gradingIndeterminacyModel SymmetricProductSpace.mk a b z
      {y | IsTorsionGenerator a b z y} = 0 := by
    unfold gradingIndeterminacyModel
    rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero,
      Ideal.span_eq_bot]
    rintro k ⟨y, hy, ψ, μ, n, hμ, hn, rfl⟩
    rw [hy ψ μ n hμ hn]
    ring
  unfold IsRelativeGradingModel
  rw [h0]
  simp only [Nat.cast_zero, Int.modEq_zero_iff]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

end Choices

/-! ### No circles -/

section NoCircles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (z : S)

/-- The one generator. -/
def origin : ↥(torus a ∩ torus b) :=
  (Classical.choice (PointModel.nonempty_unique_torus_inter a b)).default

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
theorem eq_origin (y : ↥(torus a ∩ torus b)) : y = origin a b :=
  Subtype.ext (Subsingleton.elim _ _)

/-- With no circles the one generator is torsion. -/
theorem isTorsionGenerator (y : ↥(torus a ∩ torus b)) : IsTorsionGenerator a b z y := by
  intro φ μ n hμ hn
  have h1 := (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ
  have h2 := (PointModel.hasClassMultiplicity_iff _ a b z φ n).1 hn
  subst h1 h2
  rfl

/-- With no circles the one generator is in one structure with itself, by the constant disk. -/
theorem areInOneSpinClass (y y' : ↥(torus a ∩ torus b)) : AreInOneSpinClass a b z y y' :=
  ⟨Quot.mk _ ⟨_, PointModel.isWhitneyDisk_disk _ a b _ _⟩, 0, 0,
    (PointModel.hasClassMaslovIndex_iff _ a b _ 0).2 rfl,
    (PointModel.hasClassMultiplicity_iff _ a b z _ 0).2 rfl⟩

variable (J : ℝ → ∀ x : SymmetricProductSpace S 0,
  TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- With no circles the differential is zero. -/
theorem nonPositiveDifferential_eq_zero : nonPositiveDifferential a b z J = 0 := by
  have hc : ∀ (x y : ↥(torus a ∩ torus b)) (n : ℤ),
      levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S 0) y n = 0 := by
    intro x y n
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h.1)
  refine Finsupp.lhom_ext fun p r => ?_
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [hc]

/-- With no circles `Θ` is represented by `[x, 0]` and by no other chain. -/
theorem isTopGenerator_iff (θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator a b z J θ ↔
      θ = Finsupp.single (origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 := by
  have hd := nonPositiveDifferential_eq_zero a b z J
  constructor
  · rintro ⟨-, M, e, -, hhom, -, hne, -, hmax⟩
    rw [hd, LinearMap.range_zero, Submodule.mem_bot] at hne
    have he : e = M (origin a b) := by
      by_contra h
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
      have h1 := (hhom p hp).2
      rw [eq_origin a b p.1] at h1
      have hi : (p.2 : ℤ) ≤ 0 := p.2.2
      have h2 := hmax (M (origin a b)) (Finsupp.single (origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1)
        (by omega) (fun q hq => by
          rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
          subst hq
          exact ⟨isTorsionGenerator a b z _, by simp⟩) (by simp [hd])
      rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero] at h2
      exact one_ne_zero h2
    have hsupp : θ.support ⊆ {(origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := by
      intro p hp
      have h1 := (hhom p hp).2
      rw [eq_origin a b p.1] at h1
      exact Finset.mem_singleton.2 (Prod.ext (eq_origin a b p.1)
        (Subtype.ext (show (p.2 : ℤ) = 0 by omega)))
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · exact absurd (Finsupp.single_zero _) hne
    · rfl
  · rintro rfl
    refine ⟨fun y y' _ _ => areInOneSpinClass a b z y y', fun _ => 0, 0,
      fun y y' _ _ φ μ n hμ hn => ?_, fun p hp => ?_, by simp [hd], ?_, fun θ' hhom _ => ?_,
      fun e' θ' he' hhom _ => ?_⟩
    · rw [(PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ,
        (PointModel.hasClassMultiplicity_iff _ a b z φ n).1 hn]
      simp
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
      subst hp
      exact ⟨isTorsionGenerator a b z _, by simp⟩
    · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero
    · have hsupp : θ'.support ⊆ {(origin a b, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := fun p hp =>
        Finset.mem_singleton.2 (Prod.ext (eq_origin a b p.1) (Subtype.ext
          (show (p.2 : ℤ) = 0 by
            have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = 0 := (hhom p hp).2
            omega)))
      obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
    · have : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
        fun p hp => by
          have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = e' := (hhom p hp).2
          have hi : (p.2 : ℤ) ≤ 0 := p.2.2
          omega)
      rw [this]
      exact zero_mem _

/-- `U` applied to `Θ`, a cycle of lower degree, is not `Θ`. -/
theorem not_isTopGenerator_lower :
    ¬ IsTopGenerator a b z J
      (Finsupp.single (origin a b, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩) 1) := fun h => by
  have h' := (Finsupp.single_eq_single_iff _ _ _ _).1 ((isTopGenerator_iff a b z J _).1 h)
  simp at h'

/-- The zero chain, a boundary, is not `Θ`. -/
theorem not_isTopGenerator_zero : ¬ IsTopGenerator a b z J 0 := fun h =>
  one_ne_zero (Finsupp.single_eq_zero.1 ((isTopGenerator_iff a b z J 0).1 h).symm)

end NoCircles

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The diagram of genus zero on the Riemann sphere, the basepoint at infinity: two families of no
circles are equivalent, and they have one top generator. -/
theorem existsUnique_isTopGenerator_sphere (J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    ∃! θ, IsTopGenerator (fun k : Fin 0 => k.elim0) (fun k => k.elim0) (OnePoint.infty) J θ :=
  ⟨_, (isTopGenerator_iff _ _ _ J _).2 rfl, fun _ h => (isTopGenerator_iff _ _ _ J _).1 h⟩

end Sphere

/-! ### The bigon -/

section Bigon

open PlaneModel (standardStructure realAxisTorus puncturedCircleTorus bigonClass)
open Complex (I)

theorem chartedSpace_eq : FirstPower.chartedSpace ℂ = chartedSpaceSelf (Fin 1 → ℂ) := by
  have key : (OpenPartialHomeomorph.pi fun _ : Fin 1 => OpenPartialHomeomorph.refl ℂ) =
      OpenPartialHomeomorph.refl (Fin 1 → ℂ) := by
    ext <;> simp
  refine ChartedSpace.ext ?_ ?_
  · ext e
    constructor
    · rintro ⟨f, hf, rfl⟩
      have : f = fun _ => OpenPartialHomeomorph.refl ℂ := funext fun i => hf i (Set.mem_univ _)
      simp [this, key]
    · rintro rfl
      exact ⟨fun _ => OpenPartialHomeomorph.refl ℂ, fun i _ => rfl, key⟩
  · funext x
    exact key

/-- The quotient map of the plane onto its first symmetric product, as a bijection. -/
def planeEquiv : (Fin 1 → ℂ) ≃ SymmetricProductSpace ℂ 1 :=
  Equiv.ofBijective SymmetricProductSpace.mk
    ⟨FirstPower.mk_injective, SymmetricProductSpace.mk_surjective⟩

theorem contMDiff_mk : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω
    (SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) := by
  have h := FirstPower.contMDiff_mk (S := ℂ)
  rw [chartedSpace_eq] at h
  exact h

theorem contMDiff_planeEquiv_symm :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω planeEquiv.symm := by
  have h : @ContMDiff ℂ _ _ _ _ _ _ 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) _ _ _ _ _ _ _
      𝓘(ℂ, Fin 1 → ℂ) (Fin 1 → ℂ) _ (FirstPower.chartedSpace ℂ) ω planeEquiv.symm :=
    @Diffeomorph.contMDiff_invFun ℂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FirstPower.chartedSpace ℂ) _ _
      _ _
      (FirstPower.symmDiffeomorph ℂ)
  rw [chartedSpace_eq] at h
  exact h

/-- The plane is its own first symmetric product. -/
def Ψ : (Fin 1 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 where
  toEquiv := planeEquiv
  contMDiff_toFun := contMDiff_mk
  contMDiff_invFun := contMDiff_planeEquiv_symm

theorem Ψ_apply (p : Fin 1 → ℂ) : Ψ p = SymmetricProductSpace.mk p := rfl

/-- The real axis. -/
abbrev axis : Fin 1 → Set ℂ := fun _ => {w | w.im = 0}

/-- The unit circle without `-i`. -/
abbrev arc : Fin 1 → Set ℂ := fun _ => {w | ‖w‖ = 1 ∧ w ≠ -I}

theorem mem_crossings {c : ℂ} (hc : c = -1 ∨ c = 1) :
    Ψ (fun _ => c) ∈ torus axis ∩ torus arc := by
  have h : (fun _ : Fin 1 => c) ∈ realAxisTorus ∩ puncturedCircleTorus := by
    rw [PlaneModel.realAxisTorus_inter_puncturedCircleTorus]
    rcases hc with rfl | rfl <;> simp
  exact (ComplexTransport.generatorEquiv Ψ.toEquiv Ψ_apply axis arc ⟨_, h⟩).2

/-- The crossing `-1`. -/
def neg : ↥(torus axis ∩ torus arc) := ⟨Ψ fun _ => -1, mem_crossings (Or.inl rfl)⟩

/-- The crossing `1`. -/
def pos : ↥(torus axis ∩ torus arc) := ⟨Ψ fun _ => 1, mem_crossings (Or.inr rfl)⟩

theorem crossing_cases (y : ↥(torus axis ∩ torus arc)) : y = neg ∨ y = pos := by
  obtain ⟨y', hy'⟩ :=
    (ComplexTransport.generatorEquiv Ψ.toEquiv Ψ_apply axis arc).surjective y
  have h : y'.1 ∈ ({fun _ => -1, fun _ => 1} : Set (Fin 1 → ℂ)) :=
    PlaneModel.realAxisTorus_inter_puncturedCircleTorus ▸ y'.2
  subst hy'
  rcases h with h | h
  · exact Or.inl (Subtype.ext (congrArg Ψ h))
  · exact Or.inr (Subtype.ext (congrArg Ψ h))

theorem neg_ne_pos : neg ≠ pos := fun h => by
  have h' := congrFun (Ψ.toEquiv.injective (congrArg Subtype.val h)) 0
  norm_num at h'

/-- The basepoint in the bigon. -/
abbrev p₀ : ℂ := I / 2

theorem p₀_spec : ‖p₀‖ < 1 ∧ 0 < p₀.im := by
  constructor <;> simp [p₀]
  norm_num

/-- Index and multiplicity at `p₀` of a class are those of the class in the plane. -/
theorem exists_planeClass {c c' : Fin 1 → ℂ}
    (φ : WhitneyClass (torus axis) (torus arc) (Ψ c) (Ψ c')) :
    ∃ ψ : WhitneyClass realAxisTorus puncturedCircleTorus c c',
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk axis arc φ μ ↔
        HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) axis arc ψ μ) ∧
      ∀ n, HasClassMultiplicity SymmetricProductSpace.mk axis arc p₀ φ n ↔
        HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axis arc p₀ ψ n := by
  obtain ⟨ψ, rfl⟩ :=
    (MaslovTransport.classEquiv Ψ.toHomeomorph Ψ_apply axis arc c c').surjective φ
  exact ⟨ψ, ComplexTransport.hasClassMaslovIndex_classEquiv_iff Ψ Ψ_apply axis arc ψ,
    ComplexTransport.hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph Ψ_apply axis arc p₀ ψ⟩

/-- The two crossings are torsion. -/
theorem isTorsionGenerator_bigon (y : ↥(torus axis ∩ torus arc)) :
    IsTorsionGenerator axis arc p₀ y := by
  intro φ μ n hμ hn
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (y : SymmetricProductSpace ℂ 1) = Ψ fun _ => c := by
    rcases crossing_cases y with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := y
  subst hc
  obtain ⟨ψ, h1, h2⟩ := exists_planeClass φ
  rw [(PlaneModel.hasClassMaslovIndex_same_iff c ψ μ).1 ((h1 μ).1 hμ),
    PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos p₀_spec.1 p₀_spec.2 ((h2 n).1 hn)]
  rfl

theorem hasClassMaslovIndex_reversed
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1)) {μ : ℤ}
    (h : HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) axis arc φ μ) : μ = -1 :=
  (PlaneModel.hasClassMaslovIndex_bigon_reversed_iff φ μ).1 h

/-- Along the bigon the degree drops by `1 - 2`, so a lift of the grading has `1` one degree above
`-1`, and every function with this property is a lift. -/
theorem isTorsionDegree_iff (M : ↥(torus axis ∩ torus arc) → ℤ) :
    IsTorsionDegree axis arc p₀ M ↔ M pos = M neg + 1 := by
  constructor
  · intro hM
    have h := hM neg pos (isTorsionGenerator_bigon _) (isTorsionGenerator_bigon _)
      (MaslovTransport.classEquiv Ψ.toHomeomorph Ψ_apply axis arc (fun _ => -1) (fun _ => 1)
        bigonClass) 1 1
      ((ComplexTransport.hasClassMaslovIndex_classEquiv_iff Ψ Ψ_apply axis arc _ 1).2
        ((PlaneModel.hasClassMaslovIndex_bigon_iff _ 1).2 rfl))
      ((ComplexTransport.hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph Ψ_apply axis arc p₀
        _ 1).2
        ((PlaneModel.hasClassMultiplicity_bigonClass_iff_of_im_pos p₀_spec.1 p₀_spec.2).2 rfl))
    omega
  · intro hM y y' _ _ φ μ n hμ hn
    rcases crossing_cases y with rfl | rfl <;> rcases crossing_cases y' with rfl | rfl <;>
      obtain ⟨ψ, h1, h2⟩ := exists_planeClass φ <;>
      have hμ' := (h1 μ).1 hμ <;> have hn' := (h2 n).1 hn
    · rw [(PlaneModel.hasClassMaslovIndex_same_iff _ ψ μ).1 hμ',
        PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos p₀_spec.1 p₀_spec.2 hn']
      omega
    · rw [(PlaneModel.hasClassMaslovIndex_bigon_iff ψ μ).1 hμ',
        PlaneModel.eq_one_of_hasClassMultiplicity_of_im_pos p₀_spec.1 p₀_spec.2 hn']
      omega
    · rw [hasClassMaslovIndex_reversed ψ hμ',
        PlaneModel.eq_neg_one_of_hasClassMultiplicity_of_im_pos p₀_spec.1 p₀_spec.2 hn']
      omega
    · rw [(PlaneModel.hasClassMaslovIndex_same_iff _ ψ μ).1 hμ',
        PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos p₀_spec.1 p₀_spec.2 hn']
      omega

/-- The two crossings are in one structure: constant disks, the bigon and its reflection. -/
theorem areInOneSpinClass_bigon (y y' : ↥(torus axis ∩ torus arc)) :
    AreInOneSpinClass axis arc p₀ y y' :=
  BigonSymmetric.exists_class p₀_spec.2.ne' p₀_spec.1.ne y y'

/-- The complex structure of the first symmetric product, as a constant path. -/
abbrev symStructure : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

theorem levelCount_plane (c c' : Fin 1 → ℂ) (n : ℤ) :
    levelCount SymmetricProductSpace.mk axis arc p₀ symStructure (Ψ c) (Ψ c') n =
      levelCount (fun p : Fin 1 → ℂ => p) axis arc p₀ standardStructure c c' n := by
  unfold levelCount
  split_ifs
  · rfl
  · exact ComplexTransport.diskCount_classEquiv Ψ Ψ_apply axis arc
      (ModuliTransport.intertwines_smul_I Ψ) c c' fun φ =>
      and_congr
        (forall_congr' fun μ => imp_congr
          (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Ψ Ψ_apply axis arc φ μ) Iff.rfl)
        (forall_congr' fun k => iff_congr
          (ComplexTransport.hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph Ψ_apply axis arc
            p₀ φ k) Iff.rfl)

/-- The one counted disk is the bigon, of multiplicity one at the basepoint. -/
theorem levelCount_values (n : ℤ) :
    levelCount SymmetricProductSpace.mk axis arc p₀ symStructure (neg : SymmetricProductSpace ℂ 1)
        pos n = (if n = 1 then 1 else 0) ∧
      ∀ y, levelCount SymmetricProductSpace.mk axis arc p₀ symStructure
          (pos : SymmetricProductSpace ℂ 1) y.1 n = 0 ∧
        (y = neg → levelCount SymmetricProductSpace.mk axis arc p₀ symStructure
          (neg : SymmetricProductSpace ℂ 1) y.1 n = 0) := by
  refine ⟨?_, fun y => ⟨?_, ?_⟩⟩
  · rw [show (neg : SymmetricProductSpace ℂ 1) = Ψ fun _ => -1 from rfl,
      show (pos : SymmetricProductSpace ℂ 1) = Ψ fun _ => 1 from rfl, levelCount_plane]
    unfold levelCount
    by_cases h : n = 1
    · subst h
      rw [if_neg (by norm_num), if_pos rfl]
      exact PlaneModel.diskCount_bigon_of_pos
        ⟨fun μ => (PlaneModel.hasClassMaslovIndex_bigon_iff _ μ).1, fun k =>
          PlaneModel.hasClassMultiplicity_bigonClass_iff_of_im_pos p₀_spec.1 p₀_spec.2⟩
    · rw [if_neg h]
      split_ifs
      · rfl
      · exact PlaneModel.diskCount_bigon_of_neg fun hP => h
          ((hP.2 1).1 ((PlaneModel.hasClassMultiplicity_bigonClass_iff_of_im_pos p₀_spec.1
            p₀_spec.2).2 rfl)).symm
  · rcases crossing_cases y with rfl | rfl
    · rw [show (neg : SymmetricProductSpace ℂ 1) = Ψ fun _ => -1 from rfl,
        show (pos : SymmetricProductSpace ℂ 1) = Ψ fun _ => 1 from rfl, levelCount_plane]
      unfold levelCount
      split_ifs
      · rfl
      · exact PlaneModel.diskCount_reversed _
    · rw [show (pos : SymmetricProductSpace ℂ 1) = Ψ fun _ => 1 from rfl, levelCount_plane]
      unfold levelCount
      split_ifs
      · rfl
      · exact PlaneModel.diskCount_same _ _
  · rintro rfl
    rw [show (neg : SymmetricProductSpace ℂ 1) = Ψ fun _ => -1 from rfl, levelCount_plane]
    unfold levelCount
    split_ifs
    · rfl
    · exact PlaneModel.diskCount_same _ _

/-- The differential: `[-1, i] ↦ [1, i - 1]` and `[1, i] ↦ 0`. -/
theorem nonPositiveDifferential_single (y : ↥(torus axis ∩ torus arc))
    (i : ↥(Set.Iic (0 : ℤ))) :
    nonPositiveDifferential axis arc p₀ symStructure (Finsupp.single (y, i) 1) =
      open Classical in
      if y = neg then Finsupp.single (pos, ⟨(i : ℤ) - 1,
        Set.mem_Iic.2 (by have : (i : ℤ) ≤ 0 := i.2; omega)⟩) 1 else 0 := by
  classical
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single, one_smul]
  have hi : (i : ℤ) ≤ 0 := i.2
  rcases crossing_cases y with rfl | rfl
  · rw [if_pos rfl]
    refine (finsum_eq_single _ (pos, ⟨(i : ℤ) - 1, Set.mem_Iic.2 (by omega)⟩)
      fun p hp => ?_).trans ?_
    · rcases crossing_cases p.1 with h | h
      · simp [h, ((levelCount_values _).2 neg).2 rfl]
      · have hne : (i : ℤ) - p.2 ≠ 1 := fun e =>
          hp (Prod.ext h (Subtype.ext (show (p.2 : ℤ) = (i : ℤ) - 1 by omega)))
        simp [h, (levelCount_values _).1, hne]
    · simp [(levelCount_values _).1]
  · rw [if_neg neg_ne_pos.symm]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    simp [((levelCount_values _).2 p.1).1]

/-- The coefficient of `[-1, i]` comes back at `[1, i - 1]`; nothing else is hit. -/
theorem nonPositiveDifferential_apply
    (v : ↥(torus axis ∩ torus arc) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)
    (q : ↥(torus axis ∩ torus arc) × ↥(Set.Iic (0 : ℤ))) :
    nonPositiveDifferential axis arc p₀ symStructure v q =
      open Classical in
      if h : q.1 = pos ∧ (q.2 : ℤ) + 1 ≤ 0 then v (neg, ⟨(q.2 : ℤ) + 1, h.2⟩) else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw]
    split_ifs <;> simp
  | single p r =>
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · simp
    rw [show p = (p.1, p.2) from rfl, nonPositiveDifferential_single]
    rcases crossing_cases p.1 with hp | hp
    · rw [if_pos hp]
      by_cases h : q.1 = pos ∧ (q.2 : ℤ) + 1 ≤ 0
      · rw [dif_pos h, Finsupp.single_apply, Finsupp.single_apply]
        refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
        · exact Prod.ext hp (Subtype.ext (show (p.2 : ℤ) = (q.2 : ℤ) + 1 by
            have := congrArg (fun t => (t.2 : ℤ)) e
            simp at this
            omega))
        · exact Prod.ext h.1.symm (Subtype.ext (show (p.2 : ℤ) - 1 = (q.2 : ℤ) by
            have := congrArg (fun t => (t.2 : ℤ)) e
            simp at this
            omega))
      · rw [dif_neg h, Finsupp.single_eq_of_ne]
        intro e
        have hi : (p.2 : ℤ) ≤ 0 := p.2.2
        exact h ⟨(congrArg Prod.fst e), by
          have := congrArg (fun t => (t.2 : ℤ)) e
          simp at this
          omega⟩
    · rw [if_neg (fun e => neg_ne_pos (e.symm.trans hp)), Finsupp.zero_apply]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne]
        intro e
        exact neg_ne_pos ((congrArg Prod.fst e).trans hp)
      · rfl

/-- Between the axis and the punctured circle `Θ` is `[1, 0]` and nothing else: `[1, -1]` is a
boundary, `[-1, 0]` is no cycle. -/
theorem isTopGenerator_bigon_iff
    (θ : ↥(torus axis ∩ torus arc) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator axis arc p₀ symStructure θ ↔
      θ = Finsupp.single (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 := by
  classical
  constructor
  · rintro ⟨-, M, e, hM, hhom, hcyc, hne, -, -⟩
    have hneg : ∀ i, θ (neg, i) = 0 := fun i => by
      have hi : (i : ℤ) ≤ 0 := i.2
      have h := DFunLike.congr_fun hcyc (pos, ⟨(i : ℤ) - 1, Set.mem_Iic.2 (by omega)⟩)
      rw [nonPositiveDifferential_apply, dif_pos ⟨rfl, by simpa using hi⟩] at h
      simpa using h
    have h0 : θ (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) ≠ 0 := fun h0 => hne ⟨θ.sum fun p r =>
        if h : (p.2 : ℤ) + 1 ≤ 0 then Finsupp.single (neg, ⟨(p.2 : ℤ) + 1, h⟩) r else 0, by
      rw [map_finsuppSum]
      conv_rhs => rw [← θ.sum_single]
      refine Finsupp.sum_congr fun p hp => ?_
      rcases crossing_cases p.1 with h | h
      · exact absurd (show θ p = 0 by rw [show p = (neg, p.2) from Prod.ext h rfl]; exact hneg _)
          (Finsupp.mem_support_iff.1 hp)
      have hi : (p.2 : ℤ) ≤ 0 := p.2.2
      have hi' : (p.2 : ℤ) + 1 ≤ 0 := by
        by_contra hlt
        refine Finsupp.mem_support_iff.1 hp ?_
        rwa [show p = (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) from
          Prod.ext h (Subtype.ext (show (p.2 : ℤ) = 0 by omega))]
      rw [dif_pos hi', ← Finsupp.smul_single_one, map_smul, nonPositiveDifferential_single,
        if_pos rfl, Finsupp.smul_single_one]
      exact congrArg (Finsupp.single · (θ p)) (Prod.ext h.symm (Subtype.ext (by simp)))⟩
    refine Finsupp.ext fun p => ?_
    have hp0 := (hhom _ (Finsupp.mem_support_iff.2 h0)).2
    have h1 : θ (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) = 1 :=
      ((by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) _).resolve_left h0
    by_cases hp : p = (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩)
    · rw [hp, Finsupp.single_eq_same, h1]
    rw [Finsupp.single_eq_of_ne hp]
    rcases crossing_cases p.1 with h | h
    · rw [show p = (neg, p.2) from Prod.ext h rfl]
      exact hneg _
    · by_contra hne'
      have h2 := (hhom p (Finsupp.mem_support_iff.2 hne')).2
      rw [h] at h2
      exact hp (Prod.ext h (Subtype.ext (show (p.2 : ℤ) = 0 by simp at hp0; omega)))
  · rintro rfl
    refine ⟨fun y y' _ _ => areInOneSpinClass_bigon y y', fun y => if y = pos then 1 else 0, 1,
      (isTorsionDegree_iff _).2 ?_, fun p hp => ?_, ?_, ?_, fun θ' hhom _ => ?_,
      fun e' θ' he' hhom _ => ?_⟩
    · simp [neg_ne_pos]
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
      subst hp
      exact ⟨isTorsionGenerator_bigon _, by simp⟩
    · rw [nonPositiveDifferential_single, if_neg neg_ne_pos.symm]
    · rintro ⟨v, hv⟩
      have h := DFunLike.congr_fun hv (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩)
      rw [nonPositiveDifferential_apply, dif_neg (by simp), Finsupp.single_eq_same] at h
      exact zero_ne_one h
    · have hsupp : θ'.support ⊆ {(pos, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := fun p hp => by
        have h1 : (if p.1 = pos then (1 : ℤ) else 0) + 2 * (p.2 : ℤ) = 1 := (hhom p hp).2
        refine Finset.mem_singleton.2 (Prod.ext ?_ (Subtype.ext (show (p.2 : ℤ) = 0 by
          split_ifs at h1 <;> omega)))
        by_contra hp'
        rw [if_neg hp'] at h1
        omega
      obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
    · have : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
        fun p hp => by
          have h1 : (if p.1 = pos then (1 : ℤ) else 0) + 2 * (p.2 : ℤ) = e' := (hhom p hp).2
          have hi : (p.2 : ℤ) ≤ 0 := p.2.2
          split_ifs at h1 <;> omega)
      rw [this]
      exact zero_mem _

/-- The pair `[x, i]` has degree `M x + 2 i`: the differential takes the homogeneous chain
`[-1, i]` of that degree to a chain of one degree less. -/
theorem isHomogeneousTorsion_differential (M : ↥(torus axis ∩ torus arc) → ℤ)
    (hM : M pos = M neg + 1) (i : ↥(Set.Iic (0 : ℤ))) :
    IsHomogeneousTorsion axis arc p₀ M (M neg + 2 * (i : ℤ) - 1)
      (nonPositiveDifferential axis arc p₀ symStructure (Finsupp.single (neg, i) 1)) := by
  rw [nonPositiveDifferential_single, if_pos rfl]
  intro p hp
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
  subst hp
  refine ⟨isTorsionGenerator_bigon _, ?_⟩
  rw [hM]
  push_cast
  ring

/-- `Θ = [1, 0]` has degree one above `[-1, 0]`, and the boundary `[1, -1]` of `[-1, 0]` has
degree one below it: a level counts twice and the differential lowers the degree by one. -/
theorem isTopGenerator_bigon_degree :
    IsTopGenerator axis arc p₀ symStructure
        (Finsupp.single (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1) ∧
      IsTorsionDegree axis arc p₀ (fun y => open Classical in if y = pos then 1 else 0) ∧
      IsHomogeneousTorsion axis arc p₀ (fun y => open Classical in if y = pos then 1 else 0) 1
        (Finsupp.single (pos, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1) ∧
      IsHomogeneousTorsion axis arc p₀ (fun y => open Classical in if y = pos then 1 else 0) (-1)
        (nonPositiveDifferential axis arc p₀ symStructure
          (Finsupp.single (neg, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1)) := by
  classical
  refine ⟨(isTopGenerator_bigon_iff _).2 rfl, (isTorsionDegree_iff _).2 (by simp [neg_ne_pos]),
    fun p hp => ?_, ?_⟩
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
    subst hp
    exact ⟨isTorsionGenerator_bigon _, by simp⟩
  · simpa [neg_ne_pos] using isHomogeneousTorsion_differential
      (fun y => if y = pos then (1 : ℤ) else 0) (by simp [neg_ne_pos]) ⟨0, Set.mem_Iic.2 le_rfl⟩

end Bigon

/-! ### The whole circle -/

section FullCircle

open PlaneModel (planeDisk planeDisk_eval isWhitneyDisk_planeDisk_iff diskExtension_of_mem
  cos_nonneg_of_mem cos_nonpos_of_mem)
open ModelDisk (circlePt coe_circlePt norm_circlePt re_circlePt im_circlePt continuous_circlePt
  exists_continuousOn_exp_eq)
open Complex (I)
open Metric (closedBall sphere)

/-- The unit circle. -/
abbrev circ : Fin 1 → Set ℂ := fun _ => sphere (0 : ℂ) 1

/-- The crossing `1`. -/
def one : ↥(torus axis ∩ torus circ) :=
  ⟨Ψ fun _ => 1, ⟨fun _ => 1, fun _ => by simp, rfl⟩, ⟨fun _ => 1, fun _ => by simp, rfl⟩⟩

/-- A Whitney disk of the plane from `1` to itself: there is an integer `k` such that it turns `k`
times about `i/2` and has Maslov index `2 k` and no other. -/
theorem exists_turn {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} (sphere (0 : ℂ) 1) 1 1 u) :
    ∃ k : ℤ, ModelDisk.HasWinding (fun z => diskExtension u z - I / 2) k ∧ ∀ μ,
      HasMaslovIndex (fun p : Fin 1 → ℂ => p) axis circ (fun _ => 1) (fun _ => 1) (planeDisk u) μ ↔
        μ = 2 * k := by
  have hπ := Real.pi_pos
  have hα : ∀ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), (u (circlePt t)).im = 0 := fun t ht =>
    hu.2.2.1 _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  have hβ : ∀ t ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), ‖u (circlePt t)‖ = 1 := fun t ht =>
    mem_sphere_zero_iff_norm.1
      (hu.2.2.2 _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))
  obtain ⟨θ, hθ, hθu⟩ := exists_continuousOn_exp_eq (f := fun t => u (circlePt t))
    (u.continuous.comp continuous_circlePt).continuousOn hβ
  have hends : u (circlePt (Real.pi / 2)) = 1 ∧ u (circlePt (-(Real.pi / 2))) = 1 ∧
      u (circlePt (3 * Real.pi / 2)) = 1 :=
    ⟨hu.2.1 _ ModelDisk.coe_circlePt_pi_div_two,
      hu.1 _ (by rw [coe_circlePt, ModelDisk.exp_neg_pi_div_two_mul_I]),
      hu.1 _ PlaneModel.coe_circlePt_three_pi_div_two⟩
  have hext : ∀ t : ℝ, diskExtension u (Complex.exp (t * I)) = u (circlePt t) := fun t =>
    diskExtension_of_mem u (circlePt t).2
  obtain ⟨k, hk⟩ := ModelDisk.exists_hasWinding (g := fun z => diskExtension u z - I / 2)
    (((PlaneModel.continuousOn_diskExtension_sub u (I / 2)).mono Metric.sphere_subset_closedBall))
    fun z hz h => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [diskExtension_of_mem u hz', sub_eq_zero] at h
      rcases le_total 0 z.re with hre | hre
      · have h1 := hu.2.2.1 ⟨z, hz'⟩ hz hre
        rw [Set.mem_ofPred_eq, h] at h1
        simp at h1
      · have h1 := mem_sphere_zero_iff_norm.1 (hu.2.2.2 ⟨z, hz'⟩ hz hre)
        rw [h] at h1
        norm_num at h1
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, hsum⟩ := id hk
  -- along the real arc the argument of `u - i/2` returns
  have hslit : ∀ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      u (circlePt t) - I / 2 ∈ Complex.slitPlane := fun t ht =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by simp [hα t ht]))
  have e1 : ϑ₁ (Real.pi / 2) - ϑ₁ (-(Real.pi / 2)) =
      Complex.arg (u (circlePt (Real.pi / 2)) - I / 2) -
        Complex.arg (u (circlePt (-(Real.pi / 2))) - I / 2) :=
    ModelDisk.sub_eq_sub_of_exp_eq (ϑ' := fun t => Complex.arg (u (circlePt t) - I / 2))
      (by linarith) c₁
      (fun t ht => ((Complex.continuousAt_arg (hslit t ht)).comp
        (f := fun t => u (circlePt t) - I / 2)
        ((u.continuous.comp continuous_circlePt).sub continuous_const).continuousAt
        ).continuousWithinAt)
      fun t ht => by
        rw [h₁ t ht]
        dsimp only
        rw [hext,
          ModelDisk.exp_arg_mul_I (Complex.slitPlane_ne_zero (hslit t ht))]
  -- along the circle it increases as the argument of `u`
  have hre : ∀ t : ℝ, 0 < (1 - I / 2 * Complex.exp (-(θ t : ℂ) * I)).re := fun t => by
    have h : ‖I / 2 * Complex.exp (((-θ t : ℝ) : ℂ) * I)‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      simp
    have h' := (abs_le.1 (Complex.abs_re_le_norm (I / 2 * Complex.exp (((-θ t : ℝ) : ℂ) * I)))).2
    rw [show (-(θ t : ℂ) * I) = ((-θ t : ℝ) : ℂ) * I by push_cast; ring, Complex.sub_re,
      Complex.one_re]
    linarith
  set α : ℝ → ℝ := fun t => Complex.arg (1 - I / 2 * Complex.exp (-(θ t : ℂ) * I)) with hαdef
  have e2 : ϑ₂ (3 * Real.pi / 2) - ϑ₂ (Real.pi / 2) =
      (θ (3 * Real.pi / 2) + α (3 * Real.pi / 2)) - (θ (Real.pi / 2) + α (Real.pi / 2)) :=
    ModelDisk.sub_eq_sub_of_exp_eq (ϑ' := fun t => θ t + α t) (by linarith) c₂
      (hθ.add fun t ht => (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff.2 (Or.inl (hre t)))).comp_continuousWithinAt
          (f := fun t => 1 - I / 2 * Complex.exp (-(θ t : ℂ) * I))
          (continuousWithinAt_const.sub (continuousWithinAt_const.mul
            ((Complex.continuous_exp.continuousAt).comp_continuousWithinAt
              ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                (hθ t ht)).neg.mul continuousWithinAt_const)))))
      fun t ht => by
        have hne : 1 - I / 2 * Complex.exp (-(θ t : ℂ) * I) ≠ 0 := fun h0 => by
          have := hre t
          rw [h0] at this
          simp at this
        have he : u (circlePt t) - I / 2 =
            Complex.exp (θ t * I) * (1 - I / 2 * Complex.exp (-(θ t : ℂ) * I)) := by
          rw [show u (circlePt t) = Complex.exp (θ t * I) from hθu t ht, neg_mul, Complex.exp_neg]
          field_simp
        rw [h₂ t ht]
        dsimp only
        rw [hext, he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc,
          Complex.ofReal_add, add_mul, Complex.exp_add, ModelDisk.exp_arg_mul_I hne]
  have hα' : α (3 * Real.pi / 2) = α (Real.pi / 2) := by
    have h := fun t ht => (show u (circlePt t) = Complex.exp (θ t * I) from hθu t ht)
    have ha := h (Real.pi / 2) ⟨le_rfl, by linarith⟩
    have hb := h (3 * Real.pi / 2) ⟨by linarith, le_rfl⟩
    rw [hends.1] at ha
    rw [hends.2.2] at hb
    simp only [hαdef, neg_mul, Complex.exp_neg, ← ha, ← hb]
  rw [hends.1, hends.2.1, sub_self] at e1
  refine ⟨k, hk, fun μ => ?_⟩
  refine (PlaneModel.hasMaslovIndex_real_circle_iff (Or.inl rfl) (Or.inl rfl) hθ hα hθu).trans ?_
  have hinc : θ (3 * Real.pi / 2) - θ (Real.pi / 2) = 2 * Real.pi * k := by linarith
  rw [hinc]
  constructor
  · intro h
    have h' : (μ : ℝ) = 2 * k := mul_left_cancel₀ hπ.ne' (by linarith)
    exact_mod_cast h'
  · rintro rfl
    push_cast
    ring

/-- The turns about `i/2` do not change along a homotopy of Whitney disks. -/
theorem turn_of_homotopicWith {U V : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : ContinuousMap.HomotopicWith U V (IsWhitneyDisk
      (torus.model (fun p : Fin 1 → ℂ => p) axis) (torus.model (fun p : Fin 1 → ℂ => p) circ)
      (fun _ => 1) (fun _ => 1))) {k : ℤ}
    (hk : ModelDisk.HasWinding
      (fun z => diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z -
        I / 2) k) :
    ModelDisk.HasWinding
      (fun z => diskExtension (⟨fun z => V z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z -
        I / 2) k := by
  obtain ⟨H⟩ := h
  classical
  let F : ℝ → ℂ → ℂ := fun s z =>
    (if hz : z ∈ closedBall (0 : ℂ) 1 then H (Set.projIcc 0 1 zero_le_one s, ⟨z, hz⟩) 0 else 0) -
      I / 2
  have h0 : ∀ z : ℂ, ‖z‖ = 1 →
      diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z - I / 2 =
        F 0 z := fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    simp [F, diskExtension, hz', hz.le]
  have h1 : ∀ z : ℂ, ‖z‖ = 1 → F 1 z =
      diskExtension (⟨fun z => V z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z - I / 2 :=
    fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    simp [F, diskExtension, hz', hz.le]
  refine (MultiplicityUnique.hasWinding_of_homotopy (F := F) ?_ ?_ (hk.congr h0)).congr h1
  · refine ContinuousOn.sub ?_ continuousOn_const
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) =>
        H (Set.projIcc 0 1 zero_le_one q.1.1,
          ⟨q.1.2, Metric.sphere_subset_closedBall q.2.2⟩) 0 :=
      (continuous_apply 0).comp (H.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk (Continuous.subtype_mk (by fun_prop) _)))
    refine this.congr fun q => ?_
    show _ = dite _ _ _
    rw [dif_pos (Metric.sphere_subset_closedBall q.2.2)]
  · intro s _ z hz h'
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    simp only [F, dif_pos hz', sub_eq_zero] at h'
    obtain ⟨-, -, hA, hB⟩ := H.prop (Set.projIcc 0 1 zero_le_one s)
    rcases le_total 0 z.re with hre | hre
    · have h1 := FirstPower.mem_torus_model_iff.1 (hA ⟨z, hz'⟩ hz hre)
      change (H (Set.projIcc 0 1 zero_le_one s, ⟨z, hz'⟩) 0).im = 0 at h1
      rw [h'] at h1
      simp at h1
    · have h1 := FirstPower.mem_torus_model_iff.1 (hB ⟨z, hz'⟩ hz hre)
      change H (Set.projIcc 0 1 zero_le_one s, ⟨z, hz'⟩) 0 ∈ sphere (0 : ℂ) 1 at h1
      rw [h', mem_sphere_zero_iff_norm] at h1
      norm_num at h1

/-- With the basepoint `i/2` inside the circle every periodic class has index twice its
multiplicity, so the crossing `1` is torsion. -/
theorem isTorsionGenerator_one : IsTorsionGenerator axis circ (I / 2) one := by
  intro φ μ n hμ hn
  obtain ⟨ψ, rfl⟩ :=
    (MaslovTransport.classEquiv Ψ.toHomeomorph Ψ_apply axis circ
      (fun _ => 1) (fun _ => 1)).surjective φ
  obtain ⟨U, hU, hUψ, hUμ⟩ :=
    (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Ψ Ψ_apply axis circ ψ μ).1 hμ
  obtain ⟨V, hV, hVψ, hVn⟩ :=
    (ComplexTransport.hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph Ψ_apply axis circ (I / 2)
      ψ n).1 hn
  rw [← planeDisk_eval U] at hUμ
  obtain ⟨k, hk, hμk⟩ := exists_turn (isWhitneyDisk_planeDisk_iff.1
    ((planeDisk_eval U).symm ▸ hU))
  rw [(hμk μ).1 hUμ]
  have hinv : ∀ (A B : {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ) //
      IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) axis)
        (torus.model (fun p : Fin 1 → ℂ => p) circ) (fun _ => 1) (fun _ => 1) U}),
      ContinuousMap.HomotopicWith A.1 B.1 (IsWhitneyDisk
        (torus.model (fun p : Fin 1 → ℂ => p) axis) (torus.model (fun p : Fin 1 → ℂ => p) circ)
        (fun _ => 1) (fun _ => 1)) →
      ModelDisk.HasWinding (fun z => diskExtension
        (⟨fun z => A.1 z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z - I / 2) k =
      ModelDisk.HasWinding (fun z => diskExtension
        (⟨fun z => B.1 z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z - I / 2) k :=
    fun A B h => propext ⟨turn_of_homotopicWith h, turn_of_homotopicWith h.symm⟩
  have hkV := (congrArg (Quot.lift _ hinv) (hUψ.trans hVψ.symm)).mp hk
  rw [(PlaneModel.hasWinding_of_hasMultiplicity_eval hVn).unique hkV]

/-- The loop of `SineBigon` in the plane: on the boundary it is `1` on the right and runs once
round the unit circle on the left. -/
def loopDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => 1 + 2 * I * Complex.exp ((SineBigon.angle (z : ℂ) : ℂ) * I) *
      (SineBigon.height (z : ℂ) : ℂ), by
    have h : Continuous fun z : closedBall (0 : ℂ) 1 => SineBigon.height (z : ℂ) :=
      SineBigon.continuous_height.domRestrict
    unfold SineBigon.angle
    fun_prop⟩

theorem loopDisk_boundary {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → loopDisk z = 1) ∧
      ((z : ℂ).re ≤ 0 → loopDisk z = Complex.exp ((2 * SineBigon.angle (z : ℂ) : ℝ) * I)) := by
  obtain ⟨hr, hl⟩ := SineBigon.height_of_norm_eq_one hz
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show (1 : ℂ) + _ * ((SineBigon.height (z : ℂ) : ℝ) : ℂ) = 1
    simp [hr h]
  · show (1 : ℂ) + _ * ((SineBigon.height (z : ℂ) : ℝ) : ℂ) = _
    rw [hl h]
    push_cast
    rw [mul_assoc (2 : ℂ), Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_two_mul,
      Complex.sin_two_mul]
    linear_combination 2 * Complex.sin_sq_add_cos_sq (SineBigon.angle (z : ℂ) : ℂ) * (-1 : ℂ) +
      2 * Complex.sin (SineBigon.angle (z : ℂ) : ℂ) ^ 2 * Complex.I_sq

/-- With the basepoint `-2i`, which no disk of the loop's class meets, the crossing `1` is not
torsion: the loop has index `-2` and multiplicity `0`. -/
theorem not_isTorsionGenerator_one : ¬ IsTorsionGenerator axis circ (-2 * I) one := by
  intro h
  have hπ := Real.pi_pos
  have hu : IsWhitneyDisk {w : ℂ | w.im = 0} (sphere (0 : ℂ) 1) 1 1 loopDisk := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
    · rw [(loopDisk_boundary (z := z) (by simp [hz])).1 (by simp [hz])]
    · rw [(loopDisk_boundary (z := z) (by simp [hz])).1 (by simp [hz])]
    · simp [(loopDisk_boundary hn).1 hre]
    · rw [(loopDisk_boundary hn).2 hre, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hU := isWhitneyDisk_planeDisk_iff (x := fun _ : Fin 1 => (1 : ℂ))
    (y := fun _ : Fin 1 => (1 : ℂ)) |>.2 hu
  have hμ : HasMaslovIndex (fun p : Fin 1 → ℂ => p) axis circ (fun _ => 1) (fun _ => 1)
      (planeDisk loopDisk) (-2) := by
    refine (PlaneModel.hasMaslovIndex_real_circle_iff (Or.inl rfl) (Or.inl rfl)
      (θ := fun t => 2 * SineBigon.angle (circlePt t : ℂ)) ?_ (fun t ht => ?_) fun t ht => ?_).2 ?_
    · unfold SineBigon.angle
      fun_prop
    · rw [(loopDisk_boundary (norm_circlePt t)).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)]
      simp
    · exact (loopDisk_boundary (norm_circlePt t)).2
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
    · simp only [SineBigon.angle, im_circlePt, Real.sin_pi_div_two,
        show Real.sin (3 * Real.pi / 2) = -1 by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]]
      push_cast
      ring
  have hn : HasMultiplicity (fun p : Fin 1 → ℂ => p) (-2 * I) (planeDisk loopDisk) 0 := by
    refine ⟨∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro p hp k hk
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [diskExtension, dif_pos hz] at hp
    have he : loopDisk ⟨z, hz⟩ = -2 * I := by rw [← hk, hp]; rfl
    obtain ⟨hh0, hh1⟩ := SineBigon.height_mem (mem_closedBall_zero_iff.1 hz)
    have h2 := congrArg Complex.im he
    simp only [loopDisk, ContinuousMap.coe_mk, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im] at h2
    have h3 : Real.cos (SineBigon.angle z) * SineBigon.height z = -1 := by linarith
    have h4 : 1 ≤ (Real.sin (SineBigon.angle z) * Real.cos (SineBigon.angle z)) ^ 2 := by
      have h5 : (Real.cos (SineBigon.angle z) * SineBigon.height z) ^ 2 = 1 := by
        rw [h3]; norm_num
      have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hh1 2)
        (sq_nonneg (Real.cos (SineBigon.angle z)))
      nlinarith
    nlinarith [sq_nonneg (Real.sin (SineBigon.angle z) ^ 2 - Real.cos (SineBigon.angle z) ^ 2),
      Real.sin_sq_add_cos_sq (SineBigon.angle z)]
  have key := h (MaslovTransport.classEquiv Ψ.toHomeomorph Ψ_apply axis circ (fun _ => 1)
      (fun _ => 1) (Quot.mk _ ⟨_, hU⟩)) (-2) 0
    ((ComplexTransport.hasClassMaslovIndex_classEquiv_iff Ψ Ψ_apply axis circ _ _).2
      ⟨_, hU, rfl, hμ⟩)
    ((ComplexTransport.hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph Ψ_apply axis circ _ _
      _).2 ⟨_, hU, rfl, hn⟩)
  norm_num at key

end FullCircle

/-! ### An acyclic pair -/

section Acyclic

open BigonSymmetric
open PlaneModel (bigonClass hasClassMultiplicity_bigonClass_iff_of_off)

/-- Non-example: with the basepoint beside the bigon and the disk counted every cycle is a
boundary, and no chain represents `Θ`; in particular not `[-1, 0]`, which is no cycle. -/
theorem not_isTopGenerator_off {z : ℂ} (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0)
    (θ : Gen × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    ¬ IsTopGenerator axisCurve circleCurve z
      (complexStructurePath (SymmetricProductSpace ℂ 1)) θ := by
  rintro ⟨-, M, e, -, -, hcyc, hnot, -, -⟩
  have hcount := levelCount_eq le_rfl fun j =>
    hasClassMultiplicity_bigonClass_iff_of_off hz (n := j)
  set δ := nonPositiveDifferential axisCurve circleCurve z
    (complexStructurePath (SymmetricProductSpace ℂ 1))
  have hδ : ∀ i, δ (Finsupp.single (minusGen, i) 1) = Finsupp.single (plusGen, i) 1 ∧
      δ (Finsupp.single (plusGen, i) 1) = 0 := by
    intro i
    simp only [δ, nonPositiveDifferential, levelDifferential,
      Finsupp.linearCombination_single, one_smul, hcount]
    refine ⟨?_, finsum_eq_zero_of_forall_eq_zero fun p => by
      rw [Finsupp.single_eq_zero, if_neg fun h => minusGen_ne_plusGen h.1.symm]⟩
    rw [finsum_eq_single _ (plusGen, i) fun p hp => ?_]
    · rw [if_pos ⟨rfl, rfl, sub_self _⟩]
    · rw [Finsupp.single_eq_zero, if_neg]
      rintro ⟨-, h1, h2⟩
      exact hp (Prod.ext h1 (Subtype.ext (show (p.2 : ℤ) = i by omega)))
  have happly : ∀ (v : Gen × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) i,
      δ v (plusGen, i) = v (minusGen, i) := by
    intro v i
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp [hu, hw]
    | single p r =>
      obtain ⟨y, j⟩ := p
      rw [← Finsupp.smul_single_one, map_smul]
      rcases eq_minusGen_or_eq_plusGen y with rfl | rfl
      · rw [(hδ j).1]
        by_cases h : j = i
        · subst h; simp
        · simp [Ne.symm h]
      · rw [(hδ j).2]
        simp [Finsupp.single_apply, minusGen_ne_plusGen]
  refine hnot (Finsupp.sum_single θ ▸ Submodule.sum_mem _ fun p hp => ?_)
  obtain ⟨y, i⟩ := p
  rcases eq_minusGen_or_eq_plusGen y with rfl | rfl
  · exact absurd ((happly θ i).symm.trans (DFunLike.congr_fun hcyc _))
      (Finsupp.mem_support_iff.1 hp)
  · exact ⟨θ (plusGen, i) • Finsupp.single (minusGen, i) 1, by rw [map_smul, (hδ i).1]; simp⟩

end Acyclic

/-! ### Two structures, two classes of top degree -/

section TwoClasses

open PlaneTransversal

/-- The zero path, which counts no disk. -/
abbrev noDiskPath : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))

/-- The zero path gives the zero differential. -/
theorem differential_noDiskPath (a b : Fin 1 → Set ℂ) (z : ℂ) :
    nonPositiveDifferential a b z noDiskPath = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [levelCount_zero_path]

/-- Between the axis and two vertical lines the crossings `0` and `1` are both torsion and no
class joins them: they are of two structures, and nothing represents `Θ`. -/
theorem not_isTopGenerator_twoLines
    (θ : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => TwoLines.curve) × ↥(Set.Iic (0 : ℤ)) →₀
      ZMod 2) :
    ¬ IsTopGenerator axisFamily (fun _ => TwoLines.curve) TwoLines.basepoint noDiskPath θ := by
  have htor : ∀ y, IsTorsionGenerator axisFamily (fun _ => TwoLines.curve) TwoLines.basepoint y := by
    intro y φ μ n hμ hn
    obtain ⟨c, -, -, hc⟩ := exists_eq_point y
    obtain ⟨y, _⟩ := y
    subst hc
    rw [(TwoLines.maslov_eq φ μ).1 hμ, TwoLines.multiplicity_eq φ n hn]
    rfl
  rintro ⟨hconn, -⟩
  obtain ⟨φ, -⟩ := hconn (point 0 ⟨rfl, Or.inl rfl⟩) (point 1 ⟨rfl, Or.inr rfl⟩) (htor _) (htor _)
  exact (TwoLines.isEmpty_class (Or.inl ⟨rfl, rfl⟩)).false φ

/-- Between the axis and the cubic the crossings `-1` and `1` have the top degree.  With no disk
counted that degree has two classes, so no chain is its one generator. -/
theorem not_isTopGenerator_cubic
    (θ : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve) × ↥(Set.Iic (0 : ℤ)) →₀
      ZMod 2) :
    ¬ IsTopGenerator axisFamily (fun _ => Cubic.curve) Cubic.basepoint noDiskPath θ := by
  classical
  rintro ⟨-, M, e, hM, hhom, -, hne, hgen, hmax⟩
  simp only [differential_noDiskPath, LinearMap.range_zero, Submodule.mem_bot,
    LinearMap.zero_apply, true_implies] at hne hgen hmax
  have htor : ∀ y, IsTorsionGenerator axisFamily (fun _ => Cubic.curve) Cubic.basepoint y := by
    intro y φ μ n hμ hn
    obtain ⟨c, h1, h2, hc⟩ := exists_eq_point y
    obtain ⟨y, _⟩ := y
    subst hc
    rw [(Cubic.maslov_eq ⟨h1, h2⟩ ⟨h1, h2⟩ φ μ).1 hμ, Cubic.multiplicity_eq φ n hn]
    simp
  have hdiff : ∀ {c c' : ℂ} (h : c.im = 0 ∧ c ∈ Cubic.curve) (h' : c'.im = 0 ∧ c' ∈ Cubic.curve),
      M (point c h) - M (point c' h') = Cubic.height c - Cubic.height c' := by
    intro c c' h h'
    obtain ⟨φ⟩ := Cubic.exists_class h h'
    obtain ⟨n, hn⟩ := Cubic.exists_multiplicity φ
    have h1 := hM (point c h) (point c' h') (htor _) (htor _) φ _ n
      ((Cubic.maslov_eq h h' φ _).2 rfl) hn
    rw [Cubic.multiplicity_eq φ n hn] at h1
    omega
  have hl : (-1 : ℂ).im = 0 ∧ (-1 : ℂ) ∈ Cubic.curve := Cubic.mem_iff.2 (Or.inl rfl)
  have hr : (1 : ℂ).im = 0 ∧ (1 : ℂ) ∈ Cubic.curve := Cubic.mem_iff.2 (Or.inr (Or.inr rfl))
  set left := point (-1) hl
  set right := point 1 hr
  have hlr : left ≠ right := fun h => by
    have h' := congrFun (Φ.toEquiv.injective (congrArg Subtype.val h)) 0
    norm_num at h'
  have htop : M right = M left := by
    have : M right - M left = Cubic.height 1 - Cubic.height (-1) := hdiff hr hl
    simp [Cubic.height] at this
    omega
  have hle : ∀ y, M y ≤ M left := fun y => by
    obtain ⟨c, h1, h2, hc⟩ := exists_eq_point y
    obtain rfl : y = point c ⟨h1, h2⟩ := Subtype.ext hc
    have : M (point c ⟨h1, h2⟩) - M left = Cubic.height c - Cubic.height (-1) :=
      hdiff ⟨h1, h2⟩ hl
    have h3 : Cubic.height c ≤ 1 := by unfold Cubic.height; split_ifs <;> norm_num
    simp [Cubic.height] at this h3
    omega
  let zero : ↥(Set.Iic (0 : ℤ)) := ⟨0, le_refl (0 : ℤ)⟩
  have hsingle : ∀ y, IsHomogeneousTorsion axisFamily (fun _ => Cubic.curve) Cubic.basepoint M
      (M y) (Finsupp.single (y, zero) 1) := fun y q hq => by
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
    subst hq
    exact ⟨htor _, by simp [zero]⟩
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
  have he : e ≤ M left := by
    have h1 := (hhom p hp).2
    have h2 := hle p.1
    have h3 : (p.2 : ℤ) ≤ 0 := p.2.2
    omega
  have he' : M left ≤ e := not_lt.1 fun hlt =>
    one_ne_zero (Finsupp.single_eq_zero.1 (hmax _ _ hlt (hsingle left)))
  have hlθ := (hgen _ (le_antisymm he he' ▸ hsingle left)).resolve_left
    (Finsupp.single_ne_zero.2 one_ne_zero)
  have hrθ := (hgen _ (le_antisymm he he' ▸ htop ▸ hsingle right)).resolve_left
    (Finsupp.single_ne_zero.2 one_ne_zero)
  rw [sub_eq_zero] at hlθ hrθ
  exact hlr (congrArg Prod.fst ((Finsupp.single_left_injective one_ne_zero)
    (hlθ.trans hrθ.symm)))

end TwoClasses

/-! ### Two bigons -/

section TwoBigons

open PlaneTransversal CubicBigons
open Complex (I)

/-- The crossing at `-1`. -/
abbrev leftPoint : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve) :=
  point (-1) (Cubic.mem_iff.2 (Or.inl rfl))

/-- The crossing at `0`. -/
abbrev midPoint : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve) :=
  point 0 (Cubic.mem_iff.2 (Or.inr (Or.inl rfl)))

/-- The crossing at `1`. -/
abbrev rightPoint : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve) :=
  point 1 (Cubic.mem_iff.2 (Or.inr (Or.inr rfl)))

/-- The crossings are three. -/
theorem eq_leftPoint_or (y : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve)) :
    y = leftPoint ∨ y = midPoint ∨ y = rightPoint := by
  obtain ⟨c, h1, h2, hc⟩ := exists_eq_point y
  obtain rfl : y = point c ⟨h1, h2⟩ := Subtype.ext hc
  rcases Cubic.mem_iff.1 ⟨h1, h2⟩ with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Different points of the axis are different crossings. -/
theorem point_eq_iff {c c' : ℂ} (h : c.im = 0 ∧ c ∈ Cubic.curve)
    (h' : c'.im = 0 ∧ c' ∈ Cubic.curve) : point c h = point c' h' ↔ c = c' :=
  ⟨fun e => congrFun (Φ.toEquiv.injective (congrArg Subtype.val e)) 0, fun e => by subst e; rfl⟩

/-- The differential of a crossing other than `0`: the bigon to `0`. -/
theorem differential_single {c : ℂ} {h : c.im = 0 ∧ c ∈ Cubic.curve} {k : ℤ}
    (hc : c = -1 ∧ k = 1 ∨ c = 1 ∧ k = 0) {i j : ↥(Set.Iic (0 : ℤ))} (hj : (j : ℤ) = i - k)
    (r : ZMod 2) :
    nonPositiveDifferential axisFamily (fun _ => Cubic.curve) innerPoint StandardDisk.smulI
      (Finsupp.single (point c h, i) r) = Finsupp.single (midPoint, j) r := by
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single,
    finsum_eq_single _ (midPoint, j) fun p hp => ?_]
  · have h1 := levelCount_cubic h (Cubic.mem_iff.2 (Or.inr (Or.inl rfl)) : (0 : ℂ).im = 0 ∧ _) k
    rw [if_pos ⟨rfl, hc⟩] at h1
    rw [hj, sub_sub_cancel]
    exact (congrArg (fun q => r • Finsupp.single _ q) h1).trans (by simp)
  · obtain ⟨y, l⟩ := p
    obtain ⟨c', h1, h2, hy⟩ := exists_eq_point y
    obtain rfl : y = point c' ⟨h1, h2⟩ := Subtype.ext hy
    refine Finsupp.single_eq_zero.2 ((levelCount_cubic h ⟨h1, h2⟩ _).trans (if_neg fun h3 => hp ?_))
    obtain ⟨rfl, h3⟩ := h3
    refine Prod.ext rfl (Subtype.ext ?_)
    have h4 : (i : ℤ) - l = k := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h3 <;> exact h3
    show (l : ℤ) = j
    omega

/-- No disk ends at a crossing other than `0`. -/
theorem differential_apply {c : ℂ} (h : c.im = 0 ∧ c ∈ Cubic.curve) (hc : c ≠ 0)
    (i : ↥(Set.Iic (0 : ℤ)))
    (v : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    nonPositiveDifferential axisFamily (fun _ => Cubic.curve) innerPoint StandardDisk.smulI v
      (point c h, i) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
  | single p r =>
    rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
    refine (congrArg (r • ·) (finsum_induction (fun v : ↥(torus axisFamily ∩
      torus fun _ : Fin 1 => Cubic.curve) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2 =>
        v (point c h, i) = 0) rfl (fun v w hv hw => by
          rw [Finsupp.add_apply, hv, hw, add_zero]) fun q => ?_)).trans (smul_zero r)
    rcases eq_or_ne q (point c h, i) with rfl | hq
    · obtain ⟨c', h1, h2, hy⟩ := exists_eq_point p.1
      rw [Finsupp.single_eq_same, hy]
      exact (levelCount_cubic ⟨h1, h2⟩ h _).trans (if_neg fun h3 => hc h3.1)
    · exact Finsupp.single_eq_of_ne hq.symm

/-- The degree of a crossing: `-1` at `-1`, `0` at `0` and `1` at `1`. -/
def crossingDegree (y : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve)) : ℤ :=
  open Classical in if y = leftPoint then -1 else if y = midPoint then 0 else 1

/-- The degree of each crossing. -/
theorem crossingDegree_eq : crossingDegree leftPoint = -1 ∧ crossingDegree midPoint = 0 ∧
    crossingDegree rightPoint = 1 := by
  norm_num [crossingDegree, point_eq_iff]

/-- The degrees are a lift of the relative grading. -/
theorem crossingDegree_sub {y y' : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve)}
    (φ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) y.1 y'.1) {μ n : ℤ}
    (hμ : IsMaslovIndex axisFamily (fun _ => Cubic.curve) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => Cubic.curve) innerPoint
      φ n) : crossingDegree y - crossingDegree y' = μ - 2 * n := by
  obtain ⟨h1, h2, h3⟩ := crossingDegree_eq
  rcases eq_leftPoint_or y with rfl | rfl | rfl <;>
    rcases eq_leftPoint_or y' with rfl | rfl | rfl <;>
    rw [(Cubic.maslov_eq (Cubic.mem_iff.2 (by simp)) (Cubic.mem_iff.2 (by simp)) φ μ).1 hμ,
      multiplicity_innerPoint (by simp) (by simp) hn] <;> norm_num [h1, h2, h3, Cubic.height]

/-- A chain on two pairs. -/
theorem eq_single_add_single {G : Type*} {v : G →₀ ZMod 2} {p q : G} (hpq : p ≠ q)
    (h : ∀ r ∈ v.support, r = p ∨ r = q) :
    v = Finsupp.single p (v p) + Finsupp.single q (v q) := by
  classical
  refine Finsupp.ext fun r => ?_
  rcases eq_or_ne r p with rfl | h1
  · simp [hpq.symm]
  rcases eq_or_ne r q with rfl | h2
  · simp [h1.symm]
  · simpa [h1.symm, h2.symm] using fun h3 => (h r (Finsupp.mem_support_iff.2 h3)).elim h1 h2

/-- **Only cycles count.**  Between the axis and the cubic, with the basepoint in the left bigon,
`[-1, 0] + [1, -1]` represents `Θ`: the summand `[-1, 0]` of its degree and the pair `[1, 0]` of
higher degree are not boundaries, but they are not cycles. -/
theorem isTopGenerator_twoBigons :
    IsTopGenerator axisFamily (fun _ => Cubic.curve) (-1 / 2 + I / 8) StandardDisk.smulI
      (Finsupp.single (leftPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 +
        Finsupp.single (rightPoint, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩) 1) := by
  classical
  obtain ⟨hl, hm, hr⟩ := crossingDegree_eq
  have hlr : leftPoint ≠ rightPoint := fun h => by
    norm_num [point_eq_iff] at h
  have htor : ∀ y, IsTorsionGenerator axisFamily (fun _ => Cubic.curve) innerPoint y :=
    fun y φ μ n hμ hn => by
      have := crossingDegree_sub φ hμ hn
      omega
  have h0 : ∀ i : ↥(Set.Iic (0 : ℤ)), (i : ℤ) ≤ 0 := fun i => i.2
  have hd₁ : ∀ r, nonPositiveDifferential axisFamily (fun _ => Cubic.curve) innerPoint
      StandardDisk.smulI (Finsupp.single (leftPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩) r) =
        Finsupp.single (midPoint, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩) r := fun r =>
    differential_single (Or.inl ⟨rfl, rfl⟩) (by norm_num) r
  have hd₂ : ∀ r, nonPositiveDifferential axisFamily (fun _ => Cubic.curve) innerPoint
      StandardDisk.smulI (Finsupp.single (rightPoint, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩) r) =
        Finsupp.single (midPoint, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩) r := fun r =>
    differential_single (Or.inr ⟨rfl, rfl⟩) (by norm_num) r
  refine ⟨fun y y' _ _ => ?_, crossingDegree, -1, fun y y' _ _ φ μ n hμ hn =>
    crossingDegree_sub φ hμ hn, fun p hp => ⟨htor _, ?_⟩, ?_, ?_, fun v hv hc => ?_,
    fun e v he hv hc => ?_⟩
  · obtain ⟨c, h1, h2, hy⟩ := exists_eq_point y
    obtain ⟨c', h1', h2', hy'⟩ := exists_eq_point y'
    obtain rfl : y = point c ⟨h1, h2⟩ := Subtype.ext hy
    obtain rfl : y' = point c' ⟨h1', h2'⟩ := Subtype.ext hy'
    obtain ⟨φ⟩ := Cubic.exists_class ⟨h1, h2⟩ ⟨h1', h2'⟩
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := innerPoint)
      (fun j h => innerPoint_mem (Or.inl (Set.mem_iUnion.2 ⟨j, h⟩)))
      (fun j h => innerPoint_mem (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))) φ
    exact ⟨φ, _, n, (Cubic.maslov_eq ⟨h1, h2⟩ ⟨h1', h2'⟩ φ _).2 rfl, hn⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h <;>
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h <;> subst h <;>
      simp [hl, hr]
  · rw [map_add, hd₁, hd₂, ← Finsupp.single_add]
    exact Finsupp.single_eq_zero.2 (by decide)
  · rintro ⟨v, hv⟩
    have := DFunLike.congr_fun hv (leftPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩)
    rw [differential_apply _ (by norm_num)] at this
    simp at this
  · have h1 := eq_single_add_single (v := v) (p := (leftPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩))
      (q := (rightPoint, ⟨-1, Set.mem_Iic.2 (by norm_num)⟩)) (fun h => hlr (congrArg Prod.fst h))
      fun r hr' => by
        obtain ⟨y, i⟩ := r
        have h2 : crossingDegree y + 2 * (i : ℤ) = -1 := (hv _ hr').2
        have h3 := h0 i
        rcases eq_leftPoint_or y with rfl | rfl | rfl
        · exact Or.inl (Prod.ext rfl (Subtype.ext (show (i : ℤ) = 0 by omega)))
        · omega
        · exact Or.inr (Prod.ext rfl (Subtype.ext (show (i : ℤ) = -1 by omega)))
    rw [h1, map_add, hd₁, hd₂, ← Finsupp.single_add, Finsupp.single_eq_zero] at hc
    rcases (by decide : ∀ r s : ZMod 2, r + s = 0 → r = 0 ∧ s = 0 ∨ r = 1 ∧ s = 1) _ _ hc with
      h2 | h2 <;> rw [h1, h2.1, h2.2] <;> simp
  · have hd₃ : ∀ r, nonPositiveDifferential axisFamily (fun _ => Cubic.curve) innerPoint
        StandardDisk.smulI (Finsupp.single (rightPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩) r) =
          Finsupp.single (midPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩) r := fun r =>
      differential_single (Or.inr ⟨rfl, rfl⟩) (by norm_num) r
    have h1 : ∀ r ∈ v.support, (e = 0 ∧ r = (midPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩)) ∨
        (e = 1 ∧ r = (rightPoint, ⟨0, Set.mem_Iic.2 le_rfl⟩)) := fun r hr' => by
      obtain ⟨y, i⟩ := r
      have h2 : crossingDegree y + 2 * (i : ℤ) = e := (hv _ hr').2
      have h3 := h0 i
      rcases eq_leftPoint_or y with rfl | rfl | rfl
      · omega
      · exact Or.inl ⟨by omega, Prod.ext rfl (Subtype.ext (show (i : ℤ) = 0 by omega))⟩
      · exact Or.inr ⟨by omega, Prod.ext rfl (Subtype.ext (show (i : ℤ) = 0 by omega))⟩
    by_cases h2 : e = 0
    · obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 fun r hr' =>
        Finset.mem_singleton.2 ((h1 r hr').resolve_right fun h => by omega).2
      exact ⟨_, hd₃ r⟩
    · obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 fun r hr' =>
        Finset.mem_singleton.2 ((h1 r hr').resolve_left fun h => h2 h.1).2
      rw [hd₃, Finsupp.single_eq_zero] at hc
      rw [hc, Finsupp.single_zero]
      exact zero_mem _

end TwoBigons

/-! ### A circle and a line -/

section CircleLine

open scoped Real Topology
open PlaneTransversal
open PlaneModel (planeDisk planeDisk_eval isWhitneyDisk_planeDisk_iff isTangentVector_plane_iff
  isTangentVector_real_iff_exists isCornerAngle_iff_of two_pi_mul_eq_of_hasMaslovIndex
  hasMaslovIndex_of hasMaslovIndex_real_circle_iff
  cos_nonneg_of_mem cos_nonpos_of_mem coe_circlePt_three_pi_div_two)
open ModelDisk (circlePt norm_circlePt re_circlePt im_circlePt)
open Complex (I)
open Metric (closedBall sphere)

/-- The unit circle and the line `x = 5`. -/
abbrev circleLine : Set ℂ := sphere (0 : ℂ) 1 ∪ {w : ℂ | w.re = 5}

/-- The basepoint `10 i`. -/
abbrev farPoint : ℂ := 10 * I

theorem re_le_one {w : ℂ} (h : w ∈ sphere (0 : ℂ) 1) : w.re ≤ 1 := by
  have h1 := Complex.abs_re_le_norm w
  rw [mem_sphere_zero_iff_norm.1 h] at h1
  exact (abs_le.1 h1).2

theorem mem_circleLine_iff {c : ℂ} :
    c.im = 0 ∧ c ∈ circleLine ↔ (c = 1 ∨ c = -1) ∨ c = 5 := by
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · have h3 : c.re * c.re = 1 := by
        have h := Complex.sq_norm c
        rw [mem_sphere_zero_iff_norm.1 h2, Complex.normSq_apply, h1] at h
        linarith
      rcases mul_self_eq_one_iff.1 h3 with h | h
      · exact Or.inl (Or.inl (Complex.ext h (by simpa using h1)))
      · exact Or.inl (Or.inr (Complex.ext (by simpa using h) (by simpa using h1)))
    · exact Or.inr (Complex.ext (by simpa using h2) (by simpa using h1))
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨rfl, Or.inl (by simp)⟩
    · exact ⟨by simp, Or.inl (by simp)⟩
    · exact ⟨by simp, Or.inr (by simp)⟩

/-- A disk that ends on the line has its whole second boundary arc there. -/
theorem re_eq_five {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} circleLine x y u) (hy : y.re = 5) {t : ℝ}
    (ht : t ∈ Set.Icc (π / 2) (3 * π / 2)) : (u (circlePt t)).re = 5 := by
  have hmem : ∀ s ∈ Set.Icc (π / 2) (3 * π / 2), u (circlePt s) ∈ circleLine := fun s hs =>
    hu.2.2.2 _ (norm_circlePt s) (by rw [re_circlePt]; exact cos_nonpos_of_mem hs)
  rcases hmem t ht with h | h
  · obtain ⟨s, hs, h3⟩ := intermediate_value_Icc' (f := fun s => (u (circlePt s)).re) ht.1
      ((Complex.continuous_re.comp
        (u.continuous.comp ModelDisk.continuous_circlePt)).continuousOn)
      (show (3 : ℝ) ∈ Set.Icc (u (circlePt t)).re (u (circlePt (π / 2))).re by
        rw [hu.2.1 _ ModelDisk.coe_circlePt_pi_div_two, hy]
        exact ⟨by linarith [re_le_one h], by norm_num⟩)
    simp only at h3
    rcases hmem s ⟨hs.1, hs.2.trans ht.2⟩ with h' | h'
    · linarith [re_le_one h']
    · rw [Set.mem_ofPred_eq, h3] at h'
      norm_num at h'
  · exact h

/-- On the line the tangent vectors are vertical. -/
theorem isTangentVector_circleLine_iff {p τ : ℂ} (hp : p.re = 5) :
    IsTangentVector circleLine p τ ↔ ∃ r : ℝ, τ = r * I := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    have hev : (fun t => (γ t).re) =ᶠ[𝓝 0] fun _ => 5 := by
      have hc' : ContinuousAt (fun t => (γ t).re) 0 := Complex.continuous_re.continuousAt.comp hc
      filter_upwards [hc'.eventually_const_lt (show (1 : ℝ) < (γ 0).re by rw [h0, hp]; norm_num)]
        with t ht
      rcases hγ t with h | h
      · exact absurd (re_le_one h) (not_le.2 ht)
      · exact h
    have h1 : HasDerivAt (fun t => (γ t).re) τ.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have hτ := h1.unique ((hasDerivAt_const 0 (5 : ℝ)).congr_of_eventuallyEq hev)
    exact ⟨τ.im, Complex.ext (by simp [hτ]) (by simp)⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + t * ((r : ℂ) * I), by simp, fun t => Or.inr (by simp [hp]), by fun_prop, ?_⟩
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((r : ℂ) * I)).const_add p

/-- A disk from the crossing `5` to itself has index zero and no other. -/
theorem hasMaslovIndex_five_iff {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} circleLine 5 5 u) (μ : ℤ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => circleLine) (fun _ => 5)
      (fun _ => 5) (planeDisk u) μ ↔ μ = 0 := by
  have hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0 := fun t ht =>
    hu.2.2.1 _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  have hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), (u (circlePt t)).re = 5 := fun t ht =>
    re_eq_five hu (by simp) ht
  have hc : ∀ {Θ}, IsCornerAngle (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => circleLine)
      (fun _ => 5) Θ ↔ Θ = lineAngle 1 I :=
    isCornerAngle_iff_of (by simp) (fun τ => isTangentVector_real_iff_exists (by simp))
      (fun τ => isTangentVector_circleLine_iff (by simp)) (by simp)
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  have h2 : I ^ 2 = Complex.exp (((π : ℝ) : ℂ) * I) := by rw [Complex.exp_pi_mul_I, Complex.I_sq]
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun _ => 1) (vβ := fun _ => I)
      (gα := fun _ => 0) (gβ := fun _ => π) continuousOn_const continuousOn_const
      (fun t ht => ⟨fun τ => (isTangentVector_real_iff_exists (hα t ht)).1, h1⟩)
      (fun t ht => ⟨fun τ => (isTangentVector_circleLine_iff (hβ t ht)).1, h2⟩)
      (fun _ => hc.1) (fun _ => hc.1)
    have hπ := Real.pi_pos
    have h3 : 2 * π * (μ : ℝ) = 0 := by linarith
    simpa [hπ.ne'] using h3
  · rintro rfl
    exact hasMaslovIndex_of (vα := fun _ => 1) (vβ := fun _ => I)
      (gα := fun _ => 0) (gβ := fun _ => π) continuousOn_const continuousOn_const
      (fun t ht => ⟨hα t ht, (isTangentVector_real_iff_exists (hα t ht)).2 ⟨1, by simp⟩, h1⟩)
      (fun t ht => ⟨Or.inr (hβ t ht), (isTangentVector_circleLine_iff (hβ t ht)).2 ⟨1, by simp⟩,
        h2⟩) (hc.2 rfl) (hc.2 rfl) (by simp)

/-- A curve may be enlarged without changing the index of a disk. -/
theorem hasMaslovIndex_mono {A B B' : Set ℂ} (h : B ⊆ B') {x y : Fin 1 → ℂ}
    {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {μ : ℤ}
    (hμ : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x y U μ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B') x y U μ := by
  have hT : ∀ {p τ : ℂ}, IsTangentVector B p τ → IsTangentVector B' p τ :=
    fun ⟨γ, h0, hγ, hc, hd⟩ => ⟨γ, h0, fun t => h (hγ t), hc, hd⟩
  have hC : ∀ {x : Fin 1 → ℂ} {Θ : ℝ}, IsCornerAngle (fun p => p) (fun _ => A) (fun _ => B) x Θ →
      IsCornerAngle (fun p => p) (fun _ => A) (fun _ => B') x Θ := fun {x Θ} hx => by
    rw [PlaneModel.isCornerAngle_iff] at hx ⊢
    obtain ⟨h1, ta, tb, h2, h3, h4, h5⟩ := hx
    exact ⟨h1, ta, tb, h2, h3, hT h4, h5⟩
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, h1, h2, ⟨h3, P, τ, D, h4⟩, h5, h6, h7⟩ := hμ
  refine ⟨Ψ, ϑα, ϑβ, Θx, Θy, h1, h2, ⟨h3, P, τ, D, fun t ht => ?_⟩, hC h5, hC h6, h7⟩
  obtain ⟨e1, e2, e3⟩ := h4 t ht
  exact ⟨e1, fun k => ⟨h (e2 k).1, hT (e2 k).2⟩, e3⟩

/-- The crossing `5`, on the line. -/
abbrev five : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => circleLine) :=
  point 5 (mem_circleLine_iff.2 (Or.inr rfl))

/-- The crossing `5` is torsion: the line is no loop. -/
theorem isTorsionGenerator_five :
    IsTorsionGenerator axisFamily (fun _ => circleLine) farPoint five := by
  intro φ μ n hμ hn
  have hn0 : n = 0 := multiplicity_eq_zero (x := 5) (y := 5)
    (fun t ht => by simp [farPoint]; linarith) (fun t ht h => by
      rcases h with h | h
      · have h1 := Complex.abs_im_le_norm (farPoint + t * I)
        rw [mem_sphere_zero_iff_norm.1 h] at h1
        have h2 := (abs_le.1 h1).2
        simp [farPoint] at h2
        linarith
      · simp [farPoint] at h) φ n hn
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => circleLine) (fun _ => 5)
    fun _ => 5).surjective φ
  obtain ⟨U, hU, -, hUμ⟩ := (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => circleLine) ψ μ).1 hμ
  rw [← planeDisk_eval U] at hU hUμ
  rw [(hasMaslovIndex_five_iff (isWhitneyDisk_planeDisk_iff.1 hU) μ).1 hUμ, hn0]
  rfl

/-- The crossings on the circle are not torsion: a class that runs once round the circle has index
`-2` and misses the basepoint. -/
theorem not_isTorsionGenerator_circle {c : ℂ} (hc : c = 1 ∨ c = -1) :
    ¬ IsTorsionGenerator axisFamily (fun _ => circleLine) farPoint
      (point c (mem_circleLine_iff.2 (Or.inl hc))) := by
  intro h
  have hπ := Real.pi_pos
  have hca : c = Complex.exp ((Complex.arg c : ℝ) * I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I c
    rw [show ‖c‖ = 1 by rcases hc with rfl | rfl <;> simp, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  let v : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => c * loopDisk z, by fun_prop⟩
  have hr : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → v z = c := fun z hz hre => by
    change c * loopDisk z = c
    rw [(loopDisk_boundary hz).1 hre, mul_one]
  have hl : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      v z = Complex.exp ((2 * SineBigon.angle (z : ℂ) + Complex.arg c : ℝ) * I) := fun z hz hre => by
    change c * loopDisk z = _
    rw [(loopDisk_boundary hz).2 hre]
    nth_rw 1 [hca]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have him : c.im = 0 := by rcases hc with rfl | rfl <;> simp
  have hu : IsWhitneyDisk {w : ℂ | w.im = 0} circleLine c c v := by
    refine ⟨fun z hz => hr z (by simp [hz]) (by simp [hz]),
      fun z hz => hr z (by simp [hz]) (by simp [hz]), fun z hn hre => ?_, fun z hn hre => Or.inl ?_⟩
    · rw [hr z hn hre]; exact him
    · rw [hl z hn hre, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hU := isWhitneyDisk_planeDisk_iff (x := fun _ : Fin 1 => c)
    (y := fun _ : Fin 1 => c) |>.2 hu
  have hμ : HasMaslovIndex (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => circleLine) (fun _ => c)
      (fun _ => c) (planeDisk v) (-2) := by
    refine hasMaslovIndex_mono Set.subset_union_left
      ((hasMaslovIndex_real_circle_iff hc hc
        (θ := fun t => 2 * SineBigon.angle (circlePt t : ℂ) + Complex.arg c) ?_ (fun t ht => ?_)
        fun t ht => ?_).2 ?_)
    · unfold SineBigon.angle
      fun_prop
    · rw [hr _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht), him]
    · exact hl _ (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
    · simp only [SineBigon.angle, im_circlePt, Real.sin_pi_div_two,
        show Real.sin (3 * π / 2) = -1 by
          rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]]
      push_cast
      ring
  have hn : HasMultiplicity (fun p : Fin 1 → ℂ => p) farPoint (planeDisk v) 0 := by
    refine ⟨∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro p hp k hk
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [diskExtension, dif_pos hz] at hp
    have he : c * loopDisk ⟨z, hz⟩ = farPoint := by rw [← hk, hp]; rfl
    obtain ⟨hh0, hh1⟩ := SineBigon.height_mem (mem_closedBall_zero_iff.1 hz)
    have h1 := congrArg norm he
    rw [norm_mul, show ‖c‖ = 1 by rcases hc with rfl | rfl <;> simp, one_mul] at h1
    have h2 : ‖loopDisk ⟨z, hz⟩‖ ≤ ‖(1 : ℂ)‖ + ‖2 * I *
        Complex.exp ((SineBigon.angle z : ℂ) * I) * (SineBigon.height z : ℂ)‖ := norm_add_le _ _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hh0, h1] at h2
    simp [farPoint] at h2
    linarith [Real.sin_le_one (SineBigon.angle z)]
  have key := h (MaslovTransport.classEquiv Φ.toHomeomorph (CoefficientDiffeomorph.plane_apply ω)
      axisFamily (fun _ => circleLine) (fun _ => c) (fun _ => c) (Quot.mk _ ⟨_, hU⟩)) (-2) 0
    ((ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ (CoefficientDiffeomorph.plane_apply ω)
      axisFamily (fun _ => circleLine) _ _).2 ⟨_, hU, rfl, hμ⟩)
    ((ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
      (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => circleLine) _ _ _).2
      ⟨_, hU, rfl, hn⟩)
  norm_num at key

/-- The only torsion crossing is the one on the line. -/
theorem isTorsionGenerator_circleLine_iff
    (y : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => circleLine)) :
    IsTorsionGenerator axisFamily (fun _ => circleLine) farPoint y ↔ y = five := by
  refine ⟨fun h => ?_, fun h => h ▸ isTorsionGenerator_five⟩
  obtain ⟨c, h1, h2, hc⟩ := exists_eq_point y
  obtain rfl : y = point c ⟨h1, h2⟩ := Subtype.ext hc
  rcases mem_circleLine_iff.1 ⟨h1, h2⟩ with h3 | rfl
  · exact absurd h (not_isTorsionGenerator_circle h3)
  · rfl

/-- The constant class at the crossing `5`. -/
theorem areInOneSpinClass_five :
    AreInOneSpinClass axisFamily (fun _ => circleLine) farPoint five five := by
  have hu : IsWhitneyDisk {w : ℂ | w.im = 0} circleLine 5 5 (ContinuousMap.const _ 5) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ => Or.inr (by simp)⟩
  have hU := isWhitneyDisk_planeDisk_iff (x := fun _ : Fin 1 => (5 : ℂ))
    (y := fun _ : Fin 1 => (5 : ℂ)) |>.2 hu
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := farPoint)
    (fun _ h => by simp [farPoint] at h) (fun _ h => by simp [farPoint] at h)
    (MaslovTransport.classEquiv Φ.toHomeomorph (CoefficientDiffeomorph.plane_apply ω) axisFamily
      (fun _ => circleLine) (fun _ => 5) (fun _ => 5) (Quot.mk _ ⟨_, hU⟩))
  exact ⟨_, 0, n, (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => circleLine) _ _).2
      ⟨_, hU, rfl, (hasMaslovIndex_five_iff hu 0).2 rfl⟩, hn⟩

/-- Only the torsion generators have to be in one `Spin^c` structure: between the axis and the
union of a circle and a line the crossing on the line represents `Θ`, whereas the crossings on the
circle are not torsion. -/
theorem isTopGenerator_circleLine :
    IsTopGenerator axisFamily (fun _ => circleLine) farPoint noDiskPath
      (Finsupp.single (five, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1) := by
  have hd := differential_noDiskPath axisFamily (fun _ => circleLine) farPoint
  have htor := isTorsionGenerator_circleLine_iff
  refine ⟨fun y y' hy hy' => ?_, fun _ => 0, 0, fun y y' hy hy' φ μ n hμ hn => ?_, fun p hp => ?_,
    by simp [hd], ?_, fun v hv _ => ?_, fun e v he hv _ => ?_⟩
  · rw [(htor y).1 hy, (htor y').1 hy']
    exact areInOneSpinClass_five
  · obtain rfl := (htor y).1 hy
    obtain rfl := (htor y').1 hy'
    rw [isTorsionGenerator_five φ μ n hμ hn]
    ring
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
    subst hp
    exact ⟨isTorsionGenerator_five, by simp⟩
  · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
    exact one_ne_zero
  · have hsupp : v.support ⊆ {(five, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := fun p hp =>
      Finset.mem_singleton.2 (Prod.ext ((htor _).1 (hv p hp).1) (Subtype.ext
        (show (p.2 : ℤ) = 0 by
          have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = 0 := (hv p hp).2
          omega)))
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
  · have : v = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun p hp => by
      have h1 : (0 : ℤ) + 2 * (p.2 : ℤ) = e := (hv p hp).2
      have hi : (p.2 : ℤ) ≤ 0 := p.2.2
      omega)
    rw [this]
    exact zero_mem _

end CircleLine

/-! ### The diagram of `S¹ × S²` of genus one -/

section GenusOne

open SineBigon

/-- The meridian. -/
abbrev meridianFamily : Fin 1 → Set AngleTorus := Set.range ∘ TorusSlopes.flat

/-- The sine wave over the meridian, an isotopic circle. -/
abbrev waveFamily : Fin 1 → Set AngleTorus := Set.range ∘ wave 1

/-- Both crossings are torsion. -/
theorem isTorsionGenerator_genusOne (y : Gen) :
    IsTorsionGenerator meridianFamily waveFamily outerPoint y := fun φ μ n hμ hn => by
  rw [(isMaslovIndex_iff_height y y φ μ).1 hμ, multiplicity_outerPoint_eq_zero y y φ hn]
  simp

/-- The two crossings are in one structure. -/
theorem areInOneSpinClass_genusOne (y y' : Gen) :
    AreInOneSpinClass meridianFamily waveFamily outerPoint y y' :=
  exists_class_outerPoint y y'

/-- The lifts of the grading have the upper crossing one degree above the lower one. -/
theorem isTorsionDegree_genusOne_iff (M : Gen → ℤ) :
    IsTorsionDegree meridianFamily waveFamily outerPoint M ↔
      M upperGen = M lowerGen + 1 := by
  refine ⟨fun hM => ?_, fun hM y y' _ _ φ μ n hμ hn => ?_⟩
  · obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class_outerPoint upperGen lowerGen
    have h := hM _ _ (isTorsionGenerator_genusOne _) (isTorsionGenerator_genusOne _) φ μ n hμ hn
    rw [(isMaslovIndex_iff_height _ _ φ μ).1 hμ, multiplicity_outerPoint_eq_zero _ _ φ hn] at h
    simp at h
    omega
  · rw [(isMaslovIndex_iff_height _ _ φ μ).1 hμ, multiplicity_outerPoint_eq_zero _ _ φ hn]
    rcases eq_upperGen_or_eq_lowerGen y with rfl | rfl <;>
      rcases eq_upperGen_or_eq_lowerGen y' with rfl | rfl <;> simp <;> omega

/-- The two bigons cancel: for the complex structure the differential is zero. -/
theorem differential_genusOne :
    nonPositiveDifferential meridianFamily waveFamily outerPoint StandardDisk.smulI = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [levelCount_eq_zero]

/-- **`Θ` in the diagram of genus one.**  For the complex structure the upper crossing at level
`0` represents `Θ`, and no other chain does. -/
theorem isTopGenerator_genusOne_iff (θ : Gen × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator meridianFamily waveFamily outerPoint StandardDisk.smulI θ ↔
      θ = Finsupp.single (upperGen, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1 := by
  classical
  have hd := differential_genusOne
  suffices h : IsTopGenerator meridianFamily waveFamily outerPoint StandardDisk.smulI
      (Finsupp.single (upperGen, ⟨0, Set.mem_Iic.2 le_rfl⟩) 1) by
    refine ⟨fun hθ => ?_, fun e => e ▸ h⟩
    have h' := sub_mem_range_of_isTopGenerator h hθ
    rwa [hd, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h'
  refine ⟨fun y y' _ _ => areInOneSpinClass_genusOne y y', crossingHeight, 1,
    (isTorsionDegree_genusOne_iff _).2 (by simp), fun p hp => ?_, by simp [hd], ?_,
    fun θ' hhom _ => ?_, fun e' θ' he' hhom _ => ?_⟩
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
    subst hp
    exact ⟨isTorsionGenerator_genusOne _, by simp⟩
  · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
    exact one_ne_zero
  · have hsupp : θ'.support ⊆ {(upperGen, ⟨0, Set.mem_Iic.2 le_rfl⟩)} := fun p hp => by
      have h1 := (hhom p hp).2
      have hi : (p.2 : ℤ) ≤ 0 := p.2.2
      rcases eq_upperGen_or_eq_lowerGen p.1 with h | h <;> rw [h] at h1 <;> simp at h1
      · exact Finset.mem_singleton.2 (Prod.ext h (Subtype.ext (show (p.2 : ℤ) = 0 by omega)))
      · omega
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
  · have : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
      fun p hp => by
        have h1 := (hhom p hp).2
        have hi : (p.2 : ℤ) ≤ 0 := p.2.2
        rcases eq_upperGen_or_eq_lowerGen p.1 with h | h <;> rw [h] at h1 <;> simp at h1 <;>
          omega)
    rw [this]
    exact zero_mem _

/-- Example on the closed diagram: a torsion crossing has classes to itself with an index and a
multiplicity, so the condition is not empty. -/
theorem exists_class_isTorsionGenerator_genusOne (y : Gen) :
    IsTorsionGenerator meridianFamily waveFamily outerPoint y ∧
      ∃ (φ : WhitneyClass (torus meridianFamily) (torus waveFamily) y.1 y.1) (μ n : ℤ),
        IsMaslovIndex meridianFamily waveFamily φ μ ∧
          HasClassMultiplicity SymmetricProductSpace.mk meridianFamily waveFamily outerPoint φ n :=
  ⟨isTorsionGenerator_genusOne y, exists_class_outerPoint y y⟩

open scoped Real in
open Set Metric in
/-- Non-example on the closed diagram: with the basepoint at the centre of a bigon the class
of that bigon followed by the other one backwards has index `0` and multiplicity `1`, so the
crossing is not torsion. -/
theorem not_isTorsionGenerator_genusOne :
    ¬ IsTorsionGenerator (Set.range ∘ TorusSlopes.flat) (Set.range ∘ wave 1) (shape 0)
      upperGen := by
  intro h
  have hp : shape 0 ∈ offCurves (Set.range ∘ TorusSlopes.flat) (Set.range ∘ wave 1) :=
    shape_mem_offCurves (by simp)
  have hv : IsWhitneyDisk (torus (Set.range ∘ TorusSlopes.flat)) (torus (Set.range ∘ wave 1))
      lowerGen.1 upperGen.1
      ((reflection.toHomeomorph : C(SymmetricProductSpace AngleTorus 1,
        SymmetricProductSpace AngleTorus 1)).comp (bigonDisk.comp ModelDisk.conjDisk)) :=
    MaslovTransport.isWhitneyDisk_comp _ mapsTo_reflection.1 mapsTo_reflection.2
      reflection_fixed.2 reflection_fixed.1 isWhitneyDisk_bigonDisk_conj
  have h0 : HasMultiplicity SymmetricProductSpace.mk (shape 0)
      ((reflection.toHomeomorph : C(SymmetricProductSpace AngleTorus 1,
        SymmetricProductSpace AngleTorus 1)).comp (bigonDisk.comp ModelDisk.conjDisk)) 0 := by
    refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
    rintro ⟨p, hp, k, hk⟩
    rw [diskExtension, dif_pos hz] at hp
    change _ = reflection (bigonDisk (ModelDisk.conjDisk ⟨z, hz⟩)) at hp
    rw [bigonDisk_eq, reflection_single] at hp
    have h2 := congrArg Prod.snd ((congrFun (TorusModel.mk_injective hp) k).symm.trans hk)
    rw [shape_eq, shape_eq] at h2
    simp only [reflect, AngleTorus.mk] at h2
    obtain ⟨h3, h4⟩ := height_mem (mem_closedBall_zero_iff.1 (ModelDisk.conjDisk ⟨z, hz⟩).2)
    rw [← Circle.exp_neg] at h2
    have h5 : height 0 = 1 / 2 := by simp [height]
    rw [h5] at h2
    refine GenusOneDiagrams.exp_ne_exp (by linarith) ?_ h2
    rw [abs_lt]
    constructor <;>
      linarith [Real.pi_gt_three, Real.sin_le_one (angle (ModelDisk.conjDisk ⟨z, hz⟩ : ℂ))]
  have h1 : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ TorusSlopes.flat)
      (Set.range ∘ wave 1) (shape 0) bigonClass 1 :=
    ⟨bigonDisk, isWhitneyDisk_bigonDisk, rfl, hasMultiplicity_bigonDisk_one⟩
  have hm := isClassMultiplicity_juxtapose hp upperGen.2 lowerGen.2 upperGen.2 (φ := bigonClass)
    (ψ := Quot.mk _ ⟨_, hv⟩) h1 ⟨_, hv, rfl, h0⟩
  have := h (juxtapose bigonClass (Quot.mk _ ⟨_, hv⟩)) 0 (1 + 0)
    ((isMaslovIndex_iff_height _ _ _ _).2 (by simp)) hm
  norm_num at this

end GenusOne

section Links

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {z : S}

/-- For crossing circles the generators of a torsion `Spin^c` structure are all torsion. -/
theorem isTorsionGenerator_of_spinClass {α β : Fin d → Circle → S}
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (Set.range ∘ α) (Set.range ∘ β))
    {y y' : ↥(torus (Set.range ∘ α) ∩ torus (Set.range ∘ β))}
    (hy : IsTorsionGenerator (Set.range ∘ α) (Set.range ∘ β) z y)
    (h : AreInOneSpinClass (Set.range ∘ α) (Set.range ∘ β) z y y') :
    IsTorsionGenerator (Set.range ∘ α) (Set.range ∘ β) z y' :=
  FloerTheory.TopGenerator.isTorsionGenerator_of_areInOneSpinClass hα hβ hαβ hz hy h

/-- The index of the count is that of the grading: where the differential has a coefficient at
multiplicity `n` the degree drops by `1 - 2 n`. -/
theorem degree_drop_of_levelCount_ne_zero {a b : Fin d → Set S}
    {M : ↥(torus a ∩ torus b) → ℤ} (hM : IsTorsionDegree a b z M)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {y y' : ↥(torus a ∩ torus b)} (hy : IsTorsionGenerator a b z y)
    (hy' : IsTorsionGenerator a b z y') {n : ℤ}
    (h : levelCount SymmetricProductSpace.mk a b z J (y : SymmetricProductSpace S d) y' n ≠ 0) :
    M y - M y' = 1 - 2 * n := by
  unfold levelCount at h
  split_ifs at h
  · exact absurd rfl h
  unfold diskCount at h
  obtain ⟨φ, hφ⟩ : ∃ φ, _ ≠ (0 : ZMod 2) := not_forall.1 fun hc =>
    h (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨h1, -, hn⟩ := of_not_not fun hc => hφ (if_neg hc)
  exact hM y y' hy hy' φ 1 n h1 ((hn n).2 rfl)

/-- A top generator moved down by one level is a cycle of the flavour `-` and not a boundary. -/
theorem minusShift_topGenerator {a b : Fin d → Set S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {θ : ↥(torus a ∩ torus b) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2}
    (h : IsTopGenerator a b z J θ) :
    let L := levelDifferential (fun x y : ↥(torus a ∩ torus b) =>
      levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y)
      Flavour.minus.levels
    L (FloerTheory.TopGenerator.minusShift _ θ) = 0 ∧
      FloerTheory.TopGenerator.minusShift _ θ ∉ LinearMap.range L := by
  obtain ⟨-, M, e, -, -, hc, hb, -⟩ := h
  refine ⟨?_, fun hr => hb (FloerTheory.TopGenerator.mem_range_nonPositiveDifferential_iff θ |>.2 hr)⟩
  rw [← FloerTheory.TopGenerator.minusShift_nonPositiveDifferential, hc, map_zero]

end Links

end TopGeneratorSanity

end FloerAnalysis

end
