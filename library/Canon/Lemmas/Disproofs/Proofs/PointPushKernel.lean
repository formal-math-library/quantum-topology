/-
Commutators of point pushes act as scalars in every quantum SU(n) representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Push
import Canon.Lemmas.QuantisationTheory.KernelInclusion
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.QuantumRep.SUn.Representation.Proofs.Setting

/-!
# Point pushes and the kernels of the quantum `SU(n)` representations

The mapping classes of a closed surface `S` that fix a point `p` act on the universal central
extension of the fundamental group by outer automorphisms.  A class that becomes trivial when `p`
is forgotten, a push of `p`, goes to the class of an automorphism that multiplies every element by
a power of the central generator.  Two of these commute, so the commutators of pushes act
trivially on the extension, and with it on the moduli spaces and on the flat sections of every
level.  In genus at least two the pushes do not commute.  So the quantum representations of the
mapping class group of the pointed surface are not asymptotically faithful: their kernels meet in
more than the identity, and asymptotic faithfulness is a statement about the classes of the closed
surface.

## Main results

* `Disproofs.inducesExtensionAut_commutator`: commutators of pushes act trivially on the
  extension.
* `Disproofs.exists_ne_one_forall_mem_ker`: some class fixing `p`, not the identity, lies in
  the kernels of the quantum representations of all ranks, degrees and levels.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Surface.PunctureMarking
open scoped Manifold ContDiff MatrixGroups

namespace Disproofs

/-- Two automorphisms that fix the central generator and are conjugations up to its powers have
commuting outer classes. -/
theorem commute_mk_of_conj_mul_centre {g : ℕ} {α β : SurfaceGroupExtension.centreAut g}
    {b c : SurfaceGroupExtension g}
    (hα : ∀ x, ∃ i : ℤ, (α : MulAut (SurfaceGroupExtension g)) x =
      b * x * b⁻¹ * SurfaceGroupExtension.centre g ^ i)
    (hβ : ∀ x, ∃ i : ℤ, (β : MulAut (SurfaceGroupExtension g)) x =
      c * x * c⁻¹ * SurfaceGroupExtension.centre g ^ i) :
    Commute (QuotientGroup.mk (α : MulAut (SurfaceGroupExtension g)) :
        OuterMulAut (SurfaceGroupExtension g))
      (QuotientGroup.mk (β : MulAut (SurfaceGroupExtension g))) := by
  have hz (i : ℤ) (x : SurfaceGroupExtension g) : Commute (SurfaceGroupExtension.centre g ^ i) x :=
    Commute.zpow_left (Subgroup.mem_center_iff.1 (centre_mem_center g) x).symm i
  have hred (σ : SurfaceGroupExtension.centreAut g) (b : SurfaceGroupExtension g)
      (hσ : ∀ x, ∃ i : ℤ, (σ : MulAut (SurfaceGroupExtension g)) x =
        b * x * b⁻¹ * SurfaceGroupExtension.centre g ^ i) :
      ∃ T : MulAut (SurfaceGroupExtension g),
        (QuotientGroup.mk (σ : MulAut (SurfaceGroupExtension g)) :
          OuterMulAut (SurfaceGroupExtension g)) = QuotientGroup.mk T ∧
        (∀ i : ℤ, T (SurfaceGroupExtension.centre g ^ i) = SurfaceGroupExtension.centre g ^ i) ∧
        ∀ x, ∃ i : ℤ, T x = x * SurfaceGroupExtension.centre g ^ i := by
    refine ⟨MulAut.conj b⁻¹ * σ, ?_, fun i => ?_, fun x => ?_⟩
    · rw [QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff (N := MulAut.conj.range) (MulAut.conj b⁻¹)).2 ⟨b⁻¹, rfl⟩,
        one_mul]
    · rw [MulAut.mul_apply, map_zpow,
        show (σ : MulAut (SurfaceGroupExtension g)) (SurfaceGroupExtension.centre g) = _ from σ.2,
        MulAut.conj_apply, inv_inv, mul_assoc, (hz i b).eq, inv_mul_cancel_left]
    · obtain ⟨i, hi⟩ := hσ x
      refine ⟨i, ?_⟩
      rw [MulAut.mul_apply, hi, MulAut.conj_apply, inv_inv, mul_assoc, mul_assoc (b * x * b⁻¹),
        (hz i b).eq]
      group
  obtain ⟨T, hT, hT₁, hT₂⟩ := hred α b hα
  obtain ⟨U, hU, hU₁, hU₂⟩ := hred β c hβ
  rw [hT, hU, Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine congrArg _ (MulEquiv.ext fun x => ?_)
  obtain ⟨i, hi⟩ := hT₂ x
  obtain ⟨j, hj⟩ := hU₂ x
  rw [MulAut.mul_apply, MulAut.mul_apply, hj, hi, map_mul, map_mul, hT₁, hU₁, hi, hj, mul_assoc,
    mul_assoc, (hz i _).eq]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}

/-- The commutator of two mapping classes that become trivial when the marked point is forgotten
induces the identity of the extended surface group, in every marking. -/
theorem inducesExtensionAut_commutator (hg : 0 < g)
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
    {φ ψ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1) (hψ : ForgetsTo ψ 1) :
    Surface.Mod.InducesExtensionAut Sg μ (φ * ψ * φ⁻¹ * ψ⁻¹) 1 := by
  obtain ⟨μ₀, m, hl⟩ := exists_liesOver hg Sg.isOfType p q
  obtain ⟨α, hα⟩ := Marking.exists_inducesExtensionAut (Sg := Sg) hl φ
  obtain ⟨β, hβ⟩ := Marking.exists_inducesExtensionAut (Sg := Sg) hl ψ
  obtain ⟨a, ha⟩ := Marking.exists_conj_mul_centre_zpow hl hφ hα
  obtain ⟨b, hb⟩ := Marking.exists_conj_mul_centre_zpow hl hψ hβ
  have h₀ : Surface.Mod.InducesExtensionAut Sg μ₀ (φ * ψ * φ⁻¹ * ψ⁻¹) 1 := by
    rw [Surface.Mod.InducesExtensionAut, map_mul, map_mul, map_mul, map_inv, map_inv, hα, hβ,
      (commute_mk_of_conj_mul_centre ha hb).eq, mul_inv_cancel_right, mul_inv_cancel]
    rfl
  have h₁ := Marking.inducesExtensionAut_trans (μ₀.symm.trans μ) (β := 1) (by simp) h₀
  have : μ₀.trans (μ₀.symm.trans μ) = μ := MulEquiv.ext fun x => by simp
  rwa [this] at h₁

variable (p) in
/-- A push of the marked point becomes trivial when the point is forgotten. -/
theorem forgetsTo_pointPush [T2Space S] (γ : FundamentalGroup S p) :
    ForgetsTo (Surface.Mod.pointPush Sg.orientation p BoundarylessManifold.isInteriorPoint γ)
      1 := by
  obtain ⟨F, hF, hFs, hF0, h1, -, -, hφ, -⟩ := Surface.Mod.isPointPush_pointPush Sg.orientation p
    BoundarylessManifold.isInteriorPoint γ
  refine ⟨⟨F 1, h1⟩, ⟨F 1, hF 1⟩, rfl, hφ,
    (QuotientGroup.eq_one_iff _).2 ⟨fun t => F (1 - t), fun t => hF _, ?_, ?_, ?_⟩⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × S => 1 - x.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    exact hFs.comp (h.prodMk contMDiff_snd)
  · simp
  · simpa using hF0

/-- In genus at least two some pushes of the marked point do not commute. -/
theorem exists_pointPush_commutator_ne_one [T2Space S] (hg : 2 ≤ g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ γ δ : FundamentalGroup S p, Surface.Mod.pointPush Sg.orientation p
      BoundarylessManifold.isInteriorPoint (γ * δ * γ⁻¹ * δ⁻¹) ≠ 1 := by
  obtain ⟨-, m, -⟩ := exists_liesOver (by omega : 0 < g) Sg.isOfType (q : S)
    ⟨p, fun h => q.2 h.symm⟩
  have hr : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    rintro _ rfl
    exact Marking.lift_surfaceWord_eq_one g _
  have : Nontrivial (PresentedGroup {FreeGroup.mk (surfaceWord g)}) :=
    ⟨PresentedGroup.of (⟨0, by omega⟩, 0), 1, fun h => by
      simpa using congrArg (PresentedGroup.toGroup hr) h⟩
  have : Nontrivial (FundamentalGroup.Concat S p) := m.toEquiv.nontrivial
  obtain ⟨γ, hγ⟩ := exists_ne (1 : FundamentalGroup.Concat S p)
  have hc : γ.unop ∉ Subgroup.center (FundamentalGroup S p) := by
    rw [Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) p, Subgroup.mem_bot]
    exact fun h => hγ (MulOpposite.unop_injective h)
  rw [Subgroup.mem_center_iff, not_forall] at hc
  obtain ⟨δ, hδ⟩ := hc
  refine ⟨δ, γ.unop, fun h => hδ ?_⟩
  obtain ⟨F, -, hFs, hF0, _, c, hq, hφ, hc0⟩ := Surface.Mod.isPointPush_pointPush Sg.orientation p
    BoundarylessManifold.isInteriorPoint (δ * γ.unop * δ⁻¹ * γ.unop⁻¹)
  have hc := Surface.PointPush.fromPath_mem_center_of_isotopy Sg.orientation hFs hF0 hq
    (Surface.Mod.mk_eq_mk_iff.1 ((hφ.trans h).trans (QuotientGroup.mk_one _).symm))
  rw [hc0, Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) p, Subgroup.mem_bot,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc
  exact hc

/-- **The quantum representations of the classes fixing a point are not asymptotically faithful.**
On a closed surface of genus at least two some mapping class fixing `p`, a commutator of pushes of
`p`, is not the identity and acts as a scalar in the quantum `SU(n)` representations of all ranks
`n`, degrees `d` and levels `k`. -/
theorem exists_ne_one_forall_mem_ker (hg : 2 ≤ g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), φ ≠ 1 ∧ ForgetsTo φ 1 ∧
      ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
        (hμ : MarkingPreservesOrientation Sg.orientation μ) (n : ℕ) (hn : 1 ≤ n) (d : ZMod n)
        (Q : QuantumModuli g n d) (k : ℕ+) (u : _) (hu : Q.IsProjectiveHitchinConnection k u)
        (ρ : _), Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ → φ ∈ ρ.ker := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  obtain ⟨γ, δ, h⟩ := exists_pointPush_commutator_ne_one Sg hg p q
  refine ⟨_, h, forgetsTo_pointPush Sg p _, fun μ hμ n hn d Q k u hu ρ hρ => ?_⟩
  have h₁ := inducesExtensionAut_commutator Sg (by omega : 0 < g) μ (forgetsTo_pointPush Sg p γ)
    (forgetsTo_pointPush Sg p δ)
  rw [Surface.Mod.pointPush_mul, Surface.Mod.pointPush_mul, Surface.Mod.pointPush_mul,
    Surface.Mod.pointPush_inv, Surface.Mod.pointPush_inv]
  exact LowDimensionalTopology.SUn.mem_ker_of_fixes Q hρ h₁ (one_smul _)
    fun h hh => ⟨hh, hh, 1, fun x => by rw [one_mul, inv_one, mul_one]; rfl⟩

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
