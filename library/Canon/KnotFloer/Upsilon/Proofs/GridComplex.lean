import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.KnotFloer.Upsilon
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.LINK.HatSymmetry
import Canon.Lemmas.Grid.UnitLevelClass
import Canon.Lemmas.KnotFloer.Upsilon.GradingUnique
import Canon.Lemmas.KnotFloer.Upsilon.GridStaircase

/-!
# The complexes of Υ against a grid diagram

What the comparison of grid homology with knot Floer homology gives at one path of data for `Υ`.
Along a nearly symmetric path `∂⁻` keeps the gradings; cycles avoid the generators at which its
square is a non-zero multiple of `U`, so the roof to the grid complex carries the classes below a
level to the level classes of the diagram; and as tilde grid homology is not zero, the bigraded
groups make the normalised gradings unique.

## Main results

* `KnotFloer.IsUpsilon.differential_mem`: the differential against normalised gradings.
* `KnotFloer.IsUpsilon.hasClassBelow_iff_hasLevelClass`: the classes of a roof.
* `KnotFloer.IsUpsilon.eq_of_tensor`: the gradings are unique.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace KnotFloer.IsUpsilon

/-- Along a nearly symmetric path `∂⁻` lowers the Maslov grading by one and keeps the Alexander
levels. -/
theorem differential_mem {D : PointedDiagram} (A : NearlySymmetricData D) {w z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {M : D.Generator → ℤ} {L : D.Generator → Fin 1 → ℚ}
    (h : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => z) J id M L) :
    (∀ s, ∀ c ∈ alexanderLevel id L s, minusDifferential (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => w) J c ∈ alexanderLevel id L s) ∧
      ∀ e, ∀ c ∈ maslovPiece M e, minusDifferential (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => w) J c ∈ maslovPiece M (e - 1) := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  obtain ⟨hM, hA, -, -, -⟩ := h
  -- a monomial in the image of a generator comes from a class with a disc
  have key : ∀ (x y : D.Generator), ∀ m ∈ (minusDifferential (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => w) J (Finsupp.single x 1) y).support,
      M y - 2 * (m 0 : ℤ) = M x - 1 ∧ L y 0 - (m 0 : ℚ) ≤ L x 0 := fun x y m hm => by
    rw [MvPolynomial.mem_support_iff, Grid.coeff_minusDifferential hM] at hm
    refine ⟨Grid.maslov_of_diskCount_ne_zero hM hm, ?_⟩
    obtain ⟨φ, -, ⟨-, hk⟩, hne⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hm
    obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hz
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    obtain ⟨-, u, hu, -⟩ := hne
    have h0 : (0 : ℚ) ≤ n := Int.cast_nonneg (GLUA.isClassMultiplicity_nonneg A hJ hu hz hn)
    have h1 := hA x y φ 0 (fun i => (m i : ℤ)) (fun _ => n) (fun i _ => (hk i _).2 rfl)
      fun _ _ => hn
    simp [alexanderDifference, Finset.filter_true_of_mem, Fin.eq_zero] at h1
    linarith
  refine ⟨fun s c hc => ?_, fun e c hc => ?_⟩
  · rw [MinusLaws.mem_alexanderLevel_iff] at hc ⊢
    intro y m hm j
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map _ hm
    have h3 := (key x y m₂ h₂).2
    have h4 := hc x m₁ h₁ 0
    rw [Subsingleton.elim j 0]
    simp [Finset.filter_true_of_mem, Fin.eq_zero] at h4 ⊢
    linarith
  · rw [MinusLaws.mem_maslovPiece_iff] at hc ⊢
    intro y m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map _ hm
    have h3 := (key x y m₂ h₂).1
    have h4 := hc x m₁ h₁
    simp at h4 ⊢
    omega

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : _root_.Grid.Diagram (m + 2)}

/-- Tilde grid homology of a diagram of a knot is not zero in some bidegree. -/
theorem exists_nontrivial_gridHomology (hG : G.Presents K) :
    ∃ (d : ℤ) (s : ℚ), Nontrivial
      (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d fun _ => s) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C₀, h₀⟩ := FloerAnalysis.Grid.exists_isHatKnotComplex hG
  obtain ⟨c, hc, hdc, hnc⟩ := FloerAnalysis.Grid.exists_cycle_grading_zero h₀
  obtain ⟨a, ha⟩ := FloerAnalysis.Grid.levelSupport_nonempty C₀ hc hdc hnc
  obtain ⟨e, he⟩ := (FloerAnalysis.Grid.mem_levelSupport_iff_gridHomology h₀ hG 0 a).1 ha
  refine ⟨e, a, Module.nontrivial_of_finrank_pos (R := ZMod 2) ?_⟩
  have himage : Finset.univ.image (fun _ : G.Component => (0 : Fin (m + 2))) = {0} := by
    have : Nonempty G.Component := ⟨G.comp 0⟩
    exact Finset.image_const Finset.univ_nonempty 0
  rw [FloerAnalysis.Link.finrank_gridHomology_univ_eq_sum G (fun _ => 0) (fun q => by
    have := G.subsingleton_component_of_forall_comp_eq hG.comp_eq
    exact Subsingleton.elim _ _) e fun _ => (a : ℚ)]
  have hfin := G.finite_gridHomology (ZMod 2) (fun _ => 1) {0} e fun _ => (a : ℚ)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun T _ => Nat.zero_le _)
    (Finset.empty_mem_powerset _))
  rw [himage, Finset.card_empty, Nat.cast_zero, add_zero, Finset.sum_empty, add_zero]
  exact Module.finrank_pos

/-- Cycles avoid the generators at which a square that is a multiple of `U` on the diagonal does
not vanish. -/
theorem sq_single_eq_zero_of_cycle {Γ : Type*}
    {δ : (Γ →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (hsq : ∀ x, ∃ q : ZMod 2,
      δ (δ (Finsupp.single x 1)) = Finsupp.single x (MvPolynomial.C q * MvPolynomial.X 0))
    (c : Γ →₀ MvPolynomial (Fin 1) (ZMod 2)) (hc : δ c = 0) (x : Γ) (hx : c x ≠ 0) :
    δ (δ (Finsupp.single x 1)) = 0 := by
  classical
  choose q hq using hsq
  have hsum : δ (δ c) =
      c.sum fun v r => Finsupp.single v (r * (MvPolynomial.C (q v) * MvPolynomial.X 0)) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change δ (δ (Finsupp.single v (c v))) = _
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hq, Finsupp.smul_single, smul_eq_mul]
  have h0 := DFunLike.congr_fun hsum x
  rw [hc, map_zero, Finsupp.zero_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single x (fun v _ hv => Finsupp.single_eq_of_ne (Ne.symm hv))
      (fun h => absurd (Finsupp.notMem_support_iff.1 h) hx),
    Finsupp.single_eq_same, eq_comm, mul_eq_zero, mul_eq_zero, MvPolynomial.C_eq_zero] at h0
  have hq0 : q x = 0 := (h0.resolve_left hx).resolve_right (MvPolynomial.X_ne_zero _)
  rw [hq, hq0, map_zero, zero_mul, Finsupp.single_zero]

variable {Γ : Type} [Finite Γ]
  {δ : (Γ →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin 1) (ZMod 2))} {M : Γ → ℤ} {A : Γ → Fin 1 → ℚ}

/-- The classes of a complex with a roof to the grid complex are its level classes. -/
theorem hasClassBelow_iff_hasLevelClass (hG : G.Presents K) (i : Fin (m + 2))
    (hL : ∀ s, ∀ c ∈ alexanderLevel id A s, δ c ∈ alexanderLevel id A s)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1))
    (hdd : ∀ c, δ c = 0 → ∀ x, c x ≠ 0 → δ (δ (Finsupp.single x 1)) = 0)
    (hroof : letI := (MvPolynomial.rename fun _ : Fin 1 => i :
        MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Fin (m + 2)) (ZMod 2)).toRingHom.toAlgebra
      _root_.Grid.FilteredQuasiIsomorphic (fun _ : Fin 1 => Pi.single (G.comp i) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel id A fun _ => s (G.comp i)) δ)
    {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (s : ℝ) :
    IsUpsilon.HasClassBelow δ M A t s ↔ G.HasLevelClass i t s := by
  have := G.subsingleton_component_of_forall_comp_eq hG.comp_eq
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) (fun _ => 1) (by decide)] at hroof
  rw [hasClassBelow_iff_hasWeightClass G i hL hM hdd
    (LinearMap.ext fun v => G.differential_differential_two v) hroof ⟨ht.le, ht2⟩,
    G.hasWeightClass_iff_hasLevelClass i ⟨ht.le, ht2⟩ s]

omit [Finite Γ]

/-- The gradings are unique where part one of the comparison holds. -/
theorem eq_of_tensor (hG : G.Presents K) {D : PointedDiagram} [Subsingleton (Fin D.k)]
    {i₀ : Fin D.k} {z : D.Surface} {zs : Fin D.k → D.Surface}
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) zs K)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {M : D.Generator → ℤ} {L : D.Generator → Fin 1 → ℚ}
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => z) J id M L) {i : Fin (m + 2)}
    (htilde : ∀ (d : ℤ) (s : G.Component → ℚ),
      Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
        GradedModule.GradedTensor (ZMod 2)
          (fun p : ℤ × (Fin 1 → ℚ) => hatLinkHomology (range ∘ D.lower) (range ∘ D.upper)
            (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => z) J hMA p.1 p.2)
          (fun p : ℤ × (Fin 1 → ℚ) =>
            HeegaardFloer.vSpacePower (fun _ : Fin 1 => m + 2 - 1) p.1 p.2)
          (d, fun _ => s (G.comp i))))
    {M' : D.Generator → ℤ} {L' : D.Generator → Fin 1 → ℚ}
    (h' : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => z) J id M' L') : M' = M ∧ L' = L := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  obtain ⟨e₀, s₀, hnt⟩ := exists_nontrivial_gridHomology hG
  obtain ⟨E⟩ := htilde e₀ fun _ => s₀
  obtain ⟨k, s, hks⟩ : ∃ (k : ℤ) (s : ℚ), Nontrivial (hatLinkHomology (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => z) J hMA k fun _ => s) := by
    by_contra hall
    simp only [not_exists, not_nontrivial_iff_subsingleton] at hall
    have hs : ∀ p : ℤ × (Fin 1 → ℚ), Subsingleton
        (hatLinkHomology (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
          (fun _ : Fin 1 => z) J hMA p.1 p.2) := fun p => by
      rw [show p.2 = fun _ => p.2 0 from funext fun j => by rw [Subsingleton.elim j 0]]
      exact hall p.1 (p.2 0)
    exact not_nontrivial_iff_subsingleton.2 (E.toEquiv.subsingleton_congr.2 inferInstance) hnt
  refine eq_of_isGrading (fun x y => ?_) hMA h' hks
  obtain ⟨φ, f, c, μ, hf, hμ, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hK x y
  exact ⟨φ, μ, fun _ => f (D.w i₀), fun _ => f z, hμ, fun _ => (hf _ (D.w_notMem i₀) _).2 rfl,
    fun _ => (hf z hz _).2 rfl⟩

end KnotFloer.IsUpsilon
