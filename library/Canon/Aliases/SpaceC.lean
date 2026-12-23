import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Aliases.SpaceC

open Set Topology
open scoped MatrixGroups

/-- A family of subsets of `X` is the family of opens of a Mathlib `TopologicalSpace` exactly
when it is closed under finite intersections (including the empty one) and arbitrary unions.
The source defines a topology as a family of subsets containing the whole space and closed
under finite intersections and arbitrary unions.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_agreement {X : Type*} (O : Set (Set X)) :
    (∃ t : TopologicalSpace X, {s | IsOpen[t] s} = O) ↔
      (univ ∈ O ∧ (∀ s ∈ O, ∀ u ∈ O, s ∩ u ∈ O) ∧ ∀ S ⊆ O, ⋃₀ S ∈ O) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨@isOpen_univ X t, fun s hs u hu => @IsOpen.inter X t s u hs hu,
      fun S hS => @isOpen_sUnion X t S hS⟩
  · rintro ⟨hu, hi, hU⟩
    exact ⟨⟨(· ∈ O), hu, fun s u hs hu' => hi s hs u hu', hU⟩, rfl⟩

/-- In a metric space the Mathlib topology is the source's: the open sets are exactly the
unions of finite intersections of ε-balls.
The source describes the metric topology through open ε-balls.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_metric_isOpen_iff {X : Type*} [PseudoMetricSpace X] (s : Set X) :
    IsOpen s ↔
      ∃ 𝒰 : Set (Finset (X × ℝ)), s = ⋃ F ∈ 𝒰, ⋂ p ∈ F, {y | dist y p.1 < p.2} := by
  constructor
  · intro hs
    refine ⟨{F | ∃ x ∈ s, ∃ ε > 0, Metric.ball x ε ⊆ s ∧ F = {(x, ε)}}, ?_⟩
    ext y
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hs y hy
      refine ⟨{(y, ε)}, ⟨y, hy, ε, hε, hb, rfl⟩, ?_⟩
      simpa using hε
    · rintro ⟨F, ⟨x, -, ε, -, hb, rfl⟩, hy⟩
      exact hb (by simpa using hy)
  · rintro ⟨𝒰, rfl⟩
    refine isOpen_biUnion fun F _ => ?_
    exact isOpen_biInter_finset fun p _ => Metric.isOpen_ball

/-- On `ℝ` with its metric topology, `(0, 1)` is open and
`[0, 1]` is not.
The source's example of the metric topology on `ℝ`.
Catalogue: ht-def-topological-space. -/
theorem topologicalSpace_value : IsOpen (Ioo (0 : ℝ) 1) ∧ ¬ IsOpen (Icc (0 : ℝ) 1) := by
  refine ⟨isOpen_Ioo, fun h => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h 0 (by simp)
  have : -(ε / 2) ∈ Icc (0 : ℝ) 1 := hb (by
    rw [Metric.mem_ball, Real.dist_eq]; rw [sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith)
  linarith [this.1]

/-- A map is a Mathlib `Topology.IsEmbedding` exactly when it is a homeomorphism onto its image
with the subspace topology.
The source defines an embedding as a map that is a homeomorphism onto its image, the image
carrying the subspace topology.
Catalogue: ht-def-topological-embedding. -/
theorem isEmbedding_agreement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) :
    IsEmbedding f ↔ ∃ h : X ≃ₜ range f, ∀ x, (h x : Y) = f x := by
  constructor
  · intro hf
    exact ⟨hf.toHomeomorph, fun x => rfl⟩
  · rintro ⟨h, hh⟩
    have : f = Subtype.val ∘ h := funext fun x => (hh x).symm
    rw [this]
    exact IsEmbedding.subtypeVal.comp h.isEmbedding

/-- A subset of a CW complex carries a Mathlib `RelCWComplex.Subcomplex` exactly when it is
closed and a union of (open) cells.
The source defines a subcomplex as a closed subset that is a union of cells.
Catalogue: ht-def-cw-subcomplex. -/
theorem subcomplex_agreement {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]
    (A : Set X) :
    (∃ E : RelCWComplex.Subcomplex C, (E : Set X) = A) ↔
      IsClosed A ∧ ∃ I : Π n, Set (RelCWComplex.cell C n),
        ⋃ (n : ℕ) (j : I n), RelCWComplex.openCell (C := C) n j = A := by
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨E.closed, E.I, ?_⟩
    simpa using E.union
  · rintro ⟨hA, I, hI⟩
    exact ⟨⟨A, I, hA, by simpa using hI⟩, rfl⟩

/-- Mathlib's `UniformSpace.Completion` of a metric space is its metric completion: a complete
metric space containing it isometrically as a dense subset.
The source defines the completion as a complete metric space into which the space embeds
isometrically with dense image.
Catalogue: qt-def-metric-completion. -/
theorem completion_agreement (M : Type*) [MetricSpace M] :
    (∀ x y : M, dist (x : UniformSpace.Completion M) y = dist x y) ∧
      DenseRange ((↑) : M → UniformSpace.Completion M) ∧
        CompleteSpace (UniformSpace.Completion M) :=
  ⟨UniformSpace.Completion.dist_eq, UniformSpace.Completion.denseRange_coe, inferInstance⟩

/-- Any complete metric space receiving `M` isometrically with dense image is isometric to the
Mathlib completion, compatibly with `M`: the completion is the metric completion up to isometry.
The source states that the completion is unique up to isometry.
Catalogue: qt-def-metric-completion. -/
theorem completion_unique {M N : Type*} [MetricSpace M] [MetricSpace N] [CompleteSpace N]
    (e : M → N) (he : Isometry e) (hd : DenseRange e) :
    ∃ φ : UniformSpace.Completion M → N, Isometry φ ∧ Function.Surjective φ ∧
      ∀ x : M, φ x = e x := by
  have hu := he.uniformContinuous
  have hφ : Isometry (UniformSpace.Completion.extension e) := by
    refine Isometry.of_dist_eq fun x y => ?_
    refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
    · exact isClosed_eq
        (continuous_dist.comp ((UniformSpace.Completion.continuous_extension.comp
          continuous_fst).prodMk (UniformSpace.Completion.continuous_extension.comp
          continuous_snd))) (continuous_dist.comp (continuous_fst.prodMk continuous_snd))
    · rw [UniformSpace.Completion.extension_coe hu, UniformSpace.Completion.extension_coe hu,
        he.dist_eq, UniformSpace.Completion.dist_eq]
  refine ⟨UniformSpace.Completion.extension e, hφ, ?_, fun x =>
    UniformSpace.Completion.extension_coe hu x⟩
  have hsub : range e ⊆ range (UniformSpace.Completion.extension e) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, UniformSpace.Completion.extension_coe hu x⟩
  have hcl := hφ.isClosedEmbedding.isClosed_range
  rw [← range_eq_univ, eq_univ_iff_forall]
  intro y
  exact hcl.closure_subset_iff.2 hsub (hd y)

/-- Mathlib's `unitInterval` is the closed interval of reals between `0` and `1`.
The source's unit interval is the closed interval `[0, 1]`.
Catalogue: ht-not-unit-interval. -/
theorem unitInterval_agreement (x : ℝ) : x ∈ unitInterval ↔ 0 ≤ x ∧ x ≤ 1 :=
  Iff.rfl

/-- The check on `unitInterval`: both endpoints lie in it (so it is closed, not open), and
`-1`, `2` do not.
The statement being checked is that the unit interval is the closed interval `[0, 1]` in `ℝ`.
Catalogue: ht-not-unit-interval. -/
theorem unitInterval_value :
    (0 : ℝ) ∈ unitInterval ∧ (1 : ℝ) ∈ unitInterval ∧ (1 / 2 : ℝ) ∈ unitInterval ∧
      (-1 : ℝ) ∉ unitInterval ∧ (2 : ℝ) ∉ unitInterval := by
  simp only [unitInterval_agreement]
  norm_num

/-- Mathlib's `UpperHalfPlane` sits in `ℂ` as the open set `{z | 0 < Im z}`, with the subspace
topology (an open embedding, from which its complex-analytic structure is induced).
The source defines the upper half-plane as the set of complex numbers with
positive imaginary part.
Catalogue: nt-def-upper-half-plane. -/
theorem upperHalfPlane_agreement :
    range ((↑) : UpperHalfPlane → ℂ) = {z : ℂ | 0 < z.im} ∧
      IsOpenEmbedding ((↑) : UpperHalfPlane → ℂ) := by
  refine ⟨?_, UpperHalfPlane.isOpenEmbedding_coe⟩
  ext z
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.im_pos, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

/-- The check on `UpperHalfPlane`: `i` lies in it and `-i`, `1` do not; under the `SL₂(ℤ)`
action `S = (0 -1; 1 0)` fixes `i` and `T = (1 1; 0 1)` sends `i` to `i + 1`.
The statement being checked is the definition of the upper half-plane with its action of the
modular group by Möbius transformations.
Catalogue: nt-def-upper-half-plane. -/
theorem upperHalfPlane_value :
    Complex.I ∈ range ((↑) : UpperHalfPlane → ℂ) ∧ -Complex.I ∉ range ((↑) : UpperHalfPlane → ℂ) ∧
      (1 : ℂ) ∉ range ((↑) : UpperHalfPlane → ℂ) ∧
      ((ModularGroup.S • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = Complex.I ∧
      ((ModularGroup.T • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = Complex.I + 1 := by
  simp only [upperHalfPlane_agreement.1, mem_ofPred_eq]
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · rw [UpperHalfPlane.modular_S_smul]
    simp
  · rw [UpperHalfPlane.modular_T_smul]
    simp [add_comm]

/-- Mathlib's action `UpperHalfPlane.SLAction` of `SL(2, ℝ)` on `ℍ` is the source's: it is
`z ↦ (az+b)/(cz+d)` with non-zero denominator, `Im(γz) = Im z/|cz+d|²`, `-γ` acts as `γ`, and
it is transitive.
The theorem below checks each of these properties for `UpperHalfPlane.SLAction`.
Catalogue: nt-def-m-bius-action-of-sl2-r-on-the-upper-half-plane. -/
theorem sLAction_agreement :
    (∀ (γ : SL(2, ℝ)) (z : UpperHalfPlane),
      ((UpperHalfPlane.SLAction.smul γ z : UpperHalfPlane) : ℂ) =
          ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) ∧
        (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 ∧
        (UpperHalfPlane.SLAction.smul γ z : UpperHalfPlane).im =
          z.im / Complex.normSq ((γ 1 0 : ℂ) * z + γ 1 1) ∧
        UpperHalfPlane.SLAction.smul (-γ) z = UpperHalfPlane.SLAction.smul γ z) ∧
      ∀ z w : UpperHalfPlane, ∃ γ : SL(2, ℝ), UpperHalfPlane.SLAction.smul γ z = w := by
  refine ⟨fun γ z => ⟨?_, ?_, ?_, ?_⟩, fun z w => MulAction.exists_smul_eq SL(2, ℝ) z w⟩
  · exact UpperHalfPlane.coe_specialLinearGroup_apply γ z
  · exact UpperHalfPlane.denom_ne_zero γ z
  · have := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    change (Matrix.SpecialLinearGroup.mapGL ℝ γ • z).im = _
    simpa [UpperHalfPlane.denom] using this
  · change Matrix.SpecialLinearGroup.mapGL ℝ (-γ) • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z
    rw [← UpperHalfPlane.neg_smul]
    congr 1
    ext i j
    simp

/-- `UpperHalfPlane.specialLinearGroup_apply` agrees with the source's formula over `SL(2, ℝ)`:
`γ • z` is the point of `ℍ` with coordinate `(az+b)/(cz+d)`.
Catalogue: nt-def-m-bius-action-of-sl2-r-on-the-upper-half-plane. -/
theorem specialLinearGroup_apply_agreement (γ : SL(2, ℝ)) (z : UpperHalfPlane) :
    γ • z = UpperHalfPlane.mk (((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1))
      (UpperHalfPlane.coe_specialLinearGroup_apply γ z ▸ (γ • z).im_pos) := by
  simpa using UpperHalfPlane.specialLinearGroup_apply γ z

/-- A test value for the Möbius action: `(2 1; 1 1)` sends `i` to `(2i+1)/(i+1) = (3+i)/2`, a
point that the transposed or inverse matrix would not produce.
Catalogue: nt-def-m-bius-action-of-sl2-r-on-the-upper-half-plane. -/
theorem sLAction_value (γ : SL(2, ℝ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 1; 1, 1]) :
    ((UpperHalfPlane.SLAction.smul γ UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
      (3 + Complex.I) / 2 := by
  change ((γ • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, hγ]
  have h : Complex.I + 1 ≠ 0 := by
    intro h; simpa using congrArg Complex.im h
  simp
  rw [div_eq_div_iff h two_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- A set of bounded operators is (the carrier of) a Mathlib `VonNeumannAlgebra` exactly when it
is closed under adjoints and equal to its double commutant.
Catalogue: qt-def-von-neumann-algebra. -/
theorem vonNeumannAlgebra_agreement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Set (H →L[ℂ] H)) :
    (∃ N : VonNeumannAlgebra H, (N : Set (H →L[ℂ] H)) = M) ↔
      (∀ x ∈ M, star x ∈ M) ∧
        {x | ∀ y ∈ {x | ∀ y ∈ M, x * y = y * x}, x * y = y * x} = M := by
  have hc : ∀ S : Set (H →L[ℂ] H), {x | ∀ y ∈ S, x * y = y * x} = centralizer S := by
    intro S; ext x; simp [mem_centralizer_iff, eq_comm]
  rw [hc, hc]
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨fun x hx => star_mem hx, N.centralizer_centralizer⟩
  · rintro ⟨hs, hM⟩
    refine ⟨{ Subalgebra.centralizer ℂ (centralizer M) with
      star_mem' := fun {a} ha => ?_
      centralizer_centralizer' := ?_ }, ?_⟩
    · have ha' : a ∈ centralizer (centralizer M) := ha
      change star a ∈ centralizer (centralizer M)
      rw [hM] at ha' ⊢
      exact hs a ha'
    · change centralizer (centralizer (centralizer (centralizer M))) = centralizer (centralizer M)
      rw [hM, hM]
    · change centralizer (centralizer M) = M
      exact hM

end Aliases.SpaceC
