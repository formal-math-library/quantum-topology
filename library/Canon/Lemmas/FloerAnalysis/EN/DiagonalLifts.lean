/-
The points that a holomorphic map sends into the diagonal of a symmetric product, and lifts of the
map away from them.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.CPT.LocalSection
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The diagonal along a holomorphic map, and lifts off it

In coordinates of the symmetric product the diagonal is the zero set of the discriminant, a
polynomial in the coordinates.  So where a map of the plane is holomorphic for the complex
structure it meets the diagonal at isolated points or along an open set; a map defined on a
connected open set and not inside the diagonal thus meets it at isolated points, and a Whitney
disc, whose boundary is off the diagonal, at finitely many points.  Away from them the map lifts
smoothly to the product, and the derivative of the lift lifts that of the map.

## Main results

* `FloerAnalysis.eventually_nodup_of_holomorphic`: the preimage of the diagonal is discrete.
* `FloerAnalysis.finite_diagonalPreimage`: for a disc of a moduli space it is finite.
* `FloerAnalysis.exists_smoothLift`: the lift near a point off it.
-/

noncomputable section

open Filter Function Metric Set
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {d : ℕ}

/-! ### The discriminant in coordinates -/

/-- The resultant of the monic polynomial with lower coefficients `e` and its derivative. -/
def coordDiscr (e : Fin d → ℂ) : ℂ :=
  (SymmetricProductSpace.monicPolynomial e).resultant
    (Polynomial.derivative (SymmetricProductSpace.monicPolynomial e)) d (d - 1)

/-- The discriminant is a differentiable function of the coordinates. -/
theorem differentiable_coordDiscr : Differentiable ℂ (coordDiscr (d := d)) := by
  have hcoeff : ∀ n, Differentiable ℂ fun e : Fin d → ℂ =>
      (SymmetricProductSpace.monicPolynomial e).coeff n := fun n => by
    simp only [SymmetricProductSpace.monicPolynomial, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    fun_prop
  have hdcoeff : ∀ n, Differentiable ℂ fun e : Fin d → ℂ =>
      (Polynomial.derivative (SymmetricProductSpace.monicPolynomial e)).coeff n := fun n => by
    simp only [Polynomial.coeff_derivative]
    exact (hcoeff _).mul_const _
  have hentry : ∀ i j, Differentiable ℂ fun e : Fin d → ℂ =>
      Polynomial.sylvester (SymmetricProductSpace.monicPolynomial e)
        (Polynomial.derivative (SymmetricProductSpace.monicPolynomial e)) d (d - 1) i j := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hdcoeff _
      · exact differentiable_const _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hcoeff _
      · exact differentiable_const _
  show Differentiable ℂ fun e : Fin d → ℂ => coordDiscr e
  simp only [coordDiscr, Polynomial.resultant, Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul ?_
  exact fun e => (HasFDerivAt.finsetProd
    fun i _ => (hentry (σ i) i e).hasFDerivAt).differentiableAt

/-- The discriminant vanishes exactly where the polynomial has a repeated root. -/
theorem coordDiscr_eq_zero_iff (e : Fin d → ℂ) :
    coordDiscr e = 0 ↔ ¬ (SymmetricProductSpace.monicPolynomial e).roots.Nodup := by
  set P := SymmetricProductSpace.monicPolynomial e with hP
  have hne : P ≠ 0 := (SymmetricProductSpace.monic_monicPolynomial e).ne_zero
  have hdeg : P.natDegree = d := SymmetricProductSpace.natDegree_monicPolynomial e
  have hdeg' : (Polynomial.derivative P).natDegree = d - 1 := by
    rw [← hdeg]
    rcases eq_or_ne P.natDegree 0 with h | h
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h
      simp [← hc]
    · exact Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_derivative h)
  have h : coordDiscr e = P.resultant (Polynomial.derivative P) := by
    rw [hdeg, hdeg']
    rfl
  rw [h, Polynomial.resultant_eq_zero_iff, Polynomial.nodup_roots_iff_of_splits hne
    (IsAlgClosed.splits P), Polynomial.separable_def]
  simp [hne]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- In the chart at a point the discriminant vanishes exactly on the diagonal. -/
theorem coordDiscr_chartAt_eq_zero_iff {c x : SymmetricProductSpace S d}
    (hx : x ∈ (chartAt (Fin d → ℂ) c).source) :
    coordDiscr (chartAt (Fin d → ℂ) c x) = 0 ↔ ¬ (SymmetricProductSpace.points x).Nodup := by
  set φ := Classical.choose (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source c)
    with hφ
  have hx' : ∀ y ∈ SymmetricProductSpace.points x, y ∈ φ.source := hx
  rw [coordDiscr_eq_zero_iff]
  change ¬ (SymmetricProductSpace.monicPolynomial
    (SymmetricProductSpace.coefficients φ x)).roots.Nodup ↔ _
  rw [SymmetricProductSpace.roots_monicPolynomial_coefficients]
  refine not_congr ⟨fun h => h.of_map _, fun h => h.map_on fun a ha b hb hab => ?_⟩
  exact φ.injOn (hx' a ha) (hx' b hb) hab

/-! ### The preimage of the diagonal -/

/-- A map of the plane that is holomorphic, where it enters an open set around the diagonal, for
the complex structure meets the diagonal near a point at that point alone or everywhere. -/
theorem eventually_not_nodup_or_eventually_nodup {V : Set (SymmetricProductSpace S d)}
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {u : ℂ → SymmetricProductSpace S d} {U : Set ℂ} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u U)
    (hhol : ∀ z ∈ U, u z ∈ V → planeDeriv u z Complex.I = Complex.I • planeDeriv u z 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h₀ : ¬ (SymmetricProductSpace.points (u z₀)).Nodup) :
    (∀ᶠ z in 𝓝 z₀, ¬ (SymmetricProductSpace.points (u z)).Nodup) ∨
      ∀ᶠ z in 𝓝[≠] z₀, (SymmetricProductSpace.points (u z)).Nodup := by
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u z₀)
  have hzV : u z₀ ∈ V := hp ▸ hdiag ⟨p, fun hinj => h₀ (hp ▸
    SymmetricProductSpace.nodup_points_mk.2 hinj), rfl⟩
  set e := chartAt (Fin d → ℂ) (u z₀) with he
  have hcu : ContinuousAt u z₀ := (hsm.continuousOn).continuousAt (hU.mem_nhds hz₀)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ u z ∈ V ∧ u z ∈ e.source :=
    (hU.eventually_mem hz₀).and ((hcu.eventually (hV.eventually_mem hzV)).and
      (hcu.eventually (e.open_source.eventually_mem (mem_chart_source _ _))))
  have han : AnalyticAt ℂ (fun z => coordDiscr (e (u z))) z₀ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with z hz
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z :=
      ((hsm z hz.1).contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] (Fin d → ℂ) := planeDeriv u z with hL
    have hd := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp hmd (L := L) rfl
    have hg : DifferentiableAt ℂ (fun t => chartAt (Fin d → ℂ) (u z) (u t)) z :=
      differentiableAt_complex_iff_differentiableAt_real.2
        ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hhol z hz.1 hz.2.1⟩
    refine (differentiable_coordDiscr _).comp z (?_ : DifferentiableAt ℂ (fun t => e (u t)) z)
    refine ((HeegaardFloer.ComplexStructurePath.differentiableAt_chartAt_comp_symm hz.2.2).comp z
      hg).congr_of_eventuallyEq ?_
    filter_upwards [hmd.continuousAt.eventually
      ((chartAt (Fin d → ℂ) (u z)).open_source.eventually_mem (mem_chart_source _ _))] with t ht
    simp only [Function.comp_apply, (chartAt (Fin d → ℂ) (u z)).left_inv ht, he]
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [h, hev] with z hz hz'
    exact (coordDiscr_chartAt_eq_zero_iff hz'.2.2).1 hz
  · right
    filter_upwards [h, hev.filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact not_not.1 fun hn => hz ((coordDiscr_chartAt_eq_zero_iff hz'.2.2).2 hn)

/-- **The diagonal is met at isolated points.**  A map of a connected open set of the plane,
holomorphic for the complex structure where it enters an open set around the diagonal and not
inside the diagonal, meets it at isolated points. -/
theorem eventually_nodup_of_holomorphic {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {u : ℂ → SymmetricProductSpace S d} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u U)
    (hhol : ∀ z ∈ U, u z ∈ V → planeDeriv u z Complex.I = Complex.I • planeDeriv u z 1)
    (hne : ∃ z ∈ U, (SymmetricProductSpace.points (u z)).Nodup) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z in 𝓝[≠] z₀, (SymmetricProductSpace.points (u z)).Nodup := by
  set W : Set ℂ := {z | ∀ᶠ y in 𝓝 z, ¬ (SymmetricProductSpace.points (u y)).Nodup} with hW
  have hopenN : ∀ z ∈ U, (SymmetricProductSpace.points (u z)).Nodup →
      ∀ᶠ y in 𝓝 z, (SymmetricProductSpace.points (u y)).Nodup := fun z hz hn =>
    ((hsm.continuousOn).continuousAt (hU.mem_nhds hz)).eventually
      (SymmetricProductSpace.isOpen_setOf_nodup.eventually_mem hn)
  by_cases hn : (SymmetricProductSpace.points (u z₀)).Nodup
  · exact (hopenN z₀ hz₀ hn).filter_mono nhdsWithin_le_nhds
  refine (eventually_not_nodup_or_eventually_nodup hV hdiag hU hsm hhol hz₀ hn).resolve_left ?_
  intro hzW
  have hsub : U ⊆ W := by
    refine hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z₀, hz₀, hzW⟩ ?_
    rintro y ⟨hycl, hyU⟩
    by_contra hyW
    have hy : ∀ᶠ t in 𝓝[≠] y, (SymmetricProductSpace.points (u t)).Nodup := by
      by_cases hny : (SymmetricProductSpace.points (u y)).Nodup
      · exact (hopenN y hyU hny).filter_mono nhdsWithin_le_nhds
      · exact (eventually_not_nodup_or_eventually_nodup hV hdiag hU hsm hhol hyU
          hny).resolve_left hyW
    obtain ⟨t, ht, htW⟩ := mem_closure_iff_nhds.1 hycl _ (eventually_nhdsWithin_iff.1 hy)
    rcases eq_or_ne t y with rfl | hty
    · exact hyW htW
    · exact (show ∀ᶠ _ in 𝓝 t, _ from htW).self_of_nhds (ht hty)
  obtain ⟨z, hzU, hz⟩ := hne
  exact (show ∀ᶠ _ in 𝓝 z, _ from hsub hzU).self_of_nhds hz

/-- A map of a connected open set of the plane holomorphic near the diagonal and not inside it
meets the diagonal in a countable set. -/
theorem countable_diagonalPreimage {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {u : ℂ → SymmetricProductSpace S d} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u U)
    (hhol : ∀ z ∈ U, u z ∈ V → planeDeriv u z Complex.I = Complex.I • planeDeriv u z 1)
    (hne : ∃ z ∈ U, (SymmetricProductSpace.points (u z)).Nodup) :
    {z ∈ U | ¬ (SymmetricProductSpace.points (u z)).Nodup}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  rintro z ⟨hzU, hz⟩
  rw [inf_principal_eq_bot]
  filter_upwards [eventually_nodup_of_holomorphic hV hdiag hU hUc hsm hhol hne hzU] with t ht hmem
  exact hmem.2 ht

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A tuple outside a set about the diagonal has distinct entries. -/
theorem nodup_points_of_notMem {V : Set (SymmetricProductSpace S d)}
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {x : SymmetricProductSpace S d} (hx : x ∉ V) : (SymmetricProductSpace.points x).Nodup := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact SymmetricProductSpace.nodup_points_mk.2 (not_not.1 fun h => hx (hdiag ⟨p, h, rfl⟩))

/-- A map of the closed disc, smooth inside and holomorphic for the complex structure where it
takes values in an open set about the diagonal, whose values on the circle are off the diagonal,
meets the diagonal at finitely many points of the open disc. -/
theorem finite_diagonalPreimage_of_nodup_sphere {V : Set (SymmetricProductSpace S d)}
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hbd : ∀ z : ℂ, ‖z‖ = 1 →
      (SymmetricProductSpace.points (HeegaardFloer.diskExtension u z)).Nodup)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (HeegaardFloer.diskExtension u) (ball 0 1))
    (hholV : ∀ z ∈ ball (0 : ℂ) 1, HeegaardFloer.diskExtension u z ∈ V →
      planeDeriv (HeegaardFloer.diskExtension u) z Complex.I =
        Complex.I • planeDeriv (HeegaardFloer.diskExtension u) z 1) :
    {z ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (HeegaardFloer.diskExtension u z)).Nodup}.Finite := by
  set f := HeegaardFloer.diskExtension u with hf
  have hfc : ContinuousOn f (closedBall 0 1) :=
    HeegaardFloer.MultiplicityUnique.continuousOn_diskExtension u
  -- a point of the open disc off the diagonal
  have hne : ∃ z ∈ ball (0 : ℂ) 1, (SymmetricProductSpace.points (f z)).Nodup := by
    obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hfc) _
      (SymmetricProductSpace.isOpen_setOf_nodup (S := S) (d := d))
    have h1 : (1 : ℂ) ∈ f ⁻¹' {s | (SymmetricProductSpace.points s).Nodup} ∩ closedBall 0 1 :=
      ⟨hbd 1 (by simp), by simp⟩
    rw [hOeq] at h1
    have hcl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact h1.2
    obtain ⟨z, hzO, hzb⟩ := mem_closure_iff_nhds.1 hcl O (hO.mem_nhds h1.1)
    exact ⟨z, hzb, ((hOeq.ge ⟨hzO, ball_subset_closedBall hzb⟩).1)⟩
  have hclosed : IsCompact
      {z ∈ closedBall (0 : ℂ) 1 | ¬ (SymmetricProductSpace.points (f z)).Nodup} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hfc.preimage_isClosed_of_isClosed isClosed_closedBall
        (SymmetricProductSpace.isOpen_setOf_nodup (S := S) (d := d)).isClosed_compl)
      inter_subset_left
  refine (hclosed.finite ?_).subset fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  rintro z ⟨hzc, hz⟩
  rw [inf_principal_eq_bot]
  have hzb : z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hzc).lt_of_ne fun e => hz (hbd z e))
  filter_upwards [eventually_nodup_of_holomorphic hV hdiag isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hsm hholV hne hzb] with t ht hmem
  exact hmem.2 ht

/-- A Whitney disc, smooth inside and holomorphic for the complex structure where it takes values
in an open set about the diagonal that misses the two boundary sets, meets the diagonal at
finitely many points of the open disc. -/
theorem finite_diagonalPreimage_of_holomorphicOn {V : Set (SymmetricProductSpace S d)}
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {Tα Tβ : Set (SymmetricProductSpace S d)} (hT : Disjoint V (Tα ∪ Tβ))
    {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : HeegaardFloer.IsWhitneyDisk Tα Tβ x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (HeegaardFloer.diskExtension u) (ball 0 1))
    (hholV : ∀ z ∈ ball (0 : ℂ) 1, HeegaardFloer.diskExtension u z ∈ V →
      planeDeriv (HeegaardFloer.diskExtension u) z Complex.I =
        Complex.I • planeDeriv (HeegaardFloer.diskExtension u) z 1) :
    {z ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (HeegaardFloer.diskExtension u z)).Nodup}.Finite := by
  refine finite_diagonalPreimage_of_nodup_sphere hV hdiag (fun z hz => ?_) hsm hholV
  refine nodup_points_of_notMem hdiag fun hzV => disjoint_left.1 hT hzV ?_
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [HeegaardFloer.diskExtension, dif_pos hzb]
  rcases le_total 0 z.re with hre | hre
  · exact Or.inl (hW.2.2.1 ⟨z, hzb⟩ hz hre)
  · exact Or.inr (hW.2.2.2 ⟨z, hzb⟩ hz hre)

/-- **A disc of a moduli space meets the diagonal at finitely many points of the open disc.** -/
theorem finite_diagonalPreimage {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {Tα Tβ : Set (SymmetricProductSpace S d)} (hT : Disjoint V (Tα ∪ Tβ))
    {x y : SymmetricProductSpace S d} {φ : HeegaardFloer.WhitneyClass Tα Tβ x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) :
    {z ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (HeegaardFloer.diskExtension u z)).Nodup}.Finite :=
  finite_diagonalPreimage_of_holomorphicOn hV hdiag hT hu.2.1 hu.2.2.2.1 fun z hz hzV =>
    (hu.2.2.2.2 z hz).trans
      (hJV _ (HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV _)

/-! ### Lifts -/

/-- **The lift.**  Near a point of an open set where a smooth map of the plane takes a value with
distinct points, it lifts to a smooth map into the product, whose derivative lifts that of the
map. -/
theorem exists_smoothLift {u : ℂ → SymmetricProductSpace S d} {U : Set ℂ} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {p₀ : Fin d → S}
    (hp₀ : SymmetricProductSpace.mk p₀ = u z₀) (hinj : Injective p₀) :
    ∃ (W : Set ℂ) (P : ℂ → Fin d → S), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧ P z₀ = p₀ ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => P z k) W) ∧
      (∀ z ∈ W, SymmetricProductSpace.mk (P z) = u z ∧ Injective (P z)) ∧
      (∀ z ∈ W, ∀ ξ : ℂ, mkDeriv (P z)
        (fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) z ξ) = planeDeriv u z ξ) ∧
      ∀ z ∈ W, IsVectorLift u z (P z)
        (fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) z (1 : ℂ))
        (fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) z Complex.I) := by
  obtain ⟨X, σ, hX, hmX, hσ₀, hσs, hσ, hσd⟩ := exists_localSection (S := S) hinj
  have hW : IsOpen (U ∩ u ⁻¹' X) := hsm.continuousOn.isOpen_inter_preimage hU hX
  have hd : ∀ z ∈ U ∩ u ⁻¹' X, ∀ ξ : ℂ, mkDeriv (σ (u z))
      (fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => σ (u y) k) z ξ) = planeDeriv u z ξ := by
    intro z hz ξ
    have hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z :=
      ((hsm z hz.1).contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)
    refine Eq.trans ?_ (hσd (u z) hz.2 (planeDeriv u z ξ))
    congr 1
    funext k
    have hk : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun x => σ x k) (u z) :=
      ((hσs k).contMDiffAt (hX.mem_nhds hz.2)).mdifferentiableAt (by simp)
    exact mfderiv_comp_apply z hk hu ξ
  refine ⟨U ∩ u ⁻¹' X, fun z => σ (u z), hW, ⟨hz₀, by rwa [mem_preimage, ← hp₀]⟩,
    inter_subset_left, by rw [← hσ₀, hp₀], fun k => (hσs k).comp (hsm.mono inter_subset_left)
      inter_subset_right, fun z hz => ⟨(hσ _ hz.2).1, (hσ _ hz.2).2⟩, hd, fun z hz => ?_⟩
  exact ⟨(hσ _ hz.2).1, (hσ _ hz.2).2, hd z hz 1, hd z hz Complex.I⟩

end FloerAnalysis
