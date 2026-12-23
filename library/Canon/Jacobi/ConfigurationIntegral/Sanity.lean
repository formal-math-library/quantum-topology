/-
Tests for configuration space integrals of trivalent graphs.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.ConfigurationOrientation
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Jacobi.SphereGaussIntegral
import Canon.Lemmas.Jacobi.WildForm
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold3.KKT.Transport.Integral
import Canon.Lemmas.FurtherNotions.TorusConfigurations
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Propagator.Sanity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Tests for `Canon.Jacobi.ConfigurationIntegral`

* for the antisymmetric form `Σ dxᵢ ∧ dyᵢ` the theta graph has density six on standard frames,
  also after renaming its vertices, and minus six after one vertex orientation is reversed;
* the tail of an edge is its slot at the first vertex, its form is read at the tail and the head,
  and the orientation of the configurations of the theta graph is opposite to the product one;
* in three-space the signs of the coordinate frames are `1` for the standard orientation and `-1`
  for every vertex for the reversed one, so the integrand of the theta graph is six times the
  weight;
* in every manifold the frame vectors are the derivatives of the inverse charts at the coordinate
  vectors; one point moves over the image of its chart, two points in one chart over the pairs of
  distinct points of the image;
* the density is homogeneous of the degree the number of edges;
* a form whose coefficient is measurable on no open set of the Hantzsche–Wendt manifold has no
  integral, though each of its integrals in charts has the junk value zero;
* on the three-sphere, for Gauss's propagator, the integral of the empty graph is one and that of
  every other graph without loops, the theta graph among them, is zero, as translations are in
  the kernel of the density; no other numbers are;
* the zero form, which is no propagator, has no integral, nor has a graph with a loop;
* reordering the half-edges at one vertex of the theta graph multiplies its integral by the sign,
  and exchanging its vertices keeps it;
* reversing the orientation multiplies the integral over `m` points by `(-1)ᵐ`, renaming the
  points keeps it, and one point on the flat torus gives the volume form the integral one, and
  minus one for the reversed orientation;
* over the pairs of distinct points of the flat torus the theta graph has for `Σ dxᵢ ∧ dyᵢ` the
  integral six, and minus six after one vertex orientation is reversed;
* every propagator has exactly one integral, absolutely convergent, for every graph without loops,
  and orientation-preserving diffeomorphisms keep it;
* integrals are unique, whatever point at infinity and framing witness the propagator, and they
  read the form at pairs of distinct points alone.
-/

noncomputable section

namespace Jacobi.ConfigurationIntegralSanity

open MeasureTheory Module Diagram Set
open scoped Manifold ContDiff

/-- The slots of two vertices joined slot by slot, after the slots of the second are permuted. -/
def joinedSlots (π : Equiv.Perm (Fin 3)) : Fin 2 × Fin 3 → Fin 2 × Fin 3 :=
  fun h => if h.1 = 0 then (1, π h.2) else (0, π.symm h.2)

theorem joinedSlots_joinedSlots (π : Equiv.Perm (Fin 3)) (h : Fin 2 × Fin 3) :
    joinedSlots π (joinedSlots π h) = h := by
  obtain ⟨v, i⟩ := h
  fin_cases v <;> simp [joinedSlots]

/-- The theta graph with the slot `(0, i)` joined to `(1, π i)`. -/
def joined (π : Equiv.Perm (Fin 3)) : Diagram (Fin 2) Empty where
  pair := Equiv.sumCongr ⟨joinedSlots π, joinedSlots π, joinedSlots_joinedSlots π,
    joinedSlots_joinedSlots π⟩ (Equiv.refl Empty)
  pair_pair x := by
    rcases x with h | e
    · simp [joinedSlots_joinedSlots]
    · exact e.elim
  pair_ne x := by
    rcases x with ⟨v, i⟩ | e
    · fin_cases v <;> simp [joinedSlots]
    · exact e.elim

theorem slotPair_joined (π : Equiv.Perm (Fin 3)) (h : Fin 2 × Fin 3) :
    (joined π).slotPair h = joinedSlots π h := rfl

/-- The bilinear map `((a, b), (a', b')) ↦ a i * b' i`. -/
def coordinatePair (i : Fin 3) : ContinuousMultilinearMap ℝ
    (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
    ![(EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _),
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)]

/-- The form `Σ dxᵢ ∧ dyᵢ` on `ℝ³ × ℝ³`. -/
def coordinateForm (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  show (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ from
    ∑ i : Fin 3, ContinuousMultilinearMap.alternatization (coordinatePair i)

theorem coordinateForm_apply (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (a b a' b' : EuclideanSpace ℝ (Fin 3)) :
    coordinateForm p ![(a, b), (a', b')] = ∑ i, (a i * b' i - a' i * b i) := by
  simp only [coordinateForm]
  change (∑ i : Fin 3, ContinuousMultilinearMap.alternatization (coordinatePair i))
    ![(a, b), (a', b')] = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
    Finset.sum_pair (by decide)]
  simp [coordinatePair, Fin.prod_univ_two, sub_eq_add_neg]

/-- The standard frames of the factors. -/
def standardFrame (a : Fin 2 × Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single a.2 1

/-- The coordinate `i` of the component at `t` of the standard frame vector `a`, as an integer. -/
def component (t : Fin 2) (a : Fin 2 × Fin 3) (i : Fin 3) : ℤ :=
  if a.1 = t ∧ a.2 = i then 1 else 0

theorem slotVector_standardFrame (t : Fin 2) (a : Fin 2 × Fin 3) (i : Fin 3) :
    slotVector t standardFrame a i = component t a i := by
  by_cases h1 : a.1 = t <;> by_cases h2 : a.2 = i <;>
    simp [slotVector, standardFrame, component, h1, h2, Ne.symm]

/-- The sum in the density of a joined graph for the coordinate form, as an integer. -/
def integerSum (π : Equiv.Perm (Fin 3)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 2 × Fin 3), (Equiv.Perm.sign σ : ℤ) *
    ∏ h ∈ Finset.univ.filter (fun h => toLex h < toLex (joinedSlots π h)),
      ∑ i, (component h.1 (σ h) i * component (joinedSlots π h).1 (σ (joinedSlots π h)) i -
        component h.1 (σ (joinedSlots π h)) i * component (joinedSlots π h).1 (σ h) i)

theorem density_eq_integerSum (π : Equiv.Perm (Fin 3)) (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (joined π).configurationDensity coordinateForm x standardFrame =
      ((2 : ℝ) ^ (joined π).tailSlots.card)⁻¹ * integerSum π := by
  simp only [configurationDensity, edgeWedge, slotPair_joined]
  congr 1
  simp only [integerSum, tailSlots, slotPair_joined]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  refine (coordinateForm_apply _ _ _ _ _).trans ?_
  simp only [slotVector_standardFrame]

/-- Value: for `Σ dxᵢ ∧ dyᵢ` the density of the theta graph on standard frames is `3! = 6`. -/
theorem density_theta (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (joined 1).configurationDensity coordinateForm x standardFrame = 6 := by
  rw [density_eq_integerSum, show integerSum 1 = 48 by decide +kernel,
    show (joined 1).tailSlots.card = 3 by decide +kernel]
  norm_num

/-- Value: with the orientation reversed at one vertex the density is `-6`, as AS requires. -/
theorem density_theta_reversed (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (joined (Equiv.swap 1 2)).configurationDensity coordinateForm x standardFrame = -6 := by
  rw [density_eq_integerSum, show integerSum (Equiv.swap 1 2) = -48 by decide +kernel,
    show (joined (Equiv.swap 1 2)).tailSlots.card = 3 by decide +kernel]
  norm_num

/-- Value: with the cyclic order at one vertex kept, by a rotation, the density is six again. -/
theorem density_theta_rotated (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (joined (finRotate 3)).configurationDensity coordinateForm x standardFrame = 6 := by
  rw [density_eq_integerSum, show integerSum (finRotate 3) = 48 by decide +kernel,
    show (joined (finRotate 3)).tailSlots.card = 3 by decide +kernel]
  norm_num

/-- The list of the half-edges of the theta graph by edges, each origin before its endpoint, as a
rearrangement of the list by vertices. -/
def edgeList : Equiv.Perm (Fin 6) where
  toFun := ![0, 3, 1, 4, 2, 5]
  invFun := ![0, 2, 4, 1, 3, 5]
  left_inv := by decide
  right_inv := by decide

/-- Value: the orientation of the configurations of the theta graph is opposite to the product
orientation: its list of half-edges by edges is an odd rearrangement of that by vertices, so the
density `6` of `(Σ dxᵢ ∧ dyᵢ)³ = -6 dx₁ dx₂ dx₃ dy₁ dy₂ dy₃` is minus its coefficient in the product. -/
theorem sign_edgeList : Equiv.Perm.sign edgeList = -1 ∧
    ∀ j : Fin 3, (joined 1).slotPair
        (finProdFinEquiv.symm (edgeList ⟨2 * j.val, by omega⟩)) =
      finProdFinEquiv.symm (edgeList ⟨2 * j.val + 1, by omega⟩) := by
  decide

/-- Property: the integrand is of top degree on the configurations: listing the frame vectors in
another order, as for another orientation such as the product one, multiplies it by the sign of
the change and by nothing else. -/
theorem edgeWedge_reorder {k : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (D : Diagram (Fin k) Empty)
    (η : Fin k × Fin 3 → (p : X × X) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin k → X) (w : Fin k × Fin 3 → Fin k → EuclideanSpace ℝ (Fin 3))
    (π : Equiv.Perm (Fin k × Fin 3)) :
    D.edgeWedge η x (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * D.edgeWedge η x w :=
  edgeWedge_comp_perm D η x w π

/-- Value: the tails of the theta graph are the slots at the first vertex. -/
theorem tails_theta : (joined 1).tailSlots = {(0, 0), (0, 1), (0, 2)} := by
  decide +kernel

/-- Value: the form of an edge is read at its tail and head, in this order: with the coefficient
`f` on pairs of points the density of the theta graph is `6 f(x₀, x₁)³`, its tails being at the
first vertex. -/
theorem density_theta_smul (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    (joined 1).configurationDensity (fun p => f p • coordinateForm p) x standardFrame =
      6 * f (x 0, x 1) ^ 3 := by
  rw [← density_theta x, mul_comm]
  simp only [configurationDensity, edgeWedge, slotPair_joined, tails_theta]
  rw [mul_left_comm, Finset.mul_sum (a := f (x 0, x 1) ^ 3)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [show f (x 0, x 1) ^ 3 = ∏ _h ∈ ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 2 × Fin 3)),
    f (x 0, x 1) by rw [Finset.prod_const]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h hh => ?_
  have h0 : h.1 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    obtain rfl | rfl | rfl := hh <;> rfl
  have h1 : (joinedSlots 1 h).1 = 1 := by simp [joinedSlots, h0]
  rw [h0, h1]
  rfl

/-- The standard basis of three-space, indexed by its dimension. -/
def standardBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)

/-- Three-space with its standard orientation. -/
def standardOrientation : _root_.Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  _root_.Manifold.Orientation.ofModel (𝓡 3) standardBasis.orientation

theorem configurationChartFrame_flat {m : ℕ} (c x : Fin m → EuclideanSpace ℝ (Fin 3))
    (a : Fin m × Fin 3) : configurationChartFrame c x a = EuclideanSpace.single a.2 1 :=
  DFunLike.congr_fun (_root_.Manifold.tangentCoordChange_modelSpace_eq_id (𝓡 3) _ _ _) _

theorem frame_flat {m : ℕ} (c x : Fin m → EuclideanSpace ℝ (Fin 3)) (v : Fin m) :
    (fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i)) =
      ⇑standardBasis := by
  funext i
  simp [configurationChartFrame_flat, standardBasis, finCongr]

/-- Value: in three-space with the standard orientation the frames are positive. -/
theorem sign_flat {m : ℕ} (c x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    configurationSign standardOrientation c x = 1 :=
  Finset.prod_eq_one fun v _ => by
    rw [frame_flat]
    exact if_pos ⟨standardBasis, rfl, rfl⟩

/-- Value: with the reversed orientation each vertex contributes `-1`. -/
theorem sign_flat_neg {m : ℕ} (c x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    configurationSign (-standardOrientation) c x = (-1) ^ m := by
  rw [configurationSign, Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) fun v _ => ?_]
  · simp
  · rw [frame_flat]
    refine if_neg fun ⟨b, hb, ho⟩ => ?_
    obtain rfl : b = standardBasis := Basis.eq_of_apply_eq fun i => congrFun hb i
    exact Module.Ray.ne_neg_self _ ho

/-- Value: in the one chart of three-space the integrand of the theta graph for `Σ dxᵢ ∧ dyᵢ`
is six times the weight. -/
theorem integrand_flat (ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (c y : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    configurationIntegrand standardOrientation (joined 1) coordinateForm ρ c y =
      6 * (ρ (c 0) (y 0) * ρ (c 1) (y 1)) := by
  rw [configurationIntegrand, weightedIntegrand, sign_flat,
    show configurationChartFrame c _ = standardFrame from
      funext fun a => configurationChartFrame_flat c _ a, density_theta, Fin.prod_univ_two]
  simp
  ring_nf
  simp [chartAt_self_eq]

/-- Value: in three-space with the reversed orientation the integrand of any top form at `m`
points is `(-1)ᵐ` times the weight times the form on the standard frames. -/
theorem weightedIntegrand_flat_neg {m : ℕ}
    (F : (Fin m → EuclideanSpace ℝ (Fin 3)) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (c y : Fin m → EuclideanSpace ℝ (Fin 3)) :
    weightedIntegrand (-standardOrientation) F ρ c y =
      (-1) ^ m * (∏ v, ρ (c v) (y v)) * F y fun a => EuclideanSpace.single a.2 1 := by
  rw [weightedIntegrand, sign_flat_neg,
    show configurationChartFrame c _ = fun a => EuclideanSpace.single a.2 1 from
      funext fun a => configurationChartFrame_flat c _ a]
  simp [chartAt_self_eq, mul_comm, mul_assoc]

/-- The integrand of the form without an integral is the weight times a sign of the first
coordinate. -/
theorem weightedIntegrand_wild (ρ : Manifold.HantzscheWendt → Manifold.HantzscheWendt → ℝ)
    (c : Fin 1 → Manifold.HantzscheWendt) (y : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    weightedIntegrand Manifold.HantzscheWendt.orientation WildForm.form ρ c y =
      ρ (c 0) ((extChartAt (𝓡 3) (c 0)).symm (y 0)) * WildForm.sign (y 0 0) := by
  have hsq : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι] [DecidableEq ι]
      (o : _root_.Orientation ℝ V ι) (v : ι → V),
      Manifold.frameSign o v * Manifold.frameSign o v = 1 := fun o v => by
    simp only [Manifold.frameSign]
    split_ifs <;> norm_num
  simp only [weightedIntegrand, configurationSign, Fin.prod_univ_one, WildForm.form]
  rw [Manifold.HantzscheWendt.extChartAt_symm_apply, WildForm.coefficient_proj]
  linear_combination (ρ (c 0) (Manifold.HantzscheWendt.proj (y 0)) * WildForm.sign (y 0 0)) *
    hsq (Manifold.HantzscheWendt.orientation.toFun (Manifold.HantzscheWendt.proj (y 0)))
      fun i => configurationChartFrame c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
        (0, Fin.cast finrank_euclideanSpace_fin i)

/-- Failure: the form with coefficient measurable on no open set has no integral. -/
theorem not_integral_wild :
    ¬ IsIntegralOverConfigurations Manifold.HantzscheWendt.orientation WildForm.form 0 := by
  intro h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3)
    Manifold.HantzscheWendt
  set Q := Manifold.HantzscheWendt.proj 0
  obtain ⟨c₀, hc₀⟩ := ρ.exists_pos_of_mem (mem_univ Q)
  set c : Fin 1 → Manifold.HantzscheWendt := fun _ => c₀
  have hQ : Q ∈ (extChartAt (𝓡 3) c₀).source := by
    rw [extChartAt_source]
    exact hρ c₀ (subset_tsupport _ hc₀.ne')
  set U := {y ∈ configurationChartDomain c | ρ c₀ (Manifold.HantzscheWendt.proj (y 0)) ≠ 0}
  have hcont : Continuous fun y : Fin 1 → EuclideanSpace ℝ (Fin 3) =>
      ρ c₀ (Manifold.HantzscheWendt.proj (y 0)) :=
    (ρ c₀).contMDiff.continuous.comp
      ((Manifold.HantzscheWendt.contMDiff_proj 0).continuous.comp (continuous_apply 0))
  have hdom : IsOpen (configurationChartDomain c) := by
    rw [show configurationChartDomain c = (fun y : Fin 1 → EuclideanSpace ℝ (Fin 3) => y 0) ⁻¹'
      (extChartAt (𝓡 3) c₀).target from Set.ext fun y =>
        ⟨fun hy => hy.1 0, fun hy => ⟨fun v => by rwa [Subsingleton.elim v 0],
          fun a b _ => Subsingleton.elim a b⟩⟩]
    exact (isOpen_extChartAt_target c₀).preimage (continuous_apply 0)
  have hU : IsOpen U := hdom.inter (isOpen_compl_singleton.preimage hcont)
  have hne : U.Nonempty := ⟨fun _ => extChartAt (𝓡 3) c₀ Q,
    ⟨fun _ => (extChartAt (𝓡 3) c₀).map_source hQ, fun a b _ => Subsingleton.elim a b⟩, by
      rw [Manifold.HantzscheWendt.proj_extChartAt c₀ hQ]
      exact hc₀.ne'⟩
  refine WildForm.not_aestronglyMeasurable hU hne hcont.continuousOn (fun y hy => hy.2) ?_
  refine (((h ρ hρ).1 c).mono_set (sep_subset _ _)).aestronglyMeasurable.congr
    (Filter.Eventually.of_forall fun y => ?_)
  rw [weightedIntegrand_wild (fun a b => ρ a b) c y]
  simp only [c, Manifold.HantzscheWendt.extChartAt_symm_apply]

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ}

/-- Property: the frame consists of the images of the coordinate vectors under the derivative of
the inverse of the chart. -/
theorem frame_eq_mfderiv (c x : Fin m → M) (a : Fin m × Fin 3)
    (hx : x a.1 ∈ (extChartAt (𝓡 3) (c a.1)).source) :
    configurationChartFrame c x a =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (extChartAt (𝓡 3) (c a.1)).symm
        (extChartAt (𝓡 3) (c a.1) (x a.1)) (EuclideanSpace.single a.2 1) := by
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      (extChartAt (𝓡 3) (c a.1)).symm (extChartAt (𝓡 3) (c a.1) (x a.1)) := by
    simpa [mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm ((extChartAt (𝓡 3) (c a.1)).map_source hx)
  rw [hd.mfderiv, configurationChartFrame, tangentCoordChange_def, writtenInExtChartAt,
    (extChartAt (𝓡 3) (c a.1)).left_inv hx]
  simp [chartAt_self_eq, Function.comp_def]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Value: one point moves over the whole image of its chart. -/
theorem domain_single (c : Fin 1 → M) :
    configurationChartDomain c = {y | y 0 ∈ (extChartAt (𝓡 3) (c 0)).target} := by
  ext y
  simp [configurationChartDomain, Fin.forall_fin_one, Function.injective_of_subsingleton]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Value: two points in one chart move over the pairs of distinct points of its image. -/
theorem domain_pair (p : M) :
    configurationChartDomain ![p, p] = {y | y 0 ∈ (extChartAt (𝓡 3) p).target ∧
      y 1 ∈ (extChartAt (𝓡 3) p).target ∧ y 0 ≠ y 1} := by
  ext y
  simp only [configurationChartDomain, Set.mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h0, h1⟩, hi⟩
    exact ⟨h0, h1, fun h => absurd (@hi 0 1 (by simp [h])) (by simp)⟩
  · rintro ⟨h0, h1, hne⟩
    refine ⟨⟨h0, h1⟩, fun i j h => ?_⟩
    have := (extChartAt (𝓡 3) p).symm.injOn h0 h1
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property: the density has degree the number of edges in the form. -/
theorem density_smul (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    D.configurationDensity (fun p => c • η p) x u =
      c ^ D.tailSlots.card * D.configurationDensity η x u := by
  simp only [configurationDensity, edgeWedge, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const]
  rw [← mul_assoc, mul_comm (c ^ _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- A graph with a vertex has a tail. -/
theorem tailSlots_nonempty (D : Diagram (Fin m) Empty) (v : Fin m) : D.tailSlots.Nonempty := by
  have hne : D.slotPair (v, 0) ≠ (v, 0) := by
    intro h
    apply D.pair_ne (Sum.inl (v, 0))
    have h' := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm h
    simpa [slotPair] using h'
  have hp : D.slotPair (D.slotPair (v, 0)) = (v, 0) := by
    simp [slotPair]
  rcases lt_or_gt_of_ne (fun h => hne (toLex.injective h)) with h | h
  · exact ⟨D.slotPair (v, 0), by
      rw [tailSlots, Finset.mem_filter, hp]
      exact ⟨Finset.mem_univ _, h⟩⟩
  · exact ⟨(v, 0), by
      rw [tailSlots, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h⟩⟩

variable [T2Space M] [CompactSpace M] (o : _root_.Manifold.Orientation (𝓡 3) M)

/-- Property: there is at most one integral, whatever point at infinity and framing make the form
a propagator. -/
theorem integral_unique {D : Diagram (Fin m) Empty}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {r r' : ℝ}
    (h : D.IsConfigurationIntegral o η r) (h' : D.IsConfigurationIntegral o η r') : r = r' := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  rw [← (h.2.2 ρ hρ).2, ← (h'.2.2 ρ hρ).2]

/-- Value: over the configurations of no points every form integrates to one. -/
theorem integral_empty (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    IsIntegralOverConfigurations o ((Diagram.nil (Fin 0) Empty).configurationDensity η) 1 := by
  intro ρ _
  have hd : ∀ c : Fin 0 → M, configurationChartDomain c = Set.univ := fun c =>
    Set.eq_univ_of_forall fun y => ⟨fun v => v.elim0, fun v => v.elim0⟩
  have hi : ∀ c y, weightedIntegrand o ((Diagram.nil (Fin 0) Empty).configurationDensity η)
      (fun a b => ρ a b) c y = 1 := by
    intro c y
    simp [weightedIntegrand, configurationSign, configurationDensity,
      edgeWedge, tailSlots]
  refine ⟨fun c => ?_, ?_⟩
  · rw [hd c]
    exact (integrable_const (1 : ℝ)).integrableOn.congr_fun (fun y _ => (hi c y).symm)
      MeasurableSet.univ
  · rw [finsum_eq_single _ Fin.elim0 fun c hc => (hc (Subsingleton.elim _ _)).elim, hd]
    simp [hi, measureReal_def, volume_pi]

/-- The graph without vertices has no loop. -/
theorem isLoopFree_nil : (Diagram.nil (Fin 0) Empty).IsLoopFree := by
  rintro (⟨v, _⟩ | e) <;> [exact v.elim0; exact e.elim]

/-- Value: for every propagator the integral of the empty graph is one. -/
theorem integral_empty_propagator
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {e : EuclideanSpace ℝ (Fin 3) → M} {s : ℝ}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hη : _root_.Manifold.IsPropagator o e s τ η) :
    (Diagram.nil (Fin 0) Empty).IsConfigurationIntegral o η 1 :=
  ⟨⟨e, s, τ, hη⟩, isLoopFree_nil, integral_empty o η⟩

/-- Property: a density that vanishes at every configuration integrates to zero. -/
theorem integral_of_forall_eq_zero
    {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hF : ∀ x u, F x u = 0) : IsIntegralOverConfigurations o F 0 :=
  isIntegralOverConfigurations_of_eq_zero o hF

/-- Value: over a graph with a vertex the zero form integrates to zero. -/
theorem integral_zero (D : Diagram (Fin m) Empty) (v : Fin m) :
    IsIntegralOverConfigurations o (D.configurationDensity
      (fun _ => (0 : TangentSpace ((𝓡 3).prod (𝓡 3)) _ [⋀^Fin 2]→L[ℝ] ℝ) :
        (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)) 0 := by
  refine integral_of_forall_eq_zero o fun x u => ?_
  obtain ⟨h, hh⟩ := tailSlots_nonempty D v
  simp only [configurationDensity, edgeWedge]
  rw [Finset.sum_eq_zero fun σ _ => ?_]
  · simp
  · rw [Finset.prod_eq_zero hh rfl]
    simp

/-- Non-example: the zero form on a manifold with a second point is no propagator, as its boundary
value where a point tends to infinity would be zero, so it has no integral. -/
theorem not_integral_zero [Nontrivial M] (D : Diagram (Fin m) Empty) (r : ℝ) :
    ¬ D.IsConfigurationIntegral o
      (fun _ => (0 : TangentSpace ((𝓡 3).prod (𝓡 3)) _ [⋀^Fin 2]→L[ℝ] ℝ) :
        (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) r := by
  rintro ⟨⟨e, s, τ, hst, -, -, -, hx, -, -⟩, -, -⟩
  obtain ⟨⟨hloc, -, -⟩, hs, -⟩ := hst
  obtain ⟨p, hp⟩ := exists_ne (e 0)
  obtain ⟨F, hF, hFη, hFb⟩ := (hx p).2
  let α : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set z : EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡 3) p p
  have hz : (extChartAt (𝓡 3) p).symm z = p :=
    (extChartAt (𝓡 3) p).left_inv (mem_extChartAt_source p)
  set dom : Set (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < s ∧ q.2.2 ∈ (extChartAt (𝓡 3) p).target ∧
      (extChartAt (𝓡 3) p).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) p).symm q.2.2 ≠ e (q.1 • q.2.1)}
  have h0mem : (0, α, z) ∈ dom :=
    ⟨le_rfl, by simp [α], by simpa using hs, mem_extChartAt_target p, by rwa [hz],
      by rw [hz]; simpa using hp⟩
  have hcs : ContinuousAt e 0 :=
    (hloc.contMDiffOn.continuousOn.continuousAt (Metric.ball_mem_nhds 0 one_pos))
  have hline : Filter.Tendsto (fun t : ℝ => t • α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (Continuous.tendsto' (continuous_id.smul continuous_const) 0 0 (zero_smul ℝ α)).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t ∧ (t, α, z) ∈ dom := by
    filter_upwards [self_mem_nhdsWithin, hline.eventually (Metric.ball_mem_nhds 0 hs),
      (hcs.tendsto.comp hline).eventually (isOpen_compl_singleton.mem_nhds
        (show e 0 ∈ ({p}ᶜ : Set M) from fun h => hp h.symm))] with t ht htr hte
    exact ⟨ht, le_of_lt ht, by simp [α], by simpa using htr, mem_extChartAt_target p,
      by rwa [hz], by rw [hz]; exact fun h => hte h.symm⟩
  let a : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (0, EuclideanSpace.single 1 1, 0)
  let b : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (0, EuclideanSpace.single 2 1, 0)
  have hc : Filter.Tendsto (fun t : ℝ => F (t, α, z) ![a, b]) (nhdsWithin 0 (Ioi 0))
      (nhds (F (0, α, z) ![a, b])) := by
    refine ((ContinuousAlternatingMap.apply ℝ _ ℝ ![a, b]).continuous.tendsto _).comp
      ((hF.continuousOn.continuousWithinAt h0mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ht => ht.2⟩))
    exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : F (0, α, z) ![a, b] = 0 := by
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with t ht
    rw [hFη _ ht.2 (fun _ => ht.1)]
    rfl
  rw [hFb 0 _ h0mem rfl a b rfl rfl,
    show fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => -q.2.1)
        (0, α, z) = -((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) from
      ((-((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))))
        : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))).fderiv] at h0
  replace h0 : _root_.Manifold.solidAngleForm (-α)
      ![-EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1] = 0 := h0
  rw [_root_.Manifold.SolidAngleSanity.apply_neg, _root_.Manifold.SolidAngleSanity.apply_standard,
    neg_eq_zero] at h0
  exact inv_ne_zero (by positivity) h0

/-- Non-example: a graph with a loop has no integral, whatever the form. -/
theorem not_integral_loop (D : Diagram (Fin m) Empty) (h : HalfEdge (Fin m) Empty)
    (hD : vertexOf (D.pair h) = vertexOf h)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) :
    ¬ D.IsConfigurationIntegral o η r :=
  fun hr => hr.2.1 h hD

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- A finite set of inequalities between the points cuts out an open set of coordinates. -/
theorem isOpen_configurationChartDomain (c : Fin m → M) : IsOpen (configurationChartDomain c) := by
  have ht : IsOpen {y : Fin m → EuclideanSpace ℝ (Fin 3) |
      ∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      (isOpen_extChartAt_target (I := 𝓡 3) (c v)).preimage (continuous_apply v)
  have hne : ∀ a : Fin m → Fin m → Prop, IsOpen {x : Fin m → M | ∀ v w, a v w → x v ≠ x w} :=
    fun a => by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w =>
        isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply v) (continuous_apply w)
  have hc : ContinuousOn (fun y v => (extChartAt (𝓡 3) (c v)).symm (y v))
      {y : Fin m → EuclideanSpace ℝ (Fin 3) | ∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target} :=
    continuousOn_pi.2 fun v => (continuousOn_extChartAt_symm (c v)).comp
      (continuous_apply v).continuousOn fun y hy => hy v
  convert hc.isOpen_inter_preimage ht (hne fun v w => v ≠ w) using 1
  ext y
  simp only [configurationChartDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_right fun _ =>
    ⟨fun h v w hvw e => hvw (h e), fun h v w e => by_contra fun hvw => h v w hvw e⟩

/-- Property: for the reversed orientation the integral over the configurations of `m` points
is multiplied by `(-1)ᵐ`, as each point contributes one factor of odd dimension. -/
theorem integral_neg_orientation {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {r : ℝ} (h : IsIntegralOverConfigurations o F r) :
    IsIntegralOverConfigurations (-o) F ((-1) ^ m * r) := by
  intro ρ hρ
  have key : ∀ c : Fin m → M,
      Set.EqOn (fun y => (-1) ^ m * weightedIntegrand o F (fun a b => ρ a b) c y)
        (weightedIntegrand (-o) F (fun a b => ρ a b) c) (configurationChartDomain c) := by
    intro c y hy
    have hs : configurationSign (-o) c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
        (-1) ^ m * configurationSign o c fun v => (extChartAt (𝓡 3) (c v)).symm (y v) := by
      rw [configurationSign, configurationSign, ← Fin.prod_const m (-1 : ℝ),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show (fun i => configurationChartFrame c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
          (v, Fin.cast finrank_euclideanSpace_fin i)) = fun i => tangentCoordChange (𝓡 3) (c v)
            ((extChartAt (𝓡 3) (c v)).symm (y v)) ((extChartAt (𝓡 3) (c v)).symm (y v))
            (standardBasis i) from
          funext fun i => by simp [configurationChartFrame, standardBasis, finCongr],
        _root_.Manifold.frameSign_neg_tangentCoordChange (𝓡 3) o standardBasis
          ((extChartAt (𝓡 3) (c v)).map_target (hy.1 v)), neg_one_mul]
    simp only [weightedIntegrand, hs]
    ring
  obtain ⟨h1, h2⟩ := h ρ hρ
  have hm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) :=
    fun c => (isOpen_configurationChartDomain c).measurableSet
  refine ⟨fun c => IntegrableOn.congr_fun ((h1 c).const_mul ((-1) ^ m)) (key c) (hm c), ?_⟩
  rw [← h2, mul_finsum _ _]
  exact finsum_congr fun c => by
    rw [← setIntegral_congr_fun (hm c) (key c), integral_const_mul]

/-- Property: renaming the points does not change the integral. -/
theorem integral_comp_perm {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (π : Equiv.Perm (Fin m)) {r : ℝ} (h : IsIntegralOverConfigurations o F r) :
    IsIntegralOverConfigurations o (fun x u => F (x ∘ π) fun a => u (π a.1, a.2)) r := by
  intro ρ hρ
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => EuclideanSpace ℝ (Fin 3)) π.symm
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => EuclideanSpace ℝ (Fin 3)) π.symm
  have hy : ∀ y, e y = y ∘ π := fun y => funext fun v => by
    simpa [e] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m =>
      EuclideanSpace ℝ (Fin 3)) π.symm y (π v)
  have hd : ∀ c : Fin m → M,
      configurationChartDomain c = e ⁻¹' configurationChartDomain (c ∘ π) := fun c => by
    ext y
    simp only [Set.mem_preimage, hy, configurationChartDomain, Set.mem_ofPred_eq,
      Function.comp_apply]
    exact and_congr π.forall_congr_right.symm
      (Equiv.injective_comp π fun v => (extChartAt (𝓡 3) (c v)).symm (y v)).symm
  have hi : ∀ (c : Fin m → M) y, weightedIntegrand o
      (fun x u => F (x ∘ π) fun a => u (π a.1, a.2)) (fun a b => ρ a b) c y =
      weightedIntegrand o F (fun a b => ρ a b) (c ∘ π) (e y) := fun c y => by
    rw [hy]
    simp only [weightedIntegrand, configurationSign]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (Equiv.prod_comp π _).symm
      (Equiv.prod_comp π _).symm) rfl
  obtain ⟨h1, h2⟩ := h ρ hρ
  refine ⟨fun c => ?_, ?_⟩
  · rw [funext (hi c), hd c]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 (h1 (c ∘ π))
  · rw [← h2]
    refine Eq.trans ?_ (finsum_comp_equiv (Equiv.arrowCongr π.symm (Equiv.refl M)))
    refine finsum_congr fun c => ?_
    rw [funext (hi c), hd c]
    exact he.setIntegral_preimage_emb e.measurableEmbedding _ _

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- In a graph without loops the two half-edges of an edge are at different vertices. -/
theorem slotPair_fst_ne {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) (h : Fin m × Fin 3) :
    (D.slotPair h).1 ≠ h.1 := by
  have h' := hD (Sum.inl h)
  rcases e : D.pair (Sum.inl h) with q | q
  · simpa [slotPair, e, vertexOf] using h'
  · exact q.elim

/-- Property: two propagators that agree at the pairs of distinct points have the same integrals:
the values on the diagonal are not read. -/
theorem integral_congr_off_diagonal (D : Diagram (Fin m) Empty)
    {η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ p : M × M, p.1 ≠ p.2 → η p = η' p)
    (hη' : ∃ e s τ, _root_.Manifold.IsPropagator o e s τ η') {r : ℝ}
    (h : D.IsConfigurationIntegral o η r) : D.IsConfigurationIntegral o η' r := by
  obtain ⟨-, hloop, h⟩ := h
  refine ⟨hη', hloop, ?_⟩
  intro ρ hρ
  have hD := slotPair_fst_ne hloop
  have key : ∀ c : Fin m → M, Set.EqOn
      (weightedIntegrand o (D.configurationDensity η) (fun a b => ρ a b) c)
      (weightedIntegrand o (D.configurationDensity η') (fun a b => ρ a b) c)
      (configurationChartDomain c) := fun c y hy => by
    simp only [weightedIntegrand, configurationDensity, edgeWedge]
    congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hη _ fun e => hD t (hy.2 e).symm]
  obtain ⟨h1, h2⟩ := h ρ hρ
  have hm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) :=
    fun c => (isOpen_configurationChartDomain c).measurableSet
  refine ⟨fun c => (h1 c).congr_fun (key c) (hm c), ?_⟩
  rw [← h2]
  exact finsum_congr fun c => (setIntegral_congr_fun (hm c) (key c)).symm

/-- Property: for every propagator each graph without loops has exactly one integral, so the
absolute convergence that is asked for holds. -/
theorem existsUnique_integral {e : EuclideanSpace ℝ (Fin 3) → M} {s : ℝ}
    {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : _root_.Manifold.IsPropagator o e s τ η) (D : Diagram (Fin m) Empty)
    (hD : D.IsLoopFree) : ∃! r, D.IsConfigurationIntegral o η r := by
  obtain ⟨r, hr, hu⟩ :=
    PropagatorSeries.existsUnique_isIntegralOverConfigurations o hη (D := D) hD
  exact ⟨r, ⟨⟨e, s, τ, hη⟩, hD, hr⟩, fun r' h => hu r' h.2.2⟩

/-- Property: orientation-preserving diffeomorphisms keep the integral. -/
theorem integral_formImage {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {o' : _root_.Manifold.Orientation (𝓡 3) N} (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : o.Preserves o' Φ) {D : Diagram (Fin m) Empty}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
    (h : D.IsConfigurationIntegral o η r) :
    D.IsConfigurationIntegral o' (_root_.Manifold.formImage Φ η) r :=
  _root_.Manifold.isConfigurationIntegral_formImage Φ hΦ h

end Manifold

/-! ### The orientations of the theta graph -/

theorem isLoopFree_joined (π : Equiv.Perm (Fin 3)) : (joined π).IsLoopFree := by
  rintro (⟨v, i⟩ | e)
  · fin_cases v <;> simp [joined, joinedSlots, vertexOf]
  · exact e.elim

section Theta

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : _root_.Manifold.Orientation (𝓡 3) M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

theorem tailSlots_joined : ∀ π : Equiv.Perm (Fin 3),
    (joined π).tailSlots = Finset.univ.image (fun i => ((0 : Fin 2), i)) := by
  decide +kernel

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Reordering the slots at one vertex of a theta graph multiplies its density by the sign. -/
theorem density_joined (π : Equiv.Perm (Fin 3)) (x : Fin 2 → M)
    (u : Fin 2 × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (joined π).configurationDensity η x u =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (joined 1).configurationDensity η x u := by
  let g : Equiv.Perm (Fin 2 × Fin 3) := Equiv.prodCongrRight fun v => if v = 0 then 1 else π
  have hg : Equiv.Perm.sign g = Equiv.Perm.sign π := by
    have h : ∀ π : Equiv.Perm (Fin 3), Equiv.Perm.sign
        (Equiv.prodCongrRight fun v : Fin 2 => if v = 0 then (1 : Equiv.Perm (Fin 3)) else π) =
          Equiv.Perm.sign π := by decide +kernel
    exact h π
  simp only [configurationDensity, edgeWedge, tailSlots_joined, slotPair_joined]
  rw [mul_left_comm _ (_⁻¹)]
  congr 1
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight g⁻¹)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hg, Units.val_mul,
    Int.cast_mul]
  rw [mul_comm ((Equiv.Perm.sign σ : ℤ) : ℝ), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
  have h0 : g.symm ((0 : Fin 2), i) = (0, i) := by
    rw [Equiv.symm_apply_eq]; simp [g]
  have h1 : g.symm ((1 : Fin 2), π i) = (1, i) := by
    rw [Equiv.symm_apply_eq]; simp [g]
  simp [joinedSlots, h0, h1]
  rfl

/-- Reordering the slots at one vertex of a theta graph multiplies its integral by the sign. -/
theorem integral_joined (π : Equiv.Perm (Fin 3)) {r : ℝ}
    (h : (joined 1).IsConfigurationIntegral o η r) :
    (joined π).IsConfigurationIntegral o η (((Equiv.Perm.sign π : ℤ) : ℝ) * r) := by
  obtain ⟨hη, -, h⟩ := h
  refine ⟨hη, isLoopFree_joined π, ?_⟩
  intro ρ hρ
  have e : ∀ c, weightedIntegrand o ((joined π).configurationDensity η) (fun a b => ρ a b) c =
      fun y => ((Equiv.Perm.sign π : ℤ) : ℝ) *
        weightedIntegrand o ((joined 1).configurationDensity η) (fun a b => ρ a b) c y := by
    intro c
    funext y
    unfold weightedIntegrand
    rw [density_joined]
    ring
  refine ⟨fun c => ?_, ?_⟩
  · rw [e c]
    exact ((h ρ hρ).1 c).const_mul _
  · rw [← (h ρ hρ).2, mul_finsum]
    exact finsum_congr fun c => by rw [e c, integral_const_mul]

/-- Property: exchanging the two vertices of a theta graph, which reverses its three edges,
keeps the integral. -/
theorem integral_joined_exchange (π : Equiv.Perm (Fin 3)) {r : ℝ}
    (h : (joined π).IsConfigurationIntegral o η r) :
    (joined π⁻¹).IsConfigurationIntegral o η r := by
  obtain ⟨hη, -, h⟩ := h
  refine ⟨hη, isLoopFree_joined _, ?_⟩
  rw [show (joined π⁻¹).configurationDensity η = (joined π).configurationDensity η from
    funext fun x => funext fun u => by
      rw [density_joined π⁻¹, density_joined π, Equiv.Perm.sign_inv]]
  exact h

end Theta

/-! ### One point on the flat torus -/

/-- The volume form `dx₁ ∧ dx₂ ∧ dx₃` of three-space. -/
def volumeForm : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 3) ℝ).compContinuousLinearMap
      fun i => EuclideanSpace.proj i)

theorem volumeForm_standard : volumeForm (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 := by
  rw [volumeForm, ContinuousMultilinearMap.alternatization_apply_apply,
    Finset.sum_eq_single 1 ?_ (by simp)]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi)), smul_zero]

/-- Value: on the flat torus with its standard orientation the volume form has the integral one
over the configurations of one point, with the reversed orientation minus one. -/
theorem integral_torus :
    IsIntegralOverConfigurations (_root_.Manifold.FlatTorus.orientation 3)
        (fun (_ : Fin 1 → _root_.Manifold.FlatTorus 3) u => volumeForm fun i => u (0, i)) 1 ∧
      IsIntegralOverConfigurations (-_root_.Manifold.FlatTorus.orientation 3)
        (fun (_ : Fin 1 → _root_.Manifold.FlatTorus 3) u => volumeForm fun i => u (0, i)) (-1) := by
  have h : IsIntegralOverConfigurations (_root_.Manifold.FlatTorus.orientation 3)
      (fun (_ : Fin 1 → _root_.Manifold.FlatTorus 3) u => volumeForm fun i => u (0, i)) 1 := by
    refine (isIntegralOverConfigurations_flatTorus_iff (α := fun _ => volumeForm)
      continuous_const (fun _ => rfl) 1).2 ?_
    refine Eq.symm ((setIntegral_congr_fun (_root_.Manifold.measurableSet_unitCube 3)
      (g := fun _ => (1 : ℝ)) fun z _ => volumeForm_standard).trans ?_)
    rw [setIntegral_const, measureReal_def, _root_.Manifold.volume_unitCube]
    simp
  exact ⟨h, by simpa using integral_neg_orientation _ h⟩

/-! ### Two points on the flat torus -/

/-- The form `Σ dxᵢ ∧ dyᵢ` on the pairs of points of the flat torus. -/
def torusForm (p : _root_.Manifold.FlatTorus 3 × _root_.Manifold.FlatTorus 3) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  coordinateForm 0

/-- Value: over the pairs of distinct points of the flat torus the theta graph has, for the form
`Σ dxᵢ ∧ dyᵢ`, the integral six, and minus six with the orientation reversed at one vertex. -/
theorem integral_torus_theta :
    IsIntegralOverConfigurations (_root_.Manifold.FlatTorus.orientation 3)
        ((joined 1).configurationDensity torusForm) 6 ∧
      IsIntegralOverConfigurations (_root_.Manifold.FlatTorus.orientation 3)
        ((joined (Equiv.swap 1 2)).configurationDensity torusForm) (-6) :=
  ⟨FurtherNotions.isIntegralOverConfigurations_flatTorus_const fun _ _ => density_theta 0,
    FurtherNotions.isIntegralOverConfigurations_flatTorus_const fun _ _ => density_theta_reversed 0⟩

/-! ### The three-sphere -/

section Sphere

open _root_.Manifold.PropagatorSanity (sphereForm displacement pullSolid S)
attribute [local instance] _root_.Manifold.PropagatorWitnesses.chartedSpace
  _root_.Manifold.PropagatorWitnesses.isManifold

/-- Three-space. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Value: for Gauss's propagator of the three-sphere the density of every graph with a vertex
vanishes: translations of all the points together are in its kernel. -/
theorem density_sphereForm_eq_zero {m : ℕ} (D : Diagram (Fin m) Empty) (t₀ : Fin m) (x : Fin m → S)
    (u : Fin m × Fin 3 → E₃) : D.configurationDensity sphereForm x u = 0 :=
  density_sphereForm D t₀ x u

/-- Value: on the three-sphere the integral for Gauss's propagator of every graph with a vertex
and without loops is zero. -/
theorem integral_sphere {m : ℕ} (D : Diagram (Fin m) Empty) (hD : D.IsLoopFree) (t₀ : Fin m) :
    D.IsConfigurationIntegral _root_.Manifold.PropagatorWitnesses.orientation sphereForm 0 :=
  isConfigurationIntegral_sphereForm D hD t₀

/-- Example: on the three-sphere, a closed manifold, Gauss's form being a propagator, the empty
graph has the integral one and the theta graph the integral zero. -/
theorem integrals_sphere :
    (Diagram.nil (Fin 0) Empty).IsConfigurationIntegral
        _root_.Manifold.PropagatorWitnesses.orientation sphereForm 1 ∧
      (joined 1).IsConfigurationIntegral
        _root_.Manifold.PropagatorWitnesses.orientation sphereForm 0 :=
  ⟨integral_empty_propagator _ _root_.Manifold.PropagatorSanity.isPropagator_sphereForm,
    integral_sphere _ (isLoopFree_joined 1) 0⟩

/-- Non-example: no other number is the integral of either graph. -/
theorem not_integrals_sphere {r : ℝ} :
    (r ≠ 1 → ¬ (Diagram.nil (Fin 0) Empty).IsConfigurationIntegral
        _root_.Manifold.PropagatorWitnesses.orientation sphereForm r) ∧
      (r ≠ 0 → ¬ (joined 1).IsConfigurationIntegral
        _root_.Manifold.PropagatorWitnesses.orientation sphereForm r) :=
  ⟨fun hr h => hr (integral_unique _ h integrals_sphere.1),
    fun hr h => hr (integral_unique _ h integrals_sphere.2)⟩

/-- Non-example: on the three-sphere the zero form, though it integrates to zero over the
configurations, has no configuration space integral. -/
theorem not_integral_sphere_zero (r : ℝ) :
    ¬ (joined 1).IsConfigurationIntegral (_root_.Manifold.sphereOrientation 3)
      (fun _ => (0 : TangentSpace ((𝓡 3).prod (𝓡 3)) _ [⋀^Fin 2]→L[ℝ] ℝ) :
        (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
          TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) r :=
  have : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩, fun h => by
      have := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4)) 0) h
      norm_num at this⟩⟩
  not_integral_zero _ _ r

/-- The partners of the dumbbell: a loop at each of two vertices and an edge joining them. -/
def dumbbellSlots : Fin 2 × Fin 3 → Fin 2 × Fin 3 :=
  fun h => if h.2 = 2 then (Equiv.swap 0 1 h.1, 2) else (h.1, Equiv.swap 0 1 h.2)

theorem dumbbellSlots_dumbbellSlots (h : Fin 2 × Fin 3) :
    dumbbellSlots (dumbbellSlots h) = h := by
  obtain ⟨v, i⟩ := h
  fin_cases v <;> fin_cases i <;> rfl

/-- The dumbbell: two loops joined by an edge. -/
def dumbbell : Diagram (Fin 2) Empty where
  pair := Equiv.sumCongr ⟨dumbbellSlots, dumbbellSlots, dumbbellSlots_dumbbellSlots,
    dumbbellSlots_dumbbellSlots⟩ (Equiv.refl Empty)
  pair_pair x := by
    rcases x with h | e
    · simp [dumbbellSlots_dumbbellSlots]
    · exact e.elim
  pair_ne x := by
    rcases x with ⟨v, i⟩ | e
    · fin_cases v <;> fin_cases i <;> simp [dumbbellSlots]
    · exact e.elim

/-- Non-example: the dumbbell has no integral for Gauss's propagator, although the value of that
form on the diagonal would make its density zero. -/
theorem not_integral_sphere_loop (r : ℝ) :
    ¬ dumbbell.IsConfigurationIntegral _root_.Manifold.PropagatorWitnesses.orientation
      sphereForm r :=
  not_integral_loop _ dumbbell (Sum.inl (0, 0)) rfl _ r

end Sphere

end Jacobi.ConfigurationIntegralSanity

end
