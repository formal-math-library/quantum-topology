/-
The determinant section of the Maslov index along a disc, split into the incidence of the disc
with itself and the field over its points.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.IND.Glued
import Canon.Lemmas.HeegaardFloer.ClassMaslov
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.TrivializationFamily

/-!
# Splitting the determinant section

Along a disc `u` in the symmetric product of a surface and for a chart `φ` of the surface around
the points of `u z`, a vector field `V` gives two local functions: `H`, the product of the
components of `V` at the points, and `R`, the product of the differences of the coordinates over
the ordered pairs of different places times `H`, which is the leading term of the incidence of
`u` with its push along `V`.  Both are sections of line bundles over the disc.  In a
trivialisation `Ψ` the squared determinant of the vectors of `V` at the points is, up to sign and
a function without zeros, the product of the two, by the formula for the Jacobian of a change of
coordinates of the symmetric product.  So its winding is the sum of the two windings.

## Main results

* `FloerAnalysis.IND.isCocycle_pointsProd`: the transition of the product over the points along
  a map; that over the pairs is `FloerAnalysis.IND.isCocycle_pairSlope`.
* `FloerAnalysis.IND.exists_glued_incidence`, `FloerAnalysis.IND.exists_glued_field`: the two
  glued functions.
* `FloerAnalysis.IND.det_quotientDeriv_sq`: the squared Jacobian of the quotient map in charts.
* `FloerAnalysis.IND.hasWinding_det_field`: the winding splits.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric Index SymmetricProductSpace HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.TrivializationFamily TransverseField
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The charts of the maximal atlas of a surface. -/
abbrev Chart (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] : Type _ :=
  ↥(IsManifold.maximalAtlas 𝓘(ℂ) ω S)

/-- The parameters at which all the points of a tuple lie in the domain of the chart. -/
def pointsIn (f : E → SymmetricProductSpace S d) (φ : Chart S) : Set E :=
  {z | ∀ x ∈ points (f z), x ∈ φ.1.source}

omit [RiemannSurface S] [Nonempty S] in
/-- Along a continuous map these sets are relatively open. -/
theorem pointsIn_mem_nhdsWithin {f : E → SymmetricProductSpace S d} {K : Set E}
    (hf : ContinuousOn f K) (φ : Chart S) {a : E} (ha : a ∈ K) (h : a ∈ pointsIn f φ) :
    pointsIn f φ ∈ 𝓝[K] a :=
  (hf a ha).preimage_mem_nhdsWithin ((isOpen_setOf_forall_mem φ.1.open_source).mem_nhds h)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A function of the unordered tuple that is continuous on the tuples of a common domain of two
charts is continuous along the map there. -/
theorem continuousWithinAt_comp_points {f : E → SymmetricProductSpace S d} {K : Set E}
    (hf : ContinuousOn f K) {F : SymmetricProductSpace S d → ℂ} {U : Set S} (hU : IsOpen U)
    (hF : ContinuousOn F {A | ∀ x ∈ points A, x ∈ U}) {a : E} (ha : a ∈ K)
    (h : ∀ x ∈ points (f a), x ∈ U) : ContinuousWithinAt (fun z => F (f z)) K a :=
  (hF.continuousAt ((isOpen_setOf_forall_mem hU).mem_nhds h)).comp_continuousWithinAt (hf a ha)

omit [RiemannSurface S] [Nonempty S] in
/-- The derivative of the change of charts, multiplied over the points, is continuous. -/
theorem continuousOn_pointsProd_chartSlope {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (pointsProd (d := d) fun p => chartSlope φ ψ p p)
      {A | ∀ x ∈ points A, x ∈ φ.source ∩ ψ.source} :=
  continuousOn_pointsProd (φ.open_source.inter ψ.open_source)
    ((continuousOn_chartSlope hφ hψ).comp (f := fun p : S => (p, p))
      (continuous_id.prodMk continuous_id).continuousOn fun _ ha => ⟨ha, ha⟩)

/-- The transitions of the products over the points of a map form a cocycle. -/
theorem isCocycle_pointsProd {f : E → SymmetricProductSpace S d} {K : Set E}
    (hf : ContinuousOn f K) :
    IsCocycle K (fun φ : Chart S => pointsIn f φ)
      (fun φ ψ z => pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (f z)) where
  mem_nhdsWithin φ _ ha h := pointsIn_mem_nhdsWithin hf φ ha h
  exists_mem a _ := by
    obtain ⟨φ, hφ, h1⟩ := exists_mem_maximalAtlas_forall_mem_source (f a)
    exact ⟨⟨φ, hφ⟩, h1⟩
  continuousWithinAt φ ψ a ha hi hj :=
    continuousWithinAt_comp_points hf (φ.1.open_source.inter ψ.1.open_source)
      (continuousOn_pointsProd_chartSlope φ.2 ψ.2) ha fun x hx => ⟨hi x hx, hj x hx⟩
  ne_zero φ ψ a _ hi hj := by
    simp only [pointsProd, ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map, not_exists, not_and]
    exact fun x hx => chartSlope_ne_zero φ.2 ψ.2 (hi x hx) (hj x hx) (hi x hx) (hj x hx)
  mul_eq φ ψ χ a _ hi hj hk := by
    obtain ⟨p, hp⟩ := mk_surjective (f a)
    simp only [← hp, pointsProd_mk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm : p i ∈ points (f a) := hp ▸ mem_points_mk.2 ⟨i, rfl⟩
    exact (chartSlope_trans φ.2 ψ.2 χ.2 (hi _ hm) (hj _ hm) (hk _ hm) (hi _ hm) (hj _ hm)).symm

/-! ### The two local functions of a field -/

/-- The product of the components in `φ` of the field at the points of the tuple. -/
def fieldProd (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d) : ℂ :=
  pointsProd (component V φ) A

/-- The leading term of the incidence of the tuple with its push along the field, in `φ`. -/
def selfIncidence (V : S → ℂ) (φ : OpenPartialHomeomorph S ℂ)
    (A : SymmetricProductSpace S d) : ℂ :=
  discr φ A * fieldProd V φ A

omit [Nonempty S] in
/-- The product of the components changes with the derivatives. -/
theorem fieldProd_change (V : S → ℂ) (φ ψ : Chart S) {A : SymmetricProductSpace S d}
    (hi : ∀ x ∈ points A, x ∈ φ.1.source) (hj : ∀ x ∈ points A, x ∈ ψ.1.source) :
    fieldProd V ψ.1 A = pointsProd (fun p => chartSlope φ.1 ψ.1 p p) A * fieldProd V φ.1 A := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  simp only [fieldProd, pointsProd_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := mem_points_mk.2 ⟨i, (rfl : p i = p i)⟩
  rw [chartSlope_self]
  exact component_change φ.2 ψ.2 V (hi _ hm) (hj _ hm)

omit [Nonempty S] in
/-- The self-incidence changes with the products of slopes over all pairs. -/
theorem selfIncidence_change (V : S → ℂ) (φ ψ : Chart S) {A : SymmetricProductSpace S d}
    (hi : ∀ x ∈ points A, x ∈ φ.1.source) (hj : ∀ x ∈ points A, x ∈ ψ.1.source) :
    selfIncidence V ψ.1 A =
      pairProd (chartSlope φ.1 ψ.1) A A * selfIncidence V φ.1 A := by
  rw [selfIncidence, selfIncidence, discr_change hi, fieldProd_change V φ ψ hi hj, pairProd_self]
  ring

omit [RiemannSurface S] [Nonempty S] in
/-- The product of the components is continuous on the tuples of the domain of the chart. -/
theorem continuousOn_fieldProd {V : S → ℂ} (hV : IsContinuousField V) (φ : Chart S) :
    ContinuousOn (fieldProd (d := d) V φ.1) {A | ∀ x ∈ points A, x ∈ φ.1.source} :=
  continuousOn_pointsProd φ.1.open_source (hV φ.1 φ.2)

omit [RiemannSurface S] [Nonempty S] in
/-- The self-incidence is continuous on the tuples of the domain of the chart. -/
theorem continuousOn_selfIncidence {V : S → ℂ} (hV : IsContinuousField V) (φ : Chart S) :
    ContinuousOn (selfIncidence (d := d) V φ.1) {A | ∀ x ∈ points A, x ∈ φ.1.source} :=
  (continuousOn_offDiagProd φ.1.open_source
    ((φ.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2).sub
      (φ.1.continuousOn.comp continuous_fst.continuousOn fun _ ha => ha.1))).mul
    (continuousOn_fieldProd hV φ)

section Glue

variable [NormedSpace ℝ E] {f : E → SymmetricProductSpace S d} {K : Set E}

/-- The glued product of the components of a field over the points of a map. -/
theorem exists_glued_field (hK : IsCompact K) (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K)
    (hf : ContinuousOn f K) {V : S → ℂ} (hV : IsContinuousField V) :
    ∃ (F : E → ℂ) (s : Chart S → E → ℂ), ContinuousOn F K ∧
      (∀ φ, ∀ a ∈ K, a ∈ pointsIn f φ → ContinuousWithinAt (s φ) K a ∧ s φ a ≠ 0) ∧
      (∀ φ ψ, ∀ a ∈ K, a ∈ pointsIn f φ → a ∈ pointsIn f ψ →
        s φ a = s ψ a * pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (f a)) ∧
      ∀ φ, ∀ a ∈ K, a ∈ pointsIn f φ → F a = s φ a * fieldProd V φ.1 (f a) := by
  classical
  have hg := isCocycle_pointsProd (d := d) hf
  obtain ⟨s, hs, hsg⟩ := hg.exists_trivialisation hK hray
  have : Nonempty (Chart S) :=
    ⟨⟨_, IsManifold.chart_mem_maximalAtlas (Classical.arbitrary S)⟩⟩
  choose! i₀ hi₀ using hg.exists_mem
  have heq : ∀ φ, ∀ a ∈ K, a ∈ pointsIn f φ →
      s (i₀ a) a * fieldProd V (i₀ a).1 (f a) = s φ a * fieldProd V φ.1 (f a) :=
    fun φ a ha hφ => by
      rw [fieldProd_change V φ (i₀ a) hφ (hi₀ a ha), hsg φ (i₀ a) a ha hφ (hi₀ a ha), mul_assoc]
  refine ⟨fun a => s (i₀ a) a * fieldProd V (i₀ a).1 (f a), s, fun a ha => ?_, hs, hsg, heq⟩
  refine ((hs _ a ha (hi₀ a ha)).1.mul (continuousWithinAt_comp_points hf
    (i₀ a).1.open_source (continuousOn_fieldProd hV (i₀ a)) ha (hi₀ a ha))).congr_of_eventuallyEq
    ?_ rfl
  filter_upwards [eventually_mem_nhdsWithin, hg.mem_nhdsWithin _ a ha (hi₀ a ha)] with b hbK hb
  exact heq _ b hbK hb

/-- The glued self-incidence of a map along a field. -/
theorem exists_glued_incidence (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K)
    (hf : ContinuousOn f K) {V : S → ℂ} (hV : IsContinuousField V) :
    ∃ (F : E → ℂ) (s : Chart S → E → ℂ), ContinuousOn F K ∧
      (∀ φ, ∀ a ∈ K, a ∈ pointsIn f φ → ContinuousWithinAt (s φ) K a ∧ s φ a ≠ 0) ∧
      (∀ φ ψ, ∀ a ∈ K, a ∈ pointsIn f φ → a ∈ pointsIn f ψ →
        s φ a = s ψ a * pairProd (chartSlope φ.1 ψ.1) (f a) (f a)) ∧
      ∀ φ, ∀ a ∈ K, a ∈ pointsIn f φ → F a = s φ a * selfIncidence V φ.1 (f a) := by
  obtain ⟨F, hF, s, hs, hsg, hloc⟩ := exists_isGlued hK hray hf hf
    (loc := fun φ a => selfIncidence V φ.1 (f a))
    (fun φ a ha h => continuousWithinAt_comp_points hf φ.1.open_source
      (continuousOn_selfIncidence hV φ) ha h.1)
    fun φ ψ a _ h h' => selfIncidence_change V φ ψ h.1 h'.1
  exact ⟨F, s, hF, fun φ a ha h => hs φ a ha ⟨h, h⟩,
    fun φ ψ a ha h h' => hsg φ ψ a ha ⟨h, h⟩ ⟨h', h'⟩, fun φ a ha h => hloc φ a ha ⟨h, h⟩⟩

end Glue

/-! ### The Jacobians -/

/-- The chart of the surface that gives the preferred chart of the symmetric product at `A`. -/
def pointsChart (A : SymmetricProductSpace S d) : Chart S :=
  ⟨Classical.choose (exists_mem_maximalAtlas_forall_mem_source A),
    (Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source A)).1⟩

/-- That chart contains all points of the tuple. -/
theorem mem_pointsChart (A : SymmetricProductSpace S d) :
    ∀ x ∈ points A, x ∈ (pointsChart A).1.source :=
  (Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source A)).2

omit [RiemannSurface S] [Nonempty S] in
/-- The Jacobians of changes of coordinates compose. -/
theorem transitionDet_trans (φ ψ χ : Chart S) {A : SymmetricProductSpace S d}
    (hi : ∀ x ∈ points A, x ∈ φ.1.source) (hj : ∀ x ∈ points A, x ∈ ψ.1.source)
    (hk : ∀ x ∈ points A, x ∈ χ.1.source) :
    transitionDet φ.1 χ.1 A = transitionDet ψ.1 χ.1 A * transitionDet φ.1 ψ.1 A := by
  have hA1 : ∀ x ∈ points A, x ∈ φ.1.source ∩ ψ.1.source := fun x hx => ⟨hi x hx, hj x hx⟩
  have hA2 : ∀ x ∈ points A, x ∈ ψ.1.source ∩ χ.1.source := fun x hx => ⟨hj x hx, hk x hx⟩
  have hd : ∀ α β : Chart S, (∀ x ∈ points A, x ∈ α.1.source ∩ β.1.source) →
      HasFDerivAt (fun e : Fin d → ℂ => coefficients β.1 (ofCoefficients α.1.symm e))
        (fderiv ℂ (fun e : Fin d → ℂ => coefficients β.1 (ofCoefficients α.1.symm e))
          (coefficients α.1 A)) (coefficients α.1 A) := fun α β h =>
    (((contDiffOn_coefficients_ofCoefficients α.2 β.2).contDiffAt
      ((isOpen_setOf_roots_subset (α.1.symm ≫ₕ β.1).open_source).mem_nhds
        (roots_coefficients_mem h))).differentiableAt (by simp)).hasFDerivAt
  have hmem : coefficients φ.1 A ∈ (SymmetricProductSpace.chart (d := d) φ.1).target :=
    (SymmetricProductSpace.chart (d := d) φ.1).map_source hi
  have hback : ofCoefficients φ.1.symm (coefficients φ.1 A) = A :=
    (SymmetricProductSpace.chart (d := d) φ.1).left_inv hi
  have h2 : HasFDerivAt (fun e : Fin d → ℂ => coefficients χ.1 (ofCoefficients ψ.1.symm e))
      (fderiv ℂ (fun e : Fin d → ℂ => coefficients χ.1 (ofCoefficients ψ.1.symm e))
        (coefficients ψ.1 A)) (coefficients ψ.1 (ofCoefficients φ.1.symm (coefficients φ.1 A))) :=
    by rw [hback]; exact hd ψ χ hA2
  have h3 := h2.comp (coefficients φ.1 A) (hd φ ψ hA1)
  have h4 : HasFDerivAt (fun e : Fin d → ℂ => coefficients χ.1 (ofCoefficients φ.1.symm e))
      _ (coefficients φ.1 A) := h3.congr_of_eventuallyEq <| by
    have hc : ContinuousAt (fun e : Fin d → ℂ => ofCoefficients φ.1.symm e) (coefficients φ.1 A) :=
      (SymmetricProductSpace.chart (d := d) φ.1).continuousAt_symm hmem
    filter_upwards [hc.preimage_mem_nhds ((isOpen_setOf_forall_mem ψ.1.open_source).mem_nhds
      (show ofCoefficients φ.1.symm (coefficients φ.1 A) ∈ {B | ∀ x ∈ points B, x ∈ ψ.1.source}
        by rw [hback]; exact hj))] with e he
    show _ = coefficients χ.1 (ofCoefficients ψ.1.symm (coefficients ψ.1 _))
    rw [show ofCoefficients ψ.1.symm (coefficients ψ.1 (ofCoefficients φ.1.symm e)) =
      ofCoefficients φ.1.symm e from (SymmetricProductSpace.chart (d := d) ψ.1).left_inv he]
  rw [transitionDet, h4.fderiv]
  exact LinearMap.det_comp _ _

omit [RiemannSurface S] [Nonempty S] in
/-- The Jacobian of a change of coordinates is continuous. -/
theorem continuousOn_transitionDet (φ ψ : Chart S) :
    ContinuousOn (transitionDet (d := d) φ.1 ψ.1)
      {A | ∀ x ∈ points A, x ∈ φ.1.source ∩ ψ.1.source} :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (((contDiffOn_coefficients_ofCoefficients φ.2 ψ.2).continuousOn_fderiv_of_isOpen
      (isOpen_setOf_roots_subset (φ.1.symm ≫ₕ ψ.1).open_source) (by simp)).comp
        ((continuousOn_coefficients φ.1.open_source φ.1.continuousOn).mono
          fun A hA x hx => (hA x hx).1) fun A hA => roots_coefficients_mem hA)

/-- The Jacobian of the change between two preferred charts of the symmetric product. -/
theorem det_change_eq_transitionDet (A B : SymmetricProductSpace S d) :
    haveI : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
      IsManifold.of_le (n := ω) le_top
    (change d A B B).det = transitionDet (pointsChart A).1 (pointsChart B).1 B := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  rw [change, tangentCoordChange_def]
  simp only [mfld_simps, fderivWithin_univ]
  rfl

/-- The squared Jacobian of the quotient map at a tuple of distinct points, in the preferred
charts, with the vectors of a field. -/
theorem det_quotientDeriv_sq (V : S → ℂ) {p : Fin d → S} (hp : Function.Injective p) :
    ((ClassMaslov.quotientDeriv (mk : (Fin d → S) → SymmetricProductSpace S d) p).det *
        ∏ k, V (p k)) ^ 2 =
      (∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card) *
        (selfIncidence V (pointsChart (mk p)).1 (mk p) *
          fieldProd V (pointsChart (mk p)).1 (mk p)) := by
  classical
  set φ := pointsChart (mk p) with hφdef
  have hsrc : ∀ k, p k ∈ φ.1.source := fun k => mem_pointsChart _ _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  set z₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hz₀
  set g : (Fin d → ℂ) → Fin d → ℂ := fun z k => φ.1 ((chartAt ℂ (p k)).symm (z k)) with hg
  set c : Fin d → ℂ := fun k => deriv (φ.1 ∘ (chartAt ℂ (p k)).symm) (z₀ k) with hc
  set DG : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => c k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k
    with hDG
  have hgd : HasFDerivAt g DG z₀ := hasFDerivAt_pi.2 fun k => by
    have hd : HasDerivAt (φ.1 ∘ (chartAt ℂ (p k)).symm) (c k) (z₀ k) :=
      (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) φ.2
        (mem_chart_source ℂ (p k)) (hsrc k)).1.hasDerivAt
    exact HasDerivAt.comp_hasFDerivAt (f := fun z : Fin d → ℂ => z k)
      (f' := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k) z₀ hd
      (hasFDerivAt_apply k z₀)
  set w : Fin d → ℂ := fun k => φ.1 (p k) with hw
  have hgz : g z₀ = w :=
    funext fun k => by simp [hg, hz₀, hw, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hwi : Function.Injective w := fun i j h => hp (φ.1.injOn (hsrc i) (hsrc j) h)
  have hV : HasFDerivAt (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w))
      (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w) (g z₀) := by
    rw [hgz]
    exact (differentiableAt_coefficients_id_mk differentiableAt_id).hasFDerivAt
  have hF : ClassMaslov.quotientDeriv (mk : (Fin d → S) → SymmetricProductSpace S d) p =
      (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w).comp DG := by
    rw [ClassMaslov.quotientDeriv, (mdifferentiable_mk p).mfderiv, writtenInExtChartAt_mk, hrange,
      fderivWithin_univ]
    exact (hV.comp z₀ hgd).fderiv
  have hdetDG : DG.det = ∏ k, c k := by
    have : (DG : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = Matrix.toLin' (Matrix.diagonal c) := by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp [hDG, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rw [ContinuousLinearMap.det, this, LinearMap.det_toLin', Matrix.det_diagonal]
  have hprod : (∏ k, c k) * ∏ k, V (p k) = fieldProd V φ.1 (mk p) := by
    rw [fieldProd, pointsProd_mk, ← Finset.prod_mul_distrib]
    rfl
  have hdiscr : discr φ.1 (mk p) = ∏ i, ∏ j ∈ Finset.univ.erase i, (w i - w j) := by
    rw [discr, offDiagProd_mk]
    exact Finset.prod_comm' (fun i j => by simp [eq_comm])
  have hdet : (ClassMaslov.quotientDeriv (mk : (Fin d → S) → SymmetricProductSpace S d) p).det =
      (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w).det * DG.det := by
    rw [hF]
    exact LinearMap.det_comp _ _
  have hσ : (∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card) *
      ∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← mul_pow]; norm_num
  rw [hdet, hdetDG, mul_assoc, hprod, mul_pow, det_sq_fderiv_coefficients hwi, selfIncidence,
    hdiscr, prod_sub_eq_sign_mul_vandermonde_sq]
  linear_combination
    -((Matrix.vandermonde w).det ^ 2 * fieldProd V φ.1 (mk p) ^ 2) * hσ

/-! ### The splitting -/

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- The determinant of a trivialisation, read in the chart of the symmetric product given by a
chart of the surface, is continuous. -/
theorem continuousWithinAt_det_trivialization (hΨ : IsTrivialization u Ψ) (φ : Chart S) {a : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hi : a ∈ pointsIn (diskExtension u) φ) :
    ContinuousWithinAt (fun z => (Ψ z).det *
      transitionDet φ.1 (pointsChart (diskExtension u z)).1 (diskExtension u z))
      (closedBall 0 1) a := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have hf : ContinuousOn (diskExtension u) (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun z => by simp [diskExtension]
  set φa := pointsChart (diskExtension u a) with hφa
  have h1 : ContinuousWithinAt (fun z => ((Ψ z).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) (diskExtension u a)).symm
        (chartAt (Fin d → ℂ) (diskExtension u a) (diskExtension u z)))).det)
      (closedBall 0 1) a :=
    ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt (hΨ a ha).2
  have h2 : ContinuousWithinAt (fun z => transitionDet φ.1 φa.1 (diskExtension u z))
      (closedBall 0 1) a :=
    continuousWithinAt_comp_points hf (φ.1.open_source.inter φa.1.open_source)
      (continuousOn_transitionDet φ φa) ha fun x hx => ⟨hi x hx, mem_pointsChart _ x hx⟩
  have hev : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] a,
      (Ψ z).det * transitionDet φ.1 (pointsChart (diskExtension u z)).1 (diskExtension u z) =
        ((Ψ z).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u a)).symm
            (chartAt (Fin d → ℂ) (diskExtension u a) (diskExtension u z)))).det *
          transitionDet φ.1 φa.1 (diskExtension u z) := by
    filter_upwards [pointsIn_mem_nhdsWithin hf φ ha hi,
      pointsIn_mem_nhdsWithin hf φa ha (mem_pointsChart _)] with z hz hz'
    have hdom : diskExtension u z ∈ dom d (diskExtension u a) := hz'
    rw [mfderiv_chartAt_symm hdom,
      transitionDet_trans φ φa _ hz hz' (mem_pointsChart _), ← mul_assoc]
    congr 1
    rw [← det_change_eq_transitionDet]
    exact (LinearMap.det_comp _ _).symm
  exact (h1.mul h2).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ha)

/-- Along a disc, the squared determinant in a trivialisation of the vectors of a field at the
points winds as much as the glued self-incidence and the glued product of the field together. -/
theorem hasWinding_det_field (hΨ : IsTrivialization u Ψ) (V : S → ℂ) {FR FH F : ℂ → ℂ}
    {sR sH : Chart S → ℂ → ℂ}
    (hR : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sR φ) (closedBall 0 1) a ∧ sR φ a ≠ 0)
    (hRg : ∀ φ ψ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      a ∈ pointsIn (diskExtension u) ψ → sR φ a = sR ψ a *
        pairProd (chartSlope φ.1 ψ.1) (diskExtension u a) (diskExtension u a))
    (hFR : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      FR a = sR φ a * selfIncidence V φ.1 (diskExtension u a))
    (hH : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) a ∧ sH φ a ≠ 0)
    (hHg : ∀ φ ψ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      a ∈ pointsIn (diskExtension u) ψ → sH φ a = sH ψ a *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u a))
    (hFH : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      FH a = sH φ a * fieldProd V φ.1 (diskExtension u a))
    (hF : ∀ z : ℂ, ‖z‖ = 1 → ∃ p : Fin d → S, Function.Injective p ∧
      mk p = diskExtension u z ∧
      F z = ((Ψ z).det * (ClassMaslov.quotientDeriv
        (mk : (Fin d → S) → SymmetricProductSpace S d) p).det * ∏ k, V (p k)) ^ 2)
    {nR nH : ℤ} (hnR : HasWinding FR nR) (hnH : HasWinding FH nH) :
    HasWinding F (nR + nH) := by
  have hf : ContinuousOn (diskExtension u) (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun z => by simp [diskExtension]
  set σ : ℂ := ∏ i : Fin d, (-1 : ℂ) ^ (Finset.Ioi i).card with hσdef
  have hσ0 : σ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by norm_num)
  set T : Chart S → ℂ → ℂ := fun φ z => (Ψ z).det *
    transitionDet φ.1 (pointsChart (diskExtension u z)).1 (diskExtension u z) with hT
  -- the quotient of the two trivialisations of the product cocycle
  set r : Chart S → ℂ → ℂ := fun φ z => σ * T φ z ^ 2 / (sR φ z * sH φ z) with hr
  set U : ℂ → ℂ := fun z => r (pointsChart (diskExtension u z)) z with hU
  have hT0 : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ → T φ a ≠ 0 := by
    intro φ a ha h
    refine mul_ne_zero (MaslovUnique.det_ne_zero hΨ ha) fun h0 => ?_
    have hA : ∀ x ∈ points (diskExtension u a),
        x ∈ φ.1.source ∩ (pointsChart (diskExtension u a)).1.source :=
      fun x hx => ⟨h x hx, mem_pointsChart _ x hx⟩
    have := det_sq_transition φ.2 (pointsChart (diskExtension u a)).2 hA
    rw [h0, zero_pow two_ne_zero] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact pairProd_chartSlope_ne_zero φ.2 (pointsChart (diskExtension u a)).2 hA hA h1
    · exact (isCocycle_pointsProd (d := d) hf).ne_zero φ (pointsChart (diskExtension u a)) a ha h
        (mem_pointsChart _) h1
  have heq : ∀ φ, ∀ a ∈ closedBall (0 : ℂ) 1, a ∈ pointsIn (diskExtension u) φ →
      U a = r φ a := by
    intro φ a ha h
    set ψ := pointsChart (diskExtension u a)
    have hψ : a ∈ pointsIn (diskExtension u) ψ := mem_pointsChart _
    have hA : ∀ x ∈ points (diskExtension u a), x ∈ φ.1.source ∩ ψ.1.source :=
      fun x hx => ⟨h x hx, hψ x hx⟩
    have h1 := (isCocycle_pointsProd (d := d) hf).ne_zero φ ψ a ha h hψ
    have h2 := pairProd_chartSlope_ne_zero φ.2 ψ.2 hA hA
    show r ψ a = r φ a
    simp only [hr]
    have hTT : T φ a = T ψ a * transitionDet φ.1 ψ.1 (diskExtension u a) := by
      show (Ψ a).det * transitionDet φ.1 ψ.1 _ =
        (Ψ a).det * transitionDet ψ.1 ψ.1 _ * transitionDet φ.1 ψ.1 _
      rw [mul_assoc, ← transitionDet_trans φ ψ ψ h hψ hψ]
    rw [hRg φ ψ a ha h hψ, hHg φ ψ a ha h hψ, hTT, mul_pow (T ψ a),
      det_sq_transition φ.2 ψ.2 hA]
    have h3 := (hR ψ a ha hψ).2
    have h4 := (hH ψ a ha hψ).2
    field_simp
  have hUc : ContinuousOn U (closedBall 0 1) := fun a ha => by
    set φ := pointsChart (diskExtension u a)
    have hφ : a ∈ pointsIn (diskExtension u) φ := mem_pointsChart _
    refine (((continuousWithinAt_const (b := σ)).mul
      ((continuousWithinAt_det_trivialization hΨ φ ha hφ).pow 2)).div
        ((hR φ a ha hφ).1.mul (hH φ a ha hφ).1)
        (mul_ne_zero (hR φ a ha hφ).2 (hH φ a ha hφ).2)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_mem_nhdsWithin, pointsIn_mem_nhdsWithin hf φ ha hφ] with b hbK hb
    exact heq φ b hbK hb
  have hU0 : ∀ z ∈ closedBall (0 : ℂ) 1, U z ≠ 0 := fun a ha =>
    div_ne_zero (mul_ne_zero hσ0 (pow_ne_zero 2 (hT0 _ a ha (mem_pointsChart _))))
      (mul_ne_zero (hR _ a ha (mem_pointsChart _)).2 (hH _ a ha (mem_pointsChart _)).2)
  refine hasWinding_congr_unit (hnR.mul hnH) hUc hU0 fun z hz => ?_
  obtain ⟨p, hp, hpu, hFz⟩ := hF z hz
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  set ψ := pointsChart (diskExtension u z) with hψdef
  have hψ : z ∈ pointsIn (diskExtension u) ψ := mem_pointsChart _
  have hTψ : transitionDet ψ.1 ψ.1 (diskExtension u z) = 1 := by
    have h := transitionDet_trans ψ ψ ψ hψ hψ hψ
    refine mul_left_cancel₀ ?_ (by rw [← h, mul_one])
    exact right_ne_zero_of_mul (hT0 ψ z hzK hψ)
  rw [hFz, mul_assoc, mul_pow, det_quotientDeriv_sq V hp, hpu, hFR ψ z hzK hψ, hFH ψ z hzK hψ]
  show _ = r ψ z * _
  simp only [hr, hT, ← hψdef, hTψ, mul_one, ← hσdef]
  have h3 := (hR ψ z hzK hψ).2
  have h4 := (hH ψ z hzK hψ).2
  field_simp

end IND

end FloerAnalysis
