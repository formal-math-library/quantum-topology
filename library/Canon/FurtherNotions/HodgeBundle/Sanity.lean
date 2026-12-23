/-
Tests for the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.ChernClass.CurveBundle
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.Main
import Canon.FurtherNotions.HodgeBundle

/-!
# Tests for the Hodge bundle

* two pairs of a curve and a differential are the same point of the Hodge bundle when an isomorphism
  of the curves pulls one differential back to the other (`mk_eq_mk_iff`), and the fibre at a curve
  without automorphisms is the space of its differentials, of dimension `g` (`existsUnique_mk_eq`);
* multiplication by a number multiplies the values of the differential (`smul_mk_eq_mk_iff`); it is
  continuous, and the total space is Hausdorff (`t2Space_and_continuous_smul`);
* over the charts of the orbifold `M̄_{g,n}` the Hodge bundle is the quotient of a product with
  `ℂ^g` by a linear action of the group of the chart (`exists_orbibundleChart`);
* the zero vectors of the Hodge bundle are the differentials that are zero (`zero_smul_mk_iff`), and
  they form a continuous section (`exists_zeroSection`);
* there is exactly one family of Hodge classes, with `λ_j` of degree `2j`
  (`existsUnique_isHodgeClasses`, `exists_of_isHodgeClasses`);
* in genus zero the Hodge classes are `1, 0, 0, …` (`isHodgeClasses_zero_iff`), and over the
  elliptic curves the integral of `λ_1` is `1 / 24` (`integral_lambda_one`);
* the map that forgets a marked point pulls `λ_j` back to `λ_j` (`pullback_forget`).
-/

noncomputable section

namespace StableNodalCurve.HodgeBundleSanity

open FurtherTheory GromovWitten RiemannSurface StableMappingClass.Moduli
open scoped Manifold ContDiff

section Surface

variable {X Y κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The value of a differential, given by its coefficients in the charts, on the tangent vector `v`
at `x`.  The tangent space at `x` is `ℂ` by the chart at `x`. -/
def valueAt (θ : atlas ℂ X → ℂ → ℂ) (x : X) (v : ℂ) : ℂ :=
  θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) * v

/-- **A differential is determined by its values** on tangent vectors. -/
theorem eq_of_valueAt_eq {node : κ → X × X} {θ η : regularOneForms node}
    (h : ∀ x v, valueAt θ.1 x v = valueAt η.1 x v) : θ = η :=
  regularOneForms_ext fun x _ => by
    have h1 := h x 1
    rw [valueAt, valueAt, mul_one, mul_one] at h1
    rw [coefficient_apply, coefficient_apply, h1]

variable [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The derivative of a biholomorphism in the charts. -/
theorem mfderiv_biholomorph_apply (e : Biholomorph X Y) (x : X) (v : ℂ) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x v =
      deriv (comapCoordinate e (chartAt ℂ (e.toEquiv x)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) *
        v := by
  refine (DFunLike.congr_fun (e.mdifferentiable_toFun x).mfderiv v).trans ?_
  simp only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ]
  exact (fderiv_eq_smul_deriv (F := ℂ) (v : ℂ)).trans (mul_comm (v : ℂ) _)

end Surface

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- An isomorphism of curves carries a differential over as it carries tangent vectors over. -/
theorem valueAt_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) (x : C.carrier) (v : ℂ) :
    valueAt (regularMap e he θ).1 (e.toEquiv x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x v) =
      valueAt θ.1 x v := by
  by_cases hx : e.toEquiv x ∈ branches D.node
  · have hx' : x ∈ branches C.node := by
      simpa [biholSymm] using he.symm.mem_branches hx
    have h0 : ∀ {E : StableNodalCurve g n} (η : regularOneForms E.node) {y : E.carrier} (w : ℂ),
        y ∈ branches E.node → valueAt η.1 y w = 0 := fun {E} η y w hy => by
      refine mul_eq_zero_of_left ((η.2.1 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
        ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩).2.1 fun h => h.2 ?_) w
      rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact (h0 _ _ hx).trans (h0 _ _ hx').symm
  · have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (e.toEquiv x)
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    have h1 := coefficient_chart (regularMap e he θ).2 ⟨_, chart_mem_atlas ℂ (e.toEquiv x)⟩
      (mem_chart_source ℂ _)
    have h2 := coefficient_chart θ.2 ⟨_, chart_mem_atlas ℂ x⟩ (mem_chart_source ℂ _)
    rw [coefficient_regularMap he θ hχ (mem_chart_source ℂ _) hx, e.toEquiv.symm_apply_apply] at h1
    rw [coefficient_eq_mul_deriv hψ (comapCoordinate_mem e hχ) (mem_chart_source ℂ x)
      (mem_chart_source ℂ (e.toEquiv x))] at h2
    refine (congrArg (valueAt _ _) (mfderiv_biholomorph_apply e x v)).trans ?_
    refine (mul_assoc _ _ v).symm.trans (congrArg (· * v) ?_)
    exact (congrArg (· * _) h1.symm).trans h2

/-- **The points of the Hodge bundle**: two pairs are the same point when an isomorphism of the
curves pulls one differential back to the other. -/
theorem mk_eq_mk_iff {θ : regularOneForms C.node} {η : regularOneForms D.node} :
    HodgeBundle.mk C θ = HodgeBundle.mk D η ↔ ∃ e, IsNodalIso C D e ∧
      ∀ x v, valueAt η.1 (e.toEquiv x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x v) = valueAt θ.1 x v := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := CurveBundle.Total.mk_eq_mk_iff.1
      (congrArg (hodgeBundleHomeomorph g n) h)
    exact ⟨e, he, valueAt_regularMap he θ⟩
  · rintro ⟨e, he, h⟩
    obtain ⟨θ', rfl⟩ := (regularMap e he).surjective η
    obtain rfl : θ = θ' := eq_of_valueAt_eq fun x v =>
      (h x v).symm.trans (valueAt_regularMap he θ' x v)
    exact Quot.sound ⟨e, he, rfl⟩

/-- **Multiplication by a number** multiplies the values of the differential. -/
theorem smul_mk_eq_mk_iff {a : ℂ} {θ : regularOneForms C.node} {η : regularOneForms D.node} :
    a • HodgeBundle.mk C θ = HodgeBundle.mk D η ↔ ∃ e, IsNodalIso C D e ∧ ∀ x v,
      valueAt η.1 (e.toEquiv x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x v) = a * valueAt θ.1 x v := by
  refine (mk_eq_mk_iff (θ := a • θ)).trans (exists_congr fun e => and_congr_right fun _ =>
    forall₂_congr fun x v => ?_)
  rw [← show valueAt (a • θ).1 x v = a * valueAt θ.1 x v from mul_assoc a _ v]

/-- **The total space** is Hausdorff, and multiplication by numbers is continuous. -/
theorem t2Space_and_continuous_smul (h : 2 < 2 * g + n) :
    T2Space (HodgeBundle g n) ∧ Continuous fun p : ℂ × HodgeBundle g n => p.1 • p.2 := by
  have := t2Space g n
  let E := (hodgeBundle g n).orbibundle (fun _ => one_pos) h
  have : T2Space (hodgeBundle g n).Total := E.t2Space
  let φ := hodgeBundleHomeomorph g n
  refine ⟨φ.symm.t2Space, (φ.symm.continuous.comp (E.continuous_scale.comp
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))).congr fun p => ?_⟩
  exact φ.symm_apply_eq.2 (hodgeBundleHomeomorph_smul p.1 p.2).symm

/-- **The zero section** consists of the differentials that are zero. -/
theorem zero_smul_mk_iff {θ : regularOneForms C.node} :
    (0 : ℂ) • HodgeBundle.mk C θ = HodgeBundle.mk C θ ↔ θ = 0 := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := CurveBundle.Total.mk_eq_mk_iff.1
      (congrArg (hodgeBundleHomeomorph g n) h)
    exact h.symm.trans ((congrArg (regularMap e he) (zero_smul ℂ θ)).trans (map_zero _))
  · rintro rfl
    exact congrArg (HodgeBundle.mk C) (zero_smul ℂ 0)

/-- **The zero section** is continuous. -/
theorem exists_zeroSection (h : 2 < 2 * g + n) :
    ∃ s : C(Moduli g n, HodgeBundle g n), ∀ C, s (Moduli.mk C) = HodgeBundle.mk C 0 :=
  ⟨⟨_, (hodgeBundleHomeomorph g n).symm.continuous.comp ((hodgeBundle g n).continuous_zeroSection
    (isOrbifoldAtlas_curveAtlas h).apply_zero (curveChart h))⟩, fun _ => rfl⟩

/-- **Local triviality.** Over a chart of the orbifold `M̄_{g,n}` at each of its points the Hodge
bundle is the quotient of a product with `ℂ^g` by a linear action of the group of the chart. -/
theorem exists_orbibundleChart (h : 2 < 2 * g + n) (b : Moduli g n) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (Moduli g n))
      (e : OrbibundleChart (HodgeBundle.proj g n) c g), c.toFun 0 = b ∧
        ∀ u ∈ e.source, ∀ (a : ℂ) y, a • e.toFun (u, y) = e.toFun (u, a • y) := by
  let E := (hodgeBundle g n).orbibundle (fun _ => one_pos) h
  let φ : HodgeBundle g n ≃ₜ E.Total := hodgeBundleHomeomorph g n
  refine ⟨curveAtlas h b, { E.chartAt b with
    toFun := φ.symm ∘ (E.chartAt b).toFun
    continuousOn := φ.symm.continuous.comp_continuousOn (E.chartAt b).continuousOn
    isOpen_image := fun O hO h => by
      rw [Set.image_comp]
      exact φ.symm.isOpenMap _ ((E.chartAt b).isOpen_image O hO h)
    eq_iff := fun u hu u' hu' y y' => φ.symm.injective.eq_iff.trans
      ((E.chartAt b).eq_iff u hu u' hu' y y')
    proj_apply := fun u hu y => (proj_hodgeBundleHomeomorph _).symm.trans
      ((congrArg _ (φ.apply_symm_apply _)).trans ((E.chartAt b).proj_apply u hu y)) },
    E.apply_zero b, fun u hu a y => φ.eq_symm_apply.2 ((hodgeBundleHomeomorph_smul a _).trans ?_)⟩
  refine ((congrArg _ (φ.apply_symm_apply _)).trans (E.scale_apply b u hu a y)).trans ?_
  congr 2
  ext i
  simp [weightScale]

/-- **The fibre** at a stable curve without automorphisms is the space of its regular differentials,
of dimension `g`. -/
theorem existsUnique_mk_eq (hC : ∀ e, IsNodalIso C C e → ⇑e.toEquiv = id) {x : HodgeBundle g n}
    (hx : HodgeBundle.proj g n x = Moduli.mk C) :
    (∃! θ, HodgeBundle.mk C θ = x) ∧ Module.finrank ℂ (regularOneForms C.node) = g := by
  have := C.compactSpace
  refine ⟨?_, finrank_regularOneForms C⟩
  obtain ⟨D, η⟩ := x
  obtain ⟨e, he⟩ := StableMappingClass.Moduli.mk_eq_mk_iff.1 hx
  have h₁ : HodgeBundle.mk D η = HodgeBundle.mk C (regularMap e he η) := Quot.sound ⟨e, he, rfl⟩
  refine ⟨regularMap e he η, h₁.symm, fun θ hθ => ?_⟩
  obtain ⟨a, ha, h⟩ := mk_eq_mk_iff.1 (hθ.trans h₁)
  refine eq_of_valueAt_eq fun x v => (h x v).symm.trans ?_
  rw [hC a ha, mfderiv_id]
  rfl

/-- **Genus zero.** There the Hodge bundle is zero, and its Chern class is `1`. -/
theorem isHodgeClasses_zero_iff {c : ℕ → ComplexCohomology (Moduli 0 n)} :
    IsHodgeClasses c ↔ c 0 = 1 ∧ ∀ j, 0 < j → c j = 0 :=
  (isChernClasses_of_rank_zero (isComplexOrbibundle_hodgeBundle 0 n)).trans and_comm

/-- **The Hodge classes exist and are unique.** -/
theorem existsUnique_isHodgeClasses (h : 2 < 2 * g + n) :
    ∃! c : ℕ → ComplexCohomology (Moduli g n), IsHodgeClasses c :=
  ⟨fun j => hodgeClass g n j, (isHodgeClasses_iff h).2 fun _ => rfl,
    fun _ hc => funext ((isHodgeClasses_iff h).1 hc)⟩

/-- **The class `λ_j`** has degree `2j`. -/
theorem exists_of_isHodgeClasses (h : 2 < 2 * g + n) {c : ℕ → ComplexCohomology (Moduli g n)}
    (hc : IsHodgeClasses c) (j : ℕ) : ∃ a, c j = ComplexCohomology.of (2 * j) a := by
  rw [(isHodgeClasses_iff h).1 hc j]
  exact isPureDegree_hodgeClass h j

/-- **The class `λ_1`** of the elliptic curves has the integral `1 / 24`. -/
theorem integral_lambda_one {c : ℕ → ComplexCohomology (Moduli 1 1)} (hc : IsHodgeClasses c) :
    DeligneMumford.integral 1 1 (c 1) = 1 / 24 := by
  rw [(isHodgeClasses_iff (by norm_num)).1 hc]
  exact integral_lambda_one_one DeligneMumford.isDeligneMumford_data isHodgeFamily_hodgeClass
    satisfiesElsv_hodgeClass

/-- **Forgetting a marked point** pulls the class `λ_j` back to the class `λ_j`. -/
theorem pullback_forget (h : 2 < 2 * g + n) {c : ℕ → ComplexCohomology (Moduli g n)}
    {d : ℕ → ComplexCohomology (Moduli g (n + 1))} (hc : IsHodgeClasses c) (hd : IsHodgeClasses d)
    (j : ℕ) : ComplexCohomology.pullback (DeligneMumford.forget h) (c j) = d j := by
  rw [(isHodgeClasses_iff h).1 hc, (isHodgeClasses_iff (by omega)).1 hd]
  exact congrArg Subtype.val (isHodgeFamily_hodgeClass.forget g n h j)

end StableNodalCurve.HodgeBundleSanity

end
