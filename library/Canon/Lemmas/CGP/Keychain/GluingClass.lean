/-
The class of a gluing along two halves of a circle.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.AlgebraicTopology.WindingClassOn
import Canon.Lemmas.CGP.DegreeShift

/-!
# The class of a gluing along two halves of a circle

Let the pieces of a closed manifold with a map `ℓ` to the circle lie over the two closed half
circles, let their classes be `0`, and let the first one be shifted by a function `φ` on the
components of the common surface.  Stretch the upper half circle once around the circle and
collapse the lower one to a point.  The class of the composite with `ℓ`, relative to the base
points of the common surface, restricts to the shifted class on the first piece and to `0` on the
second one, and its value on a loop is the winding of `ℓ` times the difference of the values of
`φ`.

## Main definitions and results

* `CGP.Keychain.stretch`: the map of the circle.
* `CGP.DecoratedCobordism.exists_isPullbackOn_of_halfCircles`: the class of the gluing.
-/

open scoped unitInterval
open AlgebraicTopology Set

noncomputable section

namespace AlgebraicTopology

universe v

variable {A : Type v} [AddCommGroup A]

/-- The value of the cocycle of the circle on a path with equal ends is read off from a lift. -/
theorem circleCochain_ofPath_eq_of_lift (a : A) {p q : Circle} (δ : Path p q) (h : p = q)
    (Γ : C(I, ℝ)) (hΓ : ∀ t, Circle.exp (Γ t) = δ t) (k : ℤ)
    (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    circleCochain A a (SingularSimplex.ofPath δ) = k • a := by
  subst h
  rw [circleCochain_ofPath, (Circle.fundamentalGroupEquiv_apply_eq_iff δ Γ hΓ k).2 hk,
    toAdd_ofAdd]

variable {X : Type} [TopologicalSpace X]

/-- The value of the class of a map `ℓ` to the circle on a path between two points of the set with
equal images is read off from a lift of `ℓ` along the path. -/
theorem evalPath_windingClassOn_eq_of_lift (ℓ : C(X, Circle)) {T : Set X}
    (hT : IsTotallyDisconnected T) (a : A) {x y : X} (hx : x ∈ T) (hy : y ∈ T) (γ : Path x y)
    (hxy : ℓ x = ℓ y) (Γ : C(I, ℝ)) (hΓ : ∀ t, Circle.exp (Γ t) = ℓ (γ t)) (k : ℤ)
    (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    relativeCohomology.evalPath ℤ A T hx hy γ (windingClassOn ℤ ℓ T hT a) = k • a := by
  rw [windingClassOn, relativeCohomology.evalPath_mk]
  change singularCochainMap ℤ A 1 ℓ (circleCochain A a) (SingularSimplex.ofPath γ) = _
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  exact circleCochain_ofPath_eq_of_lift a (γ.map ℓ.continuous) hxy Γ hΓ k hk

/-- The class of a map to the circle pulls back to zero along a map on which it is constant. -/
theorem map_windingClassOn_eq_zero_of_forall_eq {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    {S : Set Y} {T : Set X} (hf : MapsTo f S T) (ℓ : C(X, Circle))
    (hT : IsTotallyDisconnected T) (a : A) {z₀ : Circle} (h : ∀ y, ℓ (f y) = z₀) :
    relativeCohomology.map ℤ A 1 f hf (windingClassOn ℤ ℓ T hT a) = 0 := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z₀
  refine relativeCohomology.eq_of_evalLoop_of_evalPath S _ _ (fun x γ => ?_)
    fun x y hx hy γ => ?_
  · rw [map_zero, relativeCohomology.evalLoop_map, evalLoop_windingClassOn,
      (Circle.fundamentalGroupEquiv_apply_eq_iff _ (ContinuousMap.const I θ)
        (fun t => hθ.trans (h _).symm) 0).2 (by simp), toAdd_ofAdd]
    exact zero_smul ℤ a
  · rw [map_zero, relativeCohomology.evalPath_map,
      evalPath_windingClassOn_eq_of_lift ℓ hT a _ _ _ ((h x).trans (h y).symm)
        (ContinuousMap.const I θ) (fun t => hθ.trans (h _).symm) 0 (by simp)]
    exact zero_smul ℤ a

end AlgebraicTopology

namespace CGP

namespace Keychain

/-- The map of the circle to itself of degree `1` which stretches the upper half circle once
around the circle and collapses the lower half circle to `1`. -/
def stretch : C(Circle, Circle) :=
  ⟨fun z => Circle.exp (Real.arccos (z : ℂ).re) * z, by fun_prop⟩

/-- The stretched image of the point of angle `θ`. -/
theorem stretch_exp (θ : ℝ) :
    stretch (Circle.exp θ) = Circle.exp (Real.arccos (Real.cos θ) + θ) := by
  rw [Circle.exp_add]
  simp [stretch, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The point of angle `π h`, for `h` in `[0, 1]`, goes to the point of angle `2 π h`. -/
theorem stretch_exp_pi_mul {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    stretch (Circle.exp (Real.pi * h)) = Circle.exp (2 * Real.pi * h) := by
  rw [stretch_exp, Real.arccos_cos (mul_nonneg Real.pi_nonneg hh.1)
    (mul_le_of_le_one_right Real.pi_nonneg hh.2)]
  ring_nf

/-- The lower half circle goes to `1`. -/
theorem stretch_eq_one {z : Circle} (hz : (z : ℂ).im ≤ 0) : stretch z = 1 := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hre : |(z : ℂ).re| ≤ 1 := Circle.norm_coe z ▸ Complex.abs_re_le_norm _
  have hexp : Circle.exp (-Real.arccos (z : ℂ).re) = z := by
    refine Circle.ext ?_
    rw [Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos,
        show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs,
        abs_of_nonpos hz, neg_neg]
  calc stretch z = Circle.exp (Real.arccos (z : ℂ).re) * z := rfl
    _ = Circle.exp (Real.arccos (z : ℂ).re) * Circle.exp (-Real.arccos (z : ℂ).re) := by
      rw [hexp]
    _ = 1 := by rw [← Circle.exp_add, add_neg_cancel, Circle.exp_zero]

/-- The stretch does not change the winding of a loop of the circle. -/
theorem fundamentalGroupEquiv_stretch {z : Circle} (γ : Path z z) :
    Circle.fundamentalGroupEquiv (stretch z)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map stretch.continuous))) =
      Circle.fundamentalGroupEquiv z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨e, he⟩ := Circle.exp_surjective (γ 0)
  let Γ : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath γ.toContinuousMap e he.symm
  have hΓ : ∀ t, Circle.exp (Γ t) = γ t := fun t => congrFun
    (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap e he.symm) t
  generalize hk : Circle.fundamentalGroupEquiv z
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = k
  have hper := (Circle.fundamentalGroupEquiv_apply_eq_iff γ Γ hΓ (Multiplicative.toAdd k)).1 hk
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
    ⟨fun t => Real.arccos (Real.cos (Γ t)) + Γ t, by fun_prop⟩ (fun t => ?_)
    (Multiplicative.toAdd k)).2 ?_
  · rw [Path.map_coe]
    exact (stretch_exp _).symm.trans (congrArg stretch (hΓ t))
  · simp only [ContinuousMap.coe_mk, hper, Real.cos_add_int_mul_two_pi]
    ring

end Keychain

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S₀ S' S₂ : DecoratedSurface r}

/-- The class of a map to the circle, whose angle along a piece out of a surface without points is
`2 π h` with `h` equal to `e i` at the base point of the `i`-th component, pulls back to the
coboundary class of a function which changes by `e` times `b` between the components. -/
theorem map_windingClassOn_eq_shiftClass [IsEmpty S₀.surface.carrier]
    (M : DecoratedCobordism S₀ S') (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {Y : Type} [TopologicalSpace Y] (ι : C(↥(M.graph.support)ᶜ, Y)) {T : Set Y}
    (hι : MapsTo ι M.graph.basePoints T) (ℓ : C(Y, Circle)) (hT : IsTotallyDisconnected T)
    (b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (h : C(M.toBordismB.carrier, ℝ))
    (hℓ : ∀ w : ↥(M.graph.support)ᶜ, ℓ (ι w) = Circle.exp (2 * Real.pi * h w))
    (e : Fin S'.numComponentsB → ℤ)
    (he : ∀ i, h (M.toBordismB.outEnd (S'.base i)) = e i)
    (hφ : ∀ i j, φ j - φ i = (e j - e i) • b) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι
      (windingClassOn ℤ ℓ T hT b) = M.shiftClass φ := by
  have hlift : ∀ {x y : ↥(M.graph.support)ᶜ} (γ : Path x y),
      Continuous fun t => 2 * Real.pi * h (γ t) := fun γ =>
    continuous_const.mul (h.continuous.comp (continuous_subtype_val.comp γ.continuous))
  refine relativeCohomology.eq_of_evalLoop_of_evalPath _ _ _ (fun x γ => ?_)
    fun x y hx hy γ => ?_
  · rw [relativeCohomology.evalLoop_map, evalLoop_windingClassOn,
      (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨_, hlift γ⟩ (fun t => (hℓ _).symm) 0).2
        (by simp), toAdd_ofAdd, M.evalLoop_shiftClass φ γ]
    exact zero_smul ℤ b
  · obtain ⟨i, hi⟩ : ∃ i, M.toBordismB.outEnd (S'.base i) = x := by
      rcases hx with ⟨z, -, -⟩ | ⟨z, ⟨i, rfl⟩, hi⟩
      · exact isEmptyElim z
      · exact ⟨i, hi⟩
    obtain ⟨j, hj⟩ : ∃ j, M.toBordismB.outEnd (S'.base j) = y := by
      rcases hy with ⟨z, -, -⟩ | ⟨z, ⟨j, rfl⟩, hj⟩
      · exact isEmptyElim z
      · exact ⟨j, hj⟩
    have hxe : h x = e i := (congrArg h hi).symm.trans (he i)
    have hye : h y = e j := (congrArg h hj).symm.trans (he j)
    rw [shiftClass, relativeCohomology.evalPath_coboundaryClass, M.outFunction_outEnd φ hi,
      M.outFunction_outEnd φ hj, S'.componentIndex_base, S'.componentIndex_base, hφ,
      relativeCohomology.evalPath_map]
    refine evalPath_windingClassOn_eq_of_lift ℓ hT b _ _ _ ?_ ⟨_, hlift γ⟩
      (fun t => (hℓ _).symm) _ ?_
    · rw [hℓ, hℓ, hxe, hye, mul_comm _ (e i : ℝ), mul_comm _ (e j : ℝ),
        Circle.exp_int_mul_two_pi, Circle.exp_int_mul_two_pi]
    · simp only [ContinuousMap.coe_mk, γ.source, γ.target, hxe, hye]
      push_cast
      ring

/-- **The class of a gluing along two halves of a circle.**  The pieces `M` and `N`, with class
`0`, lie over the upper and the lower half circle; on `M` the map to the circle has the angle
`π h`, and `h` is `e i` at the base point of the `i`-th component of the middle surface.  If `φ`
changes by `e` times `b` between the components and the class of `X` takes on a loop its winding
times `b`, the classes of the shifted `M`, of `N` and of `X` are restrictions of one class. -/
theorem exists_isPullbackOn_of_halfCircles [IsEmpty S₀.surface.carrier]
    [IsEmpty S₂.surface.carrier] (M : DecoratedCobordism S₀ S') (N : DecoratedCobordism S' S₂)
    (X : DecoratedCobordism S₀ S₂)
    (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier}
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂)
    (hseam : ∀ y, j₁ (M.toBordismB.outEnd y) = j₂ (N.toBordismB.inEnd y))
    (hs₁ : j₁ ⁻¹' X.graph.support ⊆ M.graph.support)
    (hs₂ : j₂ ⁻¹' X.graph.support ⊆ N.graph.support)
    (hM : M.cohomologyClass = 0) (hN : N.cohomologyClass = 0)
    (ℓ : C(X.toBordismB.carrier, Circle)) (h : C(M.toBordismB.carrier, ℝ))
    (hh : ∀ w, h w ∈ Icc (0 : ℝ) 1) (hℓ₁ : ∀ w, ℓ (j₁ w) = Circle.exp (Real.pi * h w))
    (hℓ₂ : ∀ w, (ℓ (j₂ w) : ℂ).im ≤ 0) (e : Fin S'.numComponentsB → ℤ)
    (he : ∀ i, h (M.toBordismB.outEnd (S'.base i)) = e i)
    (b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hφ : ∀ i j, φ j - φ i = (e j - e i) • b)
    (hX : ∀ (y : ↥(X.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ X.cohomologyClass =
        Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ y)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((γ.map continuous_subtype_val).map ℓ.continuous)))) • b) :
    ∃ c : relativeCohomology ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (X.graph.basePoints ∪
          Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ _ 1 j₁ (M.degreeShift φ).cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 j₂ N.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 id X.cohomologyClass c := by
  set T : Set ↥(X.graph.support)ᶜ := X.graph.basePoints ∪
    Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base)
  have hT : IsTotallyDisconnected T := by
    have hfin : T.Finite := ((((finite_range S₀.base).image _).union
      ((finite_range S₂.base).image _)).preimage Subtype.val_injective.injOn).union
      (((finite_range S'.base).image _).preimage Subtype.val_injective.injOn)
    have : Finite T := finite_coe_iff.2 hfin
    exact totallyDisconnectedSpace_subtype_iff.1 inferInstance
  have hempty : ∀ z : ↥(X.graph.support)ᶜ, z ∉ X.graph.basePoints := by
    rintro z (⟨y, -, -⟩ | ⟨y, -, -⟩) <;> exact isEmptyElim y
  let ℓ' : C(↥(X.graph.support)ᶜ, Circle) :=
    Keychain.stretch.comp (ℓ.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let ι₁ : C(↥(M.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    ⟨fun w => ⟨j₁ w, fun hw => w.2 (hs₁ hw)⟩, (hj₁.comp continuous_subtype_val).subtype_mk _⟩
  let ι₂ : C(↥(N.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    ⟨fun w => ⟨j₂ w, fun hw => w.2 (hs₂ hw)⟩, (hj₂.comp continuous_subtype_val).subtype_mk _⟩
  have hι₁ : MapsTo ι₁ M.graph.basePoints T := by
    rintro w (⟨y, -, -⟩ | ⟨y, hy, hyw⟩)
    · exact isEmptyElim y
    · exact Or.inr ⟨y, hy, congrArg j₁ hyw⟩
  have hι₂ : MapsTo ι₂ N.graph.basePoints T := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, -, -⟩)
    · exact Or.inr ⟨y, hy, (hseam y).trans (congrArg j₂ hyw)⟩
    · exact isEmptyElim y
  have hv₁ : ∀ w : ↥(M.graph.support)ᶜ, ℓ' (ι₁ w) = Circle.exp (2 * Real.pi * h w) := fun w =>
    (congrArg Keychain.stretch (hℓ₁ w)).trans (Keychain.stretch_exp_pi_mul (hh w))
  have hv₂ : ∀ w : ↥(N.graph.support)ᶜ, ℓ' (ι₂ w) = 1 := fun w =>
    Keychain.stretch_eq_one (hℓ₂ w)
  refine ⟨windingClassOn ℤ ℓ' T hT b, ⟨ι₁, hι₁, fun _ => rfl, ?_⟩,
    ⟨ι₂, hι₂, fun _ => rfl, ?_⟩,
    ⟨ContinuousMap.id _, fun z hz => Or.inl hz, fun _ => rfl, ?_⟩⟩
  · refine (M.map_windingClassOn_eq_shiftClass φ ι₁ hι₁ ℓ' hT b h hv₁ e he hφ).trans ?_
    show M.shiftClass φ = M.cohomologyClass + M.shiftClass φ
    rw [hM, zero_add]
  · exact (map_windingClassOn_eq_zero_of_forall_eq ι₂ hι₂ ℓ' hT b hv₂).trans hN.symm
  · -- on `X`: the stretch keeps windings
    refine relativeCohomology.eq_of_evalLoop_eq (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (R := ℤ) _ (fun z hz => (hempty z hz).elim) _ _ fun x γ => ?_
    refine (relativeCohomology.evalLoop_map _ _ γ _).trans ((evalLoop_windingClassOn ℤ ℓ' T hT b
      (γ.map continuous_id)).trans (Eq.trans ?_ (hX x γ).symm))
    refine congrArg (fun k : Multiplicative ℤ => Multiplicative.toAdd k • b) ?_
    exact (congrArg _ rfl).trans (Keychain.fundamentalGroupEquiv_stretch
      ((γ.map continuous_subtype_val).map ℓ.continuous))

end DecoratedCobordism

end CGP
