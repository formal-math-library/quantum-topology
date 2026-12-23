/-
Tests for the holonomy of the fibre on the deck group.
-/
import Canon.Hyperbolic.DeckHolonomy
import Canon.Lemmas.Hyperbolic.DeckHolonomyFibre
import Canon.Lemmas.Hyperbolic.FibreBasePoint
import Canon.Lemmas.Hyperbolic.FibreDeckHolonomy
import Canon.Lemmas.Hyperbolic.FreeGroupFuchsianComponent
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.Lemmas.Hyperbolic.PuncturedPlaneCover
import Canon.Lemmas.FurtherNotions.FuchsianComponent.ClosedTorus
import Canon.Lemmas.FurtherNotions.FuchsianComponent.PeripheralExamples
import Canon.Lemmas.FurtherNotions.TorusShears

/-!
# Tests for `Hyperbolic.IsDeckHolonomy` and `Hyperbolic.IsInFuchsianComponent`

The holonomies on the deck group exist as soon as there is a holonomy representation, are
injective, are closed under conjugation and may be read at every base point.  The automorphism of a
lift of the monodromy changes one by a conjugation only, and a stabiliser of a point of a finite
orbit space, as of a puncture, is sent to parabolics.  For the identity of
the punctured plane and the exponential, the period `2 π i` acts by the translation by `1`; the
reflection has no such holonomy.

The peripheral deck transformations of a punctured surface are the conjugates of the powers of the
words of the punctures in a basis of the deck group, and those that fix a cusp of an ideal
triangulation.  A closed surface has none.

The torus with one puncture and the sphere with four have homomorphisms in a Fuchsian component,
one of them not real.  The trivial homomorphism is in none, nor is an injective one with a
hyperbolic puncture, nor, on the sphere, a certain injective real one with parabolic punctures; a
closed torus has no homomorphism in one.  On a punctured surface the condition says that the product
of the shear-bend parameters along an ideal triangulation is `1`.  It is invariant under
conjugation.  Without punctures it is about the space of all injective homomorphisms, and every
injective homomorphism of a free group of finite rank satisfies it.
-/

noncomputable section

namespace Hyperbolic

namespace DeckHolonomySanity

open MulOpposite FurtherNotions FurtherNotions.FuchsianComponent FurtherNotions.TorusGroup
open scoped Manifold MatrixGroups commutatorElement

universe u

section Properties

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E]
  {p : E → S} {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S}
  {hp : IsQuotientCoveringMap p G} {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- Property: the conjugates of a holonomy on the deck group are holonomies on the deck group. -/
theorem isDeckHolonomy_conj (h : IsDeckHolonomy o φ hp r)
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    IsDeckHolonomy o φ hp ((MulAut.conj A).toMonoidHom.comp r) := by
  obtain ⟨x₀, e, r₀, hr₀, he⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 h
  exact isDeckHolonomy_of_isFibreHolonomy e (hr₀.conj A) fun γ => congrArg (MulAut.conj A) (he γ)

/-- Property: a holonomy on the deck group is injective. -/
theorem injective_of_isDeckHolonomy (h : IsDeckHolonomy o φ hp r) : Function.Injective r := by
  obtain ⟨x₀, e, r₀, ⟨K, -, q₀, hr₀⟩, he⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 h
  intro g g' hgg
  obtain ⟨c, hc⟩ := hp.fundamentalGroupToMulOpposite_surjective e (op g⁻¹)
  obtain ⟨c', hc'⟩ := hp.fundamentalGroupToMulOpposite_surjective e (op g'⁻¹)
  have h1 := he c
  have h2 := he c'
  rw [hc, unop_op, inv_inv] at h1
  rw [hc', unop_op, inv_inv] at h2
  rw [h1, h2] at hgg
  rw [← hr₀.injective hgg, hc] at hc'
  exact inv_injective (op_injective hc')

/-- Property: a holonomy representation at one base point gives a holonomy on the deck group of
every universal cover. -/
theorem exists_isDeckHolonomy (hp : IsQuotientCoveringMap p G) {x₀ : S}
    {r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r₀) :
    ∃ r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, IsDeckHolonomy o φ hp r := by
  obtain ⟨z, hz⟩ := hp.surjective x₀
  let e : p ⁻¹' {x₀} := ⟨z, hz⟩
  let f := MulEquiv.ofBijective (hp.fundamentalGroupToMulOpposite e)
    ⟨hp.fundamentalGroupToMulOpposite_injective e, hp.fundamentalGroupToMulOpposite_surjective e⟩
  refine ⟨r₀.comp ((MulEquiv.inv' G).trans f.symm).toMonoidHom,
    isDeckHolonomy_of_isFibreHolonomy e h fun γ => ?_⟩
  show r₀ (f.symm (MulEquiv.inv' G (unop (f γ))⁻¹)) = r₀ γ
  rw [show MulEquiv.inv' G (unop (f γ))⁻¹ = f γ by simp, f.symm_apply_apply]

/-- Property: the base points do not matter, for the equation holds at every point of the cover
with some holonomy representation. -/
theorem exists_isFibreHolonomy_at (h : IsDeckHolonomy o φ hp r) (x₁ : S) (e₁ : p ⁻¹' {x₁}) :
    ∃ r₁ : FundamentalGroup S x₁ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsFibreHolonomy o φ r₁ ∧
        ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e₁ γ))⁻¹ = r₁ γ := by
  exact h.exists_isFibreHolonomy e₁

/-- Property: the definition by an equivariant developing map gives back the holonomy
representations of `π₁` of the fibre, read through a point of the cover. -/
theorem isDeckHolonomy_iff :
    IsDeckHolonomy o φ hp r ↔ ∃ (x₀ : S) (e : p ⁻¹' {x₀})
      (r₀ : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      IsFibreHolonomy o φ r₀ ∧
        ∀ γ, r (unop (hp.fundamentalGroupToMulOpposite e γ))⁻¹ = r₀ γ :=
  isDeckHolonomy_iff_isFibreHolonomy

/-- Property: the developing map of a holonomy on the deck group is a local homeomorphism of the
universal cover `E × ℝ` of the mapping torus, as a developing map is. -/
theorem exists_isLocalHomeomorph_developingMap (h : IsDeckHolonomy o φ hp r) :
    ∃ D : E × ℝ → UpperHalfSpace, IsLocalHomeomorph D ∧
      ∀ (g : G) (x : E) (t : ℝ), D (g • x, t) = pslIsometry (r g) (D (x, t)) := by
  obtain ⟨K, D, -, hD, hr⟩ := h
  refine ⟨D, IsLocalHomeomorph.of_comp ?_
    K.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph D.continuous, fun g => (hr g).2⟩
  have e : K.proj ∘ ⇑D = MappingTorusB.mk φ ∘ Prod.map p id := funext fun y => hD y.1 y.2
  rw [e]
  exact (MappingTorusB.isPresentation_mk (φ := φ)).isCoveringMap.isLocalHomeomorph.comp
    fun y => by
      obtain ⟨f, hf, hpf⟩ := hp.isCoveringMap.isLocalHomeomorph y.1
      exact ⟨f.prod (OpenPartialHomeomorph.refl ℝ), ⟨hf, trivial⟩, by rw [hpf]; rfl⟩

/-- Property: the automorphism `α` of the deck group by which a lift `Φ` of the monodromy moves
the deck transformations changes the holonomy by a conjugation only. -/
theorem exists_conj_of_isDeckHolonomy (h : IsDeckHolonomy o φ hp r) {Φ : C(E, E)} {α : G ≃* G}
    (hΦ : ∀ a, p (Φ a) = φ (p a)) (hα : ∀ (g : G) (a : E), Φ (g • a) = α g • Φ a) :
    ∃ A, r.comp α.toMonoidHom = (MulAut.conj A).toMonoidHom.comp r := by
  obtain ⟨x₀, e, r₀, hr₀, he⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 h
  obtain ⟨A, hA⟩ := (hr₀.exists_conj_deck he hΦ hα).2
  exact ⟨A, MonoidHom.ext hA⟩

/-- Property: a generator of infinite order of the subgroup fixing a point of a set with finitely
many orbits that the monodromy permutes, as the punctures of the surface, goes to a parabolic. -/
theorem isParabolic_of_isDeckHolonomy (h : IsDeckHolonomy o φ hp r) {Φ : C(E, E)} {α : G ≃* G}
    (hΦ : ∀ a, p (Φ a) = φ (p a)) (hα : ∀ (g : G) (a : E), Φ (g • a) = α g • Φ a)
    {C : Type*} [MulAction G C] [Finite (MulAction.orbitRel.Quotient G C)] {Φc : C ≃ C}
    (hΦc : ∀ (g : G) (x : C), Φc (g • x) = α g • Φc x) {c : C} {g : G}
    (hgen : MulAction.stabilizer G c = Subgroup.zpowers g)
    (hinf : ∀ n : ℤ, g ^ n = 1 → n = 0) {M : SL(2, ℂ)}
    (hM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  obtain ⟨x₀, e, r₀, hr₀, he⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 h
  exact hr₀.isParabolic_deck_stabilizer he hΦ hα hΦc hgen hinf hM

end Properties

/-! ### The punctured plane -/

/-- Value: for the identity of the punctured plane the period `2 π i` of the exponential acts by
the translation by `1`, as the deck transformations of hyperbolic space over it. -/
theorem exists_isDeckHolonomy_punctured :
    ∃ r : periods →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsDeckHolonomy puncturedOrientation (Homeomorph.refl punctured)
          isQuotientCoveringMap_expCover r ∧
        r period = (translationMatrix 1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  obtain ⟨r₀, hr₀, hv⟩ := exists_puncturedHolonomy
  let f := MulEquiv.ofBijective
    (isQuotientCoveringMap_expCover.fundamentalGroupToMulOpposite expBase)
    ⟨isQuotientCoveringMap_expCover.fundamentalGroupToMulOpposite_injective expBase,
      isQuotientCoveringMap_expCover.fundamentalGroupToMulOpposite_surjective expBase⟩
  let r := r₀.comp ((MulEquiv.inv' periods).trans f.symm).toMonoidHom
  have he : ∀ γ, r (unop (f γ))⁻¹ = r₀ γ := fun γ => by
    show r₀ (f.symm (MulEquiv.inv' periods (unop (f γ))⁻¹)) = r₀ γ
    rw [show MulEquiv.inv' periods (unop (f γ))⁻¹ = f γ by simp, f.symm_apply_apply]
  refine ⟨r, isDeckHolonomy_of_isFibreHolonomy _ hr₀ he, ?_⟩
  have h1 := he (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop))
  rw [hv, show f _ = op period from fundamentalGroupToMulOpposite_puncturedLoop, unop_op,
    map_inv, inv_eq_iff_eq_inv] at h1
  rw [h1, ← QuotientGroup.mk_inv]
  refine congrArg _ (inv_eq_of_mul_eq_one_right ?_)
  rw [← translationMatrix_add_eq_mul, neg_add_cancel, translationMatrix_zero_eq]

/-- Non-example: the trivial homomorphism is no holonomy on the deck group. -/
theorem not_isDeckHolonomy_one :
    ¬ IsDeckHolonomy puncturedOrientation (Homeomorph.refl punctured)
      isQuotientCoveringMap_expCover
      (1 : periods →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun h => by
  have h1 : period = 1 := injective_of_isDeckHolonomy h rfl
  have h2 := congrArg (fun g : periods => ((Multiplicative.toAdd g : _) : ℂ)) h1
  simp [period, Complex.I_ne_zero, Real.pi_ne_zero] at h2

/-- Non-example: the reflection of the punctured plane has no holonomy on the deck group. -/
theorem not_isDeckHolonomy_reflection
    (r : periods →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬ IsDeckHolonomy puncturedOrientation conjPunctured isQuotientCoveringMap_expCover r := by
  intro h
  obtain ⟨x₀, e, r₀, hr₀, -⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 h
  exact not_isFibreHolonomy_reflection r₀ hr₀

/-! ### Peripheral deck transformations -/

section Component

variable {S Sbar E G : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  [TopologicalSpace E] [SimplyConnectedSpace E] [Group G] [MulAction G E] {p : E → S}
  {hp : IsQuotientCoveringMap p G} {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- Value: on a surface of genus `g` with `m + 1` punctures the deck group is free, and the
peripheral deck transformations are the conjugates of the powers of the words of the punctures in a
suitable basis: `m` generators, and the product of the commutators and of these generators. -/
theorem exists_basis_isPeripheralDeck {g m : ℕ} (hS : Surface.IsPuncturedSurface ι g (m + 1))
    (hp : IsQuotientCoveringMap p G) :
    ∃ e : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) ≃* G, ∀ a, IsPeripheralDeck hp a ↔
      ∃ (k : Fin (m + 1)) (n : ℤ) (b : G), a = b * e (Surface.peripheralWord g m k) ^ n * b⁻¹ :=
  exists_mulEquiv_isPeripheralDeck hS hp

/-- Property: on a punctured surface with an ideal triangulation the peripheral deck transformations
are those that fix a cusp of the universal cover. -/
theorem isPeripheralDeck_iff_exists_smul_eq {C κ : Type*} [CircularOrder C] [MulAction G C]
    {cusp : C → Filter E} {g₀ n : ℕ} (hS : Surface.IsPuncturedSurface ι g₀ n)
    (T : FareySet.IdealTriangulation G p cusp κ) (g : G) :
    IsPeripheralDeck T.isQuotientCoveringMap g ↔ ∃ c : C, g • c = c :=
  ⟨fun h => h.exists_smul_eq T, fun ⟨_, h⟩ => isPeripheralDeck_of_smul_eq hS T h⟩

omit [SimplyConnectedSpace E] in
/-- Property: a closed surface has no peripheral deck transformation. -/
theorem not_isPeripheralDeck_of_compactSpace [CompactSpace S] (g : G) :
    ¬ IsPeripheralDeck hp g :=
  not_isPeripheralDeck g

/-! ### The Fuchsian component -/

/-- Property: a Fuchsian homomorphism with parabolic punctures is in its component. -/
theorem isInFuchsianComponent_self (hr : Function.Injective r)
    (hpar : ∀ g : G, IsPeripheralDeck hp g → g ≠ 1 → ∀ M : SL(2, ℂ),
      (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
        (Matrix.SpecialLinearGroup.toGL M).IsParabolic)
    (hd : DiscreteTopology r.range)
    (hreal : ∀ g : G, ∃ M : SL(2, ℝ), (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) :
    IsInFuchsianComponent hp r :=
  ⟨r, hr, hd, hreal, mem_connectedComponentIn ⟨r, hr, hpar, rfl⟩⟩

/-- Property: a homomorphism in a Fuchsian component is injective and sends the peripheral deck
transformations, other than `1`, to parabolics. -/
theorem injective_and_isParabolic_of_isInFuchsianComponent (h : IsInFuchsianComponent hp r) :
    Function.Injective r ∧ ∀ g : G, IsPeripheralDeck hp g → g ≠ 1 → ∀ M : SL(2, ℂ),
      (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
        (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  obtain ⟨r₁, -, -, -, hmem⟩ := h
  obtain ⟨s, hs, hpar, he⟩ := connectedComponentIn_subset _ _ hmem
  obtain rfl : s = r := DFunLike.coe_injective he
  exact ⟨hs, hpar⟩

/-- Property: the condition passes to the conjugates, as it must for a holonomy that is defined up
to conjugation. -/
theorem isInFuchsianComponent_conj (h : IsInFuchsianComponent hp r)
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    IsInFuchsianComponent hp ((MulAut.conj A).toMonoidHom.comp r) := by
  obtain ⟨hinj, hpar⟩ := injective_and_isParabolic_of_isInFuchsianComponent h
  obtain ⟨r₁, h1, h2, h3, hmem⟩ := h
  refine ⟨r₁, h1, h2, h3, ?_⟩
  rw [connectedComponentIn_eq hmem]
  obtain ⟨P, rfl⟩ := QuotientGroup.mk_surjective A
  obtain ⟨a, rfl⟩ := fourShears_surjective P
  let Q : ℂ → SL(2, ℂ) := fun t => fourShears fun i => t * a i
  have hQ : Continuous fun t => (Q t : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    refine continuous_quot_mk.comp (continuous_induced_rng.2 (continuous_matrix fun i j => ?_))
    simp only [Q]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  let R : ℂ → (G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun t =>
    (MulAut.conj (Q t : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)).toMonoidHom.comp r
  have hR : Continuous fun t => (⇑(R t) : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
    continuous_pi fun g => (hQ.mul continuous_const).mul hQ.inv
  refine (isPreconnected_range hR).subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, ?_⟩
  · have hQ0 : Q 0 = 1 := Subtype.ext (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Q, coe_fourShears])
    ext g
    simp [R, hQ0]
  · rintro _ ⟨t, rfl⟩
    refine ⟨R t, (MulAut.conj _).injective.comp hinj, fun g hg hg1 M hM => ?_, rfl⟩
    have hp := hpar g hg hg1 ((Q t)⁻¹ * M * Q t) (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hM]
      simp [R, mul_assoc])
    rwa [map_mul, map_mul, map_inv, Matrix.GeneralLinearGroup.isParabolic_conj_iff'] at hp
  · simp [R, Q]

/-- Property: for a closed surface the space is that of all injective homomorphisms. -/
theorem isInFuchsianComponent_iff_of_compactSpace [CompactSpace S] :
    IsInFuchsianComponent hp r ↔
      ∃ r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        Function.Injective r₁ ∧ DiscreteTopology r₁.range ∧
        (∀ g : G, ∃ M : SL(2, ℝ), (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ g) ∧
        (⇑r : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
          {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
            Function.Injective s ∧ ⇑s = f} ⇑r₁ := by
  simp only [IsInFuchsianComponent, not_isPeripheralDeck_of_compactSpace, false_imp_iff,
    implies_true, true_and]

/-- Value: for a compact space with a free fundamental group of finite rank, as a compact surface
with boundary, the homomorphisms in a Fuchsian component are the injective ones. -/
theorem isInFuchsianComponent_iff_of_freeGroup [CompactSpace S] {X : Type*} [Finite X]
    (e : FreeGroup X ≃* G) : IsInFuchsianComponent hp r ↔ Function.Injective r :=
  ⟨fun h => (injective_and_isParabolic_of_isInFuchsianComponent h).1, fun h =>
    isInFuchsianComponent_iff_of_compactSpace.2 (exists_fuchsian_of_freeGroup e h)⟩

/-- Property: on a punctured surface with an ideal triangulation, an injective homomorphism with
parabolic punctures is in a Fuchsian component if and only if the product of the shear-bend
parameters of its equivariant map `z` of the cusps is `1`. -/
theorem isInFuchsianComponent_iff_prod_eq_one {C κ : Type*} [MulAction G C] [Countable G]
    [CircularOrder C] [Fintype κ] {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp κ) {g₀ n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g₀ n) (hr : Function.Injective r)
    (hpar : ∀ g : G, IsPeripheralDeck T.isQuotientCoveringMap g → g ≠ 1 → ∀ M : SL(2, ℂ),
      (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
        (Matrix.SpecialLinearGroup.toGL M).IsParabolic)
    {z : C → OnePoint ℂ} (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) {x : κ → ℂ}
    (hx : ∀ (e : κ) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    IsInFuchsianComponent T.isQuotientCoveringMap r ↔ ∏ e, x e = 1 := by
  have key (s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
      (∀ g : G, IsPeripheralDeck T.isQuotientCoveringMap g → g ≠ 1 → ∀ M : SL(2, ℂ),
        (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g →
          (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ↔ HasParabolicCusps C s :=
    ⟨fun h _ g hg => h g (isPeripheralDeck_of_smul_eq hS T hg), fun h g hg =>
      (hg.exists_smul_eq T).elim fun c hc => h c g hc⟩
  rw [← exists_fuchsian_iff_prod_eq_one T hS.isOfType hr ((key r).1 hpar) hz hx]
  simp only [IsInFuchsianComponent, key]

/-! ### The torus with one puncture and the sphere with four -/

/-- Example: the deck group of the torus with one puncture is the commutator subgroup of the
modular group, by an isomorphism for which the inclusion in `PSL(2, ℂ)` is in a Fuchsian
component. -/
theorem exists_isInFuchsianComponent_torus (hS : Surface.IsPuncturedSurface ι 1 1)
    (hp : IsQuotientCoveringMap p G) : ∃ e : G ≃* FareySet.Modular.torusGroup,
      IsInFuchsianComponent hp (torusInclusion.comp e.toMonoidHom) := by
  obtain ⟨e, he, -⟩ := exists_mulEquiv_torusGroup hS hp
  refine ⟨e, isInFuchsianComponent_self (torusInclusion_injective.comp e.injective)
    (fun g hg hg1 M hM => ?_) (discreteTopology_range_comp e discreteTopology_torusInclusion)
    fun g => exists_map_eq_torusInclusion (e g)⟩
  obtain ⟨c, hc⟩ := he g hg
  exact isParabolic_torusInclusion c (e g) hc (fun h => hg1 (e.map_eq_one_iff.1 h)) M hM

/-- Example: the deck group of the sphere with four punctures is free on three generators, by an
isomorphism for which a homomorphism by shears is in a Fuchsian component. -/
theorem exists_isInFuchsianComponent_sphere (hS : Surface.IsPuncturedSurface ι 0 4)
    (hp : IsQuotientCoveringMap p G) : ∃ e : G ≃* FreeGroup (Fin 3),
      IsInFuchsianComponent hp (SphereFour.sphereHom.comp e.toMonoidHom) := by
  obtain ⟨e, he⟩ := exists_mulEquiv_sphereFour hS hp
  refine ⟨e, isInFuchsianComponent_self (SphereFour.sphereHom_injective.comp e.injective)
    (fun g hg hg1 M hM => ?_)
    (discreteTopology_range_comp e SphereFour.discreteTopology_sphereHom)
    fun g => SphereFour.exists_map_eq_sphereHom (e g)⟩
  obtain ⟨c, hc⟩ := (he g).1 hg
  exact SphereFour.hasParabolicCusps_sphereHom c (e g) hc
    (fun h => hg1 (e.map_eq_one_iff.1 h)) M hM

/-- The conjugate of the torus group by the translation by `-i` is not real. -/
private theorem map_ne_conj_torusInclusion (M : SL(2, ℝ)) :
    (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ≠
        MulAut.conj (translationMatrix (-Complex.I) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (torusInclusion (freeGroupEquiv (FreeGroup.of 1))) := by
  intro hM
  have h0 : torusInclusion (freeGroupEquiv (FreeGroup.of 1)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (torusPair 1) : SL(2, ℂ)) := by
    rw [← FreeGroup.lift_apply_of (f := torusPair), ← coe_freeGroupEquiv]
    rfl
  rw [h0, MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul] at hM
  rcases map_eq_or_eq_neg hM with h | h <;>
  · have h1 := congrFun₂ (translationMatrix_neg_mul_mul_inv Complex.I
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (torusPair 1))) 0 0
    rw [h] at h1
    simpa [torusPair] using congrArg Complex.im h1

/-- Example: a homomorphism in a Fuchsian component that is not real. -/
theorem exists_isInFuchsianComponent_not_real (hS : Surface.IsPuncturedSurface ι 1 1)
    (hp : IsQuotientCoveringMap p G) : ∃ r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsInFuchsianComponent hp r ∧
        ¬ ∀ g : G, ∃ M : SL(2, ℝ), (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g := by
  obtain ⟨e, he⟩ := exists_isInFuchsianComponent_torus hS hp
  refine ⟨_, isInFuchsianComponent_conj he (translationMatrix (-Complex.I)), fun h => ?_⟩
  obtain ⟨M, hM⟩ := h (e.symm (freeGroupEquiv (FreeGroup.of 1)))
  refine map_ne_conj_torusInclusion M (hM.trans (congrArg (fun x => MulAut.conj _
    (torusInclusion x)) (e.apply_symm_apply _)))

/-- Non-example: the trivial homomorphism, unless the deck group is trivial. -/
theorem not_isInFuchsianComponent_one [Nontrivial G] :
    ¬ IsInFuchsianComponent hp (1 : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun h =>
  let ⟨_, _, hab⟩ := exists_pair_ne G
  hab ((injective_and_isParabolic_of_isInFuchsianComponent h).1 rfl)

/-- Non-example: a homomorphism of the group of the torus with one puncture that sends the loop
round the puncture to a hyperbolic element.  It is injective, and its image is the group of a
sphere with three punctures, which is real and discrete. -/
theorem exists_not_isInFuchsianComponent_torus (hS : Surface.IsPuncturedSurface ι 1 1)
    (hp : IsQuotientCoveringMap p G) : ∃ e : G ≃* FareySet.Modular.torusGroup,
      ¬ IsInFuchsianComponent hp (shearHom.comp e.toMonoidHom) := by
  obtain ⟨e, -, he⟩ := exists_mulEquiv_torusGroup hS hp
  refine ⟨e, fun h => ?_⟩
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective
    (shearHom ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆)
  refine not_isParabolic_shearHom hM ((injective_and_isParabolic_of_isInFuchsianComponent h).2
    _ he (fun h1 => ?_) M (hM.trans ?_))
  · exact absurd (coe_commutator.symm.trans
      (congrArg Subtype.val (e.symm.map_eq_one_iff.1 h1))) (by decide)
  · exact congrArg shearHom (e.apply_symm_apply _).symm

/-- Non-example: on the sphere with four punctures a homomorphism that is injective and real and
keeps the punctures parabolic.  It is joined to a Fuchsian one by injective homomorphisms, as the
group is free, but not by ones that keep the punctures parabolic. -/
theorem exists_not_isInFuchsianComponent_sphere (hS : Surface.IsPuncturedSurface ι 0 4)
    (hp : IsQuotientCoveringMap p G) :
    ∃ r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, Function.Injective r ∧
      (∀ g : G, ∃ M : SL(2, ℝ), (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) ∧
      (∀ g : G, IsPeripheralDeck hp g → g ≠ 1 → ∀ M : SL(2, ℂ),
        (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
          (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧ ¬ IsInFuchsianComponent hp r := by
  obtain ⟨e, he⟩ := exists_mulEquiv_sphereFour hS hp
  obtain ⟨r, hr, hreal, hpar, h⟩ := SphereFour.exists_notMem_connectedComponentIn
  refine ⟨r.comp e.toMonoidHom, hr.comp e.injective, fun g => hreal (e g),
    fun g hg hg1 M hM => ?_, fun ⟨r₁, h1, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := (he g).1 hg
    exact hpar c (e g) hc (fun h => hg1 (e.map_eq_one_iff.1 h)) M hM
  · have h5 := comp_mem_connectedComponentIn (C := SphereFour.Cusp) (e := e.symm.toMonoidHom)
      e.symm.injective (fun h c hc => (he _).2 ⟨c, by simpa using hc⟩) h4
    refine h (r₁.comp e.symm.toMonoidHom) (h1.comp e.symm.injective)
      (discreteTopology_range_comp e.symm h2) (fun g => h3 (e.symm g)) ?_
    convert h5 using 1
    ext g
    simp

/-- Non-example: a closed torus, which is not hyperbolic.  Its group has rank two and is
commutative, so it has no discrete faithful real image. -/
theorem not_isInFuchsianComponent_closedTorus (e : Multiplicative (ℤ × ℤ) ≃* G) :
    ¬ IsInFuchsianComponent hp r := fun ⟨r₁, h1, h2, h3, _⟩ =>
  not_real_of_discrete (r := r₁.comp e.toMonoidHom) (h1.comp e.injective)
    (discreteTopology_range_comp e h2) fun g => h3 (e g)

end Component

end DeckHolonomySanity

end Hyperbolic

end
