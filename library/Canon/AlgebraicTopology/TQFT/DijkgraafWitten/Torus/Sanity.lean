import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Torus
import Canon.Lemmas.ComplementaryLemmas.PantsTimesCircle
import Canon.RepresentationTheory.FiniteGroup.ProjectiveCharacter
import Mathlib.Topology.Metrizable.Urysohn

open Set Complex groupCohomology DijkgraafWitten
open scoped Manifold ContDiff Real

noncomputable section

universe u

namespace DijkgraafWittenTorusSanity

variable {G : Type*} [Group G]

/-- A marked `Y × S¹` is metrizable: it is a compact manifold, with the Hausdorff condition. -/
theorem metrizableSpace_carrier (P : MarkedPantsTimesCircle.{u}) :
    TopologicalSpace.MetrizableSpace P.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) P.carrier
  TopologicalSpace.metrizableSpace_of_t3_secondCountable P.carrier

/-- The product of the pair of pants and the circle has the data of a marked `Y × S¹`. -/
theorem exists_homeomorph_pants_prod_circle :
    ∃ P : MarkedPantsTimesCircle.{0},
      Nonempty (P.carrier ≃ₜ BordismB.pants.carrier × Circle) := by
  obtain ⟨x₀, loop, B, h⟩ := ComplementaryLemmas.PantsTimesCircle.exists_isMarking
  exact ⟨{
    carrier := ComplementaryLemmas.PantsTimesCircle.Carrier
    orientation := SharedLemmasB.OrientedThreeManifolds.signsEquiv.symm
      (BordismB.CircleBordism.orientation BordismB.pants)
    base := x₀
    loop := loop
    bijective_loop := h.bijective
    boundary := B
    pairwise_disjoint_boundary := h.disjoint
    iUnion_range_boundary := h.iUnion_range
    loop_mem_range_boundary := h.mem_range
    loop_fibre_mem_range_boundary := h.fibre_mem_range },
    ⟨ComplementaryLemmas.PantsTimesCircle.ofProd.symm⟩⟩

/-- Two bundles on `Y × S¹` with the same restrictions to the three boundary tori agree: the
marked loops `a₁`, `a₂`, `z` are peripheral. -/
theorem hom_ext_of_comp_restrict (P : MarkedPantsTimesCircle.{u})
    {ρ ρ' : FundamentalGroup.Concat P.carrier P.base →* G}
    (hρ : ∀ i, ρ.comp (P.boundary i).restrict = ρ'.comp (P.boundary i).restrict) :
    ρ = ρ' := by
  have key : ∀ i x, x ∈ (P.boundary i).restrict.range → ρ x = ρ' x := by
    rintro i _ ⟨y, rfl⟩
    exact DFunLike.congr_fun (hρ i) y
  have hF : (ρ.comp P.loop).comp (MonoidHom.inl _ _) =
      (ρ'.comp P.loop).comp (MonoidHom.inl _ _) :=
    FreeGroup.ext_hom _ _ (by
      rw [Fin.forall_fin_two]
      exact ⟨key 0 _ (P.loop_mem_range_boundary 0), key 1 _ (P.loop_mem_range_boundary 1)⟩)
  have hZ : (ρ.comp P.loop).comp (MonoidHom.inr _ _) =
      (ρ'.comp P.loop).comp (MonoidHom.inr _ _) :=
    MonoidHom.ext_mint (key 0 _ (P.loop_fibre_mem_range_boundary 0))
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨w, n⟩, rfl⟩ := P.bijective_loop.2 x
  rw [show ((w, n) : FreeGroup (Fin 2) × Multiplicative ℤ) = (w, 1) * (1, n) by simp,
    map_mul, map_mul, map_mul]
  exact congr_arg₂ (· * ·) (DFunLike.congr_fun hF w) (DFunLike.congr_fun hZ n)

variable {M : Type*} [CommGroup M]

/-- (6.36): the character `ε_h(k) = c_g(h,k) c_g(k,h)⁻¹` of the stabilizer cocycle `c_g` is the
3-torus action `W(g, h, k)`. -/
theorem stabilizerChar_stabilizerCocycle (α : G → G → G → M) (g h : G)
    (k : Subgroup.centralizer ({h} : Set G)) :
    stabilizerChar (stabilizerCocycle α g) h k = threeTorusAction α g h k := by
  apply Additive.ofMul.injective
  simp only [stabilizerChar, stabilizerCocycle, threeTorusAction, ofMul_mul, ofMul_div]
  abel

/-- (6.33): under `α ↦ α · δβ`, `c_h(x, y) ↦ c_h(x, y) · β_h(x) β_h(y) β_h(xy)⁻¹` on `N_h`. -/
theorem stabilizerCocycle_gauge (α : G → G → G → M) (β : G × G → M) (h x y : G)
    (hx : Commute x h) (hy : Commute y h) :
    stabilizerCocycle (fun a b c => α a b c * (β (b, c) * β (a, b * c) / (β (a * b, c) * β (a, b))))
        h (x, y) =
      stabilizerCocycle α h (x, y) * (stabilizerGaugeCochain β h x *
        stabilizerGaugeCochain β h y / stabilizerGaugeCochain β h (x * y)) := by
  simp only [stabilizerCocycle, stabilizerGaugeCochain]
  rw [hx.eq, hy.eq]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

omit [Group G] in
/-- A symmetric 2-cochain induces the trivial 1-cochain: `β(g,h) = β(h,g)` gives `β_h = 1`. -/
theorem stabilizerGaugeCochain_of_symm (β : G × G → M) (hβ : ∀ a b, β (a, b) = β (b, a))
    (h g : G) : stabilizerGaugeCochain β h g = 1 := by
  rw [stabilizerGaugeCochain, hβ, div_self']

omit [Group G] in
/-- `W(g, h, k)` is invariant under the cyclic permutation `(g, h, k) ↦ (h, k, g)`. -/
theorem threeTorusAction_cyclic (α : G → G → G → M) (g h k : G) :
    threeTorusAction α g h k = threeTorusAction α h k g := by
  apply Additive.ofMul.injective
  simp only [threeTorusAction, ofMul_mul, ofMul_div]
  abel

omit [Group G] in
/-- A transposition inverts `W`: `W(g, h, k) W(h, g, k) = 1`. -/
theorem threeTorusAction_mul_swap (α : G → G → G → M) (g h k : G) :
    threeTorusAction α g h k * threeTorusAction α h g k = 1 := by
  apply Additive.ofMul.injective
  simp only [threeTorusAction, ofMul_mul, ofMul_div, ofMul_one]
  abel

/-- Trivial stabilizer cocycles are trivialised by `κ = 1`. -/
theorem isTrivializingPhase_one :
    IsTrivializingPhase (fun (_ : G) (_ : G × G) => (1 : M)) fun _ _ => 1 := by
  intro g h k _ _
  simp

/-- On the trivial group, a constant phase `κ = t` trivialises the constant cocycle `c = t`
(`c(1,1) = κ(1) κ(1) κ(1)⁻¹`). -/
theorem isTrivializingPhase_const_unit :
    IsTrivializingPhase (fun (_ : Unit) (_ : Unit × Unit) => Multiplicative.ofAdd (1 : ℤ))
      fun _ _ => Multiplicative.ofAdd (1 : ℤ) := by
  intro g h k _ _
  simp

/-- Non-instance: the cocycle `c = -1` on the trivial group is not trivialised by `κ = 1`. -/
theorem not_isTrivializingPhase_neg_one :
    ¬ IsTrivializingPhase (fun (_ : Unit) (_ : Unit × Unit) => (-1 : ℤˣ)) fun _ _ => 1 := by
  intro hκ
  have := hκ () () () (Commute.refl _) (Commute.refl _)
  simp at this

omit [Group G] in
/-- `σ(g|h) = σ(h|g)`. -/
theorem torusPhase_comm (κ : G → G → M) (g h : G) : torusPhase κ g h = torusPhase κ h g :=
  mul_comm _ _

/-- The phases `κ_a(b) = e^{πi k ab/N²}` of `ℤ_N`. -/
def cyclicPhase (N : ℕ) (k : ℤ) (a b : Multiplicative (ZMod N)) : ℂˣ :=
  Units.mk0 (cexp (π * I * k * ((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val : ℕ)
    / (N : ℂ) ^ 2)) (Complex.exp_ne_zero _)

/-- For `ℤ_N`, `κ_a(b) = e^{πi k ab/N²}` gives `σ(a|b) = e^{2πi k ab/N²}`, the gauge-fixed
orbifold phase (5.108). -/
theorem torusPhase_cyclicPhase (N : ℕ) [NeZero N] (k : ℤ) (a b : Multiplicative (ZMod N)) :
    torusPhase (cyclicPhase N k) a b = Orbifold.cyclicCocycle N k a b := by
  apply Units.ext
  simp only [torusPhase, cyclicPhase, Orbifold.cyclicCocycle, Units.val_mul, Units.val_mk0]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The additive group `ℤ` is equivalent to the subgroup of `ℝ` of integer multiples of `2π`,
by `n ↦ n • 2π`. -/
def intEquivZMultiplesTwoPi : ℤ ≃+ AddSubgroup.zmultiples (2 * π) :=
  AddEquiv.ofBijective (zmultiplesHom _ ⟨2 * π, AddSubgroup.mem_zmultiples _⟩) ⟨by
    intro m n h
    have h' := congrArg Subtype.val h
    simp only [zmultiplesHom_apply, AddSubgroup.coe_zsmul, zsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ (by positivity) h', by
    rintro ⟨x, k, rfl⟩
    exact ⟨k, rfl⟩⟩

/-- `π₁(S¹) ≅ ℤ`: the fundamental group of the circle at `1`, in the loop-concatenation order
that `MarkedPantsTimesCircle.loop` uses, is infinite cyclic, through the covering `θ ↦ e^{iθ}`.
Catalogue: qt-def-the-function-c-h-associated-to-the-pair-of-pants-times-the-c. -/
theorem nonempty_fundamentalGroupConcat_circle_mulEquiv_int :
    Nonempty (FundamentalGroup.Concat Circle 1 ≃* Multiplicative ℤ) :=
  ⟨((MulEquiv.op (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
      ⟨0, Circle.exp_zero⟩)).trans (MulEquiv.opOp _).symm).trans
    (AddEquiv.toMultiplicative intEquivZMultiplesTwoPi.symm)⟩

end DijkgraafWittenTorusSanity
