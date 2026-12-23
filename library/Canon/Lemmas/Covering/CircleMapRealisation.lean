/-
Maps to the circle with prescribed winding numbers on a paracompact space.
-/
import Canon.Lemmas.Manifold.CircleClassRealisation
import Mathlib.Topology.PartitionOfUnity

/-!
# Maps to the circle with prescribed winding numbers

On a paracompact Hausdorff space that is path connected, locally path connected and semilocally
simply connected every homomorphism `π₁ → ℤ` is induced by a continuous map to the circle.  This
is the topological form of `Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq`: the sheet
numbers of the covering with holonomy `φ` are averaged by a continuous partition of unity.

## Main results

* `Circle.exists_equivariant_height`: the averaged sheet number.
* `Circle.exists_fundamentalGroupEquiv_map_eq`: the map to the circle.
-/

open Set Topology Filter
open scoped Real

universe u

namespace Circle

variable {M : Type u} [TopologicalSpace M] [ParacompactSpace M] [T2Space M]

/-- A covering of a paracompact Hausdorff space with deck transformations `ℤ` carries a continuous
real function that grows by `n` under the translation by `n`. -/
theorem exists_equivariant_height {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative ℤ) X] {p : X → M}
    (hp : IsQuotientCoveringMap p (Multiplicative ℤ)) :
    ∃ u : C(X, ℝ), ∀ (g : Multiplicative ℤ) a, u (g • a) = (g.toAdd : ℤ) + u a := by
  classical
  have := hp.toContinuousConstSMul
  choose V s hV hxV hs hps hsV using Manifold.exists_openSection hp
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  -- the sheet numbers
  let n : M → X → ℤ := fun i a =>
    if h : ∃ g : Multiplicative ℤ, g • s i (p a) = a then h.choose.toAdd else 0
  have hn : ∀ i a (g : Multiplicative ℤ), g • s i (p a) = a → n i a = g.toAdd := by
    intro i a g hg
    have hex : ∃ g : Multiplicative ℤ, g • s i (p a) = a := ⟨g, hg⟩
    have h : hex.choose = g :=
      hp.isCancelSMul.right_cancel _ _ (s i (p a)) (hex.choose_spec.trans hg.symm)
    simp only [n, dif_pos hex, h]
  have hdiv : ∀ i a, p a ∈ V i → ∃ g : Multiplicative ℤ, g • s i (p a) = a := fun i a ha =>
    hp.apply_eq_iff_mem_orbit.1 (hps i _ ha).symm
  let f : M → X → ℝ := fun i a => ρ i (p a) * (n i a : ℝ)
  have hfc : ∀ i, Continuous (f i) := by
    refine fun i => continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : p a ∈ V i
    · obtain ⟨g, hg⟩ := hdiv i a ha
      have ho : IsOpen ((fun b => g • b) '' (s i '' V i)) :=
        (Homeomorph.smul g).isOpenMap _ (hsV i)
      have hev : (fun b => ρ i (p b) * (n i a : ℝ)) =ᶠ[𝓝 a] f i := by
        filter_upwards [ho.mem_nhds ⟨_, mem_image_of_mem _ ha, hg⟩] with b hb
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hb
        have hpb : p (g • s i y) = y := (hp.map_smul g).trans (hps i y hy)
        simp only [f, hn i a g hg, hn i (g • s i y) g (by rw [hpb])]
      exact ((((ρ i).continuous.comp hp.continuous).mul continuous_const).continuousAt).congr hev
    · have h1 : p a ∉ tsupport (ρ i) := fun h => ha (hρ i h)
      have hev : (fun _ : X => (0 : ℝ)) =ᶠ[𝓝 a] f i := by
        filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds h1)] with b hb
        simp only [f, image_eq_zero_of_notMem_tsupport (hb : p b ∉ tsupport (ρ i)), zero_mul]
      exact continuousAt_const.congr hev
  have hlf : LocallyFinite fun i => Function.support (f i) := by
    refine (ρ.locallyFinite.preimage_continuous hp.continuous).subset fun i a ha h0 => ha ?_
    simp only [f, h0, zero_mul]
  refine ⟨⟨fun a => ∑ᶠ i, f i a, continuous_finsum hfc hlf⟩, fun g a => ?_⟩
  have hterm : ∀ i, f i (g • a) = f i a + (g.toAdd : ℤ) * ρ i (p a) := by
    intro i
    by_cases h0 : ρ i (p a) = 0
    · simp only [f, hp.map_smul g, h0, zero_mul, mul_zero, add_zero]
    · obtain ⟨g', hg'⟩ := hdiv i a (hρ i (subset_tsupport _ h0))
      simp only [f, hp.map_smul g, hn i a g' hg',
        hn i (g • a) (g * g') (by rw [hp.map_smul g, mul_smul, hg']), toAdd_mul]
      push_cast
      ring
  have hfin : (Function.support fun i => ρ i (p a)).Finite :=
    ρ.locallyFinite.point_finite (p a)
  change ∑ᶠ i, f i (g • a) = _ + ∑ᶠ i, f i a
  rw [finsum_congr hterm, finsum_add_distrib (hlf.point_finite a)
    (hfin.subset (Function.support_mul_subset_right _ _)), ← mul_finsum _ _,
    ρ.sum_eq_one (mem_univ _), mul_one, add_comm]

/-- **Every homomorphism to `ℤ` is a winding number.**  On a paracompact Hausdorff space that is
path connected, locally path connected and semilocally simply connected, a homomorphism
`π₁(M, x₀) → ℤ` is induced by a map to the circle. -/
theorem exists_fundamentalGroupEquiv_map_eq [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) {x₀ : M}
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) :
    ∃ f : C(M, Circle), ∀ γ,
      fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  obtain ⟨X, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp φ) hM
  obtain ⟨u, hu⟩ := exists_equivariant_height hp
  let h : C(X, Circle) := ⟨fun a => Circle.exp (2 * π * u a), by fun_prop⟩
  have hfac : Function.FactorsThrough h p := fun a b hab => by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hab
    change Circle.exp (2 * π * u (g • b)) = Circle.exp (2 * π * u b)
    rw [hu, mul_add, Circle.exp_add, mul_comm (2 * π) ((g.toAdd : ℤ) : ℝ),
      Circle.exp_int_mul_two_pi, one_mul]
  let f : C(M, Circle) := hp.toIsQuotientMap.lift (f := ⟨p, hp.continuous⟩) h hfac
  have hf : ∀ a, f (p a) = Circle.exp (2 * π * u a) := fun a =>
    DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp (f := ⟨p, hp.continuous⟩) h hfac) a
  refine ⟨f, fun γ => ?_⟩
  obtain ⟨γ', rfl⟩ : ∃ γ' : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') = γ :=
    Path.Homotopic.Quotient.mk_surjective γ
  have hmon : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) • e.1 =
      hp.isCoveringMap.monodromy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) e := by
    have h := hp.unop_fundamentalGroupToMulOpposite_smul (e := e)
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))
    rw [he] at h
    exact h
  set L := hp.isCoveringMap.liftPath γ' e.1 (γ'.source.trans e.2.symm) with hL
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun τ => 2 * π * u (L τ), continuous_const.mul (u.continuous.comp L.continuous)⟩
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ'.map f.continuous) Γ (fun τ => ?_)
    (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))).toAdd).2 ?_
  · show Circle.exp (2 * π * u (L τ)) = f (γ' τ)
    rw [← hf]
    exact congrArg f (congrFun (hp.isCoveringMap.liftPath_lifts ..) τ)
  · show 2 * π * u (L 1) = 2 * π * u (L 0) + _
    have h1 : L 1 = φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) • e.1 := hmon.symm
    rw [h1, hu, hp.isCoveringMap.liftPath_zero]
    ring

end Circle
