/-
Characters of coverings whose values are roots of a map to the circle.
-/
import Canon.Lemmas.Manifold.CircleClassRealisation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Roots of maps to the circle along a covering

Let a finite commutative group `G` act on `F` with quotient covering map `π : F → Q`, and let `χ`
be a character of `G` with values in the `N`-th roots of unity.  If the abelianised fundamental
group of `Q` is free, the composite of `χ` with the holonomy lifts to a homomorphism to `ℤ`; a
smooth map `u : Q → S¹` inducing it has an `N`-th root on `F` which transforms by `χ`.

## Main results

* `Knot.CassonGordon.exists_circle_root_of_addEquiv`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon

/-- Two homomorphisms out of a free abelian group of finite rank into a commutative group agree
when they agree on the basis. -/
theorem monoidHom_eq_of_eq_on_single {P A : Type*} [Group P] [CommGroup A] {r : ℕ}
    (e : Additive (Abelianization P) ≃+ (Fin r → ℤ)) {f g : P →* A}
    (h : ∀ i c, Additive.ofMul (Abelianization.of c) = e.symm (Pi.single i 1) → f c = g c) :
    f = g := by
  have hl : (Abelianization.lift f).toAdditive.comp e.symm.toAddMonoidHom =
      (Abelianization.lift g).toAdditive.comp e.symm.toAddMonoidHom := by
    refine AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int ?_
    obtain ⟨c, hc⟩ := Quot.exists_rep (e.symm (Pi.single i 1)).toMul
    have hc' : Additive.ofMul (Abelianization.of c) = e.symm (Pi.single i 1) := by
      rw [show Abelianization.of c = (e.symm (Pi.single i 1)).toMul from hc]
      rfl
    show Additive.ofMul (Abelianization.lift f (e.symm (Pi.single i 1)).toMul) =
      Additive.ofMul (Abelianization.lift g (e.symm (Pi.single i 1)).toMul)
    rw [← hc', toMul_ofMul, Abelianization.lift_apply_of, Abelianization.lift_apply_of,
      h i c hc']
  ext c
  have := DFunLike.congr_fun hl (e (Additive.ofMul (Abelianization.of c)))
  simpa using this

/-- A character with values in roots of unity, composed with a homomorphism on a group with free
abelianisation, is the exponential of a homomorphism to the integers. -/
theorem exists_monoidHom_int_exp_eq {P G : Type*} [Group P] [Group G] {r : ℕ}
    (e : Additive (Abelianization P) ≃+ (Fin r → ℤ)) (χ : G →* Circle) {N : ℕ} [NeZero N]
    (hN : ∀ g, χ g ^ N = 1) (hol : P → G) (f : P →* Circle) (hf : ∀ c, f c = χ (hol c)) :
    ∃ ψ : P →* Multiplicative ℤ,
      ∀ c, χ (hol c) = Circle.exp (((ψ c).toAdd : ℝ) * (2 * Real.pi) / N) := by
  have hroot : ∀ g, ∃ k : ℤ, χ g = Circle.exp ((k : ℝ) * (2 * Real.pi) / N) := fun g => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (χ g)
    have h1 : Circle.exp ((N : ℝ) * t) = 1 := by
      rw [← nsmul_eq_mul, Circle.exp_nsmul, ht, hN]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
    refine ⟨k, ?_⟩
    rw [← ht, ← hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
  choose rep hrep using fun i => Quot.exists_rep (e.symm (Pi.single i (1 : ℤ))).toMul
  choose k hk using fun i : Fin r => hroot (hol (rep i))
  let L : (Fin r → ℤ) →+ ℤ := ∑ i, (AddMonoidHom.mulRight (k i)).comp (Pi.evalAddMonoidHom _ i)
  let ψ : P →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicativeLeft (L.comp e.toAddMonoidHom)).comp Abelianization.of
  have hψ : ∀ c, (ψ c).toAdd = L (e (Additive.ofMul (Abelianization.of c))) := fun c => rfl
  let E : P →* Circle :=
    { toFun := fun c => Circle.exp (((ψ c).toAdd : ℝ) * (2 * Real.pi) / N)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, toAdd_mul, Int.cast_add, add_mul, add_div, Circle.exp_add] }
  refine ⟨ψ, fun c => (hf c).symm.trans (DFunLike.congr_fun (?_ : f = E) c)⟩
  refine monoidHom_eq_of_eq_on_single e fun i c hc => ?_
  have hrepc : Abelianization.of (rep i) = Abelianization.of c := by
    rw [show Abelianization.of (rep i) = (e.symm (Pi.single i (1 : ℤ))).toMul from hrep i, ← hc]
    rfl
  have hfrep : f c = f (rep i) := by
    rw [← Abelianization.lift_apply_of f, ← Abelianization.lift_apply_of f (rep i), hrepc]
  rw [hfrep, hf, hk i]
  show _ = Circle.exp _
  congr 3
  rw [hψ, hc, e.apply_symm_apply]
  simp [L, Pi.single_apply]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
  [CompactSpace Q]

/-- **A root transforming by the character.**  Over a compact connected manifold with free first
homology some smooth map to the circle has, on a finite abelian covering, an `N`-th root which
transforms by a given character with values in the `N`-th roots of unity. -/
theorem exists_circle_root_of_addEquiv [PathConnectedSpace Q] [LocallyPathConnectedSpace Q]
    (hQ : SemilocallySimplyConnected Q) {q₀ : Q} {r : ℕ}
    (e : Additive (Abelianization (FundamentalGroup Q q₀)) ≃+ (Fin r → ℤ))
    {G : Type*} [CommGroup G] {F : Type*} [TopologicalSpace F] [LocallyPathConnectedSpace F]
    [MulAction G F] {π : F → Q} (hπ : IsQuotientCoveringMap π G) (χ : G →* Circle)
    {N : ℕ} [NeZero N] (hN : ∀ g, χ g ^ N = 1) :
    ∃ u : C(Q, Circle), ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (u x : ℂ)) ∧
      ∃ z : C(F, Circle), (∀ (g : G) x, z (g • x) = χ g * z x) ∧ ∀ x, z x ^ N = u (π x) := by
  have := hπ.toContinuousConstSMul
  obtain ⟨x₀, hx₀⟩ := hπ.surjective q₀
  let e₀ : π ⁻¹' {q₀} := ⟨x₀, hx₀⟩
  let hol : FundamentalGroup Q q₀ → G := fun c => (hπ.fundamentalGroupToMulOpposite e₀ c).unop
  let f : FundamentalGroup Q q₀ →* Circle :=
    { toFun := fun c => χ (hol c)
      map_one' := by
        show χ (MulOpposite.unop _) = 1
        rw [map_one, MulOpposite.unop_one, map_one]
      map_mul' := fun a b => by
        show χ (MulOpposite.unop _) = χ (MulOpposite.unop _) * χ (MulOpposite.unop _)
        rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm] }
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_int_exp_eq e χ hN hol f fun _ => rfl
  obtain ⟨u, hus, hu⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := I) hQ ψ
  refine ⟨u, hus, ?_⟩
  -- the component of the chosen point
  set A : Set F := connectedComponent x₀
  have hAo : IsOpen A := isOpen_connectedComponent
  have : LocallyPathConnectedSpace A := hAo.locallyPathConnectedSpace
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let a₀ : A := ⟨x₀, mem_connectedComponent⟩
  let πA : C(A, Q) := ⟨fun a => π a, hπ.continuous.comp continuous_subtype_val⟩
  let pN : Circle → Circle := (· ^ N)
  have hp : IsQuotientCoveringMap pN (powMonoidHom (α := Circle) N).ker :=
    Circle.isQuotientCoveringMap_npow N
  obtain ⟨ζ₀, hζ₀⟩ := hp.surjective (u (π x₀))
  -- loops at the point and the real lifts of their images
  have hloop : ∀ {y : A} (γ : Path a₀ y) (hy : π y = q₀),
      ∃ (g : G) (Γ : C(unitInterval, ℝ)), g • x₀ = y ∧
        (∀ t, Circle.exp (Γ t) = u (π (γ t))) ∧
        χ g = Circle.exp ((Γ 1 - Γ 0) / N) := by
    intro y γ hy
    let δ : Path q₀ q₀ := (γ.map πA.continuous).cast hx₀.symm hy.symm
    set c : FundamentalGroup Q q₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : C(unitInterval, ℝ), ∀ t, Circle.exp (Γ t) = u (δ t) := by
      obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts (u.comp δ.toContinuousMap)
        (Circle.exp_surjective (u (δ 0))).choose (Circle.exp_surjective (u (δ 0))).choose_spec.symm
      exact ⟨Γ, fun t => congrFun hΓ t⟩
    refine ⟨hol c, Γ, ?_, hΓ, ?_⟩
    · have h := hπ.unop_fundamentalGroupToMulOpposite_smul (e := e₀) (γ := c)
      refine h.trans ?_
      have hm := hπ.isCoveringMap.monodromy_eq_of_map_eq (γ := Path.Homotopic.Quotient.mk δ)
        (ex := e₀) (ey := ⟨(y : F), hy⟩) (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))
      exact congrArg Subtype.val (hm (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)))
    · rw [hψ c]
      have hk := (Circle.fundamentalGroupEquiv_apply_eq_iff (δ.map u.continuous) Γ
        (fun t => hΓ t) (ψ c).toAdd).1 (by
          rw [ofAdd_toAdd, ← hu c]
          rfl)
      congr 1
      rw [hk]
      ring
  -- the root on the component
  obtain ⟨z₁, ⟨hz₁0, hz₁⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := u.comp πA) (a₀ := a₀) (e₀ := ζ₀) hζ₀ (by
      rintro _ ⟨c, rfl⟩
      obtain ⟨γ, rfl⟩ : ∃ γ : Path a₀ a₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = c :=
        Path.Homotopic.Quotient.mk_surjective c
      obtain ⟨g, Γ, hg, hΓ, hχ⟩ := hloop γ hx₀
      have hg1 : g = 1 := hπ.isCancelSMul.right_cancel _ _ x₀ (hg.trans (one_smul G x₀).symm)
      rw [hg1, map_one] at hχ
      let L : Path ζ₀ ζ₀ :=
        { toFun := fun t => Circle.exp ((Γ t - Γ 0) / N) * ζ₀
          source' := by simp
          target' := by simp [← hχ] }
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      show (Circle.exp ((Γ t - Γ 0) / N) * ζ₀) ^ N = u (π (γ t))
      rw [mul_pow, ← Circle.exp_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Circle.exp_sub, hΓ, hΓ, γ.source]
      rw [show ζ₀ ^ N = u (π (a₀ : F)) from hζ₀, div_mul_cancel])
  have hz₁' : ∀ a : A, z₁ a ^ N = u (π a) := fun a => congrFun hz₁ a
  -- a translation inside the component multiplies the root by the character
  have hAsmul : ∀ (g : G) (a b : A), g • (a : F) = b → z₁ b = χ g * z₁ a := by
    intro g a b hab
    let B : Set F := (fun x => g • x) '' A
    have hgA : ∀ x ∈ A, g • x ∈ A := fun x hx => by
      have h1 : IsConnected B :=
        isConnected_connectedComponent.image _ (continuous_const_smul g).continuousOn
      have h2 := h1.isPreconnected.subset_connectedComponent (x := (b : F)) ⟨a, a.2, hab⟩
      show g • x ∈ connectedComponent x₀
      rw [connectedComponent_eq b.2]
      exact h2 ⟨x, hx, rfl⟩
    let T : C(A, A) := ⟨fun x => ⟨g • (x : F), hgA x x.2⟩,
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
    let rt : C(A, Circle) := ⟨fun x => z₁ (T x) * (z₁ x)⁻¹,
      (z₁.continuous.comp T.continuous).mul z₁.continuous.inv⟩
    obtain ⟨γ⟩ : Nonempty (Path a₀ (T a₀)) := PathConnectedSpace.joined _ _
    obtain ⟨g', Γ, hg', hΓ, hχ⟩ := hloop γ ((hπ.map_smul g).trans hx₀)
    have hgg : g' = g := hπ.isCancelSMul.right_cancel _ _ x₀ hg'
    subst hgg
    have hz : ∀ t, z₁ (γ t) = Circle.exp ((Γ t - Γ 0) / N) * z₁ a₀ := by
      refine fun t => congrFun (hp.isCoveringMap.eq_of_comp_eq
        (g₁ := fun t => z₁ (γ t)) (g₂ := fun t => Circle.exp ((Γ t - Γ 0) / N) * z₁ a₀)
        (z₁.continuous.comp γ.continuous) (by fun_prop) ?_ 0 (by simp)) t
      funext s
      show z₁ (γ s) ^ N = (Circle.exp ((Γ s - Γ 0) / N) * z₁ a₀) ^ N
      rw [hz₁', mul_pow, hz₁', ← Circle.exp_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Circle.exp_sub, hΓ, hΓ, γ.source,
        div_mul_cancel]
    have h0 : rt a₀ = χ g' := by
      show z₁ (T a₀) * (z₁ a₀)⁻¹ = _
      rw [← γ.target, hz, hχ, mul_inv_cancel_right]
    have hconst : (rt : A → Circle) = fun _ => χ g' := by
      refine hp.isCoveringMap.eq_of_comp_eq rt.continuous continuous_const ?_ a₀ h0
      funext x
      show (z₁ (T x) * (z₁ x)⁻¹) ^ N = χ g' ^ N
      rw [mul_pow, inv_pow, hz₁', hz₁', hN, show π (T x : F) = π x from hπ.map_smul g',
        mul_inv_cancel]
    have h2 : z₁ (T a) * (z₁ a)⁻¹ = χ g' := congrFun hconst a
    rw [show T a = b from Subtype.ext hab] at h2
    exact mul_inv_eq_iff_eq_mul.1 h2
  -- the translates of the component cover
  have hcover : ∀ x : F, ∃ (g : G) (a : A), g • (a : F) = x := by
    intro x
    obtain ⟨γ⟩ : Nonempty (Path q₀ (π x)) := PathConnectedSpace.joined _ _
    let L := hπ.isCoveringMap.liftPath γ x₀ (γ.source.trans hx₀.symm)
    have hL1 : π (L 1) = π x := (congrFun (hπ.isCoveringMap.liftPath_lifts ..) 1).trans γ.target
    have hLA : L 1 ∈ A := (isPreconnected_range L.continuous).subset_connectedComponent
      ⟨0, hπ.isCoveringMap.liftPath_zero ..⟩ ⟨1, rfl⟩
    obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.1 hL1.symm
    exact ⟨g, ⟨L 1, hLA⟩, hg⟩
  choose gx ax hax using hcover
  let z : F → Circle := fun x => χ (gx x) * z₁ (ax x)
  have hzval : ∀ (g : G) (a : A), z (g • (a : F)) = χ g * z₁ a := by
    intro g a
    have h := hAsmul ((gx (g • (a : F)))⁻¹ * g) a (ax (g • (a : F))) (by
      rw [mul_smul, inv_smul_eq_iff, hax])
    show χ (gx (g • (a : F))) * z₁ (ax (g • (a : F))) = _
    rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel_left]
  have hzc : Continuous z := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have ho : IsOpen ((fun y => gx x • y) '' A) := (Homeomorph.smul (gx x)).isOpenMap A hAo
    have hmem : x ∈ (fun y => gx x • y) '' A := ⟨ax x, (ax x).2, hax x⟩
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hmem)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : ((fun y => gx x • y) '' A : Set F) =>
        χ (gx x) * z₁ ⟨(gx x)⁻¹ • (w : F), by
          obtain ⟨y, hy, hw⟩ := w.2
          rw [← hw, inv_smul_smul]
          exact hy⟩ :=
      continuous_const.mul (z₁.continuous.comp
        (((continuous_const_smul (gx x)⁻¹).comp continuous_subtype_val).subtype_mk _))
    convert hc using 1
    funext w
    show z w = _
    rw [← hzval, smul_inv_smul]
  refine ⟨⟨z, hzc⟩, fun g x => ?_, fun x => ?_⟩
  · show z (g • x) = χ g * z x
    conv_lhs => rw [← hax x, ← mul_smul, hzval, map_mul, mul_assoc]
  · show (χ (gx x) * z₁ (ax x)) ^ N = _
    rw [mul_pow, hN, one_mul, hz₁']
    conv_rhs => rw [← hax x, hπ.map_smul]

end Knot.CassonGordon
