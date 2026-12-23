/-
The kernel of the Johnson homomorphism from the stabiliser of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.Casson.Morita.Proofs.JohnsonKernel.SeparatingTwistValue
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistRealisation
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Surface.Wajnryb.Proofs.Twists.Smooth

/-!
# The kernel of the Johnson homomorphism from the stabiliser

A mapping class in the kernel moves every loop at the boundary only within the third term of the
lower central series.  When the mapping classes are the automorphisms fixing the surface word, the
image of the separating twists is a normal subgroup with the twists of the first handles; so if
every such subgroup holds the automorphisms trivial modulo the third term, the kernel is generated
by the separating twists.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.prod_mem_lowerCentralSeries_two`: products of commutators
  with wedge sum zero;
* `FiniteTypeFoundations.JohnsonKernel.apply_mul_inv_mem_of_isJohnsonValue_zero`: the value zero;
* `FiniteTypeFoundations.JohnsonKernel.normal_separatingTwistSubgroup`: normality;
* `FiniteTypeFoundations.JohnsonKernel.handleTwist_mem_map`: the twists of the first handles;
* `FiniteTypeFoundations.JohnsonKernel.map_ker_le_separatingTwistSubgroup`: the reduction.
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff commutatorElement IsMulCommutative

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (frameHom handleTwist Aut)

variable {g : ℕ}

/-- A conjugate of a separating twist is a separating twist, so their subgroup is normal. -/
theorem normal_separatingTwistSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (o : Manifold.Orientation I S) : (Surface.separatingTwistSubgroup o).Normal := by
  constructor
  intro φ hφ ψ
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective ψ
  induction hφ using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c, ⟨γ, hγ, hγc⟩, ⟨x, hxc, hsep⟩, hf⟩ := hy
    have h := Surface.isPositiveDehnTwist_image hf u
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
    refine Subgroup.subset_closure ⟨_, ⟨_, (u : S ≃ₜ S).isEmbedding.comp hγ, ?_⟩,
      ⟨_, mem_image_of_mem _ hxc, fun hc => hsep ?_⟩, h⟩
    · rw [range_comp, hγc]
    · have hK : (u : S ≃ₜ S) '' connectedComponent x = connectedComponent ((u : S ≃ₜ S) x) := by
        simpa [connectedComponentIn_univ] using
          (u : S ≃ₜ S).image_connectedComponentIn (mem_univ x)
      rwa [← hK, ← image_sdiff (u : S ≃ₜ S).injective, Homeomorph.isPreconnected_image] at hc
  | one => simp
  | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
  | inv a _ ha => simpa [mul_assoc] using inv_mem ha

open Surface.Johnson in
/-- The bracket of the quotient by the third term factors through the exterior algebra. -/
theorem exists_bracketLift (g : ℕ) :
    ∃ Ψ : ExteriorAlgebra ℤ (Homology g) →ₗ[ℤ] Values g,
      ∀ a b, Ψ (ExteriorAlgebra.ι ℤ (expo a) * ExteriorAlgebra.ι ℤ (expo b)) =
        bracket (expo a) (expo b) := by
  have hsurj : Surjective (expo (g := g)) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨1, expo_one⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x * y, expo_mul x y⟩
    | single x k => exact ⟨FreeGroup.of x ^ k, by simp [expo, FreeGroup.exponentVector]⟩
  have hB : ∀ x, bracket (g := g) x x = 0 := fun x => by
    obtain ⟨a, rfl⟩ := hsurj x
    refine Additive.toMul.injective (Subtype.ext ?_)
    change val _ = val _
    rw [← cls_commutator, commutatorElement_self, map_one, val_zero]
  let B : Homology g [⋀^Fin 2]→ₗ[ℤ] Values g :=
    { toFun := fun v => bracket (v 0) (v 1)
      map_update_add' := fun v i x y => by fin_cases i <;> simp
      map_update_smul' := fun v i r x => by fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j hv hij => by fin_cases i <;> fin_cases j <;> simp_all }
  let F : ∀ i, Homology g [⋀^Fin i]→ₗ[ℤ] Values g
    | 2 => B
    | _ => 0
  refine ⟨ExteriorAlgebra.liftAlternating F, fun a b => ?_⟩
  have h := ExteriorAlgebra.liftAlternating_apply_ιMulti F (R := ℤ) ![expo a, expo b]
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

open Surface.Johnson in
/-- **The wedge detects commutators.**  A product of commutators whose wedges in the free abelian
quotient sum to zero lies in the third term of the lower central series. -/
theorem prod_mem_lowerCentralSeries_two {A : Type*} [AddCommGroup A] [Module ℤ A]
    (hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A) (c : Module.Basis (Fin g ⊕ Fin g) ℤ A)
    (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x) {n : ℕ}
    (y z : Fin n → FreeGroup (Fin g ⊕ Fin g))
    (h : ∑ i, ExteriorAlgebra.ι ℤ (hF (y i)).toAdd * ExteriorAlgebra.ι ℤ (hF (z i)).toAdd = 0) :
    (List.ofFn fun i => ⁅y i, z i⁆).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := by
  have hexpo : ∀ u, (c.repr : A →ₗ[ℤ] Homology g) (hF u).toAdd = expo u := fun u => by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x => rw [LinearEquiv.coe_coe, hc, Module.Basis.repr_self, expo_of]
    | inv_of x ih => rw [map_inv, toAdd_inv, map_neg, ih, expo_inv]
    | mul a b ha hb => rw [map_mul, toAdd_mul, map_add, ha, hb, expo_mul]
  obtain ⟨Ψ, hΨ⟩ := exists_bracketLift g
  have hsum : ∑ i, bracket (expo (y i)) (expo (z i)) = 0 := by
    have h2 := congrArg (fun e => Ψ (ExteriorAlgebra.map (c.repr : A →ₗ[ℤ] Homology g) e)) h
    simp only [map_sum, map_mul, ExteriorAlgebra.map_apply_ι, hexpo, hΨ, map_zero] at h2
    exact h2
  have hprod : ∀ (n : ℕ) (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)),
      cls (List.ofFn fun i => ⁅y i, z i⁆).prod = val (∑ i, bracket (expo (y i)) (expo (z i))) := by
    intro n y z
    induction n with
    | zero => rw [List.ofFn_zero, List.prod_nil, map_one, Finset.univ_eq_empty, Finset.sum_empty,
        val_zero]
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, map_mul, cls_commutator, ih, Fin.sum_univ_succ, val_add]
  refine (QuotientGroup.eq_one_iff _).1 ?_
  show cls (g := g) _ = 1
  rw [hprod, hsum, val_zero]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- **A map with Johnson value zero moves loops within the third term.** -/
theorem apply_mul_inv_mem_of_isJohnsonValue_zero (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) [T2Space S]
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (f : FundamentalGroup S x₀ →* FundamentalGroup S x₀)
    (hf : Surface.IsJohnsonValue
      (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
        Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q
      (fun x => MulOpposite.op (f x.unop)) 0) (a : FundamentalGroup S x₀) :
    f a * a⁻¹ ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2 := by
  obtain ⟨E, hF, c, k, -, hc, -, hiff⟩ := exists_wordClasses hS hg hx₀ hQ
  obtain ⟨n, y, z, hy, hsum⟩ := (hiff f 0).1 hf (E a)
  rw [Submodule.coe_zero, map_zero] at hsum
  have h := mul_mem hy (prod_mem_lowerCentralSeries_two hF c hc y z hsum)
  rw [inv_mul_cancel_right] at h
  replace h : E (f (E.symm (E a))) * (E a)⁻¹ ∈ _ := h
  rw [E.symm_apply_apply] at h
  have h' := Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top h
  rwa [map_mul, map_inv, MulEquiv.coe_toMonoidHom, E.symm_apply_apply, E.symm_apply_apply] at h'

/-- **The twists of the first handles are images of separating twists.** -/
theorem handleTwist_mem_map [T2Space S] (hS : Surface.IsOfType S g 1 0) (c : C(Circle, S))
    (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S) (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hγ : ∀ t, FundamentalGroup.circleLoop c t ∈ (𝓡∂ 2).boundary S)
    (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)))
      = Surface.surfaceRelator g)
    (hsurj : Surjective (frameHom o hx₀ E (FundamentalGroup.circleLoop c) hγ hE))
    (n m : ℕ) (hnm : n + m = g) :
    (hnm ▸ handleTwist n m) ∈ (Surface.separatingTwistSubgroup o).map
      (frameHom o hx₀ E (FundamentalGroup.circleLoop c) hγ hE) := by
  subst hnm
  obtain ⟨e, f, σ, he, hf, hft⟩ := exists_frame_handleTwist o hS c hci hcr
  set Φ := frameHom o hx₀ E (FundamentalGroup.circleLoop c) hγ hE
  let β : wordStabilizer (n + m) := ⟨e.trans E, by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    show E (e _) = _
    rw [he]
    exact hE⟩
  have hconj : Φ (QuotientGroup.mk f) = β * handleTwist n m ^ (σ : ℤ) * β⁻¹ :=
    Subtype.ext (MulEquiv.ext fun x => by
      obtain ⟨u, rfl⟩ := (e.trans E).surjective x
      rw [MoritaCore.frameHom_mk, MulEquiv.trans_apply, E.symm_apply_apply,
        hft (f.2.1.2 _ hx₀) u]
      simp [β, MulAut.mul_apply])
  have hN : ((Surface.separatingTwistSubgroup o).map Φ).Normal :=
    (normal_separatingTwistSubgroup o).map Φ hsurj
  have hσ : handleTwist n m ^ (σ : ℤ) ∈ (Surface.separatingTwistSubgroup o).map Φ := by
    have h := hN.conj_mem _ (Subgroup.mem_map_of_mem Φ hf) β⁻¹
    rw [hconj] at h
    simpa [mul_assoc] using h
  have h := Subgroup.zpow_mem _ hσ (σ : ℤ)
  rwa [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at h

/-- **The kernel of the Johnson homomorphism consists of separating twists**, when every frame
reads the mapping classes as all automorphisms fixing the surface word and a normal subgroup with
the twists of the first handles holds the automorphisms trivial modulo the third term. -/
theorem map_ker_le_separatingTwistSubgroup [T2Space S] (hS : Surface.IsOfType S g 1 0)
    (hg : 1 ≤ g) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3 (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (hbij : ∀ (c : C(Circle, S)), Injective c → range c = (𝓡∂ 2).boundary S →
      ∀ (hx : c 1 ∈ (𝓡∂ 2).boundary S)
        (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
        (hγ : ∀ t, FundamentalGroup.circleLoop c t ∈ (𝓡∂ 2).boundary S)
        (hE : E (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))) = Surface.surfaceRelator g),
        Bijective (frameHom o hx E (FundamentalGroup.circleLoop c) hγ hE))
    (hT : ∀ N : Subgroup (wordStabilizer g), N.Normal →
      (∀ n m (e : n + m = g), (e ▸ handleTwist n m) ∈ N) →
      ∀ θ : wordStabilizer g, (∀ u, (θ : Aut g) u * u⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) → θ ∈ N) :
    τ.ker.map (Surface.torelliGroup o).subtype ≤ Surface.separatingTwistSubgroup o := by
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨Q, hQ, hval⟩ := hτ
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  have hmove := apply_mul_inv_mem_of_isJohnsonValue_zero hS hg hx₀ hQ
    (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)) (by
      have h := hval φ f hf
      rwa [MonoidHom.mem_ker.1 hφ, toAdd_one] at h)
  obtain ⟨E, c, hc, hci, hcr, hE, -⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  subst hc
  have hγ : ∀ t, FundamentalGroup.circleLoop c t ∈ (𝓡∂ 2).boundary S := fun t => by
    rw [← hcr]
    exact ⟨_, rfl⟩
  obtain ⟨hinj, hsurj⟩ := hbij c hci hcr hx₀ E hγ hE
  set Φ := frameHom o hx₀ E (FundamentalGroup.circleLoop c) hγ hE
  obtain ⟨ψ, hψ, hψΦ⟩ := hT _
    ((normal_separatingTwistSubgroup o).map Φ hsurj)
    (handleTwist_mem_map hS c hci hcr hx₀ E hγ hE hsurj) (Φ φ) fun u => by
    rw [← hf]
    show E (_) * u⁻¹ ∈ _
    have h := Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top (hmove (E.symm u))
    rwa [map_mul, map_inv, MulEquiv.coe_toMonoidHom, E.apply_symm_apply] at h
  show (φ : Surface.Mod o (∅ : Set S)) ∈ _
  rw [← hinj hψΦ]
  exact hψ

end FiniteTypeFoundations.JohnsonKernel

end
