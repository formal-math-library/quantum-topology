/-
The Johnson homomorphism exists for every positive genus and vanishes on separating twists.
-/
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistSideFrame
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.BandFlip
import Canon.Lemmas.FiniteTypeFoundations.Regluing.SeparatingSide
import Canon.Lemmas.FiniteTypeFoundations.Torelli.SeparatingTwist
import Canon.Surface.JohnsonHomomorphism.Proofs

/-!
# The Johnson homomorphism on separating twists

The assembly of Johnson's homomorphism from a boundary word basis works in every positive genus.
A separating twist is, in a frame of the fundamental group at the boundary, the conjugation of
some of the handles by a product of commutators and the identity on the others, so it moves every
loop only within the third term of the lower central series, and its value is zero.

## Main results

* `existsUnique_isJohnsonHomomorphism`: existence and uniqueness for `g ≥ 1`;
* `mapOfEq_mul_inv_mem_lowerCentralSeries`: a separating twist modulo the third term;
* `exists_wordClasses`: Johnson values read on a free group;
* `separatingTwistSubgroup_le_map_ker`: the separating twists are in the kernel.
-/

open Set Topology Function AlgebraicTopology
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open private existsUnique_and_surjective_of_basis exists_basis_of_symplectic from
  Canon.Surface.JohnsonHomomorphism.Proofs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- **The Johnson homomorphism exists and is unique** in every positive genus. -/
theorem existsUnique_isJohnsonHomomorphism (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃! τ, Surface.IsJohnsonHomomorphism o x₀ hx₀ τ := by
  have := hS.pathConnectedSpace
  obtain ⟨E, b, hb, hbi, hrange, hE, hreal⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o b hbi hrange hb E hE
  exact (existsUnique_and_surjective_of_basis o hx₀ E
    ((FundamentalGroup.circleLoop b).cast hb.symm hb.symm)
    (fun t => by rw [← hrange]; exact ⟨_, rfl⟩) hE hreal Q hQ huniq hk hQv).1

/-- A product of commutators lies in the derived term. -/
theorem surfaceRelator_mem_lowerCentralSeries (n : ℕ) :
    Surface.surfaceRelator n ∈
      (⊤ : Subgroup (FreeGroup (Fin n ⊕ Fin n))).lowerCentralSeries 1 := by
  rw [Surface.surfaceRelator]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

omit [T2Space S] in
/-- **A separating twist moves loops at the boundary within the third term** of the lower
central series. -/
theorem mapOfEq_mul_inv_mem_lowerCentralSeries (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}
    (hb : BandTwist.IsHeight b h) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b p)) {f : C(S, S)}
    (hfb : ∀ p, f (b p) = b (Surface.AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range b → f x = x) (hfx : f x₀ = x₀) (a : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq f hfx a * a⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2 := by
  obtain ⟨b', h', hb', hsm', hbij', hbd, hfb', hfo'⟩ :=
    BandTwist.exists_height_nonpos_boundary hb hsm hbij (Regluing.isPreconnected_boundary hS) f
      hfb hfo
  obtain ⟨-, δ, hδ, hδi, hrange, -, -⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  subst hδ
  let δA : C(Circle, {x | h' x ≤ 1 / 6}) :=
    ⟨fun z => ⟨δ z, (hbd _ (hrange ▸ mem_range_self z)).trans (by norm_num)⟩,
      δ.continuous.subtype_mk _⟩
  obtain ⟨n, k, e, ς, P, -, -, -, -, -, -, htw⟩ := BandTwist.exists_separating_frame o hS hb'
    hsm' hbij' hbd δA (fun z w hzw => hδi (congrArg Subtype.val hzw))
    fun z => hrange ▸ mem_range_self z
  have hfb'' : ∀ p, f (b' p) = b' (Surface.AnnulusTwist.twist ((1 : ℤ) : ℝ) p) := fun p => by
    rw [Int.cast_one, hfb']
  obtain ⟨hfirst, hlast⟩ := htw 1 f hfb'' hfo' hfx
  let L := (⊤ : Subgroup (FundamentalGroup S (δ 1))).lowerCentralSeries 2
  let q := QuotientGroup.mk' L
  suffices hq : q.comp ((FundamentalGroup.mapOfEq f hfx).comp e.toMonoidHom) =
      q.comp e.toMonoidHom by
    obtain ⟨w, rfl⟩ := e.surjective a
    refine (QuotientGroup.eq_one_iff _).1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
    exact DFunLike.congr_fun hq w
  -- the conjugating word is central modulo the third term
  set C := e (SeparatingFrame.firstHandles n k
    (Surface.surfaceRelator n ^ (-((ς : ℤ) * 1)))) with hC
  have hcen : ∀ y, Commute (q C) (q y) := fun y => by
    have hC1 : C ∈ (⊤ : Subgroup (FundamentalGroup S (δ 1))).lowerCentralSeries 1 :=
      Subgroup.map_mem_lowerCentralSeries (e.toMonoidHom.comp (SeparatingFrame.firstHandles n k))
        le_top (Subgroup.zpow_mem _ (surfaceRelator_mem_lowerCentralSeries n) _)
    refine commutatorElement_eq_one_iff_commute.1 ?_
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.commutator_mem_commutator hC1 (Subgroup.mem_top y))
  have hf1 : ∀ w, q (FundamentalGroup.mapOfEq f hfx (e (SeparatingFrame.firstHandles n k w))) =
      q (e (SeparatingFrame.firstHandles n k w)) := fun w => by
    rw [hfirst]
    simp only [map_mul, map_inv]
    rw [← hC, (hcen _).eq, mul_inv_cancel_right]
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa using hf1 (FreeGroup.of (Sum.inl i))
  · exact congrArg q (by simpa using hlast (FreeGroup.of (Sum.inl i)))
  · simpa using hf1 (FreeGroup.of (Sum.inr i))
  · exact congrArg q (by simpa using hlast (FreeGroup.of (Sum.inr i)))

/-- The classes of the loops at a boundary point read on a free group, with the values of the
intersection form on the generators. -/
theorem exists_wordClasses (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) :
    ∃ (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
      (hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (((singularHomologyFunctor
        (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (c : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) (k : ℤ),
      k * k = 1 ∧ (∀ x, (hF (FreeGroup.of x)).toAdd = c x) ∧
      (∀ x y, Q (c x) (c y) = k * Surface.symplecticSum (Pi.single x 1) (Pi.single y 1)) ∧
      ∀ (f : FundamentalGroup S x₀ →* FundamentalGroup S x₀) t,
        Surface.IsJohnsonValue
          (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
            Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q
          (fun x => MulOpposite.op (f x.unop)) t ↔
        Surface.IsJohnsonValue (fun a => (hF a).toAdd) Q
          (fun a => E (f (E.symm a))) t := by
  classical
  have := hS.pathConnectedSpace
  obtain ⟨E, b, hb, hbi, hrange, hE, -⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  obtain ⟨Q', hQ', huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o b hbi hrange hb E hE
  obtain rfl := huniq Q hQ
  let cls := Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
  let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
  let hP : (FundamentalGroup S x₀)ᵐᵒᵖ →* Multiplicative _ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (cls (Additive.ofMul x.unop))) fun x y => by
      rw [← ofAdd_add, MulOpposite.unop_mul, ofMul_mul, map_add, add_comm]
  let hF := hP.comp e.symm.toMonoidHom
  have hQF : ∀ x y, Q (hF (FreeGroup.of x)).toAdd (hF (FreeGroup.of y)).toAdd =
      k * Surface.symplecticSum (Pi.single x 1) (Pi.single y 1) := fun x y => by
    have hv : ∀ x, (hF (FreeGroup.of x)).toAdd =
        -cls (Additive.ofMul (E.symm (FreeGroup.of x))) := fun x => by
      rw [← map_neg, ← ofMul_inv]
      rfl
    rw [hv, hv, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hQv]
  obtain ⟨c, hc⟩ := exists_basis_of_symplectic hk (fun y => by
    obtain ⟨a, rfl⟩ :=
      Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ y
    exact ⟨e (MulOpposite.op a.toMul), by simp [hF, hP, cls]⟩) hQF
  refine ⟨E, hF, c, k, hk, hc, fun x y => by rw [← hc, ← hc, hQF], fun f t => ?_⟩
  exact Surface.isJohnsonValue_iff_of_mulEquiv e (fun x => by simp [hF, hP, cls])
    fun x => by simp [e, map_inv]

/-- The Johnson value of a diffeomorphism that moves loops within the third term is zero. -/
theorem eq_zero_of_isJohnsonValue (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : ∀ a, FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a * a⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    {t : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (ht : Surface.IsJohnsonValue
      (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
        Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q
      (fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
        (f.2.1.2 x₀ hx₀) x.unop)) t) : t = 0 := by
  obtain ⟨E, hF, c, k, hk, hc, hQb, hiff⟩ := exists_wordClasses hS hg hx₀ hQ
  rw [hiff] at ht
  let θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) := E.toMonoidHom.comp
    ((FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)).comp
      E.symm.toMonoidHom)
  refine (ht : Surface.IsJohnsonValue _ Q θ t).eq c hc hk hQb
    fun a => ⟨0, Fin.elim0, Fin.elim0, ?_, by simp⟩
  have h := Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top (hf (E.symm a))
  rw [map_mul, map_inv, MulEquiv.coe_toMonoidHom, E.apply_symm_apply] at h
  rw [List.ofFn_zero, List.prod_nil, inv_one, mul_one]
  exact h

/-- **Separating twists lie in the kernel of the Johnson homomorphism.** -/
theorem separatingTwistSubgroup_le_map_ker (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3 (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) :
    Surface.separatingTwistSubgroup o ≤ τ.ker.map (Surface.torelliGroup o).subtype := by
  have := hS.compactSpace
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡∂ 2) S
  obtain ⟨Q, hQ, hval⟩ := hτ
  refine (Subgroup.closure_le _).2 ?_
  rintro φ hφ
  have hmem := separatingTwistSubgroup_le_torelliGroup o (Subgroup.subset_closure hφ)
  obtain ⟨c, -, ⟨x, -, hc⟩, b, f, hb, hsm, hor, -, rfl, hfb, hfo, hf⟩ := hφ
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at hc
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨h, hcont, hhb, hrange⟩ := exists_height_of_separating hb hsm hbij hc
  have hfmem : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o :=
    hf ▸ inv_mem hmem
  have hzero := eq_zero_of_isJohnsonValue hS hg hx₀ (fun a =>
    mapOfEq_mul_inv_mem_lowerCentralSeries o hS hg hx₀
      ⟨hb, hcont, hhb, hrange⟩ hsm hbij (f := ((f : S ≃ₜ S) : C(S, S))) hfb hfo
      (f.2.1.2 x₀ hx₀) a) hQ (hval ⟨_, hfmem⟩ f rfl)
  refine ⟨⟨φ, hmem⟩, MonoidHom.mem_ker.2 (inv_eq_one.1 ?_), rfl⟩
  rw [← map_inv, show (⟨φ, hmem⟩ : Surface.torelliGroup o)⁻¹ = ⟨_, hfmem⟩ from Subtype.ext hf.symm]
  exact Multiplicative.toAdd.injective (hzero.trans toAdd_one.symm)

end FiniteTypeFoundations.JohnsonKernel

end
