import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney.Projective
import Canon.Topology.VectorBundle.Classical.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open CategoryTheory Opposite Bundle TopPair ComplexConjugate
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace CharacteristicClassStiefelWhitneyProjectiveSanity

section CharClass

variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [AddCommGroup G] (T : OrdinaryCohomologyTheory.{0} G)
  {n : ℕ}

/-- The bundle map `B × 𝕜ⁿ → pt × 𝕜ⁿ` collapsing the base of a trivial bundle. -/
def toPoint (B : Type) [TopologicalSpace B] :
    BundleMap 𝕜 (EuclideanSpace 𝕜 (Fin n)) (Trivial B (EuclideanSpace 𝕜 (Fin n)))
      (EuclideanSpace 𝕜 (Fin n)) (Trivial PUnit (EuclideanSpace 𝕜 (Fin n))) where
  baseMap _ := PUnit.unit
  fiberEquiv _ := LinearEquiv.refl 𝕜 _
  continuous_toFun := (Trivial.isInducing_toProd PUnit _).continuous_iff.2
    (continuous_const.prodMk (continuous_snd.comp (Trivial.isInducing_toProd B _).continuous))

/-- On a trivial bundle `B × 𝕜ⁿ` a characteristic class is pulled back from the point.
Catalogue: ht-def-characteristic-class. -/
theorem toFun_trivial_eq_pullback {k : ℕ} (x : OrdinaryCharacteristicClass 𝕜 T n k) (B : Type)
    [TopologicalSpace B] :
    x.toFun (Trivial B (EuclideanSpace 𝕜 (Fin n))) =
      ((incl.op ⋙ T.A k).map (TopCat.ofHom ⟨fun _ : B => PUnit.unit, continuous_const⟩).op).hom
        (x.toFun (Trivial PUnit (EuclideanSpace 𝕜 (Fin n)))) :=
  (x.map_bundleMap _ _ (toPoint B) continuous_const).symm

/-- Degenerate case: a characteristic class of positive degree `k + 1` vanishes on every trivial
bundle, since `H^{k+1}(pt; G) = 0`.
Catalogue: ht-def-characteristic-class. -/
theorem toFun_trivial_eq_zero {k : ℕ} (x : OrdinaryCharacteristicClass 𝕜 T n (k + 1)) (B : Type)
    [TopologicalSpace B] : x.toFun (Trivial B (EuclideanSpace 𝕜 (Fin n))) = 0 := by
  rw [toFun_trivial_eq_pullback T x B,
    @Subsingleton.elim _ (T.subsingleton_coeff ((k + 1 : ℕ) : ℤ) (by omega))
      (x.toFun (Trivial PUnit (EuclideanSpace 𝕜 (Fin n)))) 0, map_zero]

end CharClass

/-- `pᵢ(E) = ±c₂ᵢ(E ⊗ ℂ)`: `pᵢ` and `c₂ᵢ` both have degree `4i`.
Catalogue: ht-not-characteristic-classes. -/
theorem degree_pontryagin (i : ℕ) : (CharacteristicClassKind.pontryagin i).degree =
    (CharacteristicClassKind.chern (2 * i)).degree := by
  simp only [CharacteristicClassKind.degree]; ring

/-- `e` of an `n`-plane bundle and `wₙ` have the same degree `n` (`e` reduces to `wₙ` mod 2).
Catalogue: ht-not-characteristic-classes. -/
theorem degree_euler (n : ℕ) : (CharacteristicClassKind.euler n).degree =
    (CharacteristicClassKind.stiefelWhitney n).degree := rfl

/-- The coefficients of `wᵢ` have two elements, those of `cᵢ` are infinite.
Catalogue: ht-not-characteristic-classes. -/
theorem coefficients_card (i : ℕ) :
    Nat.card (CharacteristicClassKind.stiefelWhitney i).Coefficients = 2 ∧
      Infinite (CharacteristicClassKind.chern i).Coefficients := by
  refine ⟨?_, ?_⟩
  · show Nat.card (ZMod 2) = 2
    exact Nat.card_zmod 2
  · show Infinite ℤ
    infer_instance

/-- Degenerate case: the projectivization of a rank-`0` bundle is empty (`ℝP⁻¹ = ∅`).
Catalogue: ht-con-projectivization-of-a-vector-bundle. -/
theorem isEmpty_projectivization_rank_zero (B F : Type) [AddCommGroup F] [Module ℝ F]
    [Subsingleton F] : IsEmpty (TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ (Trivial B F))) :=
  ⟨fun p => (p.2 : ℙ ℝ F).rep_nonzero (Subsingleton.elim _ _)⟩

/-- For a line bundle the fibres of `P(π)` are points (`ℝP⁰ = pt`): `P(π)` is injective.
Catalogue: ht-con-projectivization-of-a-vector-bundle. -/
theorem proj_injective_line (B : Type) [TopologicalSpace B] :
    Function.Injective (ProjectiveBundle.proj ℝ (Trivial B ℝ)) := by
  rintro ⟨b, p⟩ ⟨b', q⟩ (h : b = b')
  subst h
  refine congrArg (TotalSpace.mk b) ?_
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ hv hw).2 ⟨v / w, by
    change (v / w) * w = v; field_simp⟩

section Canonical

variable (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2)))

/-- Test for `α`: the generator is nonzero as soon as `H¹(ℝP^∞; ℤ/2) ≠ 0`.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
theorem realProjectiveGenerator_ne_zero
    (h : ∃ a : (incl.op ⋙ T.A 1).obj (op (TopCat.of (ℙ ℝ RealInfinity))), a ≠ 0) :
    realProjectiveGenerator T ≠ 0 :=
  Classical.epsilon_spec h

/-- The inclusion `γ ⊂ ℝP^∞ × ℝ^∞` of the tautological line bundle, fibrewise injective: Hatcher's
`g : E → ℝ^∞` for `E = γ` (Vector bundles and K-theory, §3.1, p. 79, proof of Theorem 3.1). -/
def tautologicalInjection :
    FiberwiseLinearInjection ℝ (Projectivization.Tautological ℝ RealInfinity) RealInfinity where
  toLinearMap L := L.submodule.subtype
  injective _ := Subtype.val_injective
  continuous := (continuous_snd.comp continuous_induced_dom :
    Continuous (Prod.snd ∘ Projectivization.Tautological.inclusion ℝ RealInfinity))

theorem mem_submodule_self (v : RealInfinity) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk ℝ v hv).submodule := by
  rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v

theorem rep_mem_submodule (L : ℙ ℝ RealInfinity) : L.rep ∈ L.submodule := by
  have h := mem_submodule_self L.rep L.rep_nonzero
  rwa [Projectivization.mk_rep] at h

/-- The section `L ↦ (L, [L])` of `P(γ) → ℝP^∞`. -/
def tautologicalSection (L : ℙ ℝ RealInfinity) :
    TotalSpace (ℙ ℝ ℝ) (ProjectiveBundle ℝ (Projectivization.Tautological ℝ RealInfinity)) :=
  ⟨L, Projectivization.mk ℝ (⟨L.rep, rep_mem_submodule L⟩ : L.submodule)
    fun h => L.rep_nonzero (congrArg Subtype.val h)⟩

theorem continuous_tautologicalSection : Continuous tautologicalSection := by
  refine continuous_coinduced_dom.2 ?_
  have hc : Continuous fun v : {v : RealInfinity // v ≠ 0} =>
      (⟨⟨Projectivization.mk ℝ v.1 v.2, ⟨v.1, mem_submodule_self v.1 v.2⟩⟩,
        fun e => v.2 (congrArg Subtype.val e)⟩ :
        {p : TotalSpace ℝ (Projectivization.Tautological ℝ RealInfinity) // p.2 ≠ 0}) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.2 ?_
    have hq : Continuous fun v : {v : RealInfinity // v ≠ 0} => Projectivization.mk ℝ v.1 v.2 := by
      exact continuous_quotient_mk'
    exact hq.prodMk continuous_subtype_val
  refine (continuous_coinduced_rng.comp hc).congr fun v => ?_
  refine congrArg (TotalSpace.mk (Projectivization.mk ℝ v.1 v.2)) ?_
  have hmem : (Projectivization.mk ℝ v.1 v.2).rep ∈ ℝ ∙ v.1 := by
    rw [← Projectivization.submodule_mk (K := ℝ) v.1 v.2]
    exact rep_mem_submodule _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  refine Eq.symm ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨a, ?_⟩)
  exact Subtype.ext ha

/-- For the tautological line bundle `γ` over `ℝP^∞` (with `g` the inclusion), the
canonical class pulls back to `α` along the section `ℝP^∞ → P(γ)`; so `x(γ) = w₁(γ)` is nonzero.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
theorem canonicalClass_tautological :
    ((incl.op ⋙ T.A 1).map
        (TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩).op).hom
      (ProjectiveBundle.canonicalClass T tautologicalInjection) = realProjectiveGenerator T := by
  have h : TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩ ≫
      TopCat.ofHom tautologicalInjection.projectivize = 𝟙 _ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun L => Projectivization.mk_rep L)
  show ((incl.op ⋙ T.A 1).map (TopCat.ofHom tautologicalInjection.projectivize).op ≫
    (incl.op ⋙ T.A 1).map (TopCat.ofHom ⟨tautologicalSection, continuous_tautologicalSection⟩).op
    ).hom (realProjectiveGenerator T) = _
  rw [← Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]
  rfl

end Canonical

section StiefelWhitney

variable (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type)
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  (g : FiberwiseLinearInjection F E RealInfinity)

/-- `x¹ = x`.
Catalogue: ht-def-stiefel-whitney-class-2. -/
theorem cupPow_one {X : TopCat.{0}} (x : (incl.op ⋙ T.A 1).obj (op X)) : cupPow T x 1 = x :=
  T.one_mul X _ x

/-- Test (Axiom 1): `w₀(E) = 1`.
Catalogue: ht-def-stiefel-whitney-class-2. -/
theorem stiefelWhitneyClass_zero : stiefelWhitneyClass F E T g 0 = T.one _ := rfl

/-- Convention: `wᵢ(E) = 0` for `i` above the rank `n`.
Catalogue: ht-def-stiefel-whitney-class-2. -/
theorem stiefelWhitneyClass_of_rank_lt (i : ℕ) (hi : Module.finrank ℝ F < i) :
    stiefelWhitneyClass F E T g i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [stiefelWhitneyClass, if_pos hi]

/-- Characterisation: if `w` satisfies `w₀ = 1` and Hatcher's relation
`∑_{i ≤ n} π*(wᵢ) xⁿ⁻ⁱ = 0` and is the only such family in degrees `1, …, n`, then `wᵢ(E) = wᵢ`.
Catalogue: ht-def-stiefel-whitney-class-2. -/
theorem stiefelWhitneyClass_eq_of_relation (w : ∀ i : ℕ, (incl.op ⋙ T.A i).obj (op (TopCat.of B)))
    (hw0 : w 0 = T.one _)
    (hrel : ∑ i : Fin (Module.finrank ℝ F + 1), T.mul (TopCat.of (TotalSpace (ℙ ℝ F)
        (ProjectiveBundle ℝ E))) (r := Module.finrank ℝ F) (by have := i.isLt; omega)
        (((incl.op ⋙ T.A i).map (TopCat.ofHom (ProjectiveBundle.proj F E)).op).hom (w i))
        (cupPow T (ProjectiveBundle.canonicalClass T g) (Module.finrank ℝ F - i)) = 0)
    (huniq : ∀ w' : ∀ i : ℕ, (incl.op ⋙ T.A i).obj (op (TopCat.of B)),
      IsStiefelWhitneyFamily T (TopCat.ofHom (ProjectiveBundle.proj F E))
        (ProjectiveBundle.canonicalClass T g) (Module.finrank ℝ F) w' →
      ∀ i, 0 < i → i ≤ Module.finrank ℝ F → w' i = w i)
    (i : ℕ) (hi : 0 < i) (hin : i ≤ Module.finrank ℝ F) : stiefelWhitneyClass F E T g i = w i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [stiefelWhitneyClass, if_neg (by omega)]
  exact huniq _ (Classical.epsilon_spec ⟨w, hw0, hrel⟩) (j + 1) hi hin

end StiefelWhitney

section First

variable (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) (B : Type) [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a trivial bundle `B × F` (any rank, including `0`) orientations are preserved around every
loop: a basis of `F` is a constant frame.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
theorem preservesOrientationAlong_trivial (γ : C(Circle, B)) :
    PreservesOrientationAlong F (Trivial B F) γ :=
  ⟨fun j _ => Module.finBasis ℝ F j,
    fun _ => (Trivial.isInducing_toProd B F).continuous_iff.2
      (γ.continuous.prodMk continuous_const),
    fun _ => ⟨(Module.finBasis ℝ F).linearIndependent, (Module.finBasis ℝ F).span_eq⟩⟩

/-- `w₁` of a trivial (orientable) bundle restricts to zero on every loop.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
theorem firstStiefelWhitneyClass_trivial (γ : C(Circle, B)) :
    ((incl.op ⋙ T.A 1).map (TopCat.ofHom γ).op).hom
      (firstStiefelWhitneyClass F (Trivial B F) T) = 0 := by
  have hex : ∃ w : (incl.op ⋙ T.A 1).obj (op (TopCat.of B)), ∀ γ : C(Circle, B),
      ((incl.op ⋙ T.A 1).map (TopCat.ofHom γ).op).hom w = 0 ↔
        PreservesOrientationAlong F (Trivial B F) γ :=
    ⟨0, fun γ => ⟨fun _ => preservesOrientationAlong_trivial B F γ, fun _ => map_zero _⟩⟩
  exact ((Classical.epsilon_spec hex) γ).2 (preservesOrientationAlong_trivial B F γ)

omit [FiniteDimensional ℝ F] in
/-- Conditional nonvanishing: if some class `w` detects orientation along loops
(`γ*w = 0 ↔` orientations are preserved around `γ`) and `γ` reverses orientation, then
`γ*w₁(E) ≠ 0`.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
theorem firstStiefelWhitneyClass_ne_zero (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
    (hex : ∃ w : (incl.op ⋙ T.A 1).obj (op (TopCat.of B)), ∀ γ : C(Circle, B),
      ((incl.op ⋙ T.A 1).map (TopCat.ofHom γ).op).hom w = 0 ↔ PreservesOrientationAlong F E γ)
    (γ : C(Circle, B)) (hγ : ¬ PreservesOrientationAlong F E γ) :
    ((incl.op ⋙ T.A 1).map (TopCat.ofHom γ).op).hom (firstStiefelWhitneyClass F E T) ≠ 0 :=
  fun h => hγ (((Classical.epsilon_spec hex) γ).1 h)

end First

section Mobius

/-- The fibres of the Möbius bundle are additive groups (submodules of `ℂ`). -/
local instance instAddCommGroupMobius (z : Circle) : AddCommGroup (Mobius z) :=
  inferInstanceAs (AddCommGroup (mobiusLine z))

/-- Orientations are reversed once around `S¹` in the Möbius bundle. A frame `σ` would
give `σ(e^{it}) e^{-it/2}`, real and nonzero on `[0, 2π]` and changing sign: a continuous square
root of `z` on `S¹`.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
theorem not_preservesOrientationAlong_mobius :
    ¬ PreservesOrientationAlong ℝ Mobius (ContinuousMap.id Circle) := by
  rintro ⟨s, hs, hbasis⟩
  have j : Fin (Module.finrank ℝ ℝ) := ⟨0, by rw [Module.finrank_self]; exact Nat.one_pos⟩
  let σ : Circle → ℂ := fun z => (show mobiusLine z from s j z).1
  have hσc : Continuous σ :=
    continuous_snd.comp ((Trivial.isInducing_toProd Circle ℂ).continuous.comp
      (continuous_induced_dom.comp (hs j)))
  have hσmem : ∀ z, σ z = z * conj (σ z) := fun z => (show mobiusLine z from s j z).2
  have hσne : ∀ z, σ z ≠ 0 := fun z h => (hbasis z).1.ne_zero j
    (show (show mobiusLine z from s j z) = 0 from Subtype.ext h)
  let f : ℝ → ℂ := fun t => σ (Circle.exp t) * Complex.exp (-(t / 2 : ℝ) * Complex.I)
  have hfc : Continuous f := by fun_prop
  have hfreal : ∀ t, f t = conj (f t) := by
    intro t
    have hw := hσmem (Circle.exp t)
    rw [Circle.coe_exp] at hw
    simp only [f]
    nth_rewrite 1 [hw]
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      show (t : ℂ) * Complex.I = ((t / 2 : ℝ) : ℂ) * Complex.I + ((t / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add,
      show -((t / 2 : ℝ) : ℂ) * -Complex.I = ((t / 2 : ℝ) : ℂ) * Complex.I by ring,
      neg_mul, Complex.exp_neg]
    field_simp
  have hfne : ∀ t, f t ≠ 0 := fun t => mul_ne_zero (hσne _) (Complex.exp_ne_zero _)
  have h2pi : f (2 * Real.pi) = - f 0 := by
    simp only [f]
    rw [Circle.exp_two_pi, ← Circle.exp_zero,
      show ((2 * Real.pi / 2 : ℝ) : ℂ) = Real.pi by push_cast; ring]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  let g : ℝ → ℝ := fun t => (f t).re
  have hgc : Continuous g := Complex.continuous_re.comp hfc
  have hgne : ∀ t, g t ≠ 0 := fun t h => hfne t (Complex.ext h (by
    have := congrArg Complex.im (hfreal t)
    rw [Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith))
  have hg2pi : g (2 * Real.pi) = - g 0 := by simp only [g, h2pi, Complex.neg_re]
  have h0 : (0 : ℝ) ∈ Set.uIcc (g 0) (g (2 * Real.pi)) := by
    rw [hg2pi, Set.mem_uIcc]
    rcases le_total (g 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hgc.continuousOn h0
  exact hgne t ht

end Mobius

end CharacteristicClassStiefelWhitneyProjectiveSanity
