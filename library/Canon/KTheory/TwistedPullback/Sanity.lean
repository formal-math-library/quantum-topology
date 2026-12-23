/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.Banach.SuspensionVanishing
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.RelativeDegree
import Canon.Lemmas.KTheory.Sections.Exact
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.KTheory.TwistingTorsion
import Canon.Lemmas.FurtherNotions.RepresentationClass.Ring
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pauli
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Tests for `Canon.KTheory.TwistedPullback`

The pull-back is the fibre product: its projection to the frames below is a map of twistings
over `f`, its fibres are those below, every map of twistings over `f` factors through it in
exactly one way, along the identity it is the twisting itself, and along a composite it is the
pull-back of the pull-back.  On the group itself the twistings of a point become trivial, while over
a fixed point the twisting of the Pauli matrices does not.

The group in degree `0` is the twisted group, the groups have period two, and those of `X × ℝ^a` are
those of `X` in degrees lower by `a`.  For a point the untwisted groups are the representation ring
in even degrees and zero in odd ones.  For the twisting of the Pauli matrices they are infinite
cyclic in even and zero in odd degrees, and so differ from the untwisted ones.

For compact spaces the group in degree `-d` is the relative group of the product with a sphere, the
groups of the complement of a closed invariant part are those of the pair, and the groups of a based
space without its base point are the reduced groups of its suspensions.
-/

noncomputable section

open Topology
open scoped ZeroAtInfty

namespace KTheory.TwistedPullbackSanity

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (τ : CompactOperatorBundle G X H P)

/-- The projection of the pull-back to the frames of `τ` is a map of twistings over `f`. -/
theorem isBundleMap_snd (f : EquivariantMap G Y X) :
    IsBundleMap (τ.pullback f) τ f.1 (fun q => q.1.2) where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The frames of the pull-back over `y` are the frames of `τ` over `f y`. -/
theorem exists_equiv_fibre (f : EquivariantMap G Y X) (y : Y) :
    ∃ e : {q // (τ.pullback f).proj q = y} ≃ {p // τ.proj p = f.1 y},
      ∀ q, (e q).1 = q.1.1.2 :=
  ⟨{ toFun := fun q => ⟨q.1.1.2, q.1.2.symm.trans (congrArg f.1 q.2)⟩
     invFun := fun p => ⟨⟨(y, p.1), p.2.symm⟩, rfl⟩
     left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext q.2.symm rfl))
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- A map of twistings over `f` factors through the pull-back in exactly one way. -/
theorem existsUnique_lift {P' : Type*} [TopologicalSpace P'] [MulAction G P']
    (f : EquivariantMap G Y X) {σ : CompactOperatorBundle G Y H P'} {F : P' → P}
    (hF : IsBundleMap σ τ f.1 F) :
    ∃! L : P' → τ.PullbackFrames f,
      IsBundleMap σ (τ.pullback f) id L ∧ ∀ p, (L p).1.2 = F p := by
  refine ⟨fun p => ⟨(σ.proj p, F p), (hF.proj_map p).symm⟩, ⟨⟨?_, fun _ => rfl, fun p u => ?_,
    fun g p => ?_⟩, fun _ => rfl⟩, fun L hL => funext fun p => ?_⟩
  · exact Continuous.subtype_mk (σ.continuous_proj.prodMk hF.continuous_map) _
  · exact Subtype.ext (Prod.ext (σ.proj_act p u) (hF.map_act p u))
  · exact Subtype.ext (Prod.ext (σ.proj_smul g p) (hF.map_smul g p))
  · exact Subtype.ext (Prod.ext (hL.1.proj_map p) (hL.2 p))

/-- Along the identity the pull-back is the twisting itself. -/
theorem exists_homeomorph_pullback_id :
    ∃ e : τ.PullbackFrames (⟨ContinuousMap.id X, fun _ _ => rfl⟩ : EquivariantMap G X X) ≃ₜ P,
      IsBundleMap (τ.pullback (⟨ContinuousMap.id X, fun _ _ => rfl⟩ : EquivariantMap G X X)) τ
        id e :=
  ⟨{ toFun := fun q => q.1.2
     invFun := fun p => ⟨(τ.proj p, p), rfl⟩
     left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
     right_inv := fun _ => rfl
     continuous_toFun := continuous_snd.comp continuous_subtype_val
     continuous_invFun := Continuous.subtype_mk (τ.continuous_proj.prodMk continuous_id) _ },
    isBundleMap_snd τ _⟩

/-- The pull-back along a composite is the pull-back of the pull-back. -/
theorem exists_homeomorph_pullback_comp {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] (f : EquivariantMap G Y X) (h : EquivariantMap G Z Y) :
    ∃ e : (τ.pullback f).PullbackFrames h ≃ₜ
        τ.PullbackFrames (⟨f.1.comp h.1, fun g z => by simp [h.2, f.2]⟩ : EquivariantMap G Z X),
      IsBundleMap ((τ.pullback f).pullback h) (τ.pullback _) id e :=
  ⟨{ toFun := fun q => ⟨(q.1.1, q.1.2.1.2), (congrArg f.1 q.2).trans q.1.2.2⟩
     invFun := fun q => ⟨(q.1.1, ⟨(h.1 q.1.1, q.1.2), q.2⟩), rfl⟩
     left_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext q.2 rfl)))
     right_inv := fun _ => rfl
     continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
       (continuous_snd.comp (continuous_subtype_val.comp
         (continuous_snd.comp continuous_subtype_val)))) _
     continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
       (Continuous.subtype_mk ((h.1.continuous.comp (continuous_fst.comp
         continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _)) _ },
    ⟨Homeomorph.continuous _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Example. On a group that acts on itself the pull-back of a twisting of a point is trivial: it
has a continuous equivariant section of frames. -/
theorem exists_equivariant_frames [IsTopologicalGroup G] [Unique X] (f : EquivariantMap G G X) :
    ∃ s : G → τ.PullbackFrames f, Continuous s ∧ (∀ g, (τ.pullback f).proj (s g) = g) ∧
      ∀ g h, s (g * h) = g • s h := by
  obtain ⟨p, -⟩ := τ.surjective_proj default
  refine ⟨fun g => ⟨(g, g • p), Subsingleton.elim _ _⟩, ?_, fun _ => rfl, fun g h => ?_⟩
  · exact Continuous.subtype_mk (continuous_id.prodMk (τ.continuous_smul.comp
      (continuous_id.prodMk continuous_const))) _
  · exact Subtype.ext (Prod.ext rfl (mul_smul g h p))

/-- Example. The pull-back of the twisting of the Pauli matrices does not come from a
representation. -/
theorem not_exists_smul_eq_pullback_act {X Y : Type*} [TopologicalSpace X]
    [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X] [TopologicalSpace Y]
    [MulAction (ℤˣ × ℤˣ) Y] [ContinuousSMul (ℤˣ × ℤˣ) Y] (f : EquivariantMap (ℤˣ × ℤˣ) Y X)
    (q : (pauliTwisting X).PullbackFrames f) :
    ¬ ∃ φ : ℤˣ × ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ g, g • q = ((pauliTwisting X).pullback f).act q (φ g) := fun ⟨φ, hφ⟩ =>
  not_exists_smul_eq_pauliTwisting_act X q.1.2 ⟨φ, fun g => congrArg (fun r => r.1.2) (hφ g)⟩

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- Non-example. A constant map to a point that the group moves is not equivariant. -/
theorem not_exists_const_of_smul_ne {g : G} {x : X} (h : g • x ≠ x) (y : Y) :
    ¬ ∃ f : EquivariantMap G Y X, ∀ y', f.1 y' = x := fun ⟨f, hf⟩ => by
  refine h ?_
  rw [← hf y, ← f.2 g y, hf, hf]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- In degree `0` the group is the twisted group. -/
theorem nonempty_twistedKDegree_zero_equiv [T2Space X] :
    Nonempty (τ.TwistedKDegree 0 ≃+ τ.twistedK) := by
  let : Unique (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))) :=
    ⟨⟨WithTrivialAction.mk (0 : EuclideanSpace ℝ (Fin 0))⟩,
      fun a => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a _⟩
  have hb : IsBundleMap (τ.suspension 0) τ
      (Homeomorph.prodUnique X (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))))
      (fun q => q.1.2) :=
    isBundleMap_snd τ (EquivariantMap.fst : EquivariantMap G (Suspended G X 0) X)
  exact ⟨(τ.suspension 0).twistedKEquiv.symm.trans
    ((IsBundleMap.k0EquivOfHomeomorph hb).symm.trans τ.twistedKEquiv)⟩

/-- **Bott periodicity.** The groups in degrees `-d` and `-d - 2` are isomorphic. -/
theorem nonempty_twistedKDegree_add_two_equiv [T2Space X] (d : ℕ) :
    Nonempty (τ.TwistedKDegree d ≃+ τ.TwistedKDegree (d + 2)) :=
  ⟨τ.twistedKDegreePeriodicity d⟩

/-- The product with two Euclidean spaces is the product with one. -/
def suspendedHomeomorph (G X : Type*) [TopologicalSpace X] (a b : ℕ) :
    Suspended G (Suspended G X a) b ≃ₜ Suspended G X (a + b) :=
  (Homeomorph.prodAssoc X (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b))).trans
    ((Homeomorph.refl X).prodCongr
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := a) (m := b)).symm.toHomeomorph)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The suspension of a suspension is a suspension. -/
theorem isBundleMap_suspension_suspension (a b : ℕ) :
    IsBundleMap ((τ.suspension a).suspension b) (τ.suspension (a + b)) (suspendedHomeomorph G X a b)
      (fun q => ⟨(suspendedHomeomorph G X a b q.1.1, q.1.2.1.2),
        (congrArg Prod.fst q.2).trans q.1.2.2⟩) where
  continuous_map := Continuous.subtype_mk (((suspendedHomeomorph G X a b).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The groups of `X × ℝ^a` are those of `X` in degrees lower by `a`. -/
theorem nonempty_suspension_twistedKDegree_equiv [T2Space X] (a b : ℕ) :
    Nonempty ((τ.suspension a).TwistedKDegree b ≃+ τ.TwistedKDegree (a + b)) :=
  ⟨((τ.suspension a).suspension b).twistedKEquiv.symm.trans
    ((IsBundleMap.k0EquivOfHomeomorph (isBundleMap_suspension_suspension τ a b)).symm.trans
      (τ.suspension (a + b)).twistedKEquiv)⟩

section pauli

variable (X : Type*) [TopologicalSpace X] [Unique X] [T2Space X] [MulAction (ℤˣ × ℤˣ) X]
  [ContinuousSMul (ℤˣ × ℤˣ) X]

/-- Value. For the twisting of the Pauli matrices the groups of a point in even degree are infinite
cyclic. -/
theorem nonempty_twistedKDegree_pauli_equiv (m : ℕ) :
    Nonempty ((pauliTwisting X).TwistedKDegree (2 * m) ≃+ ℤ) :=
  ⟨(FurtherNotions.TwistedDegree.pauliDegreeEquiv X m).symm⟩

omit [T2Space X] in
/-- Value. The groups of a point in odd degree are zero. -/
theorem twistedKDegree_pauli_odd_eq_zero (m : ℕ)
    (x : (pauliTwisting X).TwistedKDegree (2 * m + 1)) : x = 0 :=
  FurtherNotions.TwistedDegree.eq_zero_of_odd _ (odd_two_mul_add_one m) x

/-- The group depends on the twisting: without it, the group of a point has another rank. -/
theorem isEmpty_twistedKDegree_pauli_equiv (m : ℕ) :
    IsEmpty ((pauliTwisting X).TwistedKDegree (2 * m) ≃+
      (trivialTwisting (ℤˣ × ℤˣ) X (EuclideanSpace ℂ (Fin 2))).TwistedKDegree (2 * m)) :=
  ⟨fun e => (FurtherNotions.TwistedDegree.isEmpty_pauli_addEquiv_untwisted X _).false
    (((FurtherNotions.TwistedDegree.evenDegreeEquiv _ m).symm.trans e).trans
      (FurtherNotions.TwistedDegree.evenDegreeEquiv _ m))⟩

end pauli

section point

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A point with trivial action. -/
abbrev Point : Type :=
  WithTrivialAction G PUnit.{1}

/-- The untwisted twisting of a point, by the algebra `ℂ`. -/
abbrev pointTwisting :
    CompactOperatorBundle G (Point G) ℂ ((trivialProjectiveRep G ℂ).Frames (Point G)) :=
  trivialTwisting G (Point G) ℂ

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The algebra of sections over a point is of finite dimension. -/
theorem finiteDimensional_sections : FiniteDimensional ℂ (pointTwisting G).Sections := by
  let p₀ : (trivialProjectiveRep G ℂ).Frames (Point G) := (default, Frame.one)
  have hsub : ∀ p, p = p₀ := fun p =>
    ((pointTwisting G).bijective_proj_of_finrank_eq_one (Module.finrank_self ℂ)).1
      (Subsingleton.elim _ _)
  refine FiniteDimensional.of_injective
    ({ toFun := fun s => s p₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (pointTwisting G).Sections →ₗ[ℂ] (ℂ →L[ℂ] ℂ)) fun s t h => Sections.ext fun p => ?_
  rw [hsub p]
  exact h

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A matrix over the sections of a point with a unit has a countable spectrum. -/
theorem countable_spectrum (n : ℕ)
    (g : Matrix (Fin n) (Fin n) (Unitization ℂ (pointTwisting G).Sections)) :
    (spectrum ℂ g).Countable := by
  have := finiteDimensional_sections G
  have : Module.Finite ℂ (Unitization ℂ (pointTwisting G).Sections) :=
    FiniteDimensional.of_injective
      ({ toFun := fun x => (x.fst, x.snd)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        Unitization ℂ (pointTwisting G).Sections →ₗ[ℂ] ℂ × (pointTwisting G).Sections)
      fun _ _ h => Unitization.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rcases subsingleton_or_nontrivial
      (Matrix (Fin n) (Fin n) (Unitization ℂ (pointTwisting G).Sections)) with h | h
  · rw [spectrum.of_subsingleton]
    exact Set.countable_empty
  refine Set.Countable.mono (fun z hz => ?_)
    (Polynomial.finite_setOfPred_isRoot (minpoly.ne_zero (IsIntegral.of_finite ℂ g))).countable
  have h := spectrum.subset_polynomial_aeval g (minpoly ℂ g) ⟨z, hz, rfl⟩
  rw [minpoly.aeval, spectrum.zero_eq] at h
  exact h

/-- The line of the suspension of a point. -/
abbrev Line : Type :=
  WithTrivialAction G (EuclideanSpace ℝ (Fin 1))

local instance locallyCompactSpace_line : LocallyCompactSpace (Line G) :=
  inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin 1)))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The suspension of a point is the product with the line. -/
theorem isBundleMap_suspension_point :
    IsBundleMap ((pointTwisting G).suspension 1) ((pointTwisting G).prodSpace (Line G))
      (Homeomorph.refl (Suspended G (Point G) 1)) (fun q => (q.1.2, q.1.1.2)) :=
  ⟨(continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)),
    fun q => Prod.ext q.2.symm rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line is the real line. -/
def lineHomeomorph : ℝ ≃ₜ Line G :=
  ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

/-- Value. The untwisted groups of a point in even degree are the representation ring. -/
theorem nonempty_twistedKDegree_point_equiv [T2Space G] (m : ℕ) :
    Nonempty (equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+
      (pointTwisting G).TwistedKDegree (2 * m)) := by
  let p : (trivialProjectiveRep G ℂ).Frames (Point G) := (default, Frame.one)
  have hp (g : G) : g • p = (pointTwisting G).act p 1 :=
    ((pointTwisting G).bijective_proj_of_finrank_eq_one (Module.finrank_self ℂ)).1 rfl
  obtain ⟨Φ, -⟩ := FurtherNotions.RepresentationClass.exists_addEquiv_isClassFor (π := 1)
    (fun _ => continuous_const) hp
  exact ⟨Φ.trans (FurtherNotions.TwistedDegree.evenDegreeEquiv _ m).symm⟩

/-- Value. The group of a point in degree `-1` is zero. -/
theorem twistedKDegree_one_point_eq_zero (x : (pointTwisting G).TwistedKDegree 1) : x = 0 := by
  have e₁ := (IsBundleMap.k0EquivOfHomeomorph (isBundleMap_suspension_point G)).symm.trans
    ((pointTwisting G).k0EquivProd (Line G))
  have e₂ := (AlgAction.k0EquivOfTrivial (X := Line G) (pointTwisting G).sectionsAction
    fun _ _ => rfl).trans ((pointTwisting G).sectionsAction.k0EquivHomeomorph (lineHomeomorph G))
  have h := (pointTwisting G).sectionsAction.k0_zeroAtInfty_real_eq_zero
    (fun n g _ _ => countable_spectrum G n g)
  exact e₁.injective ((e₂.injective ((h _).trans (map_zero e₂).symm)).trans (map_zero e₁).symm)

/-- Value. The group of a point in degree `0` is not zero. -/
theorem exists_twistedKDegree_zero_point_ne_zero :
    ∃ x : (pointTwisting G).TwistedKDegree 0, x ≠ 0 := by
  obtain ⟨e⟩ := nonempty_twistedKDegree_zero_equiv (pointTwisting G)
  have : CompactSpace (Point G) := inferInstanceAs (CompactSpace PUnit)
  let u : (pointTwisting G).twistedK :=
    ⟨_, (trivialProjectiveRep G ℂ).unitClass_mem_twistedK _⟩
  refine ⟨e.symm u, fun h => ?_⟩
  have h₂ : u = 0 := e.symm.injective (h.trans (map_zero _).symm)
  exact (trivialProjectiveRep G ℂ).nsmul_unitClass_ne_zero (X := Point G) _ one_ne_zero
    ((one_smul ℕ (u : equivariantK0 (pointTwisting G).action)).trans (congrArg Subtype.val h₂))

end point

end KTheory.TwistedPullbackSanity

/-! ### Relative and reduced groups -/

namespace Supplements.TwistedPullbackSanity

open KTheory KTheory.CompactOperatorBundle Metric

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **The group by spheres.** For a compact space the group in degree `-d` is the relative group of
`X × S^d` and `X`: the classes on the product with the sphere whose restriction to the slice over a
point `v` of the sphere is zero.  For `d = 1` this is the definition of the odd group by the
circle. -/
theorem nonempty_equiv_relative_sphere {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (slice : EquivariantMap G X (Along (ContinuousMonoidHom.id G)
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))))
    (hs : ∀ x, (slice.1 x).out = (x, WithTrivialAction.mk v)) :
    Nonempty (τ.TwistedKDegree d ≃+ ((τ.pullback (EquivariantMap.fst : EquivariantMap G
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) X)).pullbackClass
        (ContinuousMonoidHom.id G) slice 0).ker) :=
  Supplements.TwistedDegree.nonempty_equiv_ker_sphere τ hs

/-- **Relative groups.** The groups of the complement `S` of a closed invariant part `A` of a
compact space are the relative groups of the pair: they stand in its exact sequence with the
restrictions. -/
theorem exists_exact_pair {S A : SubMulAction G X} (hA : IsClosed (A : Set X)) [CompactSpace A]
    (hS : IsCompl (S : Set X) A) (inclS : EquivariantMap G S X) (hk : ∀ x, inclS.1 x = x)
    (inclA : EquivariantMap G A (Along (ContinuousMonoidHom.id G) X))
    (hi : ∀ x, (inclA.1 x).out = x) (d : ℕ) :
    ∃ (j : (τ.pullback inclS).TwistedKDegree d →+ τ.TwistedKDegree d)
      (b : ((τ.along (ContinuousMonoidHom.id G)).pullback inclA).TwistedKDegree (d + 1) →+
        (τ.pullback inclS).TwistedKDegree d),
      Function.Exact (τ.pullbackClass (ContinuousMonoidHom.id G) inclA (d + 1)) b ∧
        Function.Exact b j ∧
          Function.Exact j (τ.pullbackClass (ContinuousMonoidHom.id G) inclA d) :=
  Supplements.TwistedDegree.exists_exact_pair τ hA hS hk hi d

/-- **Reduced groups of suspensions.** Let `x₀` be a fixed point of a compact space `X`, and `Z` its
reduced suspension of dimension `d`: the quotient of `X × S^d` that makes one point of the slices
over `x₀` and over a point `v` of the sphere.  The reduced group of `Z`, the classes that are zero
at this point, is the group in degree `-d` of `X` without `x₀`. -/
theorem nonempty_equiv_reduced_suspension {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [CompactSpace Z] [T2Space Z] {d : ℕ} {S A : SubMulAction G X} {x₀ : X}
    (hA : (A : Set X) = {x₀}) (hS : (S : Set X) = {x₀}ᶜ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (π : EquivariantMap G
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) Z)
    (hs : Function.Surjective π.1) (hπ : ∀ a b, π.1 a = π.1 b ↔
      a = b ∨ (a.1 = x₀ ∨ a.2.out = v) ∧ (b.1 = x₀ ∨ b.2.out = v))
    (base : EquivariantMap G (WithTrivialAction G PUnit) (Along (ContinuousMonoidHom.id G) Z))
    (hb : ∀ x, (base.1 x).out = π.1 (x₀, WithTrivialAction.mk v)) :
    Nonempty ((trivialTwisting G S H).TwistedKDegree d ≃+
      ((trivialTwisting G Z H).pullbackClass (ContinuousMonoidHom.id G) base 0).ker) := by
  have hm : ∀ x, x ∈ A ↔ x = x₀ := fun x => Set.ext_iff.1 hA x
  have : Nonempty X := ⟨x₀⟩
  refine Supplements.TwistedDegree.nonempty_equiv_ker_suspension H (S := S) (A := A) (v := v)
    (hA ▸ isClosed_singleton) (by rw [hA, hS]; exact isCompl_compl.symm) hs
    (fun a b => by simp only [hπ, hm]) fun x y =>
      (hb x).trans ((hπ _ _).2 (.inr ⟨.inr rfl, .inr rfl⟩))

end Supplements.TwistedPullbackSanity

end
