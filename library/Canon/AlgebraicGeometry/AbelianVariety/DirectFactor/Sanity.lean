import Canon.AlgebraicGeometry.AbelianVariety.DirectFactor
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DirectFactorSanity

open AlgebraicGeometry

/-- The one-point scheme `Spec k` with its unique group structure is an abelian variety. -/
theorem isAbelianVariety_tensorUnit {k : Type u} [Field k] :
    IsAbelianVariety (𝟙_ (Over (Spec (.of k)))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of k))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of k))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of k))) := by constructor
  have hG : IsGroupVariety (𝟙_ (Over (Spec (.of k)))) := { toIsAlgebraicVariety := this }
  have hP : IsProper (𝟙 (Spec (.of k))) := inferInstance
  have hC : ConnectedSpace (Spec (.of k)) := inferInstance
  exact { hG, hP with connectedSpace := hC }

/-- The identity section `Spec k ⟶ A` of an abelian variety is a closed immersion (a section of
the separated map `A ⟶ Spec k`). -/
theorem isClosedImmersion_one_left {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety A] : IsClosedImmersion η[A].left := by
  have : IsClosedImmersion (η[A].left ≫ A.hom) := by
    rw [Over.w η[A]]
    exact (inferInstance : IsClosedImmersion (𝟙 (Spec (.of k))))
  exact IsClosedImmersion.of_comp η[A].left A.hom

section DirectFactor

variable {k : Type u} [Field k]

/-- An abelian variety `A` is a direct factor of itself, with complement `0`.
Catalogue: nt-def-direct-factor. -/
theorem isDirectFactor_id (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    IsDirectFactor (𝟙 A) where
  isMonHom := inferInstance
  isClosedImmersion := by rw [Over.id_left]; infer_instance
  exists_isIso_add := ⟨𝟙_ _, inferInstance, isAbelianVariety_tensorUnit, η[A], inferInstance,
    isClosedImmersion_one_left A, by rw [id_tensorHom, MonObj.mul_one]; infer_instance⟩

attribute [local instance] isAbelianVariety_tensorUnit

/-- The zero abelian subvariety `0 = Spec k` is a direct factor of `A`, with complement
`A`.
Catalogue: nt-def-direct-factor. -/
theorem isDirectFactor_one (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    IsDirectFactor η[A] where
  isMonHom := inferInstance
  isClosedImmersion := isClosedImmersion_one_left A
  exists_isIso_add := ⟨A, inferInstance, inferInstance, 𝟙 A, inferInstance,
    by rw [Over.id_left]; infer_instance, by rw [tensorHom_id, MonObj.one_mul]; infer_instance⟩

/-- Characterisation: a direct factor `B ⟶ A` has a retraction `A ⟶ B` (the projection along the
complement); an abelian subvariety that is merely complemented up to isogeny need not.
Catalogue: nt-def-direct-factor. -/
theorem exists_retraction_of_isDirectFactor {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] {i : B ⟶ A} (h : IsDirectFactor i) :
    ∃ p : A ⟶ B, i ≫ p = 𝟙 B := by
  obtain ⟨C, _, _, j, hj, -, hs⟩ := h.exists_isIso_add
  have := hj
  refine ⟨inv ((i ⊗ₘ j) ≫ μ[A]) ≫ fst B C, ?_⟩
  have key : i = lift (𝟙 B) (toUnit B ≫ η[C]) ≫ (i ⊗ₘ j) ≫ μ[A] := by
    rw [← Category.assoc, lift_map, Category.id_comp, Category.assoc, IsMonHom.one_hom,
      ← Hom.one_def, ← Hom.mul_def, _root_.mul_one]
  have hinv : i ≫ inv ((i ⊗ₘ j) ≫ μ[A]) = lift (𝟙 B) (toUnit B ≫ η[C]) := by
    rw [IsIso.comp_inv_eq]; exact key
  rw [← Category.assoc, hinv, lift_fst]

/-- Characterisation: the image of a direct factor under an automorphism of `A` is a direct
factor (with the transported complement).
Catalogue: nt-def-direct-factor. -/
theorem isDirectFactor_comp_aut {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] {i : B ⟶ A} (h : IsDirectFactor i) (α : A ≅ A)
    [IsMonHom α.hom] : IsDirectFactor (i ≫ α.hom) where
  isMonHom := by have := h.isMonHom; infer_instance
  isClosedImmersion := by
    have : IsIso α.hom.left := Functor.map_isIso (Over.forget _) α.hom
    rw [Over.comp_left]
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).2
      h.isClosedImmersion
  exists_isIso_add := by
    obtain ⟨C, _, hC, j, hj, hjc, hs⟩ := h.exists_isIso_add
    have := hj
    have : IsIso α.hom.left := Functor.map_isIso (Over.forget _) α.hom
    refine ⟨C, inferInstance, hC, j ≫ α.hom, inferInstance, ?_, ?_⟩
    · rw [Over.comp_left]
      exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).2 hjc
    rw [← tensorHom_comp_tensorHom, Category.assoc, ← IsMonHom.mul_hom, ← Category.assoc]
    infer_instance

/-- Characterisation: a direct factor is isomorphic to its image under any automorphism of `A`.
Catalogue: nt-def-direct-factor. -/
theorem isomorphicDirectFactors_comp_aut {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] {i : B ⟶ A} (h : IsDirectFactor i) (α : A ≅ A)
    [IsMonHom α.hom] : IsomorphicDirectFactors i (i ≫ α.hom) :=
  ⟨h, isDirectFactor_comp_aut h α, α, Iso.refl B, inferInstance,
    by rw [Iso.refl_hom, Category.id_comp]⟩

/-- Non-instance: the direct factors `0` and `A` of `A` are isomorphic only when `A` is the zero
abelian variety.
Catalogue: nt-def-direct-factor. -/
theorem nonempty_iso_of_isomorphicDirectFactors_one_id (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety A] (h : IsomorphicDirectFactors η[A] (𝟙 A)) :
    Nonempty (𝟙_ (Over (Spec (.of k))) ≅ A) := by
  obtain ⟨_, e, _, _⟩ := h.exists_aut
  exact ⟨e⟩

/-- Inhabitant (degenerate): the zero abelian variety over `ℚ` is a direct factor of itself.
Catalogue: nt-def-direct-factor. -/
theorem isDirectFactor_id_tensorUnit_rat : IsDirectFactor (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) :=
  isDirectFactor_id _

/-- Inhabitant (degenerate): the direct factor `Spec ℚ` of itself is isomorphic to itself.
Catalogue: nt-def-direct-factor. -/
theorem isomorphicDirectFactors_tensorUnit_rat :
    IsomorphicDirectFactors (𝟙 (𝟙_ (Over (Spec (.of ℚ)))))
      (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) :=
  ⟨isDirectFactor_id_tensorUnit_rat, isDirectFactor_id_tensorUnit_rat, Iso.refl _, Iso.refl _,
    inferInstanceAs (IsMonHom (𝟙 _)), rfl⟩

/-- Inhabitant (degenerate): `isomorphicDirectFactors_tensorUnit_rat` under a short name.
Catalogue: nt-def-direct-factor. -/
theorem isoDirectFactorsPointRat :
    IsomorphicDirectFactors (𝟙 (𝟙_ (Over (Spec (.of ℚ)))))
      (𝟙 (𝟙_ (Over (Spec (.of ℚ))))) :=
  isomorphicDirectFactors_tensorUnit_rat

end DirectFactor

section Reduced

/-- Degenerate case: for the trivial group every element is a universal norm (the norm of `G/G`
is the identity), so `H⁰_r = 0`.
Catalogue: nt-not-reduced-0-dimensional-galois-cohomology-group. -/
theorem subsingleton_reducedZerothCohomology_unit {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (ρ : Representation k Unit V) : Subsingleton ρ.reducedZerothCohomology := by
  have hV : ∀ v : V, v ∈ ρ.universalNorms := by
    intro v
    simp only [Representation.universalNorms, Submodule.mem_iInf]
    intro U _
    have hv : v ∈ Representation.invariants (ρ.comp U.toSubgroup.subtype) :=
      (Representation.mem_invariants _ v).2 fun g => by
        rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
    have : Subsingleton (Unit ⧸ U.toSubgroup) :=
      ⟨fun a b => QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => by
        rw [Subsingleton.elim x y]⟩
    refine Submodule.mem_map.2 ⟨⟨v, hv⟩, ⟨⟨v, hv⟩, ?_⟩, rfl⟩
    rw [Representation.norm, LinearMap.sum_apply, Fintype.sum_subsingleton _ 1,
      map_one, Module.End.one_apply]
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_comap.2 (hV _)

/-- For `G = ℤ/2` (discrete) acting trivially on `𝔽₂` the universal norms are `0`:
the norm of `G/1` is multiplication by `|G| = 2`.
Catalogue: nt-not-reduced-0-dimensional-galois-cohomology-group. -/
theorem universalNorms_trivial_zmod_two :
    (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).universalNorms = ⊥ := by
  set ρ := Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)
  let U : OpenNormalSubgroup (Multiplicative (ZMod 2)) :=
    { toSubgroup := ⊥, isOpen' := isOpen_discrete _ }
  have : Fintype (Multiplicative (ZMod 2) ⧸ U.toSubgroup) := Fintype.ofFinite _
  rw [eq_bot_iff]
  intro x hx
  have hx' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx U) this
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_map.1 hx'
  have hq : ∀ q, ρ.quotientToInvariants U.toSubgroup q y = y := fun q =>
    QuotientGroup.induction_on q fun _ => Subtype.ext rfl
  have hcard : Fintype.card (Multiplicative (ZMod 2) ⧸ U.toSubgroup) = 2 := by
    rw [Fintype.card_eq_nat_card]
    change (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2
    rw [Subgroup.index_bot]
    exact Nat.card_zmod 2
  rw [Submodule.mem_bot, Representation.norm, LinearMap.sum_apply]
  have key : ∀ t : ZMod 2, t + t = 0 := by decide
  simp only [hq, Finset.sum_const, Finset.card_univ, hcard, two_nsmul]
  rw [map_add]
  exact key _

/-- For `G = ℤ/2` (discrete) acting trivially on `𝔽₂`, Tate's
`Ĥ⁰(G, 𝔽₂) = 𝔽₂/2𝔽₂ = 𝔽₂` is nonzero (while the unreduced quotient by all of `M^G`, or by the
norms of `G/G`, is `0`).
Catalogue: nt-not-reduced-0-dimensional-galois-cohomology-group. -/
theorem nontrivial_reducedZerothCohomology_trivial_zmod_two :
    Nontrivial (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2))
      (ZMod 2)).reducedZerothCohomology := by
  refine ⟨⟨Submodule.Quotient.mk
    ⟨1, (Representation.mem_invariants _ _).2 fun _ => rfl⟩, 0, ?_⟩⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, universalNorms_trivial_zmod_two,
    Submodule.mem_bot]
  exact one_ne_zero

end Reduced

/-- Agreement: the additive group `𝔽₅⁺` (Mathlib's `AddCommGrpCat.of (ZMod 5)`) has order
`5`, while the multiplicative group `𝔽₅^×` has order `4`.
Catalogue: nt-not-additive-group-l. -/
theorem card_addCommGrpCat_of_zmod_five :
    Nat.card (AddCommGrpCat.of (ZMod 5)) = 5 ∧ Nat.card (ZMod 5)ˣ = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨Nat.card_zmod 5, by rw [Nat.card_eq_fintype_card, ZMod.card_units 5]⟩

end DirectFactorSanity
