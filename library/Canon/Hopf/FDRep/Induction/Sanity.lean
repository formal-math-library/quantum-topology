import Canon.Hopf.FDRep.Induce.Sanity
import Canon.Hopf.FDRep.Induction
import Canon.Lemmas.Hopf.FDRepModuleInduced
import Mathlib.CategoryTheory.Adjunction.Unique
import Canon.Lemmas.Hopf.DoubleCenter.InductionMonad
import Mathlib.GroupTheory.Coset.Card

/-!
# Tests for induction of finite-dimensional representations

The unit and counit of the adjunction and the unit and product of the monad are computed on
classes. Induction is transitive, by `c ⊗ (b ⊗ x) ↦ c ψ(b) ⊗ x`, from a subgroup it multiplies
dimensions by the index, and the modules over the monad are the representations of `B`.
-/

namespace Hopf.FDRep.InductionSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory

section Induce

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

/-- Value. The unit of the adjunction is `x ↦ 1 ⊗ x`. -/
theorem induceAdjunction_unit (X : FDRep k A) (x : X.V) :
    underlyingMap ((induceAdjunction φ).unit.app X) x = inducedMk φ X 1 x :=
  rfl

/-- Value. The counit is `b ⊗ m ↦ b m`. -/
theorem induceAdjunction_counit (M : FDRep k B) (b : B) (m : M.V) :
    underlyingMap ((induceAdjunction φ).counit.app M)
      (inducedMk φ ((restrict φ).obj M) b m) = M.ρ b m :=
  rfl

/-- Value. A morphism `f` out of the induced representation corresponds to `x ↦ f (1 ⊗ x)`. -/
theorem induceAdjunction_homEquiv {X : FDRep k A} {M : FDRep k B}
    (f : (induce φ).obj X ⟶ M) (x : X.V) :
    underlyingMap ((induceAdjunction φ).homEquiv X M f) x =
      underlyingMap f (inducedMk φ X 1 x) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Value. A morphism `g` into a restriction corresponds to `b ⊗ x ↦ b g(x)`. -/
theorem induceAdjunction_homEquiv_symm {X : FDRep k A} {M : FDRep k B}
    (g : X ⟶ (restrict φ).obj M) (b : B) (x : X.V) :
    underlyingMap (((induceAdjunction φ).homEquiv X M).symm g) (inducedMk φ X b x) =
      M.ρ b (underlyingMap g x) := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- Property. The correspondence is linear: Frobenius reciprocity is an isomorphism of vector
spaces, not just a bijection. -/
theorem induceAdjunction_homEquiv_linear {X : FDRep k A} {M : FDRep k B}
    (f g h : (induce φ).obj X ⟶ M) (c : k)
    (e : underlyingMap h = c • underlyingMap f + underlyingMap g) :
    underlyingMap ((induceAdjunction φ).homEquiv X M h) =
      c • underlyingMap ((induceAdjunction φ).homEquiv X M f) +
        underlyingMap ((induceAdjunction φ).homEquiv X M g) := by
  refine LinearMap.ext fun x => ?_
  have := DFunLike.congr_fun e (inducedMk φ X 1 x)
  rw [induceAdjunction_homEquiv φ h]
  refine this.trans ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, induceAdjunction_homEquiv φ f,
    induceAdjunction_homEquiv φ g]
  rfl

/-- Degenerate case. Along the identity induction gives the representation back: the unit
`x ↦ 1 ⊗ x` is bijective. -/
theorem induce_id_unit_bijective (X : FDRep k B) :
    Function.Bijective (underlyingMap ((induceAdjunction (AlgHom.id k B)).unit.app X)) :=
  InduceSanity.inducedMk_one_id_bijective X

/-- Property. Induction is transitive: inducing along `φ` and then along `ψ` is inducing along
their composite. -/
theorem induce_comp_iso {A' : Type u} [Ring A'] [Algebra k A'] (χ : A' →ₐ[k] B) {C : Type u}
    [Ring C] [Algebra k C] [FiniteDimensional k C] (ψ : B →ₐ[k] C) :
    Nonempty (induce χ ⋙ induce ψ ≅ induce (ψ.comp χ)) :=
  ⟨((induceAdjunction χ).comp (induceAdjunction ψ)).leftAdjointUniq
    (induceAdjunction (ψ.comp χ))⟩


/-- Value. The comparison of two successive inductions with induction along the composite is
`c ⊗ (b ⊗ x) ↦ c ψ(b) ⊗ x`, and it is an isomorphism of functors. -/
theorem induce_comp_value {A' : Type u} [Ring A'] [Algebra k A'] (χ : A' →ₐ[k] B) {C : Type u}
    [Ring C] [Algebra k C] [FiniteDimensional k C] (ψ : B →ₐ[k] C) :
    ∃ e : induce χ ⋙ induce ψ ≅ induce (ψ.comp χ), ∀ (X : FDRep k A') (c : C) (b : B) (x : X.V),
      underlyingMap (e.hom.app X) (inducedMk ψ ((induce χ).obj X) c (inducedMk χ X b x)) =
        inducedMk (ψ.comp χ) X (c * ψ b) x := by
  refine ⟨((induceAdjunction χ).comp (induceAdjunction ψ)).leftAdjointUniq
    (induceAdjunction (ψ.comp χ)), fun X c b x => ?_⟩
  let e := ((induceAdjunction χ).comp (induceAdjunction ψ)).leftAdjointUniq
    (induceAdjunction (ψ.comp χ))
  have h : underlyingMap (e.hom.app X) (inducedMk ψ ((induce χ).obj X) 1 (inducedMk χ X 1 x)) =
      inducedMk (ψ.comp χ) X 1 x :=
    LinearMap.congr_fun (congrArg underlyingMap (Adjunction.unit_leftAdjointUniq_hom_app
      ((induceAdjunction χ).comp (induceAdjunction ψ)) (induceAdjunction (ψ.comp χ)) X)) x
  have hc : inducedMk ψ ((induce χ).obj X) c (inducedMk χ X b x) =
      (inducedObj ψ ((induce χ).obj X)).ρ (c * ψ b)
        (inducedMk ψ ((induce χ).obj X) 1 (inducedMk χ X 1 x)) := by
    refine Eq.trans ?_ (inducedObj_ρ_inducedMk ψ ((induce χ).obj X) (c * ψ b) 1 _).symm
    rw [mul_one]
    refine Eq.trans ?_ (inducedMk_mul ψ ((induce χ).obj X) c b _).symm
    congr 1
    exact ((inducedObj_ρ_inducedMk χ X b 1 x).trans (by rw [mul_one])).symm
  change underlyingMap (e.hom.app X) _ = _
  rw [hc]
  refine (IsRepHom.apply (e.hom.app X).2 _ _).trans ?_
  refine (congrArg (((induce (ψ.comp χ)).obj X).ρ (c * ψ b)) h).trans ?_
  exact (inducedObj_ρ_inducedMk (ψ.comp χ) X _ 1 x).trans (by rw [mul_one])

/-- The space on which the adjunction is built is the module `B ⊗_A X` of the lemma for arbitrary
rings and modules, by `b ⊗ x ↦ b ⊗ x`. -/
theorem inducedSpace_eq_moduleInduced (X : FDRep k A) :
    letI : Module A B := Module.compHom B φ.toRingHom
    haveI := isScalarTower_compHom_algHom φ
    letI : Module A X.V := Module.compHom X.V X.ρ.toRingHom
    letI : Module B (InducedSpace φ X) :=
      Module.compHom (InducedSpace φ X) (inducedObj φ X).ρ.toRingHom
    ∃ e : Module.Induced A B X.V ≃ₗ[B] InducedSpace φ X,
      ∀ b x, e (Submodule.Quotient.mk (b ⊗ₜ[ℤ] x)) = inducedMk φ X b x :=
  exists_linearEquiv_moduleInduced φ X

end Induce

section Index

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] (K : Subgroup G)

/-- Example. Induction from a subgroup multiplies the dimension by the index:
`dim (k[G] ⊗_{k[K]} X) = [G : K] dim X`. -/
theorem finrank_induce_subgroup (X : FDRep k (MonoidAlgebra k K)) :
    Module.finrank k ((induce (MonoidAlgebra.mapDomainAlgHom k k K.subtype)).obj X).V =
      K.index * Module.finrank k X.V := by
  classical
  let φ := MonoidAlgebra.mapDomainAlgHom k k K.subtype
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ K)
  let q : Fin K.index ≃ G ⧸ K :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; rfl)).symm
  let s : Fin K.index → MonoidAlgebra k G := fun i => MonoidAlgebra.single (q i).out 1
  refine InduceSanity.finrank_induce_of_free φ s ?_ X
  let Φ : (Fin K.index → MonoidAlgebra k K) →ₗ[k] MonoidAlgebra k G :=
    ∑ i, LinearMap.mulLeft k (s i) ∘ₗ φ.toLinearMap ∘ₗ LinearMap.proj i
  have hΦ : (⇑Φ) = fun a => ∑ i, s i * φ (a i) := funext fun a => by simp [Φ]
  rw [← hΦ]
  have hsurj : Function.Surjective Φ := fun w => by
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero Φ⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha, hb]⟩
    | single g r =>
      let i := q.symm (g : G ⧸ K)
      have hg : (q i).out⁻¹ * g ∈ K := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq', q.apply_symm_apply]
      refine ⟨Pi.single i (MonoidAlgebra.single ⟨_, hg⟩ r), ?_⟩
      rw [hΦ]
      dsimp only
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp [φ, s, MonoidAlgebra.single_mul_single]
  have hcard : Module.finrank k (Fin K.index → MonoidAlgebra k K) =
      Module.finrank k (MonoidAlgebra k G) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_eq_card_basis (MonoidAlgebra.basis K k),
      Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, K.index_mul_card]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).2 hsurj, hsurj⟩

end Index

section Monad

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- Value. `A` acts on `B ⊗_A X` through left multiplication by `φ a`. -/
theorem inductionMonad_obj_ρ (X : FDRep k A) (a : A) (b : B) (x : X.V) :
    ((inductionMonad φ).obj X).ρ a (inducedMk (φ : A →ₐ[k] B) X b x) =
      inducedMk (φ : A →ₐ[k] B) X ((φ : A →ₐ[k] B) a * b) x :=
  rfl

/-- Value. The unit of the monad is `x ↦ 1 ⊗ x`. -/
theorem inductionMonad_η (X : FDRep k A) (x : X.V) :
    underlyingMap ((inductionMonad φ).η.app X) x = inducedMk (φ : A →ₐ[k] B) X 1 x :=
  rfl

/-- Value. The multiplication is `b ⊗ (c ⊗ x) ↦ b c ⊗ x`, in this order. -/
theorem inductionMonad_μ (X : FDRep k A) (b c : B) (x : X.V) :
    underlyingMap ((inductionMonad φ).μ.app X)
        (inducedMk (φ : A →ₐ[k] B) ((inductionMonad φ).obj X) b
          (inducedMk (φ : A →ₐ[k] B) X c x)) =
      inducedMk (φ : A →ₐ[k] B) X (b * c) x :=
  rfl

/-- Property. The modules over the monad are the representations of `B`, a representation `M`
going to the module with action `b ⊗ m ↦ b m`. -/
theorem inductionMonad_algebra_eq_rep :
    (∃ G : (inductionMonad φ).Algebra ⥤ FDRep k B,
      Monad.comparison (induceAdjunction (φ : A →ₐ[k] B)) ⋙ G = 𝟭 _ ∧
        G ⋙ Monad.comparison (induceAdjunction (φ : A →ₐ[k] B)) = 𝟭 _) ∧
      ∀ (M : FDRep k B) (b : B) (m : M.V),
        underlyingMap ((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj M).a
          (inducedMk (φ : A →ₐ[k] B) ((restrict (φ : A →ₐ[k] B)).obj M) b m) = M.ρ b m :=
  ⟨⟨algebraToRep φ, comparison_algebraToRep φ, algebraToRep_comparison φ⟩, fun _ _ _ => rfl⟩


/-- Degenerate case. Along the identity `B ⊗_B X` has the dimension of `X`. -/
theorem finrank_inductionMonad_id (X : FDRep k B) :
    Module.finrank k ((inductionMonad (BialgHom.id k B)).obj X).V = Module.finrank k X.V :=
  (LinearEquiv.ofBijective (inducedMk (AlgHom.id k B) X 1)
    (InduceSanity.inducedMk_one_id_bijective X)).finrank_eq.symm

/-- Non-example. From the ground field the unit is not bijective once `B` has dimension above one:
`B` and `k` differ in dimension. -/
theorem inductionMonad_ofId_η_not_bijective (hB : 1 < Module.finrank k B) :
    ¬ Function.Bijective
      (underlyingMap ((inductionMonad (Bialgebra.unitBialgHom k B)).η.app (trivial k k))) := by
  intro h
  have h1 := (LinearEquiv.ofBijective _ h).finrank_eq
  change Module.finrank k k = Module.finrank k ((induce (Algebra.ofId k B)).obj (trivial k k)).V
    at h1
  rw [InduceSanity.finrank_induce_ofId] at h1
  change Module.finrank k k = Module.finrank k B * Module.finrank k k at h1
  rw [Module.finrank_self] at h1
  omega

/-- Example. For the trivial subgroup of the symmetric group on three letters the monad sends the
trivial representation to the group algebra, of dimension six, and its unit is not bijective. -/
theorem inductionMonad_perm_three :
    Module.finrank k ((inductionMonad (Bialgebra.unitBialgHom k
        (MonoidAlgebra k (Equiv.Perm (Fin 3))))).obj (trivial k k)).V = 6 ∧
      ¬ Function.Bijective (underlyingMap ((inductionMonad (Bialgebra.unitBialgHom k
        (MonoidAlgebra k (Equiv.Perm (Fin 3))))).η.app (trivial k k))) := by
  have h : Module.finrank k (MonoidAlgebra k (Equiv.Perm (Fin 3))) = 6 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) k)]
    simp [Fintype.card_perm, Nat.factorial]
  refine ⟨?_, inductionMonad_ofId_η_not_bijective (by omega)⟩
  change Module.finrank k ((induce (Algebra.ofId k
    (MonoidAlgebra k (Equiv.Perm (Fin 3))))).obj (trivial k k)).V = 6
  rw [InduceSanity.finrank_induce_ofId, h]
  change 6 * Module.finrank k k = 6
  rw [Module.finrank_self]

end Monad

end Hopf.FDRep.InductionSanity
