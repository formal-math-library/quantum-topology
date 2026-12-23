import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe u v

open CategoryTheory MonoidalCategory

namespace RepFusion

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The endomorphisms of the unit object `𝟙` of `Rep(G) = FDRep k G` (the trivial representation
on `k`) are the scalars: an endomorphism `f` is sent to `f 1 ∈ k`, and a scalar `c` to `c • 𝟙`.
This holds over every field and for every group (no finiteness is used).

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
noncomputable def endTensorUnitEquiv : (𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G)) ≃ₗ[k] k where
  toFun f := f.hom.hom.hom (1 : k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • 𝟙 _
  left_inv f := by
    ext : 3
    exact mul_one _
  right_inv c := mul_one c

/-- The identity of the unit of `Rep(G)` has scalar `1`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
@[simp]
theorem endTensorUnitEquiv_id : endTensorUnitEquiv k G (𝟙 (𝟙_ (FDRep k G))) = 1 :=
  rfl

/-- The endomorphism space of the unit of `Rep(G)` is one-dimensional over `k`: the unit clause
that separates a fusion category from a multifusion one.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem finrank_end_tensorUnit : Module.finrank k (𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G)) = 1 :=
  (endTensorUnitEquiv k G).finrank_eq.trans (Module.finrank_self k)

/-- For any rigid structure on `Rep(G)`, if `Rep(G)` is a multifusion category then it is a
fusion category: the remaining clause, `End(𝟙) = k`, always holds.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem isFusionCategory_of_isMultifusionCategory [RigidCategory (FDRep k G)]
    (h : IsMultifusionCategory k (FDRep k G)) : IsFusionCategory k (FDRep k G) :=
  { h with finrank_end_tensorUnit := finrank_end_tensorUnit k G }

section Splitting

open Limits

variable {K : Type u} [Field K] {H : Type u} [Group H] [Finite H] [NeZero (Nat.card H : K)]

/-- The inductive step of semisimplicity for `Rep(H)`, `H` a finite group whose order is invertible
in the field `K`: a nonzero object `V` that is not simple is a biproduct `W ⊞ Q` of two nonzero
objects. A proper nonzero subobject `W ↪ V` splits, since every object of `Rep(H)` is injective
(Maschke), and `Q` is its cokernel.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem exists_biprod_iso_of_not_simple (V : FDRep K H) (hV : ¬ IsZero V) (hs : ¬ Simple V) :
    ∃ (W Q : FDRep K H), ¬ IsZero W ∧ ¬ IsZero Q ∧ Nonempty (V ≅ W ⊞ Q) := by
  obtain ⟨W, f, hm, hf⟩ : ∃ (W : FDRep K H) (f : W ⟶ V) (_ : Mono f), ¬ (IsIso f ↔ f ≠ 0) := by
    by_contra h
    exact hs ⟨fun {Y} g hg => Classical.byContradiction fun hne => h ⟨Y, g, hg, hne⟩⟩
  have key : IsIso f → f = 0 → False := by
    intro hi h0
    apply hV
    rw [IsZero.iff_id_eq_zero]
    subst h0
    rw [← IsIso.inv_hom_id (0 : W ⟶ V), comp_zero]
  have : IsSplitMono f :=
    IsSplitMono.mk' ⟨Injective.factorThru (𝟙 W) f, Injective.comp_factorThru _ _⟩
  refine ⟨W, cokernel f, ?_, ?_, ⟨biprod.uniqueUpToIso W (cokernel f)
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))⟩⟩
  · intro hW
    exact hf ⟨fun hi h0 => key hi h0, fun hne => absurd (hW.eq_of_src _ _) hne⟩
  · intro hQ
    have : Epi f := Preadditive.epi_of_cokernel_zero (hQ.eq_of_tgt _ _)
    have hi : IsIso f := isIso_of_mono_of_epi f
    exact hf ⟨fun hi h0 => key hi h0, fun _ => hi⟩

end Splitting

section Semisimple

open Limits

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The family on `Fin m ⊕ Fin n` that is `S` on the left and `T` on the right.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
abbrev sumFam {C : Type*} {m n : ℕ} (S : Fin m → C) (T : Fin n → C) : Fin m ⊕ Fin n → C :=
  fun i => Sum.rec S T i

/-- In a preadditive category, `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`, indexed by `Fin m ⊕ Fin n`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
noncomputable def biprodBiproductSumIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m n : ℕ} (S : Fin m → C) (T : Fin n → C) :
    (⨁ S) ⊞ (⨁ T) ≅ ⨁ (sumFam S T) where
  hom := biproduct.lift (@Sum.rec _ _ (fun i => (⨁ S) ⊞ (⨁ T) ⟶ sumFam S T i)
    (fun a => biprod.fst ≫ biproduct.π S a) (fun b => biprod.snd ≫ biproduct.π T b))
  inv := biproduct.desc (@Sum.rec _ _ (fun i => sumFam S T i ⟶ (⨁ S) ⊞ (⨁ T))
    (fun a => biproduct.ι S a ≫ biprod.inl) (fun b => biproduct.ι T b ≫ biprod.inr))
  hom_inv_id := by
    rw [biproduct.lift_desc, Fintype.sum_sum_type]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    exact biprod.total (X := ⨁ S) (Y := ⨁ T)
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    rcases i with a | b <;> rcases j with a' | b' <;>
      erw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π] <;> dsimp only <;>
      simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, zero_comp, Category.comp_id]
    · by_cases h : a = a'
      · subst h; simp
      · rw [biproduct.ι_π_ne _ h]
        exact (biproduct.ι_π_ne (sumFam S T) (Sum.inl_injective.ne h)).symm
    · rw [comp_zero]; exact (biproduct.ι_π_ne (sumFam S T) Sum.inl_ne_inr).symm
    · rw [comp_zero]; exact (biproduct.ι_π_ne (sumFam S T) Sum.inr_ne_inl).symm
    · by_cases h : b = b'
      · subst h; simp
      · rw [biproduct.ι_π_ne _ h]
        exact (biproduct.ι_π_ne (sumFam S T) (Sum.inr_injective.ne h)).symm

/-- `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`, reindexed over `Fin (m + n)`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
noncomputable def biprodBiproductIso {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {m n : ℕ} (S : Fin m → C) (T : Fin n → C) :
    (⨁ S) ⊞ (⨁ T) ≅ ⨁ (sumFam S T ∘ finSumFinEquiv.symm) :=
  biprodBiproductSumIso S T ≪≫ biproduct.whiskerEquiv finSumFinEquiv fun j => eqToIso (by simp)

variable {K : Type u} [Field K] {H : Type u} [Group H]

/-- The underlying vector space of a representation, as a functor `Rep(H) ⥤ Vect_K`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
abbrev underlyingModule : FDRep K H ⥤ ModuleCat K :=
  Action.forget (FGModuleCat K) H ⋙ ObjectProperty.ι _

/-- The underlying vector space of an object of `Rep(H)` is finite-dimensional.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem finite_underlyingModule (V : FDRep K H) : Module.Finite K (underlyingModule.obj V) :=
  V.V.property

attribute [local instance] finite_underlyingModule

/-- Dimension is additive on biproducts in `Rep(H)`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem finrank_biprod (X Y : FDRep K H) :
    Module.finrank K (underlyingModule.obj (X ⊞ Y)) =
      Module.finrank K (underlyingModule.obj X) + Module.finrank K (underlyingModule.obj Y) := by
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts
    (underlyingModule (K := K) (H := H))
  rw [(underlyingModule.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq]
  exact Module.finrank_prod

/-- A nonzero object of `Rep(H)` has positive dimension.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem finrank_pos_of_not_isZero (V : FDRep K H) (hV : ¬ IsZero V) :
    0 < Module.finrank K (underlyingModule.obj V) := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have : Subsingleton (underlyingModule.obj V) := Module.finrank_zero_iff.mp h
  apply hV
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact @Subsingleton.elim _ this _ _

variable (K H) in
/-- The regular representation `K[H]` of a finite group `H`, as an object of `Rep(H)`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
noncomputable abbrev regularRep [Finite H] : FDRep K H :=
  FDRep.of (Representation.ofMulAction K H H)

/-- Every nonzero object `X` of `Rep(H)` receives a nonzero map from the regular representation
(`e_h ↦ h · x` for a nonzero vector `x`).

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem exists_ne_zero_from_regularRep [Finite H] (X : FDRep K H) (hX : ¬ IsZero X) :
    ∃ g : regularRep K H ⟶ X, g ≠ 0 := by
  have hpos := finrank_pos_of_not_isZero X hX
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hpos
  let F := forget₂ (FDRep K H) (Rep K H)
  let f : F.obj (regularRep K H) ⟶ F.obj X := Rep.leftRegularHom (F.obj X) x
  refine ⟨F.preimage f, fun hg => hx ?_⟩
  have h1 : f = 0 := by rw [← F.map_preimage f, hg, F.map_zero]
  have h3 := Rep.leftRegularHom_hom_single (A := F.obj X) (1 : H) x (1 : K)
  rw [show Rep.leftRegularHom (F.obj X) x = 0 from h1] at h3
  simp only [map_one, one_smul] at h3
  exact h3.symm

variable [Finite H] [NeZero (Nat.card H : K)]

/-- `Rep(H)` is semisimple, for `H` a finite group whose order is invertible in `K` (Maschke): every
object of dimension `n` is a finite biproduct of simple objects. The proof is by strong induction
on `n`, splitting a nonzero non-simple object into two nonzero summands.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem exists_iso_biproduct_simple_of_finrank : ∀ (n : ℕ) (V : FDRep K H),
    Module.finrank K (underlyingModule.obj V) = n →
    ∃ (m : ℕ) (S : Fin m → FDRep K H), (∀ i, Simple (S i)) ∧ Nonempty (V ≅ ⨁ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn
  by_cases hz : IsZero V
  · exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨hz.iso ((IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ fun i => Fin.elim0 i))⟩⟩
  by_cases hs : Simple V
  · exact ⟨1, fun _ => V, fun _ => hs, ⟨(biproductUniqueIso (fun _ : Fin 1 => V)).symm⟩⟩
  obtain ⟨W, Q, hW, hQ, ⟨e⟩⟩ := exists_biprod_iso_of_not_simple V hz hs
  have hsum : n = Module.finrank K (underlyingModule.obj W) +
      Module.finrank K (underlyingModule.obj Q) := by
    rw [← hn, (underlyingModule.mapIso e).toLinearEquiv.finrank_eq, finrank_biprod]
  have hW' := finrank_pos_of_not_isZero W hW
  have hQ' := finrank_pos_of_not_isZero Q hQ
  obtain ⟨m₁, S, hS, ⟨eS⟩⟩ := ih _ (by omega) W rfl
  obtain ⟨m₂, T, hT, ⟨eT⟩⟩ := ih _ (by omega) Q rfl
  refine ⟨m₁ + m₂, sumFam S T ∘ finSumFinEquiv.symm, fun i => ?_,
    ⟨e ≪≫ biprod.mapIso eS eT ≪≫ biprodBiproductIso S T⟩⟩
  rcases h : finSumFinEquiv.symm i with a | b <;> simp only [Function.comp_apply, h]
  exacts [hS a, hT b]

/-- `Rep(H)` is semisimple: every object is a finite biproduct of simple objects. This is the
clause `exists_iso_biproduct_simple` of a multifusion category, for `H` a finite group whose order
is invertible in `K`.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem exists_iso_biproduct_simple (V : FDRep K H) :
    ∃ (m : ℕ) (S : Fin m → FDRep K H), (∀ i, Simple (S i)) ∧ Nonempty (V ≅ ⨁ S) :=
  exists_iso_biproduct_simple_of_finrank _ V rfl

/-- A finite group `H` whose order is invertible in `K` has finitely many simple representations up
to isomorphism: each is isomorphic to a summand of the regular representation.

See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 3, pdf p. 73.

Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → FDRep K H), ∀ X : FDRep K H, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨m, T, hT, ⟨e⟩⟩ := exists_iso_biproduct_simple (regularRep K H)
  refine ⟨m, T, fun X hX => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne_zero_from_regularRep X (Simple.not_isZero X)
  have h' : e.inv ≫ g ≠ 0 := fun h => hg (by simpa using congrArg (e.hom ≫ ·) h)
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι T i ≫ e.inv ≫ g ≠ 0 := by
    by_contra! hall
    exact h' (biproduct.hom_ext' _ _ fun i => by simpa using hall i)
  have := hT i
  have := isIso_of_hom_simple hi
  exact ⟨i, ⟨(asIso (biproduct.ι T i ≫ e.inv ≫ g)).symm⟩⟩

/-- `Rep(H) = FDRep K H`, for a finite group `H` whose order is invertible in the field `K`, is a
fusion category for every rigid structure on it (for instance the one obtained from its symmetric
braiding): Hom spaces are finite-dimensional, every object is a finite biproduct of simple objects,
there are finitely many simple objects up to isomorphism, and `End(𝟙) = K`.
Here `K` and `H` lie in one universe.

See more: Douglas, Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Recollection 2.1.9, pdf p. 40.
Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem isFusionCategory [RigidCategory (FDRep K H)] : IsFusionCategory K (FDRep K H) :=
  isFusionCategory_of_isMultifusionCategory K H
    { finiteDimensional_hom := fun _ _ => inferInstance
      exists_iso_biproduct_simple := exists_iso_biproduct_simple
      exists_simple_representatives := exists_simple_representatives }

end Semisimple

end RepFusion
