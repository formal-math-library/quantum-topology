import Canon.CategoryTheory.Sites.Grothendieck
import Mathlib.Algebra.Category.CommAlgCat.Basic

namespace CategoryTheory

open Opposite Limits

universe w v u

section IsSieve

/-- The inclusion of the object `0` into the poset `0 < 1` is a sieve. -/
theorem Functor.isSieve_fromPUnit_zero : (Functor.fromPUnit.{0} (0 : Fin 2)).IsSieve := by
  refine ⟨fun x' f => ⟨Over.mk (𝟙 x'), ?_, fun g _ => ?_⟩, fun a b _ => Subsingleton.elim a b⟩
  · have h0 : f.left ≤ (0 : Fin 2) := leOfHom f.hom
    exact CostructuredArrow.obj_ext _ _ (nonpos_iff_eq_zero.mp h0).symm (Subsingleton.elim _ _)
  · exact CostructuredArrow.obj_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The inclusion of the object `1` into the poset `0 < 1` is not a sieve: `0 ⟶ 1` does not lift. -/
theorem Functor.not_isSieve_fromPUnit_one : ¬ (Functor.fromPUnit.{0} (1 : Fin 2)).IsSieve := by
  rintro ⟨h, -⟩
  obtain ⟨g, hg, -⟩ := h ⟨⟨⟩⟩ (Over.mk (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))
  have h10 : (1 : Fin 2) = 0 := congrArg (Over.forget _).obj hg
  exact absurd h10 (by decide)

/-- The functor from the discrete category on two objects to the point is not a sieve, since it
identifies two objects (although it is a discrete fibration). -/
theorem Functor.not_isSieve_star_discrete_bool : ¬ (Functor.star.{0} (Discrete Bool)).IsSieve := by
  rintro ⟨-, hinj⟩
  have h := @hinj ⟨true⟩ ⟨false⟩ rfl
  simp at h

end IsSieve

section IsBase

variable {C : Type u} [Category.{v} C]

/-- Every sieve is a base of itself. -/
theorem Presieve.isBase_arrows {X : C} (S : Sieve X) : S.arrows.IsBase S :=
  Sieve.generate_sieve S

/-- The single identity arrow is a base of the maximal sieve. -/
theorem Presieve.isBase_singleton_id_top (X : C) : (Presieve.singleton (𝟙 X)).IsBase ⊤ :=
  Sieve.generate_of_singleton_isSplitEpi (𝟙 X)

/-- The empty family is not a base of the maximal sieve. -/
theorem Presieve.not_isBase_bot_top (X : C) : ¬ (⊥ : Presieve X).IsBase ⊤ := by
  intro h
  have h1 : (Sieve.generate (⊥ : Presieve X)).arrows (𝟙 X) := by
    rw [show Sieve.generate (⊥ : Presieve X) = ⊤ from h]
    exact Sieve.top_apply _
  obtain ⟨_, _, _, hg, _⟩ := h1
  exact hg

end IsBase

section IsCorepresentableLocal

/-- The indiscrete topology (every sieve covers) is local on affines. -/
theorem GrothendieckTopology.isCorepresentableLocal_top (A : Type u) [Category.{v} A] :
    (⊤ : GrothendieckTopology (A ⥤ Type v)).IsCorepresentableLocal :=
  fun _ _ _ => GrothendieckTopology.top_covering

/-- With no affines (empty index category), the only topology local on affines is the indiscrete
one. -/
theorem GrothendieckTopology.isCorepresentableLocal_iff_eq_top_of_isEmpty (A : Type u)
    [Category.{v} A] [IsEmpty A] (J : GrothendieckTopology (A ⥤ Type v)) :
    J.IsCorepresentableLocal ↔ J = ⊤ := by
  constructor
  · intro h
    apply GrothendieckTopology.ext
    funext X
    exact Set.eq_univ_of_forall fun S => h S fun a => isEmptyElim a
  · rintro rfl
    exact isCorepresentableLocal_top A

/-- With no affines, the trivial topology (only maximal sieves cover) is not local on affines. -/
theorem GrothendieckTopology.not_isCorepresentableLocal_bot_of_isEmpty (A : Type u)
    [Category.{v} A] [IsEmpty A] :
    ¬ (⊥ : GrothendieckTopology (A ⥤ Type v)).IsCorepresentableLocal := by
  intro h
  have h' := h (X := (Functor.const A).obj PUnit) ⊥ fun a => isEmptyElim a
  rw [GrothendieckTopology.bot_covering] at h'
  exact (Sieve.bot_apply (𝟙 _)).mp (by rw [h']; exact Sieve.top_apply _)

end IsCorepresentableLocal

section IsCoveringFamilyTopology

variable {A : Type u} [Category.{v} A]

/-- The covering families of a topology local on affines (those generating a covering sieve) form
a topology given by covering families. -/
theorem GrothendieckTopology.toPretopology_isCoveringFamilyTopology
    (J : GrothendieckTopology (A ⥤ Type v)) (hJ : J.IsCorepresentableLocal) :
    J.toPretopology.IsCoveringFamilyTopology where
  saturated _ R T hR hRT :=
    J.superset_covering ((Sieve.generate_le_iff R _).mpr hRT) hR
  local_corepresentable X T hT := by
    refine hJ _ fun a f => ?_
    rw [← Sieve.pullbackArrows_comm]
    exact hT a f

/-- In a topology given by covering families, a family containing a covering family covers. -/
theorem Pretopology.IsCoveringFamilyTopology.mem_of_le {K : Pretopology (A ⥤ Type v)}
    (hK : K.IsCoveringFamilyTopology) {X : A ⥤ Type v} {R T : Presieve X} (hR : R ∈ K X)
    (hRT : R ≤ T) : T ∈ K X :=
  hK.saturated R T hR (le_trans hRT (Sieve.le_generate T))

/-- With no affines, the trivial pretopology (singleton isomorphisms only) is not a topology given by
covering families: locality forces the empty family to cover. -/
theorem Pretopology.not_isCoveringFamilyTopology_trivial_of_isEmpty (A : Type u)
    [Category.{v} A] [IsEmpty A] :
    ¬ (Pretopology.trivial (A ⥤ Type v)).IsCoveringFamilyTopology := by
  intro h
  obtain ⟨_, f, _, hf⟩ :=
    h.local_corepresentable (X := (Functor.const A).obj PUnit) ⊥ fun a => isEmptyElim a
  have hff : (⊥ : Presieve ((Functor.const A).obj PUnit)) f := by
    rw [hf]; exact Presieve.singleton_self f
  exact hff

end IsCoveringFamilyTopology

section IsSheafOver

variable {A : Type u} [Category.{v} A]

/-- Every presheaf on `Aff/X` is a sheaf for the trivial topology (only maximal sieves cover). -/
theorem Presieve.isSheafOver_bot (X : A ⥤ Type v)
    (F : (CostructuredArrow coyoneda X)ᵒᵖ ⥤ Type w) : Presieve.IsSheafOver ⊥ X F := by
  intro U G hG
  rw [GrothendieckTopology.bot_covering] at hG
  subst hG
  rw [show Sieve.functorPullback (CostructuredArrow.proj coyoneda X ⋙ coyoneda)
      (⊤ : Sieve (coyoneda.obj U.left)) = ⊤ from Sieve.functorPullback_top _ _]
  exact Presieve.isSheafFor_top F

/-- The constant presheaf `Bool` on `Aff/Spec a` is not a sheaf for the indiscrete topology: the
empty sieve covers, and the empty family has two amalgamations. -/
theorem Presieve.not_isSheafOver_top_const_bool (a : A) :
    ¬ Presieve.IsSheafOver ⊤ (coyoneda.obj (op a))
      ((Functor.const (CostructuredArrow coyoneda (coyoneda.obj (op a)))ᵒᵖ).obj Bool) := by
  intro h
  let U := CostructuredArrow.mk (𝟙 (coyoneda.obj (op a)))
  let E := CostructuredArrow.proj coyoneda (coyoneda.obj (op a)) ⋙ coyoneda
  have hbot : ∀ {Y} (g : Y ⟶ U), ¬ (Sieve.functorPullback E ⊥).arrows g :=
    fun g hg => (Sieve.bot_apply (E.map g)).mp hg
  obtain ⟨t, -, ht⟩ := h U ⊥ GrothendieckTopology.top_covering
    (fun _ g hg => (hbot g hg).elim) (fun _ _ _ _ _ _ _ hg _ _ => (hbot _ hg).elim)
  have h1 := ht true fun _ g hg => (hbot g hg).elim
  have h2 := ht false fun _ g hg => (hbot g hg).elim
  cases h1.trans h2.symm

/-- The empty presheaf on `Aff/Spec a` is not a sheaf for the indiscrete topology: the empty family
over the covering empty sieve has no amalgamation. -/
theorem Presieve.not_isSheafOver_top_const_empty (a : A) :
    ¬ Presieve.IsSheafOver ⊤ (coyoneda.obj (op a))
      ((Functor.const (CostructuredArrow coyoneda (coyoneda.obj (op a)))ᵒᵖ).obj PEmpty.{1}) := by
  intro h
  let U := CostructuredArrow.mk (𝟙 (coyoneda.obj (op a)))
  let E := CostructuredArrow.proj coyoneda (coyoneda.obj (op a)) ⋙ coyoneda
  have hbot : ∀ {Y} (g : Y ⟶ U), ¬ (Sieve.functorPullback E ⊥).arrows g :=
    fun g hg => (Sieve.bot_apply (E.map g)).mp hg
  obtain ⟨t, -, -⟩ := h U ⊥ GrothendieckTopology.top_covering
    (fun _ g hg => (hbot g hg).elim) (fun _ _ _ _ _ _ _ hg _ _ => (hbot _ hg).elim)
  exact PEmpty.elim t

end IsSheafOver

namespace PrepWitness

section Epimorphic

variable (A : Type u) [Category.{v} A]

/-- The epimorphic topology on `A ⥤ Type v`: a sieve covers `X` when it contains every map from a
corepresentable `Spec a ⟶ X`, that is, when its members are jointly surjective on points. -/
def epiTopology : GrothendieckTopology (A ⥤ Type v) where
  sieves X := {S | ∀ (a : A) (f : coyoneda.obj (op a) ⟶ X), S f}
  top_mem' _ _ _ := trivial
  pullback_stable' _ _ _ g hS a f := hS a (f ≫ g)
  transitive' X S hS R hR a f := by
    have h := hR (hS a f) a (𝟙 _)
    rwa [Sieve.pullback_apply, Category.id_comp] at h

end Epimorphic

/-- On `ℤ`-functors, the empty family does not cover `Spec ℤ` in the epimorphic topology. -/
theorem bot_not_mem_epiTopology :
    (⊥ : Presieve (coyoneda.obj (op (CommAlgCat.of ℤ ℤ)))) ∉
      (epiTopology (CommAlgCat.{0} ℤ)).toPretopology _ := by
  intro h
  have h' := h (CommAlgCat.of ℤ ℤ) (𝟙 _)
  rw [Sieve.generate_apply] at h'
  obtain ⟨_, _, _, hg, _⟩ := h'
  exact hg

end PrepWitness

namespace PrepWitness

/-- The epimorphic topology is local on affines. -/
theorem epiTopology_isCorepresentableLocal (A : Type u) [Category.{v} A] :
    (epiTopology A).IsCorepresentableLocal := by
  intro X S hS a f
  have h := hS a f a (𝟙 _)
  rwa [Sieve.pullback_apply, Category.id_comp] at h

end PrepWitness

/-- Goerss's topology given by covering families on `ℤ`-functors `CommAlgCat ℤ ⥤ Type`: the
jointly surjective families of the epimorphic topology (the canonical topology of the presheaf
topos), in which the empty family does not cover `Spec ℤ`.
Catalogue: ht-def-grothendieck-topology-given-by-covering-families. -/
theorem epiFamilyTopology_prepWitness :
    (PrepWitness.epiTopology (CommAlgCat.{0} ℤ)).toPretopology.IsCoveringFamilyTopology :=
  GrothendieckTopology.toPretopology_isCoveringFamilyTopology _
    (PrepWitness.epiTopology_isCorepresentableLocal _)

namespace PrepWitness

/-- The witness is not the indiscrete topology given by covering families: it satisfies the
definition, yet the empty family does not cover `Spec ℤ`.
Catalogue: ht-def-grothendieck-topology-given-by-covering-families. -/
theorem epiTopology_isCoveringFamilyTopology_and_bot_not_mem :
    (epiTopology (CommAlgCat.{0} ℤ)).toPretopology.IsCoveringFamilyTopology ∧
      (⊥ : Presieve (coyoneda.obj (op (CommAlgCat.of ℤ ℤ)))) ∉
        (epiTopology (CommAlgCat.{0} ℤ)).toPretopology _ :=
  ⟨epiFamilyTopology_prepWitness, bot_not_mem_epiTopology⟩

end PrepWitness

section PretopologyAgreement

variable {A : Type u} [Category.{v} A]

/-- Mathlib's `Pretopology` (fields `has_isos`, `pullbacks`, `transitive`: Goerss's axioms (1),
(3), (4)) completed by `Pretopology.toGrothendieck` agrees with Goerss's completion by saturation
(5): a family `T` on `X` covers in the completion exactly when some family `R ∈ K X` has every
member factoring through a member of `T`.
Catalogue: ht-def-pretopology-basis-for-a-grothendieck-topology. -/
theorem pretopology_toGrothendieck_agreement (K : Pretopology (A ⥤ Type v)) {X : A ⥤ Type v}
    (T : Presieve X) :
    T ∈ K.toGrothendieck.toPretopology X ↔ ∃ R ∈ K X, R ≤ (Sieve.generate T).arrows :=
  Iff.rfl

end PretopologyAgreement

end CategoryTheory
