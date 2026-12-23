import Canon.Lemmas.ComplementaryLemmas.PartialFamilies.Fibre
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# The partial families form a symmetric monoidal ∞-category

The fibre over `⟨n⟩` is the `n`-fold product of the nerve of the category of finite sets and
relations.  So the finite families of finite sets are a symmetric monoidal ∞-category, whose tensor
product consists of the nonempty partial families of elements.

## Main results

* `ComplementaryLemmas.PartialFamilies.Family.evalHom`: the morphism to a member, over `ρ^i`.
* `ComplementaryLemmas.PartialFamilies.Family.isSymmetricMonoidal_proj`: the statement.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace ComplementaryLemmas.PartialFamilies.Family

/-- The functor from finite sets to families with one member. -/
abbrev one : FinRel ⥤ Family :=
  toTuple ⋙ fam 1

/-- **The underlying ∞-category is the nerve of the category of finite sets and relations.** -/
noncomputable def underlyingIso : nerve FinRel ≅ (underlying proj : SSet.{0}) :=
  asIso (nerveMap toTuple) ≪≫ fibreIso 1

/-- The underlying ∞-category is included by the functor to families with one member. -/
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap one :=
  rfl

variable {n : ℕ} (i : Fin n)

/-- The morphism from a family to the family with one of its members, over the pointed map `ρ^i`:
it relates the partial families with one element, of this member, to this element. -/
def evalHom (X : Fin n → FinRel) : (fam n).obj X ⟶ one.obj (X i) where
  index := FinPtd.rho.{0} n i
  rel _ x b := x = single (X := ⟨n, X⟩) i b
  index_eq := by
    rintro (j : Fin 1) _ b rfl k hk
    obtain rfl := Subsingleton.elim 0 j
    refine if_pos ?_
    by_contra h
    exact hk (single_of_ne h _)
  exists_ne := by
    rintro j _ b rfl
    exact ⟨i, single_self_ne_none (X := ⟨n, X⟩) i b⟩

theorem isPushforward_evalHom (X : Fin n → FinRel) : Hom.IsPushforward (evalHom i X) where
  exists_left _ b := ⟨_, rfl⟩
  left_unique h h' := h.trans h'.symm
  exists_right h h' := exists_eq_single (X := ⟨n, X⟩) (fun k hk => by
    by_contra hi
    exact absurd ((if_neg hi).symm.trans (h k hk)) (by simp)) h'
  right_unique h h' := single_injective (X := ⟨n, X⟩) i (h.symm.trans h')

/-- The morphisms to the members of a family are natural. -/
def evalTransformation : fam n ⟶ Pi.eval (fun _ : Fin n => FinRel) i ⋙ one where
  app := evalHom i
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) fun j x b => ?_
    · change (some j).bind (FinPtd.rho.{0} n i) = (FinPtd.rho.{0} n i j).bind some
      exact (Option.bind_fun_some _).symm
    · refine ⟨?_, ?_⟩
      · rintro ⟨_, h, rfl⟩
        obtain ⟨a, rfl, h'⟩ := total_single_iff.1 h
        exact ⟨single (X := one.obj (X i)) j a, total_single_iff.2 rfl, a, rfl, h'⟩
      · rintro ⟨_, h, a, rfl, h'⟩
        exact ⟨single (X := ⟨n, Y⟩) i b, total_single_iff.2 ⟨a, total_single_iff.1 h, h'⟩, rfl⟩

/-- The morphisms to the members of a family lie over the pointed map `ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index :
    transformationFunctor (evalTransformation i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → FinRel) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{0} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{0} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking a member is a functor associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_rho :
    IsAssociatedFunctor proj (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => FinRel) i) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{0} n i)
    (Pi.eval (fun _ : Fin n => FinRel) i) (evalTransformation i) (fibreIso n) (fibreIso_hom_ι n)
    underlyingIso underlyingIso_hom_ι (transformationFunctor_evalTransformation_comp_index i)
    fun X => isCoCartesianEdge_of_isPushforward (isPushforward_evalHom i X)

/-- **The finite families of finite sets are a symmetric monoidal ∞-category.** -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨_, fun i => isAssociatedFunctor_rho i, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => FinRel) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => FinRel) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => FinRel) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

end ComplementaryLemmas.PartialFamilies.Family
