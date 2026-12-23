import Canon.Lemmas.ComplementaryLemmas.Quasicategory.GroupQuotients
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveFullSubcategory
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveFunctors
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveInclusions
import Canon.Lemmas.InfinityCat.MultilinearCurrying

/-!
# Commutative group objects of a full subcomplex of a nerve

The commutative group objects of a full subcomplex of the nerve of a category form a full
subcategory of the functors from the finite based sets `⟨n⟩` to the category. Their zero objects are
the trivial groups, and the quotients of group objects are pushouts.

## Main definitions and results

* `ComplementaryLemmas.NerveGroupFunctors.inclusion`: the full inclusion.
* `ComplementaryLemmas.NerveGroupFunctors.isGroup_object`: the points of a group object form a group.
* `ComplementaryLemmas.NerveGroupFunctors.isZeroVertex_of_isTerminal`: zero objects.
* `ComplementaryLemmas.NerveGroupFunctors.isPushoutSquare_of_kernel`: quotients.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open ComplementaryLemmas.NerveFunctors ComplementaryLemmas.NerveInclusions ComplementaryLemmas.NerveMonoids
open ComplementaryLemmas.GroupQuotients ComplementaryLemmas.SpecialFunctor

noncomputable section

namespace ComplementaryLemmas.NerveGroupFunctors

variable {C : Type (u + 1)} [Category.{u} C] (S : (nerve C) _⦋0⦌ → Prop)

/-- Full inclusions compose. -/
theorem isFullInclusion_comp {X Y Z : SSet.{u}} {i : X ⟶ Y} {j : Y ⟶ Z} (hi : IsFullInclusion i)
    (hj : IsFullInclusion j) : IsFullInclusion (i ≫ j) := by
  have := hi.mono
  have := hj.mono
  refine ⟨inferInstance, fun f hf ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hj.exists_lift f fun t ↦ ⟨i.app _ (hf t).choose, (hf t).choose_spec⟩
  obtain ⟨l, rfl⟩ := hi.exists_lift g fun t ↦ ⟨(hf t).choose, hj.app_injective (hf t).choose_spec⟩
  exact ⟨l, (Category.assoc _ _ _).symm⟩

/-- **The commutative group objects** of a full subcomplex of a nerve are functors on the finite
based sets `⟨n⟩`. -/
def inclusion : (commGroupObjects (SSet.fullSubcomplex (nerve C) S : SSet.{u + 1}) : SSet.{u + 1}) ⟶
    nerve (FinBasedSet.Skel ⥤ C) :=
  (commGroupObjects _).ι ≫ (ihom _).map (SSet.fullSubcomplex (nerve C) S).ι ≫
    (functorsIso FinBasedSet.Skel C).inv

/-- The commutative group objects form a full subcategory of the functors. -/
theorem isFullInclusion_inclusion : IsFullInclusion (inclusion S) :=
  isFullInclusion_comp (isFullInclusion_fullSubcomplex _)
    (isFullInclusion_comp ((isFullInclusion_fullSubcomplex S).ihom _)
      ⟨inferInstance, fun f _ ↦ ⟨f ≫ (functorsIso FinBasedSet.Skel C).hom, by simp⟩⟩)

/-- The value at `⟨n⟩` of a commutative group object. -/
theorem inclusion_comp_evaluation (n : FinBasedSet.Skel) :
    inclusion S ≫ nerveMap ((CategoryTheory.evaluation _ C).obj n) =
      (commGroupObjects _).ι ≫ evalAt _ (vertex n) ≫ (SSet.fullSubcomplex (nerve C) S).ι := by
  rw [← functorsIso_hom_comp_evalAt, inclusion, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

/-- The functor of a commutative group object. -/
theorem nerveOf_object
    (x : (commGroupObjects (SSet.fullSubcomplex (nerve C) S : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌) :
    nerveOf (object (inclusion S) x) = homOfVertex x.1 ≫ (SSet.fullSubcomplex (nerve C) S).ι := by
  rw [← InfinityCat.homOfVertex_map, ← homOfVertex_functorsIso_hom_app]
  refine congrArg homOfVertex ?_
  exact congrArg (fun φ : (ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj (nerve C) ⟶ _ ↦
    φ.app (op ⦋0⦌) (((ihom _).map (SSet.fullSubcomplex (nerve C) S).ι).app _ x.1))
      (functorsIso FinBasedSet.Skel C).inv_hom_id

/-- A functor on the finite based sets `⟨n⟩` that is a commutative group object of a nerve has a
commutative group of points over every object. -/
theorem isGroup_of_isSegalCommGroup {F : FinBasedSet.Skel ⥤ C}
    (h : IsSegalCommGroup (nerveOf F)) : IsGroup F := by
  have hS (T : C) : IsSpecial (pointsOver F T) := fun n ↦ by
    have hn := (isSegalCommMonoid_iff _).1 h.1 n
    rw [functorOf_nerveOf] at hn
    obtain ⟨l⟩ := hn
    exact ⟨fun f g h ↦ l.hom_ext fun i ↦ congrFun h i.as, fun m ↦
      ⟨l.lift ⟨T, Discrete.natTrans fun i ↦ m i.as⟩, funext fun i ↦ l.fac _ _⟩⟩
  refine ⟨hS, fun T a ↦ ?_⟩
  have h₂ : Nonempty (IsLimit (BinaryFan.mk ((functorOf (nerveOf F)).map (FinBasedSet.rho 2 0))
      ((functorOf (nerveOf F)).map (FinBasedSet.fold 2)))) := h.2.map fun l ↦
    isLimitMapConeBinaryFanEquiv (ofNerve C) ((segalDiagram (nerveOf F)).map (FinBasedSet.rho 2 0))
      ((segalDiagram (nerveOf F)).map (FinBasedSet.fold 2)) (isLimitOfPreserves (ofNerve C) l)
  rw [functorOf_nerveOf] at h₂
  obtain ⟨z, h₀, h₁⟩ := BinaryFan.IsLimit.lift' h₂.some a (hS T).one
  exact ⟨z, h₀, h₁.trans ((hS T).map_char_empty z).symm⟩

section Products

variable {S} [PreservesFiniteProducts (ObjectProperty.ι fun X : C ↦ S (nerveEquiv.symm X))]

/-- A commutative group object of a full subcomplex of a nerve whose objects are closed under finite
products is one of the nerve. -/
theorem isSegalCommGroup_comp_ι {M : nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶
    (SSet.fullSubcomplex (nerve C) S : SSet.{u + 1})} (h : IsSegalCommGroup M) :
    IsSegalCommGroup (M ≫ (SSet.fullSubcomplex (nerve C) S).ι) := by
  let G := (hoFunctor.map (SSet.fullSubcomplex (nerve C) S).ι).toFunctor
  have : (nerveToHomotopyCategory C).IsEquivalence :=
    inferInstanceAs (InfinityCat.nerveToHo (C := C)).IsEquivalence
  have (J : Type) [Finite J] : PreservesLimitsOfShape (Discrete J) G :=
    preservesLimitsOfShape_of_natIso (NerveFullSubcategory.mapιIso S).symm
  have hS : segalDiagram (M ≫ (SSet.fullSubcomplex (nerve C) S).ι) = segalDiagram M ⋙ G := by
    simp only [segalDiagram, Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.assoc, G]
  rw [IsSegalCommGroup, IsSegalCommMonoid, IsGrouplike, hS]
  refine ⟨fun n ↦ NerveProducts.isProductCone_nerve_iff.2 ?_, ?_⟩
  · obtain ⟨l⟩ := NerveFullSubcategory.isProductCone_iff.1 (h.1 n)
    exact ⟨isLimitOfPreserves G l⟩
  · exact h.2.map fun l ↦ isLimitMapConeBinaryFanEquiv G
      ((segalDiagram M).map (FinBasedSet.rho 2 0)) ((segalDiagram M).map (FinBasedSet.fold 2))
        (isLimitOfPreserves G l)

/-- **The functor of a commutative group object** has a commutative group of points over every
object. -/
theorem isGroup_object
    (x : (commGroupObjects (SSet.fullSubcomplex (nerve C) S : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌) :
    IsGroup (object (inclusion S) x) :=
  isGroup_of_isSegalCommGroup (by
    rw [nerveOf_object]
    exact isSegalCommGroup_comp_ι ((vertex_mem_fullSubcomplex_iff_pred _ _).1 x.2))

end Products

section Inclusion

variable {X : SSet.{u + 1}} {j : X ⟶ nerve (FinBasedSet.Skel ⥤ C)} (hj : IsFullInclusion j)
  (hX : ∀ x, IsGroup (object j x))

include hj hX

/-- **Zero objects**: the commutative group objects whose underlying object is terminal. -/
theorem isZeroVertex_of_isTerminal {o : X _⦋0⦌} (ho : IsTerminal ((object j o).obj (fin 1))) :
    IsZeroVertex _ o :=
  isZeroVertex_of_unique hj fun x ↦
    ⟨nonempty_unique_hom_from (hX x) (hX o) ho, nonempty_unique_hom_to (hX o) ho⟩

/-- **Quotients of commutative group objects** are pushouts. Let `i` be the kernel of `p`, and let
`p` be an effective epimorphism on underlying objects and an epimorphism on powers. Then `p` is the
cokernel of `i`. -/
theorem isPushoutSquare_of_kernel {x'' x o y : X _⦋0⦌} {i : Edge x'' x} {p : Edge x y}
    {a : Edge x'' o} {b : Edge o y} {d : Edge x'' y} (τ₁ : Edge.CompStruct a b d)
    (τ₂ : Edge.CompStruct i p d) (ho : IsTerminal ((object j o).obj (fin 1)))
    (hk : IsPullback ((morphism j i).app (fin 1)) ((morphism j a).app (fin 1))
      ((morphism j p).app (fin 1)) ((morphism j b).app (fin 1)))
    [EffectiveEpi ((morphism j p).app (fin 1))] [∀ n, Epi ((morphism j p).app n)] :
    IsPushoutSquare τ₁ τ₂ := by
  refine isPushoutSquare_of_existsUnique.{u, u + 1} hj τ₁ τ₂ fun w t t' h ↦ ?_
  have hO (T : C) := (hX o).isSpecial T
  have key (T : C) (e : T ⟶ (object j x).obj (fin 1))
      (he : e ≫ (morphism j p).app (fin 1) = ((hX y).isSpecial T).one) :
      e ≫ t.app (fin 1) = ((hX w).isSpecial T).one := by
    have he' : e ≫ _ = (hO T).one ≫ (morphism j b).app (fin 1) :=
      he.trans ((hO T).app_one _ (pointsOverMap (morphism j b) T)).symm
    have h₁ := congrArg (fun φ ↦ φ.app (fin 1)) h
    refine ((congrArg (· ≫ t.app (fin 1)) (hk.lift_fst _ _ he').symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (hk.lift _ _ he' ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t'.app (fin 1)) (hk.lift_snd _ _ he')))))).trans ?_
    exact (hO T).app_one _ (pointsOverMap t' T)
  obtain ⟨c, hc, hc'⟩ := existsUnique_comp_eq (hX x) (hX y) (hX w) (morphism j p) t key
  obtain ⟨u⟩ := nonempty_unique_hom_from (hX w) (hX o) ho
  exact ⟨c, ⟨hc, (u.uniq _).trans (u.uniq _).symm⟩, fun r hr ↦ hc' r hr.1⟩

end Inclusion

end ComplementaryLemmas.NerveGroupFunctors
