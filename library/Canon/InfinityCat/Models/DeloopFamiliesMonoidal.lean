import Canon.InfinityCat.Models.DeloopFamilies
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Mathlib.CategoryTheory.Groupoid

/-!
# The symmetric monoidal groupoid of an abelian group is a symmetric monoidal ∞-category

The fibre over `⟨n⟩` of the nerve of the category of operators of the symmetric monoidal
groupoid of an abelian group `A` is the nerve of the `n`-fold product of the groupoid with one
object and automorphism group `A`, and the nerve, with its map to the nerve of pointed finite
sets, is a symmetric monoidal ∞-category.

## Main definitions and results

* `InfinityCat.Deloop A`: the groupoid with one object whose automorphisms are the elements
  of `A`.
* `InfinityCat.DeloopFam.fam n`, `InfinityCat.DeloopFam.single`: the functors from the
  `n`-fold product of this groupoid, and from the groupoid, to the category of operators.
* `InfinityCat.DeloopFam.fibreIso n`, `InfinityCat.DeloopFam.underlyingIso`: the isomorphisms
  from the nerves of these to the fibre over `⟨n⟩` and to the underlying ∞-category.
* `InfinityCat.DeloopFam.isSymmetricMonoidal_proj`: the nerve of the category of operators is
  a symmetric monoidal ∞-category.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- The type of objects of the groupoid of an abelian group `A`: it has one object. -/
def Deloop (_ : Type) : Type 1 :=
  PUnit.{2}

namespace Deloop

variable {A : Type} [AddCommGroup A]

/-- The groupoid of an abelian group `A` has one object. -/
instance subsingleton : Subsingleton (Deloop A) :=
  inferInstanceAs (Subsingleton PUnit.{2})

/-- The groupoid of an abelian group `A`: one object, the elements of `A` as its
automorphisms, and the addition as composition. -/
instance category : Category.{0} (Deloop A) where
  Hom _ _ := A
  id _ := (0 : A)
  comp a b := (a + b : A)
  id_comp a := zero_add (a : A)
  comp_id a := add_zero (a : A)
  assoc a b c := add_assoc (a : A) b c

/-- Every morphism of the groupoid of an abelian group is an isomorphism, with the opposite
element as inverse. -/
instance isGroupoid : IsGroupoid (Deloop A) where
  all_isIso a := ⟨⟨(-a : A), add_neg_cancel (a : A), neg_add_cancel (a : A)⟩⟩

end Deloop

namespace DeloopFam

variable {A : Type} [AddCommGroup A]

/-- The functor from the `n`-fold product of the groupoid of `A` to the category of operators:
a family of `n` elements of `A` is a morphism over the identity of `⟨n⟩`. -/
def fam (n : ℕ) : (Fin n → Deloop A) ⥤ DeloopFam A where
  obj _ := ⟨n⟩
  map φ := ((some, fun j => φ j) : Hom (⟨n⟩ : DeloopFam A) ⟨n⟩)
  map_id _ := rfl
  map_comp φ ψ := Prod.ext rfl (funext fun l => by
    change (φ l + ψ l : A) = ψ l + ∑ j : Fin n, if some j = some l then φ j else 0
    refine (add_comm (φ l : A) (ψ l)).trans ?_
    simp)

/-- The functor from the groupoid of `A` to the category of operators: an element of `A` is a
morphism of the family with one member over the identity of `⟨1⟩`. -/
def single : Deloop A ⥤ DeloopFam A where
  obj _ := ⟨1⟩
  map a := ((some, fun _ => a) : Hom (⟨1⟩ : DeloopFam A) ⟨1⟩)
  map_id _ := rfl
  map_comp a b := Prod.ext rfl (funext fun l => by
    change (a + b : A) = b + ∑ j : Fin 1, if some j = some l then a else 0
    refine (add_comm (a : A) b).trans ?_
    obtain rfl : l = 0 := Subsingleton.elim _ _
    simp)

/-- The vertices of the fibre over `⟨n⟩` are the family with `n` members. -/
theorem eq_of_mem_fibre_zero {n : ℕ} (x : (nerve (DeloopFam A)) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    x = ComposableArrows.mk₀ (⟨n⟩ : DeloopFam A) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : X.card = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  obtain ⟨n'⟩ := X
  change n' = n at hcard
  subst hcard
  rfl

/-- An edge of the fibre over `⟨n⟩` is a family of `n` elements of `A`. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve (DeloopFam A)) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ a : Fin n → A, e = ComposableArrows.mk₁ (X₀ := (⟨n⟩ : DeloopFam A)) (X₁ := ⟨n⟩)
      ((some, a) : Hom (⟨n⟩ : DeloopFam A) ⟨n⟩) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{1}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) = ComposableArrows.mk₁ (index.map f) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ index f))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁⟩ := X
  obtain ⟨n₂⟩ := Y
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : f.1 = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ index.map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  refine ⟨f.2, ?_⟩
  congr 1
  exact Prod.ext hf' rfl

/-- The nerve of the functor from the `n`-fold product of the groupoid of `A` takes values in
the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam (A := A) n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → Deloop A) (FinPtd.of.{1} n))

/-- The nerve of the functor from the groupoid of `A` takes values in the underlying
∞-category. -/
theorem range_nerveMap_single_le :
    Subcomplex.range (nerveMap (single (A := A))) ≤ underlying proj :=
  range_le_fibre proj _ _ (nerveMap_const (J := Deloop A) (FinPtd.of.{1} 1))

/-- The functor from the `n`-fold product of the groupoid of `A` is injective on objects: the
product has one object. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam (A := A) n).obj :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The functor from the `n`-fold product of the groupoid of `A` is faithful. -/
instance fam_faithful (n : ℕ) : (fam (A := A) n).Faithful where
  map_injective h := funext fun j => congrFun (congrArg Prod.snd h) j

/-- The functor from the groupoid of `A` is injective on objects. -/
theorem single_obj_injective : Function.Injective (single (A := A)).obj :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The functor from the groupoid of `A` is faithful. -/
instance single_faithful : (single (A := A)).Faithful where
  map_injective h := congrFun (congrArg Prod.snd h) (0 : Fin 1)

/-- The nerve of the `n`-fold product of the groupoid of `A` is the fibre over `⟨n⟩` of the
nerve of the category of operators: the map induced by the nerve of `fam n` is an
isomorphism. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fin n → Deloop A) ≅ (fibre (proj (A := A)) (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam (A := A) n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        rw [eq_of_mem_fibre_zero y hy]
        exact ⟨ComposableArrows.mk₀ (fun _ => PUnit.unit), nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨a, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ (X₀ := fun _ : Fin n => (PUnit.unit : Deloop A))
          (X₁ := fun _ : Fin n => (PUnit.unit : Deloop A)) a, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre over `⟨n⟩`, followed by the inclusion of the fibre, is the
nerve of the functor from the `n`-fold product of the groupoid of `A`. -/
@[reassoc]
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso (A := A) n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The nerve of the groupoid of `A` is the underlying ∞-category of the nerve of the category
of operators: the map induced by the nerve of `single` is an isomorphism. -/
noncomputable def underlyingIso :
    nerve (Deloop A) ≅ (underlying (proj (A := A)) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (single (A := A))) range_nerveMap_single_le) :=
    isIso_lift_nerveMap single single_obj_injective _ _
      (fun y hy => by
        rw [eq_of_mem_fibre_zero y hy]
        exact ⟨ComposableArrows.mk₀ (PUnit.unit : Deloop A), nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨a, rfl⟩ := exists_of_mem_fibre_one y hy
        refine ⟨ComposableArrows.mk₁ (X₀ := (PUnit.unit : Deloop A))
          (X₁ := (PUnit.unit : Deloop A)) (a 0), (nerveMap_app_mk₁ _ _).trans ?_⟩
        congr 1
        refine Prod.ext rfl (funext fun (l : Fin 1) => ?_)
        obtain rfl : l = 0 := Subsingleton.elim _ _
        rfl)
  asIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le)

/-- The isomorphism to the underlying ∞-category, followed by its inclusion, is the nerve of
the functor from the groupoid of `A`. -/
@[reassoc]
theorem underlyingIso_hom_ι :
    (underlyingIso (A := A)).hom ≫ (underlying proj).ι = nerveMap single :=
  rfl

/-- The morphism from the family with `n` members to the family with one member over the
pointed map `ρ^i`, with the element `0`. -/
def evalHom {n : ℕ} (i : Fin n) (X : Fin n → Deloop A) :
    (fam n).obj X ⟶ single.obj (X i) :=
  ((FinPtd.rho.{1} n i, fun _ => 0) : Hom (⟨n⟩ : DeloopFam A) ⟨1⟩)

/-- The morphisms over `ρ^i` with the element `0` form a natural transformation: composing
with them takes the element of index `i` of a family of `n` elements of `A`. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam (A := A) n ⟶ Pi.eval (fun _ : Fin n => Deloop A) i ⋙ single where
  app X := evalHom i X
  naturality X Y f := by
    refine Prod.ext (funext fun j => ?_) (funext fun (l : Fin 1) => ?_)
    · change (some j).bind (FinPtd.rho.{1} n i) = (FinPtd.rho.{1} n i j).bind some
      exact (Option.bind_fun_some _).symm
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      change (0 : A) + ∑ j : Fin n, (if FinPtd.rho.{1} n i j = some 0 then f j else 0) =
        f i + ∑ j : Fin 1, if some j = some (0 : Fin 1) then (0 : A) else 0
      simp [FinPtd.rho]

/-- The natural transformation of the morphisms over `ρ^i` lies over the pointed map
`ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation (A := A) n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Deloop A) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{1} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{1} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking the element of index `i` of a family of `n` elements of `A` is a functor
associated to the edge `ρ^i`, under the identifications of the fibre over `⟨n⟩` with the nerve
of the `n`-fold product of the groupoid of `A` and of the underlying ∞-category with the nerve
of this groupoid. -/
theorem isAssociatedFunctor_rho (n : ℕ) (i : Fin n) :
    IsAssociatedFunctor (proj (A := A)) (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Deloop A) i) ≫
        underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Deloop A) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun _ => isCoCartesianEdge_mk₁ _)

/-- The nerve of the category of operators of the symmetric monoidal groupoid of an abelian
group, with its map to the nerve of pointed finite sets, is a symmetric monoidal
∞-category. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj (A := A)) where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Deloop A) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_rho n i, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n =>
        nerveMap (Pi.eval (fun _ : Fin n => Deloop A) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso (A := A) n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => Deloop A) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Deloop A) i)) ≫
            Limits.Pi.map (fun _ : Fin n => (underlyingIso (A := A)).hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration (proj (A := A)) := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

end DeloopFam

end InfinityCat
