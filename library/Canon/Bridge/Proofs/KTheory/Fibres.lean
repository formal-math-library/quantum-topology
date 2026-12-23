/-
Split Grothendieck groups of categories that are disjoint unions of fibres.
-/
import Canon.Bridge.Proofs.KTheory.KaroubiMatMap
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Mat
import Canon.Other.Proofs.Lemmas.Category.Split.Sum

/-!
# Split Grothendieck groups of categories that are disjoint unions of fibres

Let full and faithful additive functors `Φ ν : d ν ⥤ C` have as images the fibres of a map on
the objects of `C`, and let morphisms between different fibres vanish. Then the split
Grothendieck group of the completed `C` is the direct sum of those of the completed fibres.

## Main definitions

* `KTheory.FibreDecomposition`: the data.
* `KTheory.FibreDecomposition.restrict`: the restriction of formal sums to a fibre.

## Main statements

* `KTheory.FibreDecomposition.exists_eq_sum`, `KTheory.FibreDecomposition.eq_zero_of_sum`: the
  classes of the fibres generate, and their sum is direct.
-/

universe v v' u u'

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace KTheory

variable {ι : Type*} {d : ι → Type u} [∀ ν, Category.{v} (d ν)] [∀ ν, Preadditive (d ν)]
  {C : Type u'} [Category.{v'} C] [Preadditive C] (Φ : ∀ ν, d ν ⥤ C)

/-- A map on the objects of `C` whose fibres are the images of the functors `Φ ν`, morphisms
between different fibres being zero. -/
structure FibreDecomposition where
  /-- The fibre of an object. -/
  fib : C → ι
  /-- The object of the fibre. -/
  sec : ∀ (X : C) (ν : ι), fib X = ν → d ν
  /-- The object of the fibre gives back the object. -/
  secIso : ∀ (X : C) (ν : ι) (h : fib X = ν), (Φ ν).obj (sec X ν h) ≅ X
  fib_obj : ∀ (ν : ι) (Y : d ν), fib ((Φ ν).obj Y) = ν
  orthogonal : ∀ (X Y : C) (f : X ⟶ Y), fib X ≠ fib Y → f = 0

namespace FibreDecomposition

omit [Preadditive C] in
/-- Composites of conjugates cancel the middle isomorphism. -/
theorem comp_conj {A A' B B' E E' : C} (a : A' ≅ A) (b : B' ≅ B) (c : E' ≅ E) (f : A ⟶ B)
    (g : B ⟶ E) :
    (a.hom ≫ f ≫ b.inv) ≫ b.hom ≫ g ≫ c.inv = a.hom ≫ (f ≫ g) ≫ c.inv := by
  simp

omit [Preadditive C] in
/-- An isomorphism cancels against the conjugate by it. -/
theorem conj_comp_hom {A A' B B' : C} (a : A' ≅ A) (b : B' ≅ B) (f : A ⟶ B) :
    (a.hom ≫ f ≫ b.inv) ≫ b.hom = a.hom ≫ f := by
  simp

variable {Φ} (D : FibreDecomposition Φ) [∀ ν, (Φ ν).Full] [∀ ν, (Φ ν).Faithful]
  [∀ ν, (Φ ν).Additive] (ν : ι)

open scoped Classical in
/-- The summands of a formal sum in one fibre. -/
def restrictObj (M : Mat_ C) : Mat_ (d ν) :=
  { ι := {i : M.ι // D.fib (M.X i) = ν}, X := fun i => D.sec (M.X i.1) ν i.2 }

/-- The entries between the summands in one fibre. -/
def restrictMap {M N : Mat_ C} (f : M ⟶ N) : D.restrictObj ν M ⟶ D.restrictObj ν N :=
  fun i j => (Φ ν).preimage
    ((D.secIso _ _ i.2).hom ≫ f i.1 j.1 ≫ (D.secIso _ _ j.2).inv)

omit [∀ ν, (Φ ν).Faithful] [∀ ν, (Φ ν).Additive] in
/-- An entry of the restriction, in `C`. -/
theorem map_restrictMap {M N : Mat_ C} (f : M ⟶ N) (i : {i : M.ι // D.fib (M.X i) = ν})
    (j : {j : N.ι // D.fib (N.X j) = ν}) :
    (Φ ν).map (D.restrictMap ν f i j) =
      (D.secIso _ _ i.2).hom ≫ f i.1 j.1 ≫ (D.secIso _ _ j.2).inv :=
  (Φ ν).map_preimage _

/-- The restriction of formal sums to a fibre. -/
def restrict : Mat_ C ⥤ Mat_ (d ν) where
  obj := D.restrictObj ν
  map f := D.restrictMap ν f
  map_id M := by
    ext i j
    refine (Φ ν).map_injective ((D.map_restrictMap ν _ i j).trans ?_)
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self, Category.id_comp, Iso.hom_inv_id,
        Mat_.id_apply_self, CategoryTheory.Functor.map_id]
      rfl
    · rw [Mat_.id_apply_of_ne M i.1 j.1 fun e => h (Subtype.ext e),
        Mat_.id_apply_of_ne _ i j h, Limits.zero_comp, Limits.comp_zero, Functor.map_zero]
      rfl
  map_comp {M N N'} f g := by
    classical
    ext i l
    refine (Φ ν).map_injective ((D.map_restrictMap ν _ i l).trans ?_)
    rw [Mat_.comp_apply, Mat_.comp_apply, Functor.map_sum]
    simp only [Functor.map_comp]
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine (Fintype.sum_subtype_add_sum_subtype (fun j => D.fib (N.X j) = ν) _).symm.trans ?_
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
    · exact ((congrArg₂ (· ≫ ·) (D.map_restrictMap ν f i j) (D.map_restrictMap ν g j l)).trans
        (comp_conj (D.secIso _ _ i.2) (D.secIso _ _ j.2) (D.secIso _ _ l.2) (f i.1 j.1)
          (g j.1 l.1))).symm
    · rw [D.orthogonal _ _ (f i.1 j.1) fun e => j.2 (e.symm.trans i.2)]
      simp
      rfl

instance : (D.restrict ν).Additive where
  map_add {M N f g} := by
    ext i j
    refine (Φ ν).map_injective ((D.map_restrictMap ν _ i j).trans ?_)
    erw [Functor.map_add, D.map_restrictMap ν f i j, D.map_restrictMap ν g i j]
    show (D.secIso _ _ i.2).hom ≫ (f i.1 j.1 + g i.1 j.1) ≫ _ = _
    rw [Preadditive.add_comp, Preadditive.comp_add]
    rfl

instance : ((functorExtension₂ _ _).obj (D.restrict ν)).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ ((D.restrict ν).map_add (f := f.f) (g := g.f))

/-- The restriction on the completed categories. -/
abbrev restrictK0 : Canon.SplitK0 (Karoubi (Mat_ C)) →+ Canon.SplitK0 (Karoubi (Mat_ (d ν))) :=
  Canon.SplitK0.map ((functorExtension₂ _ _).obj (D.restrict ν))

/-- The restriction undoes the inclusion of the fibre. -/
theorem restrictK0_map_self (y : Canon.SplitK0 (Karoubi (Mat_ (d ν)))) :
    D.restrictK0 ν (Canon.SplitK0.map (karoubiMatMap (Φ ν)) y) = y := by
  classical
  refine DFunLike.congr_fun (f := (D.restrictK0 ν).comp (Canon.SplitK0.map (karoubiMatMap (Φ ν))))
    (g := AddMonoidHom.id _) (Canon.SplitK0.hom_ext fun P => ?_) y
  simp only [AddMonoidHom.comp_apply, restrictK0, Canon.SplitK0.map_of, AddMonoidHom.id_apply]
  refine Canon.SplitK0.of_eq_of_iso (Mat_.karoubiReindexIso
    (Equiv.subtypeUnivEquiv fun i => D.fib_obj ν (P.X.X i))
    (fun i => (Φ ν).preimageIso (D.secIso _ _ i.2)) fun i j => ?_)
  refine (Φ ν).map_injective ?_
  refine ((Φ ν).map_comp _ _).trans ?_
  refine ((congrArg₂ (· ≫ ·) (D.map_restrictMap ν _ i j) ((Φ ν).map_preimage _)).trans
    (conj_comp_hom (D.secIso _ _ i.2) (D.secIso _ _ j.2) _)).trans ?_
  exact ((((Φ ν).map_comp _ _).trans (congrArg (· ≫ _) ((Φ ν).map_preimage _)))).symm

/-- The restriction kills the other fibres. -/
theorem restrictK0_map_of_ne {μ : ι} (h : μ ≠ ν) (y : Canon.SplitK0 (Karoubi (Mat_ (d μ)))) :
    D.restrictK0 ν (Canon.SplitK0.map (karoubiMatMap (Φ μ)) y) = 0 := by
  refine DFunLike.congr_fun (f := (D.restrictK0 ν).comp (Canon.SplitK0.map (karoubiMatMap (Φ μ))))
    (g := 0) (Canon.SplitK0.hom_ext fun P => ?_) y
  simp only [AddMonoidHom.comp_apply, restrictK0, Canon.SplitK0.map_of, AddMonoidHom.zero_apply]
  refine (Canon.SplitK0.of_eq_sum (Y := fun e : Empty => e.elim) ∅ (fun r => r.elim)
    (fun r => r.elim) ?_ (by simp) (by simp)).trans Finset.sum_empty
  rw [Finset.sum_empty]
  refine Karoubi.hom_ext _ _ ?_
  ext i
  exact absurd ((D.fib_obj μ (P.X.X i.1)).symm.trans i.2) h

/-- Every object is the sum of its restrictions to finitely many fibres. -/
theorem of_eq_sum_restrict (P : Karoubi (Mat_ C)) :
    ∃ S : Finset ι, Canon.SplitK0.of P =
      ∑ μ ∈ S, Canon.SplitK0.map (karoubiMatMap (Φ μ)) (D.restrictK0 μ (Canon.SplitK0.of P)) := by
  classical
  refine ⟨Finset.univ.image fun i => D.fib (P.X.X i), ?_⟩
  simp only [restrictK0, Canon.SplitK0.map_of]
  let Y := fun μ => (karoubiMatMap (Φ μ)).obj (((functorExtension₂ _ _).obj (D.restrict μ)).obj P)
  have hpp : ∀ a b, ∑ j, P.p a j ≫ P.p j b = P.p a b := fun a b =>
    (Mat_.comp_apply P.p P.p a b).symm.trans (congrFun (congrFun P.idem a) b)
  have hpp' : ∀ a b, ∀ {Z : C} (t : P.X.X b ⟶ Z),
      ∑ j, P.p a j ≫ P.p j b ≫ t = P.p a b ≫ t := fun a b Z t => by
    rw [← hpp a b, Preadditive.sum_comp]
    simp only [Category.assoc]
  have hsub : ∀ (μ : ι) a b, (D.fib (P.X.X a) = μ ∨ D.fib (P.X.X b) = μ) →
      ∑ j : {j // D.fib (P.X.X j) = μ}, P.p a j.1 ≫ P.p j.1 b = P.p a b := fun μ a b hab => by
    refine Eq.trans ?_ (hpp a b)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => D.fib (P.X.X j) = μ)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {j // ¬D.fib (P.X.X j) = μ}))
      fun j _ => ?_, add_zero]
    rcases hab with e | e
    · rw [D.orthogonal _ _ (P.p a j.1) fun e' => j.2 (e'.symm.trans e), Limits.zero_comp]
    · rw [D.orthogonal _ _ (P.p j.1 b) fun e' => j.2 (e'.trans e), Limits.comp_zero]
  have hY : ∀ μ (i j : {i // D.fib (P.X.X i) = μ}), (Y μ).p i j =
      (D.secIso _ _ i.2).hom ≫ P.p i.1 j.1 ≫ (D.secIso _ _ j.2).inv := fun μ i j =>
    D.map_restrictMap μ P.p i j
  let u : ∀ μ, P ⟶ Y μ := fun μ => ⟨fun i j => P.p i j.1 ≫ (D.secIso _ _ j.2).inv, by
    let u' : P.X ⟶ (Y μ).X := fun i j => P.p i j.1 ≫ (D.secIso _ _ j.2).inv
    have h₁ : P.p ≫ u' = u' := by
      ext i l
      exact (Mat_.comp_apply P.p u' i l).trans (hpp' i l.1 _)
    have h₂ : u' ≫ (Y μ).p = u' := by
      ext i l
      refine (Mat_.comp_apply u' (Y μ).p i l).trans ?_
      refine (Finset.sum_congr rfl fun j _ => ?_).trans
        ((Preadditive.sum_comp (Finset.univ : Finset {j // D.fib (P.X.X j) = μ})
          (fun j => P.p i j.1 ≫ P.p j.1 l.1) (D.secIso _ _ l.2).inv).symm.trans
            (congrArg (· ≫ _) (hsub μ i l.1 (Or.inr l.2))))
      refine (congrArg (u' i j ≫ ·) (hY μ j l)).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (P.p i j.1 ≫ ·)
        (Iso.inv_hom_id_assoc _ _))).trans (Category.assoc _ _ _).symm
    show P.p ≫ u' ≫ (Y μ).p = u'
    rw [h₂, h₁]⟩
  let v : ∀ μ, Y μ ⟶ P := fun μ => ⟨fun i j => (D.secIso _ _ i.2).hom ≫ P.p i.1 j, by
    let v' : (Y μ).X ⟶ P.X := fun i j => (D.secIso _ _ i.2).hom ≫ P.p i.1 j
    have h₁ : v' ≫ P.p = v' := by
      ext i l
      refine (Mat_.comp_apply v' P.p i l).trans ?_
      exact (Finset.sum_congr rfl fun j _ => Category.assoc _ _ _).trans
        ((Preadditive.comp_sum Finset.univ (D.secIso _ _ i.2).hom
          (fun j => P.p i.1 j ≫ P.p j l)).symm.trans
            (congrArg ((D.secIso _ _ i.2).hom ≫ ·) (hpp i.1 l)))
    have h₂ : (Y μ).p ≫ v' = v' := by
      ext i l
      refine (Mat_.comp_apply (Y μ).p v' i l).trans ?_
      refine (Finset.sum_congr rfl fun j _ => ?_).trans
        ((Preadditive.comp_sum (Finset.univ : Finset {j // D.fib (P.X.X j) = μ})
          (D.secIso _ _ i.2).hom (fun j => P.p i.1 j.1 ≫ P.p j.1 l)).symm.trans
            (congrArg (_ ≫ ·) (hsub μ i.1 l (Or.inl i.2))))
      exact (congrArg (· ≫ v' j l) (hY μ i j)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.p j.1 l)
          (conj_comp_hom (D.secIso _ _ i.2) (D.secIso _ _ j.2) (P.p i.1 j.1))).trans
            (Category.assoc _ _ _)))
    show (Y μ).p ≫ v' ≫ P.p = v'
    rw [h₁, h₂]⟩
  refine Canon.SplitK0.of_eq_sum (Y := Y) _ u v ?_ (fun μ _ => ?_) fun μ _ μ' _ hne => ?_
  · refine Karoubi.hom_ext _ _ ?_
    ext i l
    have hsum : ∀ T : Finset ι,
        (∑ μ ∈ T, u μ ≫ v μ : P ⟶ P).f i l = ∑ μ ∈ T, (u μ ≫ v μ).f i l := fun T => by
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    refine (hsum _).trans ?_
    refine (Finset.sum_congr rfl fun μ _ => ?_).trans
      ((Finset.sum_fiberwise_of_maps_to (g := fun j => D.fib (P.X.X j))
        (fun j _ => Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
        fun j => P.p i j ≫ P.p j l).trans (hpp i l))
    refine (Mat_.comp_apply (u μ).f (v μ).f i l).trans ?_
    refine ((Finset.sum_subtype (F := Subtype.fintype _)
      (Finset.univ.filter fun j => D.fib (P.X.X j) = μ) (p := fun j => D.fib (P.X.X j) = μ)
      (fun j => by simp) fun j => P.p i j ≫ P.p j l).trans
        (Finset.sum_congr rfl fun j _ => ?_)).symm
    exact ((Category.assoc _ _ _).trans
      (congrArg (P.p i j.1 ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm
  · refine Karoubi.hom_ext _ _ ?_
    ext i l
    refine (Mat_.comp_apply (v μ).f (u μ).f i l).trans ?_
    show ∑ j, ((D.secIso _ _ i.2).hom ≫ P.p i.1 j) ≫ P.p j l.1 ≫ (D.secIso _ _ l.2).inv =
      (Y μ).p i l
    refine Eq.trans ?_ (hY μ i l).symm
    simp [← Preadditive.comp_sum, hpp']
  · refine Karoubi.hom_ext _ _ ?_
    ext i l
    refine (Mat_.comp_apply (v μ).f (u μ').f i l).trans ?_
    show ∑ j, ((D.secIso _ _ i.2).hom ≫ P.p i.1 j) ≫ P.p j l.1 ≫ (D.secIso _ _ l.2).inv = 0
    simp only [Category.assoc, ← Preadditive.comp_sum, hpp']
    rw [D.orthogonal _ _ (P.p i.1 l.1) fun e => hne (i.2.symm.trans (e.trans l.2))]
    simp

include D in
/-- Every class is a sum of classes of finitely many fibres. -/
theorem exists_eq_sum (x : Canon.SplitK0 (Karoubi (Mat_ C))) :
    ∃ (S : Finset ι) (y : ∀ μ, Canon.SplitK0 (Karoubi (Mat_ (d μ)))),
      x = ∑ μ ∈ S, Canon.SplitK0.map (karoubiMatMap (Φ μ)) (y μ) := by
  classical
  suffices h : ∃ S : Finset ι, ∀ T, S ⊆ T →
      x = ∑ μ ∈ T, Canon.SplitK0.map (karoubiMatMap (Φ μ)) (D.restrictK0 μ x) by
    obtain ⟨S, hS⟩ := h
    exact ⟨S, _, hS S subset_rfl⟩
  let mk : FreeAbelianGroup (Karoubi (Mat_ C)) →+ Canon.SplitK0 (Karoubi (Mat_ C)) :=
    QuotientAddGroup.mk' _
  obtain ⟨z, rfl⟩ : ∃ z, mk z = x := QuotientAddGroup.mk'_surjective _ x
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨∅, fun T _ => by simp⟩
  | of P =>
    obtain ⟨S, hS⟩ := D.of_eq_sum_restrict P
    refine ⟨S, fun T hT => hS.trans (Finset.sum_subset hT fun μ _ hμ => ?_)⟩
    rw [hS]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun μ' hμ' => ?_
    rw [D.restrictK0_map_of_ne μ fun e => hμ (e ▸ hμ'), map_zero]
  | neg P h =>
    obtain ⟨S, hS⟩ := h
    exact ⟨S, fun T hT => by
      simp only [map_neg, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (hS T hT)⟩
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    exact ⟨S ∪ S', fun T hT => by
      simp only [map_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hS T (Finset.union_subset_left hT))
        (hS' T (Finset.union_subset_right hT))⟩

include D in
/-- A vanishing sum of classes of different fibres has vanishing terms. -/
theorem eq_zero_of_sum (S : Finset ι) (y : ∀ μ, Canon.SplitK0 (Karoubi (Mat_ (d μ))))
    (h : ∑ μ ∈ S, Canon.SplitK0.map (karoubiMatMap (Φ μ)) (y μ) = 0) {μ : ι} (hμ : μ ∈ S) :
    y μ = 0 := by
  classical
  have := congrArg (D.restrictK0 μ) h
  rw [map_sum, map_zero, Finset.sum_eq_single μ
    (fun μ' _ hne => D.restrictK0_map_of_ne μ hne _) (fun h' => absurd hμ h'),
    restrictK0_map_self] at this
  exact this

end FibreDecomposition

end KTheory
