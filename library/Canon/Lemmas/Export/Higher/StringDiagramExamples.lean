import Canon.Export.Higher.StringDiagram
import Canon.Lemmas.CategoryTheory.CategoricalPullbackComparison
import Canon.Lemmas.HigherCat.IsoNerveSegal
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples of string-diagram data

The grids of commuting squares in a category are string-diagram data.  Data that are constant in the
second index are arbitrary simplicial categories.  Data that are constant in the first index are
simplicial categories with the Segal condition; for sets of strings and monoids of morphisms it is
the strict Segal condition.

## Main results

* `Export.exists_stringDiagram_grids`
* `Export.exists_stringDiagram_fst`
* `Export.exists_stringDiagram_snd_iff`
* `Export.exists_stringDiagram_discrete_iff`
* `Export.exists_stringDiagram_monoid_iff`
* `Export.exists_stringDiagram_codiscrete`
-/

universe u

open CategoryTheory Limits Simplicial Opposite CategoricalPullback

namespace Export

/-- Families over the two parts of an interval that agree at the common point glue. -/
theorem exists_glue {m n : ℕ} {β : Fin (m + n + 1) → Sort*}
    (f : ∀ j : Fin (m + 1), β ⟨j.1 + 0, by omega⟩) (g : ∀ j : Fin (n + 1), β ⟨j.1 + m, by omega⟩)
    (h : HEq (f (Fin.last m)) (g 0)) :
    ∃ φ : ∀ i, β i, (∀ j, φ _ = f j) ∧ ∀ j, φ _ = g j := by
  have key : ∀ (i : ℕ) (hi : i < m + n + 1), ∃ b : β ⟨i, hi⟩,
      (∀ j : Fin (m + 1), j.1 = i → HEq b (f j)) ∧
        ∀ j : Fin (n + 1), j.1 + m = i → HEq b (g j) := by
    intro i hi
    by_cases him : i ≤ m
    · refine ⟨f ⟨i, by omega⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · subst hj
        rfl
      · obtain rfl : m = i := by omega
        obtain rfl : j = 0 := Fin.ext (show j.1 = 0 by omega)
        exact h
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + m := ⟨i - m, by omega⟩
      refine ⟨g ⟨k, by omega⟩, fun j hj ↦ absurd hj (by omega), fun j hj ↦ ?_⟩
      obtain rfl : j.1 = k := by omega
      rfl
  choose φ h₁ h₂ using key
  exact ⟨fun i ↦ φ i i.2, fun j ↦ eq_of_heq (h₁ _ _ j rfl), fun j ↦ eq_of_heq (h₂ _ _ j rfl)⟩

section Chains

/-- The categories of chains in a category, as a simplicial category. -/
def chains (D : Type u) [Category.{u} D] : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj b := Cat.of (ComposableArrows D b.unop.len)
  map f := ((Functor.whiskeringLeft _ _ D).obj
    (SimplexCategory.toCat.map f.unop).toFunctor).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {D : Type u} [Category.{u} D] {m n : ℕ}

/-- The first part of a chain of length `m + n`. -/
abbrev front (D : Type u) [Category.{u} D] (m n : ℕ) :
    ComposableArrows D (m + n) ⥤ ComposableArrows D m :=
  ((chains D).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op).toFunctor

/-- The second part of a chain of length `m + n`. -/
abbrev back (D : Type u) [Category.{u} D] (m n : ℕ) :
    ComposableArrows D (m + n) ⥤ ComposableArrows D n :=
  ((chains D).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op).toFunctor

/-- Morphisms of chains are glued from morphisms of their parts that agree at the common vertex. -/
theorem existsUnique_hom_chains (w w' : ComposableArrows D (m + n))
    (f : (front D m n).obj w ⟶ (front D m n).obj w') (g : (back D m n).obj w ⟶ (back D m n).obj w')
    (h : HEq (NatTrans.app f (Fin.last m)) (NatTrans.app g (0 : Fin (n + 1)))) :
    ∃! k : w ⟶ w', (front D m n).map k = f ∧ (back D m n).map k = g := by
  obtain ⟨φ, hf, hg⟩ := exists_glue (β := fun i ↦ w.obj i ⟶ w'.obj i)
    (fun j ↦ NatTrans.app f j) (fun j ↦ NatTrans.app g j) h
  have nat_f : ∀ (j j' : Fin (m + 1)) (hj : j ≤ j'),
      w.map (homOfLE (Fin.le_def.2 (Fin.le_def.1 hj))) ≫ φ ⟨j'.1 + 0, by omega⟩ =
        φ ⟨j.1 + 0, by omega⟩ ≫ w'.map (homOfLE (Fin.le_def.2 (Fin.le_def.1 hj))) := fun j j' hj ↦
    (congrArg (_ ≫ ·) (hf j')).trans ((f.naturality (homOfLE hj)).trans
      (congrArg (· ≫ _) (hf j).symm))
  have nat_g : ∀ (j j' : Fin (n + 1)) (hj : j ≤ j'),
      w.map (homOfLE (Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hj) m))) ≫
        φ ⟨j'.1 + m, by omega⟩ = φ ⟨j.1 + m, by omega⟩ ≫
          w'.map (homOfLE (Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hj) m))) :=
    fun j j' hj ↦ (congrArg (_ ≫ ·) (hg j')).trans ((g.naturality (homOfLE hj)).trans
      (congrArg (· ≫ _) (hg j).symm))
  refine ⟨ComposableArrows.homMk φ fun i hi ↦ ?_,
    ⟨NatTrans.ext (funext hf), NatTrans.ext (funext hg)⟩,
      fun k hk ↦ NatTrans.ext (funext fun i ↦ ?_)⟩
  · by_cases him : i < m
    · exact nat_f ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.le_def.2 (Nat.le_succ i))
    · suffices ∀ (x y : Fin (m + n + 1)) (hxy : x ≤ y) (j j' : Fin (n + 1)),
          j.1 + m = x → j'.1 + m = y →
          w.map (homOfLE hxy) ≫ φ y = φ x ≫ w'.map (homOfLE hxy) from
        this ⟨i, _⟩ ⟨i + 1, _⟩ _ ⟨i - m, by omega⟩ ⟨i + 1 - m, by omega⟩
          (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel (by omega))
      rintro ⟨_, _⟩ ⟨_, _⟩ hxy j j' rfl rfl
      exact nat_g j j' (Fin.le_def.2 (Nat.le_of_add_le_add_right (Fin.le_def.1 hxy)))
  · obtain ⟨rfl, rfl⟩ := hk
    by_cases him : i.1 ≤ m
    · exact (hf ⟨i, by omega⟩).symm
    · suffices ∀ (x : Fin (m + n + 1)) (j : Fin (n + 1)), j.1 + m = x → k.app x = φ x from
        this i ⟨i - m, by omega⟩ (Nat.sub_add_cancel (by omega))
      rintro ⟨_, _⟩ j rfl
      exact (hg j).symm

/-- The components of a natural isomorphism given by an equality of functors. -/
theorem eqToIso_hom_app_app {W J E : Type*} [Category* W] [Category* J] [Category* E]
    {F G : W ⥤ J ⥤ E} (h : F = G) (w : W) (j : J) :
    ((eqToIso h).hom.app w).app j = eqToHom (Functor.congr_obj (Functor.congr_obj h w) j) := by
  subst h
  rfl

/-- An isomorphism read off from the inverse of a composite with an equality of objects. -/
theorem hom_eq_of_hom_eq {E : Type*} [Category* E] {x y z : E} (p : x ≅ y) (e : y ≅ z) (q : x = z)
    (h : e.hom = p.inv ≫ eqToHom q) : p.hom = eqToHom q ≫ e.inv := by
  rw [Iso.eq_comp_inv, h, Iso.hom_inv_id_assoc]

/-- The chains in a category satisfy the Segal condition. -/
theorem isEquivalence_segalFunctor_chains (D : Type u) [Category.{u} D] (m n : ℕ) :
    (segalFunctor (chains D) m n).IsEquivalence := by
  have hv (w : ComposableArrows D (m + n)) :=
    Functor.congr_obj (Functor.congr_obj (subinterval_last_eq_zero (chains D) m n) w) (0 : Fin 1)
  have hi (w : ComposableArrows D (m + n)) :
      NatTrans.app ((eqToIso (subinterval_last_eq_zero (chains D) m n)).hom.app w) (0 : Fin 1) =
        eqToHom (hv w) :=
    eqToIso_hom_app_app (subinterval_last_eq_zero (chains D) m n) w (0 : Fin 1)
  refine (CatCommSqOver.isEquivalence_comparison_iff _).2
    ⟨fun x y φ ↦ ?_, fun w w' f g h ↦ existsUnique_hom_chains w w' f g ?_⟩
  · let a : ComposableArrows D 0 :=
      ((chains D).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).toFunctor.obj x
    obtain ⟨⟨y'⟩, ε, h, hε⟩ :=
      HigherCat.exists_lift_chainVertex D (0 : Fin (n + 1)) ⟨y⟩ ⟨a⟩ ⟨φ.symm⟩
    obtain ⟨w, ⟨hx, hy⟩, -⟩ := HigherCat.existsUnique_glue_of_strictSegal
      (SSet.StrictSegal.ofIsStrictSegal (nerve D)) m n x y' (congrArg Core.of h).symm
    subst hx hy
    refine ⟨w, Iso.refl _, ε.iso.symm, NatTrans.ext (funext fun j ↦ ?_)⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hε₀ : ε.iso.hom.app (0 : Fin (n + 1)) = φ.inv.app (0 : Fin 1) ≫ eqToHom (hv w) :=
      (congrArg (fun ψ ↦ NatTrans.app ψ.iso.hom (0 : Fin 1)) hε).trans
        (congrArg (_ ≫ ·) (HigherCat.core_eqToHom_iso_hom_app h.symm (0 : Fin 1)))
    have key := hom_eq_of_hom_eq (φ.app (0 : Fin 1)) (ε.iso.app (0 : Fin (n + 1))) (hv w) hε₀
    exact (Category.id_comp _).trans (key.trans (congrArg (· ≫ _) (hi w).symm))
  · have key : f.app (Fin.last m) ≫ eqToHom (hv w') = eqToHom (hv w) ≫ g.app (0 : Fin (n + 1)) :=
      ((congrArg (_ ≫ ·) (hi w')).symm.trans (NatTrans.congr_app h (0 : Fin 1))).trans
        (congrArg (· ≫ _) (hi w))
    exact (comp_eqToHom_heq _ (hv w')).symm.trans
      ((heq_of_eq key).trans (eqToHom_comp_heq _ (hv w)))

end Chains

/-- The grids of commuting squares in a category: at `(a, b)` the chains of length `b` in the
category of chains of length `a`. -/
def grids (D : Type u) [Category.{u} D] : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj p := (chains (ComposableArrows D p.1.unop.len)).obj p.2
  map {_ q} f := (chains _).map f.2 ≫
    (((chains D).map f.1).toFunctor.mapComposableArrows q.2.unop.len).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grids in a category are string-diagram data. -/
theorem exists_stringDiagram_grids (D : Type u) [Category.{u} D] :
    ∃ P : StringDiagram.{u}, P.diagram = grids D :=
  ⟨⟨grids D, fun a ↦ isEquivalence_segalFunctor_chains (ComposableArrows D a.unop.len)⟩, rfl⟩

/-- A constant simplicial category satisfies the Segal condition. -/
theorem isEquivalence_segalFunctor_const (D : Cat.{u, u}) (m n : ℕ) :
    (segalFunctor ((Functor.const _).obj D) m n).IsEquivalence := by
  have hi (x : D) : (eqToIso (subinterval_last_eq_zero ((Functor.const _).obj D) m n)).hom.app x =
      𝟙 x := by
    rw [eqToIso.hom, eqToHom_app]
    rfl
  refine (CatCommSqOver.isEquivalence_comparison_iff _).2
    ⟨fun x y φ ↦ ⟨x, Iso.refl x, φ, ?_⟩, fun x y f g h ↦ ⟨f, ⟨rfl, ?_⟩, fun k hk ↦ hk.1⟩⟩
  · exact congrArg (· ≫ φ.hom) (hi x).symm
  · exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hi y).symm).trans
      (h.trans ((congrArg (· ≫ _) (hi x)).trans (Category.id_comp _))))

/-- In the first index nothing is asked: every simplicial category is string-diagram data, constant
in the second index. -/
theorem exists_stringDiagram_fst (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    ∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.fst _ _ ⋙ C := by
  refine ⟨⟨CategoryTheory.Prod.fst _ _ ⋙ C, fun a m n ↦ ?_⟩, rfl⟩
  have h : Prod.sectR a SimplexCategoryᵒᵖ ⋙ CategoryTheory.Prod.fst _ _ ⋙ C =
      (Functor.const _).obj (C.obj a) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      (C.map_id a).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  rw [h]
  exact isEquivalence_segalFunctor_const _ m n

/-- Data that are constant in the first index are simplicial categories with the Segal condition. -/
theorem exists_stringDiagram_snd_iff (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    (∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ C) ↔
      ∀ m n, (segalFunctor C m n).IsEquivalence := by
  refine ⟨fun ⟨P, hP⟩ m n ↦ ?_, fun h ↦ ⟨⟨CategoryTheory.Prod.snd _ _ ⋙ C, fun _ ↦ h⟩, rfl⟩⟩
  have h := P.isEquivalence_segalFunctor (op ⦋0⦌) m n
  rw [hP] at h
  exact h

/-- A simplicial set is strict Segal when any two simplices with a common vertex glue. -/
theorem isStrictSegal_iff_existsUnique_glue (K : SSet.{u}) :
    K.IsStrictSegal ↔ ∀ (m n : ℕ) (y : K _⦋m⦌) (z : K _⦋n⦌),
      K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y =
        K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z →
      ∃! x : K _⦋m + n⦌, K.map (SimplexCategory.subinterval 0 m (by omega)).op x = y ∧
        K.map (SimplexCategory.subinterval m n le_rfl).op x = z :=
  ⟨fun _ ↦ HigherCat.existsUnique_glue_of_strictSegal (.ofIsStrictSegal K),
    fun h ↦ HigherCat.isStrictSegal_of_existsUnique_glue fun m ↦ h m 1⟩

/-- The simplices of a simplicial set, with identities only, are the strings of data exactly when it
is strict Segal. -/
theorem exists_stringDiagram_discrete_iff (K : SSet.{u}) :
    (∃ P : StringDiagram.{u}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ K ⋙ typeToCat) ↔
      K.IsStrictSegal := by
  rw [exists_stringDiagram_snd_iff, isStrictSegal_iff_existsUnique_glue]
  exact forall₂_congr fun m n ↦ CatCommSqOver.isEquivalence_comparison_discrete_iff _

/-- Categories with one object satisfy the Segal condition when the sets of their morphisms do. -/
theorem isEquivalence_segalFunctor_monoid_iff (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) (m n : ℕ) :
    (segalFunctor (M ⋙ MonCat.toCat) m n).IsEquivalence ↔
      ∀ (y : M.obj (op ⦋m⦌)) (z : M.obj (op ⦋n⦌)),
        M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y =
          M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z →
        ∃! x : M.obj (op ⦋m + n⦌), M.map (SimplexCategory.subinterval 0 m (by omega)).op x = y ∧
          M.map (SimplexCategory.subinterval m n le_rfl).op x = z := by
  have hi (w : (M ⋙ MonCat.toCat).obj (op ⦋m + n⦌)) :
      (eqToIso (subinterval_last_eq_zero (M ⋙ MonCat.toCat) m n)).hom.app w = 𝟙 _ := by
    rw [eqToIso.hom, eqToHom_app]
    rfl
  have hs (x : M.obj (op ⦋0⦌)) : M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
      (M.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) = x := by
    rw [← ConcreteCategory.comp_apply, ← M.map_comp, ← op_comp,
      SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _), op_id, M.map_id_apply]
  refine (CatCommSqOver.isEquivalence_comparison_iff _).trans
    ⟨fun h y z hyz ↦ h.2 PUnit.unit PUnit.unit y z ?_, fun h ↦ ⟨fun a c φ ↦
      ⟨PUnit.unit, Iso.refl _,
        ((M ⋙ MonCat.toCat).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).toFunctor.mapIso φ, ?_⟩,
        fun w w' f g hfg ↦ h f g ?_⟩⟩
  · exact (congrArg (_ ≫ ·) (hi PUnit.unit)).trans ((Category.comp_id _).trans (hyz.trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (hi PUnit.unit)).symm)))
  · exact (congrArg (· ≫ φ.hom) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans ((hs φ.hom).symm.trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (hi PUnit.unit)).symm)))
  · exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hi w').symm).trans
      (hfg.trans ((congrArg (· ≫ _) (hi w)).trans (Category.id_comp _))))

/-- The elements of a simplicial monoid are the morphisms of strings of data with one string of each
length exactly when the simplicial monoid is strict Segal. -/
theorem exists_stringDiagram_monoid_iff (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) :
    (∃ P : StringDiagram.{0}, P.diagram = CategoryTheory.Prod.snd _ _ ⋙ M ⋙ MonCat.toCat) ↔
      SSet.IsStrictSegal (M ⋙ forget MonCat) :=
  ((exists_stringDiagram_snd_iff _).trans
    (forall₂_congr (isEquivalence_segalFunctor_monoid_iff M))).trans
      (isStrictSegal_iff_existsUnique_glue (M ⋙ forget MonCat)).symm

/-- The simplices of every simplicial set are the strings of data when there is one morphism between
any two strings: composites exist up to isomorphism only. -/
theorem exists_stringDiagram_codiscrete (K : SSet.{0}) : ∃ P : StringDiagram.{0},
    P.diagram = CategoryTheory.Prod.snd _ _ ⋙ K ⋙ Codiscrete.functorToCat :=
  (exists_stringDiagram_snd_iff _).2 fun m n ↦ (CatCommSqOver.isEquivalence_comparison_iff _).2
    ⟨fun x _ _ ↦ ⟨⟨K.map (SimplexCategory.const ⦋m + n⦌ ⦋m⦌ 0).op x.as⟩, Codiscrete.iso _ _,
      Codiscrete.iso _ _, rfl⟩, fun _ _ _ _ _ ↦ ⟨(), ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩⟩

end Export
