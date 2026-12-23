import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Discrete.Segal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidSquare
import Mathlib.CategoryTheory.Category.Cat

/-!
# The classifying diagram of a category

At `[c]` it is the nerve of the groupoid of chains of length `c` and their isomorphisms. It is
functorial in the category, strictly in both variables.

A prime marks the version in every universe of a notion of universe `0`.
-/

universe w

open CategoryTheory Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

namespace Canon

/-- The functor on chains given by an operator and a functor of categories. -/
abbrev chainsFunctor' {A B : Cat.{w, w}} {a b : SimplexCategory} (F : A ⟶ B) (θ : b ⟶ a) :
    ComposableArrows A a.len ⥤ ComposableArrows B b.len :=
  (Functor.whiskeringLeft _ _ _).obj (SimplexCategory.toCat.map θ).toFunctor ⋙
    F.toFunctor.mapComposableArrows b.len

/-- The nerves of the groupoids of chains in categories. -/
def coreNerve' : Cat.{w, w} × SimplexCategoryᵒᵖ ⥤ SSet.{w} where
  obj p := nerve (Core (ComposableArrows p.1 p.2.unop.len))
  map f := nerveMap (chainsFunctor' f.1 f.2.unop).core
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The classifying diagram of a category, as a simplicial space. -/
abbrev classifyingSpace' (A : Cat.{w, w}) : SimplicialSpace :=
  Prod.sectR A SimplexCategoryᵒᵖ ⋙ coreNerve'.{w}

theorem kanComplex_coreNerve' (p : Cat.{w, w} × SimplexCategoryᵒᵖ) :
    SSet.KanComplex (coreNerve'.{w}.obj p) :=
  kanComplex_nerve _

/-- Restriction of chains along an operator. -/
abbrev restrictChains' (A : Cat.{w, w}) {a b : SimplexCategory} (θ : b ⟶ a) :
    ComposableArrows A a.len ⥤ ComposableArrows A b.len :=
  chainsFunctor' (𝟙 A) θ

/-- The square of restrictions of chains to a front and a back part. -/
theorem restrictChains_comm' (A : Cat.{w, w}) (m l : ℕ) :
    restrictChains' A (SimplicialSpace.frontIncl m l) ⋙
        restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) =
      restrictChains' A (SimplicialSpace.backIncl m l) ⋙
        restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0) := by
  show restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫
    SimplicialSpace.frontIncl m l) = restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0 ≫
      SimplicialSpace.backIncl m l)
  rw [SimplicialSpace.frontIncl_comp_last]

/-- A chain of length `m + l` is a chain of length `m` and one of length `l` with isomorphic
objects at the junction. -/
theorem isCategoricalPullback_restrictChains' (A : Cat.{w, w}) (m l : ℕ) :
    IsCategoricalPullback (restrictChains' A (SimplicialSpace.frontIncl m l))
      (restrictChains' A (SimplicialSpace.backIncl m l))
      (restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
      (restrictChains' A (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)) (restrictChains_comm' A m l) where
  hom_ext {a b} u v hu hv := NatTrans.ext (funext fun (i : Fin (m + l + 1)) ↦ by
    by_cases h : (i : ℕ) ≤ m
    · exact NatTrans.congr_app hu (⟨i, by omega⟩ : Fin (m + 1))
    · have := NatTrans.congr_app hv (⟨i - m, by omega⟩ : Fin (l + 1))
      obtain ⟨j, rfl⟩ : ∃ j : Fin (l + 1), Fin.natAdd m j = i :=
        ⟨⟨i - m, by omega⟩, Fin.ext (by simp; omega)⟩
      exact NatTrans.congr_app hv j)
  exists_hom a b u v huv := by
    let front (j : Fin (m + 1)) : Fin (m + l + 1) := Fin.castLE (by omega) j
    have h₀ : u.app (Fin.last m) ≫ eqToHom (congrArg b.obj
        (show front (Fin.last m) = Fin.natAdd m (0 : Fin (l + 1)) from Fin.ext rfl)) =
        eqToHom (congrArg a.obj
          (show front (Fin.last m) = Fin.natAdd m (0 : Fin (l + 1)) from Fin.ext rfl)) ≫
          v.app (0 : Fin (l + 1)) := by
      have := NatTrans.congr_app huv (0 : Fin 1)
      simp [eqToHom_app] at this
      exact this
    let back (i : Fin (m + l + 1)) (h : ¬ (i : ℕ) ≤ m) :
        Fin.natAdd m (⟨i - m, by omega⟩ : Fin (l + 1)) = i := Fin.ext (by simp; omega)
    let c : ∀ i : Fin (m + l + 1), a.obj i ⟶ b.obj i := fun i ↦
      if h : (i : ℕ) ≤ m then u.app (⟨i, by omega⟩ : Fin (m + 1))
      else eqToHom (congrArg a.obj (back i h)).symm ≫ v.app (⟨i - m, by omega⟩ : Fin (l + 1)) ≫
        eqToHom (congrArg b.obj (back i h))
    have hu : ∀ j, c (front j) = u.app j := fun j ↦ dif_pos (Nat.le_of_lt_succ j.2)
    have hv : ∀ j, c (Fin.natAdd m j) = v.app j := fun j ↦ by
      by_cases h : j = 0
      · subst h
        have hc : ∀ {i i'} (e : i = i'), c i' = eqToHom (congrArg a.obj e).symm ≫ c i ≫
            eqToHom (congrArg b.obj e) := by
          rintro i _ rfl
          simp
        have key : ∀ {p q r s : A} (f : p ⟶ q) (g : r ⟶ s) (hp : p = r) (hq : q = s),
            f ≫ eqToHom hq = eqToHom hp ≫ g → eqToHom hp.symm ≫ f ≫ eqToHom hq = g := by
          rintro p q _ _ f g rfl rfl h
          simpa using h
        refine Eq.trans (show c (Fin.natAdd m (0 : Fin (l + 1))) = eqToHom (congrArg a.obj
          (show front (Fin.last m) = Fin.natAdd m (0 : Fin (l + 1)) from Fin.ext rfl)).symm ≫
            c (front (Fin.last m)) ≫ eqToHom (congrArg b.obj
              (show front (Fin.last m) = Fin.natAdd m (0 : Fin (l + 1)) from Fin.ext
                  rfl)) from ?_) ?_
        · exact hc (show front (Fin.last m) = Fin.natAdd m (0 : Fin (l + 1)) from Fin.ext rfl)
        · rw [hu]
          exact key _ _ _ _ h₀
      · have hn : ¬ ((Fin.natAdd m j : Fin (m + l + 1)) : ℕ) ≤ m := by
          have : (j : ℕ) ≠ 0 := fun e ↦ h (Fin.ext e)
          simp; omega
        have : ∀ j' (e : j' = j), eqToHom (congrArg (fun t ↦ a.obj (Fin.natAdd m t)) e).symm ≫
            v.app j' ≫ eqToHom (congrArg (fun t ↦ b.obj (Fin.natAdd m t)) e) = v.app j := by
          rintro _ rfl
          simp
          exact Category.comp_id _
        exact (dif_neg hn).trans (this _ (Fin.ext (by simp)))
    refine ⟨ComposableArrows.homMk c fun i hi ↦ ?_, NatTrans.ext (funext hu),
        NatTrans.ext (funext hv)⟩
    replace hi : i < m + l := hi
    by_cases h : i < m
    · have := u.naturality (homOfLE (show (⟨i, by omega⟩ : Fin (m + 1)) ≤ ⟨i + 1, by omega⟩ from
        Nat.le_succ i))
      rw [← hu, ← hu] at this
      exact this
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
      have := v.naturality (homOfLE (show (⟨j, by omega⟩ : Fin (l + 1)) ≤ ⟨j + 1, by omega⟩ from
        Nat.le_succ j))
      rw [← hv, ← hv] at this
      exact this
  exists_obj (x : ComposableArrows A m) (y : ComposableArrows A l) e := by
    let e₀ : x.obj (Fin.last m) ≅ y.obj 0 := e.app (0 : Fin 1)
    let objIso : ∀ j : Fin (l + 1), y.obj j ≅ if j = 0 then x.obj (Fin.last m) else y.obj j :=
      fun j ↦ if h : j = 0 then eqToIso (by rw [h]) ≪≫ e₀.symm ≪≫ eqToIso (if_pos h).symm
        else eqToIso (if_neg h).symm
    let y' : ComposableArrows A l := y.copyObj _ objIso
    obtain ⟨d, ⟨hd, hd'⟩, -⟩ := existsUnique_glue' (S := nerve A) x y'
      (ComposableArrows.ext₀
        (show x.obj (Fin.last m) = if (0 : Fin (l + 1)) =
            0 then x.obj (Fin.last m) else y.obj 0 from
          (if_pos rfl).symm))
    refine ⟨d, eqToIso hd, eqToIso hd' ≪≫ (Functor.isoCopyObj y _ objIso).symm,
      NatTrans.ext (funext fun i ↦ ?_)⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp only [NatTrans.comp_app, eqToHom_app]
    refine Eq.trans (b := (eqToHom hd).app (Fin.last m) ≫ e₀.hom) rfl ?_
    refine Eq.trans ?_ (b := eqToHom _ ≫ (eqToHom hd').app (0 : Fin (l + 1)) ≫
      (objIso 0).inv) rfl
    simp only [objIso, dif_pos, Iso.trans_inv, eqToIso.inv, Iso.symm_inv, Category.assoc,
      eqToHom_refl]
    rw [show (eqToHom hd).app (Fin.last m) = eqToHom (Functor.congr_obj hd _) from eqToHom_app hd _,
      show (eqToHom hd').app (0 : Fin (l + 1)) = eqToHom (Functor.congr_obj hd' _) from
        eqToHom_app hd' _, Category.comp_id]
    have key : ∀ {p q r s t : A} (g : q ⟶ t) (h₁ : p = q) (h₂ : p = r) (h₃ : r = s) (h₄ : s = q),
        eqToHom h₁ ≫ g = eqToHom h₂ ≫ eqToHom h₃ ≫ eqToHom h₄ ≫ g := by
      intros; subst_vars; simp
    exact key _ _ _ _ _

/-- The classifying diagram of a category is a Segal space. -/
theorem isSegalSpace_classifyingSpace' (A : Cat.{w, w}) : (classifyingSpace' A).IsSegalSpace where
  isKan _ := kanComplex_coreNerve' _
  segal m l := isHomotopyPullback_nerveMap (isCategoricalPullback_restrictChains' A m l).core

/-- The arrow of a point of the space of morphisms. -/
abbrev classifyingArrow' {A : Cat.{w, w}} (x : Core (ComposableArrows A 1)) :
    x.of.obj (0 : Fin 2) ⟶ x.of.obj (1 : Fin 2) :=
  x.of.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- Isomorphic arrows are invertible together. -/
theorem isIso_arrow_of_iso' {A : Cat.{w, w}} {x y : ComposableArrows A 1} (e : x ≅ y)
    (h : IsIso (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) :
    IsIso (y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :=
  ((MorphismProperty.isomorphisms A).arrow_mk_iso_iff
    (Arrow.isoMk (e.app 0) (e.app 1) (e.hom.naturality _).symm)).1 h

/-- Isomorphic arrows are split monomorphisms together. -/
theorem isSplitMono_arrow_of_iso' {A : Cat.{w, w}} {x y : ComposableArrows A 1} (e : x ≅ y)
    (r : x.obj (1 : Fin 2) ⟶ x.obj (0 : Fin 2))
    (hr : x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫ r = 𝟙 _) :
    IsSplitMono (y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :=
  IsSplitMono.mk'
    { retraction := e.inv.app 1 ≫ r ≫ e.hom.app 0
      id := by
        rw [← Category.assoc, e.inv.naturality, Category.assoc, reassoc_of% hr,
          Iso.inv_hom_id_app] }

/-- Isomorphic arrows are split epimorphisms together. -/
theorem isSplitEpi_arrow_of_iso' {A : Cat.{w, w}} {x y : ComposableArrows A 1} (e : x ≅ y)
    (r : x.obj (1 : Fin 2) ⟶ x.obj (0 : Fin 2))
    (hr : r ≫ x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = 𝟙 _) :
    IsSplitEpi (y.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :=
  IsSplitEpi.mk'
    { section_ := e.inv.app 1 ≫ r ≫ e.hom.app 0
      id := by
        rw [Category.assoc, Category.assoc, ← e.hom.naturality, reassoc_of% hr,
          Iso.inv_hom_id_app] }

/-- A point of the space of morphisms of a classifying diagram is invertible exactly when its
arrow is an isomorphism. -/
theorem isInvertibleEdge_classifyingSpace_iff' (A : Cat.{w, w})
    (f : ComposableArrows (Core (ComposableArrows A 1)) 0) :
    (classifyingSpace' A).IsInvertibleEdge f ↔ IsIso (classifyingArrow' (f.obj 0)) := by
  let X := classifyingSpace' A
  constructor
  · rintro ⟨⟨(s : ComposableArrows (Core (ComposableArrows A 2)) 0),
      (z : ComposableArrows (Core (ComposableArrows A 0)) 0), hs, hs'⟩,
      ⟨(t : ComposableArrows (Core (ComposableArrows A 2)) 0),
      (z' : ComposableArrows (Core (ComposableArrows A 0)) 0), ht, ht'⟩⟩
    obtain ⟨e₁⟩ := (π₀_mk_eq_iff_nonempty_iso _ _).1 hs
    obtain ⟨e₂⟩ := (π₀_mk_eq_iff_nonempty_iso _ _).1 hs'
    obtain ⟨e₃⟩ := (π₀_mk_eq_iff_nonempty_iso _ _).1 ht
    obtain ⟨e₄⟩ := (π₀_mk_eq_iff_nonempty_iso _ _).1 ht'
    let long := homOfLE (show (0 : Fin 3) ≤ 2 by decide)
    let fst' := homOfLE (show (0 : Fin 3) ≤ 1 by decide)
    let snd' := homOfLE (show (1 : Fin 3) ≤ 2 by decide)
    have hl : ∀ (r : ComposableArrows A 2) (c : ComposableArrows A 0)
        (e : (restrictChains' A (SimplexCategory.δ (1 : Fin 3))).obj r ≅
          (restrictChains' A (SimplexCategory.σ (0 : Fin 1))).obj c),
        IsIso (r.map fst' ≫ r.map snd') := fun r c e ↦ by
      rw [← Functor.map_comp]
      exact isIso_arrow_of_iso' e.symm (inferInstanceAs (IsIso (c.map (𝟙 (0 : Fin 1)))))
    have hS : IsSplitMono (classifyingArrow' (f.obj 0)) := by
      have := hl (s.obj 0).of (z.obj 0).of e₂.hom.iso
      obtain ⟨r, hr⟩ : ∃ r, (s.obj 0).of.map fst' ≫ r = 𝟙 _ :=
        ⟨(s.obj 0).of.map snd' ≫ inv ((s.obj 0).of.map fst' ≫ (s.obj 0).of.map snd'), by
          rw [← Category.assoc, IsIso.hom_inv_id]⟩
      exact isSplitMono_arrow_of_iso'
        (x := (restrictChains' A (SimplexCategory.δ (2 : Fin 3))).obj (s.obj 0).of) e₁.hom.iso r hr
    have hT : IsSplitEpi (classifyingArrow' (f.obj 0)) := by
      have := hl (t.obj 0).of (z'.obj 0).of e₄.hom.iso
      obtain ⟨r, hr⟩ : ∃ r, r ≫ (t.obj 0).of.map snd' = 𝟙 _ :=
        ⟨inv ((t.obj 0).of.map fst' ≫ (t.obj 0).of.map snd') ≫ (t.obj 0).of.map fst', by
          rw [Category.assoc, IsIso.inv_hom_id]⟩
      exact isSplitEpi_arrow_of_iso'
        (x := (restrictChains' A (SimplexCategory.δ (0 : Fin 3))).obj (t.obj 0).of) e₃.hom.iso r hr
    exact isIso_of_mono_of_isSplitEpi _
  · intro h
    let z : ComposableArrows (Core (ComposableArrows A 0)) 0 :=
      ComposableArrows.mk₀ ⟨ComposableArrows.mk₀ ((f.obj 0).of.obj (0 : Fin 2))⟩
    have e : SSet.π₀.mk (X := X _⦋1⦌) ((X.σ 0).app _ z) = SSet.π₀.mk (X := X _⦋1⦌) f := by
      refine (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (ComposableArrows.isoMk₁ (Iso.refl _)
        (@asIso _ _ _ _ (classifyingArrow' (f.obj 0)) h) ?_)⟩
      exact (congrArg (· ≫ classifyingArrow' (f.obj 0))
        ((ComposableArrows.mk₀ ((f.obj 0).of.obj (0 : Fin 2))).map_id (0 : Fin 1)))
    obtain ⟨⟨s, w, hs, hs'⟩, t, w', ht, ht'⟩ := X.isInvertibleEdge_σ z
    exact ⟨⟨s, w, hs.trans e, hs'⟩, t, w', ht.trans e, ht'⟩

/-- The classifying diagram of a category is a complete Segal space. -/
theorem isCompleteSegalSpace_classifyingSpace' (A : Cat.{w, w}) :
    (classifyingSpace' A).IsCompleteSegalSpace where
  toIsSegalSpace := isSegalSpace_classifyingSpace' A
  complete := by
    let X := classifyingSpace' A
    let S : ObjectProperty (Core (ComposableArrows A 1)) := fun x ↦ IsIso (classifyingArrow' x)
    have mem : ∀ {l : SimplexCategoryᵒᵖ}
        (s : ComposableArrows (Core (ComposableArrows A 1)) l.unop.len),
        s ∈ X.invertibleEdges.obj l ↔ ∀ i, S (s.obj i) := by
      intro l s
      constructor
      · intro hs i
        obtain ⟨g, hg, hgi⟩ := hs i
        obtain ⟨e⟩ := (π₀_mk_eq_iff_nonempty_iso _ _).1 hg
        exact isIso_arrow_of_iso' e.hom.iso ((isInvertibleEdge_classifyingSpace_iff' A g).1 hgi)
      · intro hs i
        exact ⟨_, rfl, (isInvertibleEdge_classifyingSpace_iff' A _).2 (hs i)⟩
    let ι : S.FullSubcategory ⥤ Core (ComposableArrows A 1) := S.ι
    let j : nerve S.FullSubcategory ⟶ (X.invertibleEdges : SSet) :=
      SSet.Subcomplex.lift (nerveMap ι) (by
        rintro l _ ⟨s, rfl⟩
        exact (mem _).2 fun i ↦ ((show ComposableArrows S.FullSubcategory _ from s).obj i).property)
    have hj : ∀ l, IsIso (j.app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun (s t : ComposableArrows S.FullSubcategory l.unop.len) h ↦ by
        have h' : s ⋙ ι = t ⋙ ι := congrArg Subtype.val h
        refine CategoryTheory.Functor.ext (fun i ↦ ObjectProperty.FullSubcategory.ext
          (Functor.congr_obj h' i)) fun a b f ↦ ι.map_injective ?_
        refine (Functor.congr_hom h' f).trans ?_
        simp only [Functor.map_comp, eqToHom_map]
        rfl,
      fun ⟨s, hs⟩ ↦ ⟨S.lift s ((mem s).1 hs), Subtype.ext rfl⟩⟩
    have : IsIso j := NatIso.isIso_of_isIso_app _
    let σ₀ := (restrictChains' A (SimplexCategory.σ (0 : Fin 1))).core
    let L : Core (ComposableArrows A 0) ⥤ S.FullSubcategory := S.lift σ₀ fun x ↦
      inferInstanceAs (IsIso (x.of.map (𝟙 (0 : Fin 1))))
    have : L.Faithful := ⟨fun {x y u v} h ↦ Core.hom_ext (NatTrans.ext (funext fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun q ↦ NatTrans.app (CoreHom.iso (InducedCategory.Hom.hom q)).hom
        (0 : Fin 2)) h))⟩
    have : L.Full := ⟨fun {x y} w ↦ by
      let e := w.hom.iso
      refine ⟨⟨ComposableArrows.isoMk₀ (e.app (0 : Fin 2))⟩, ?_⟩
      refine InducedCategory.hom_ext (Core.hom_ext (NatTrans.ext (funext fun i ↦ ?_)))
      have h := e.hom.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      have h₁ : (e.hom.app (1 : Fin 2) : x.of.obj 0 ⟶ y.of.obj 0) = e.hom.app (0 : Fin 2) := by
        refine ((Category.id_comp _).symm.trans ?_).trans
            (h.trans (Eq.trans ?_ (Category.comp_id _)))
        · exact congrArg (· ≫ e.hom.app (1 : Fin 2)) (x.of.map_id (0 : Fin 1)).symm
        · exact congrArg (e.hom.app (0 : Fin 2) ≫ ·) (y.of.map_id (0 : Fin 1))
      obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) :=
        (Fin.forall_fin_two (p := fun c ↦ c = 0 ∨ c = 1)).2 ⟨.inl rfl, .inr rfl⟩ i
      · rfl
      · exact h₁.symm⟩
    have : L.EssSurj := ⟨fun x ↦ ⟨⟨ComposableArrows.mk₀ (x.obj.of.obj (0 : Fin 2))⟩,
      ⟨ObjectProperty.isoMk S (Core.isoMk (ComposableArrows.isoMk₁ (Iso.refl _)
        (@asIso _ _ _ _ (classifyingArrow' x.obj) x.property) (congrArg (· ≫ classifyingArrow' x.obj)
          ((ComposableArrows.mk₀ (x.obj.of.obj (0 : Fin 2))).map_id (0 : Fin 1)))))⟩⟩⟩
    have : L.IsEquivalence := {}
    have key : nerveMap L ≫ j = X.toInvertibleEdges := rfl
    have := (isWeakEquivalence_nerveMap L).comp (IsWeakEquivalence.of_isIso j)
    rw [key] at this
    exact this

/-- In a groupoid every chain is isomorphic to a constant one. -/
theorem isEquivalence_restrictChains_point' (A : Cat.{w, w}) [IsGroupoid A] (c : SimplexCategory) :
    (restrictChains' A (SimplexCategory.const c ⦋0⦌ 0)).IsEquivalence := by
  let R := restrictChains' A (SimplexCategory.const c ⦋0⦌ 0)
  have : R.Faithful := ⟨fun {x y u v} h ↦ NatTrans.ext (funext fun i ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact NatTrans.congr_app h (0 : Fin (c.len + 1)))⟩
  have : R.Full := ⟨fun {x y} w ↦ by
    let u : x.obj (0 : Fin 1) ⟶ y.obj (0 : Fin 1) := w.app (0 : Fin (c.len + 1))
    have hu : ∀ i, w.app i = u := fun i ↦ by
      have h := w.naturality (homOfLE (Fin.zero_le i))
      exact ((Category.id_comp _).symm.trans
        (congrArg (· ≫ w.app i) (x.map_id (0 : Fin 1)).symm)).trans
        (h.trans ((congrArg (u ≫ ·) (y.map_id (0 : Fin 1))).trans (Category.comp_id _)))
    exact ⟨ComposableArrows.homMk₀ u, NatTrans.ext (funext fun i ↦ (hu i).symm)⟩⟩
  have : R.EssSurj := ⟨fun x ↦ ⟨ComposableArrows.mk₀ (x.obj (0 : Fin (c.len + 1))),
    ⟨NatIso.ofComponents (fun i ↦ @asIso _ _ _ _ (x.map (homOfLE (Fin.zero_le i)))
      (IsGroupoid.all_isIso _)) fun {i j} f ↦ (congrArg (· ≫ x.map (homOfLE (Fin.zero_le j)))
        ((ComposableArrows.mk₀ (x.obj (0 : Fin (c.len + 1)))).map_id (0 : Fin 1))).trans
      ((Category.id_comp _).trans (x.map_comp (homOfLE (Fin.zero_le i)) f))⟩⟩⟩
  exact {}

/-- In a groupoid all operators act by weak equivalences on the classifying diagram. -/
theorem isWeakEquivalence_classifyingSpace_map' (A : Cat.{w, w}) [IsGroupoid A]
    {a b : SimplexCategory} (θ : b ⟶ a) :
    IsWeakEquivalence ((classifyingSpace' A).map θ.op) := by
  let X := classifyingSpace' A
  have h : ∀ c, IsWeakEquivalence (X.map (SimplexCategory.const c ⦋0⦌ 0).op) := fun c ↦ by
    have := isEquivalence_restrictChains_point' A c
    have : (restrictChains' A (SimplexCategory.const c ⦋0⦌ 0)).core.IsEquivalence :=
      (restrictChains' A (SimplexCategory.const c ⦋0⦌ 0)).asEquivalence.core.isEquivalence_functor
    exact isWeakEquivalence_nerveMap (restrictChains' A (SimplexCategory.const c ⦋0⦌ 0)).core
  refine (IsWeakEquivalence.comp_iff_right (h a)).1 ?_
  rw [← X.map_comp, ← op_comp, show θ ≫ SimplexCategory.const a ⦋0⦌ 0 =
    SimplexCategory.const b ⦋0⦌ 0 by ext i; rfl]
  exact h b

end Canon
