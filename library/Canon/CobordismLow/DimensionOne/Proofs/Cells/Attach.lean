import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.GroupoidSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Attaching cells to diagrams of nerves of groupoids

A class of families closed under isomorphisms and under the maps of labels and of levels gives a
subdiagram of the diagram of families, a union of components at every index.  Such a subdiagram
is enlarged by a cell, a diagram of categories over the families, as soon as the cell is an
equivalence onto the families added, away from those it had; the cobase change of the part of
the cell that it had is then a levelwise weak equivalence onto the larger subdiagram.

## Main definitions

* `CobordismLow.DimensionOne.Cells.nerveSub`: the nerve of a class of objects, as a subcomplex.
* `CobordismLow.DimensionOne.Cells.FamilyClass`, `FamilyClass.sub`: classes of families and their
  subdiagrams.
* `CobordismLow.DimensionOne.Cells.cellMap`, `old`: the map of a cell and its old part.

## Main results

* `CobordismLow.DimensionOne.Cells.isWeakEquivalence_restrict`: an equivalence of classes of
  objects gives a weak equivalence of their subcomplexes.
* `CobordismLow.DimensionOne.Cells.exists_comparison`: the comparison of the cobase change.
* `CobordismLow.DimensionOne.Cells.isLocal_homOfLE_of_cell`: attaching a cell along a local part.
-/

open CategoryTheory Simplicial Opposite Limits

namespace CobordismLow.DimensionOne.Cells

open Local

section Nerve

variable {A B : Type} [Category.{0} A] [Category.{0} B]

/-- The chains which start in a class of objects closed under going along morphisms. -/
def nerveSub (p : A → Prop) (hp : ∀ {x y : A}, (x ⟶ y) → p x → p y) :
    (nerve A).Subcomplex where
  obj _ := {z | p (z.obj 0)}
  map f z hz := hp (z.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))) hz

variable {p : A → Prop} {hp : ∀ {x y : A}, (x ⟶ y) → p x → p y}

/-- The chains in a class of objects lie in its subcomplex. -/
noncomputable def toNerveSub :
    nerve (ObjectProperty.FullSubcategory p) ⟶ (nerveSub p hp : SSet.{0}) :=
  SSet.Subcomplex.lift (nerveMap (ObjectProperty.ι p)) (by
    rintro l _ ⟨z, rfl⟩
    exact (z.obj 0).property)

/-- The nerve of a class of objects is its subcomplex. -/
theorem isIso_toNerveSub : IsIso (toNerveSub (p := p) (hp := hp)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2 ⟨fun z z' e ↦ ?_,
    fun z ↦ ⟨ObjectProperty.lift p z.1 fun i ↦ hp (z.1.map (homOfLE (Fin.zero_le i))) z.2, rfl⟩⟩
  have e' : (z ⋙ ObjectProperty.ι p) = (z' ⋙ ObjectProperty.ι p) := congrArg Subtype.val e
  refine CategoryTheory.Functor.ext
    (fun i ↦ ObjectProperty.FullSubcategory.ext (Functor.congr_obj e' i)) fun i j f ↦ ?_
  refine (ObjectProperty.ι p).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom e' f

variable {q : B → Prop} {hq : ∀ {x y : B}, (x ⟶ y) → q x → q y} {F : A ⥤ B}

/-- The map of subcomplexes of a functor between classes of objects. -/
noncomputable def restrictNerve (h : ∀ x, p x → q (F.obj x)) :
    (nerveSub p hp : SSet.{0}) ⟶ (nerveSub q hq : SSet.{0}) :=
  SSet.Subcomplex.lift ((nerveSub p hp).ι ≫ nerveMap F) (by
    rintro l _ ⟨z, rfl⟩
    exact h _ z.2)

/-- A functor which is bijective on morphisms within a class of objects and reaches each object
of another class up to isomorphism gives a weak equivalence of their subcomplexes. -/
theorem isWeakEquivalence_restrict [IsGroupoid B] (h : ∀ x, p x → q (F.obj x))
    (hess : ∀ y, q y → ∃ x, p x ∧ Nonempty (F.obj x ⟶ y))
    (hhom : ∀ x y, p x → p y → Function.Bijective (fun f : x ⟶ y ↦ F.map f)) :
    Canon.IsWeakEquivalence (restrictNerve (hp := hp) (hq := hq) h) := by
  let G : ObjectProperty.FullSubcategory p ⥤ ObjectProperty.FullSubcategory q :=
    ObjectProperty.lift q (ObjectProperty.ι p ⋙ F) fun x ↦ h _ x.property
  have : G.Full := ⟨fun {x y} g ↦ by
    obtain ⟨f, hf⟩ := (hhom x.obj y.obj x.property y.property).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  have : G.Faithful := ⟨fun {x y} {f g} e ↦ ObjectProperty.hom_ext _
    ((hhom x.obj y.obj x.property y.property).1 (congrArg (fun u ↦ u.hom) e))⟩
  have : G.EssSurj := ⟨fun y ↦ by
    obtain ⟨x, hx, ⟨f⟩⟩ := hess y.obj y.property
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨⟨x, hx⟩, ⟨(ObjectProperty.ι q).preimageIso (asIso f)⟩⟩⟩
  have : G.IsEquivalence := { }
  have : IsIso (toNerveSub (p := p) (hp := hp)) := isIso_toNerveSub
  have : IsIso (toNerveSub (p := q) (hp := hq)) := isIso_toNerveSub
  have e : toNerveSub ≫ restrictNerve (hp := hp) (hq := hq) h = nerveMap G ≫ toNerveSub := rfl
  rw [← Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (toNerveSub (p := p) (hp := hp))), e]
  exact (Canon.isWeakEquivalence_nerveMap G).comp (Canon.IsWeakEquivalence.of_isIso _)

/-- A subcomplex decomposes into two disjoint ones which cover it. -/
theorem isPushout_of_disjoint {X : SSet.{0}} {S T U : X.Subcomplex} (hinf : S ⊓ T = ⊥)
    (hsup : S ⊔ T = U) :
    IsPushout (SSet.Subcomplex.homOfLE (show ⊥ ≤ S from bot_le))
      (SSet.Subcomplex.homOfLE (show ⊥ ≤ T from bot_le))
      (SSet.Subcomplex.homOfLE (show S ≤ U from hsup ▸ le_sup_left))
      (SSet.Subcomplex.homOfLE (show T ≤ U from hsup ▸ le_sup_right)) :=
  SSet.Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩

end Nerve

open Lists

variable {m m' k k' : ℕ}

/-- A class of families closed under isomorphisms and under the maps of labels and of levels. -/
structure FamilyClass where
  /-- The families in the class. -/
  Mem : ∀ {m k : ℕ}, Family m k → Prop
  of_hom : ∀ {m k : ℕ} {F G : Family m k}, (F ⟶ G) → Mem F → Mem G
  mem_pull : ∀ {m m' k k' : ℕ} (φ : Fin m → Option (Fin m'))
    (θ : Fin (k' + 1) →o Fin (k + 1)) {F : Family m k}, Mem F → Mem (F.pull φ θ)

namespace FamilyClass

instance : LE FamilyClass where
  le P Q := ∀ ⦃m k : ℕ⦄ (F : Family m k), P.Mem F → Q.Mem F

/-- The union of two classes. -/
def union (P Q : FamilyClass) : FamilyClass where
  Mem F := P.Mem F ∨ Q.Mem F
  of_hom {_ _ _ _} f h := Or.imp (P.of_hom f) (Q.of_hom f) h
  mem_pull {_ _ _ _} φ θ {_} h := Or.imp (P.mem_pull φ θ) (Q.mem_pull φ θ) h

/-- The union of a family of classes. -/
def iUnion {ι : Sort*} (P : ι → FamilyClass) : FamilyClass where
  Mem F := ∃ i, (P i).Mem F
  of_hom f := fun ⟨i, h⟩ ↦ ⟨i, (P i).of_hom f h⟩
  mem_pull φ θ := fun ⟨i, h⟩ ↦ ⟨i, (P i).mem_pull φ θ h⟩

variable (P : FamilyClass)

/-- Membership does not distinguish isomorphic families. -/
theorem mem_iff_of_hom {F G : Family m k} (f : F ⟶ G) : P.Mem F ↔ P.Mem G :=
  ⟨P.of_hom f, P.of_hom (Groupoid.inv f)⟩

/-- The subdiagram of a class: the simplices whose first vertex lies in it. -/
noncomputable def sub : Sub listsDiagram where
  set d := nerveSub (A := listsCat.obj d) (fun F ↦ P.Mem F) fun f ↦ P.of_hom f
  map_mem {_ _} a {_} _ hz := P.mem_pull (Lists.labelMap a.1) (a.2.unop 0).toOrderHom hz

/-- A simplex is in the subdiagram when its first vertex is in the class. -/
theorem mem_sub {d : Index} {l : SimplexCategoryᵒᵖ} {z : (listsDiagram.obj d).obj l} :
    P.sub.Mem z ↔ P.Mem (z.obj 0) :=
  Iff.rfl

variable {P}

/-- Larger classes give larger subdiagrams. -/
theorem sub_mono {Q : FamilyClass} (h : P ≤ Q) : P.sub ≤ Q.sub :=
  fun _ _ _ hz ↦ h _ hz

/-- The inclusion of a class in an equal one is local. -/
theorem isLocal_homOfLE_of_le {Q : FamilyClass} (h : P ≤ Q) (h' : Q ≤ P) :
    IsLocal (Sub.homOfLE (sub_mono h)) :=
  have : IsIso (Sub.homOfLE (sub_mono h)) := ⟨Sub.homOfLE (sub_mono h'), rfl, rfl⟩
  isLocal_of_isIso _

end FamilyClass

/-- The categories of families are groupoids. -/
instance isGroupoid_listsCat (d : Index) : IsGroupoid (listsCat.obj d) :=
  inferInstanceAs (IsGroupoid (Family d.1 (d.2.unop 0).len))

section Cell

variable {CP : Index ⥤ Cat.{0, 0}} (η : CP ⟶ listsCat) {V W : FamilyClass}

/-- The map of diagrams of nerves of a cell. -/
noncomputable def cellMap : CP ⋙ nerveFunctor ⟶ listsDiagram :=
  Functor.whiskerRight η nerveFunctor

/-- The part of a cell over a class. -/
noncomputable def old (V : FamilyClass) : Sub (CP ⋙ nerveFunctor) :=
  Sub.preimage (cellMap η) V.sub

variable {η}

/-- A cell which is an equivalence onto the families of a larger class outside a smaller one
exhibits the larger subdiagram as the cobase change of its old part, up to levelwise weak
equivalence. -/
theorem exists_comparison (hVW : V ≤ W)
    (hW : ∀ {d : Index} (x : CP.obj d), W.Mem ((η.app d).toFunctor.obj x))
    (hess : ∀ {d : Index} (F : listsCat.obj d), W.Mem F → ¬ V.Mem F →
      ∃ x : CP.obj d, Nonempty ((η.app d).toFunctor.obj x ⟶ F))
    (hhom : ∀ {d : Index} (x y : CP.obj d), ¬ V.Mem ((η.app d).toFunctor.obj x) →
      ¬ V.Mem ((η.app d).toFunctor.obj y) →
        Function.Bijective (fun f : x ⟶ y ↦ (η.app d).toFunctor.map f)) :
    ∃ (Q : Diagram) (inl : V.sub.toDiagram ⟶ Q) (inr : CP ⋙ nerveFunctor ⟶ Q)
      (comparison : Q ⟶ W.sub.toDiagram),
      IsPushout (Sub.lift ((old η V).ι ≫ cellMap η) V.sub fun z ↦ z.2) (old η V).ι inl inr ∧
      inl ≫ comparison = Sub.homOfLE (FamilyClass.sub_mono hVW) ∧
      inr ≫ comparison = Sub.lift (cellMap η) W.sub (fun _ ↦ hW _) ∧
      ∀ d, Canon.IsWeakEquivalence (comparison.app d) := by
  let a := Sub.lift ((old η V).ι ≫ cellMap η) V.sub fun z ↦ z.2
  let b := (old η V).ι
  let c := Sub.lift (cellMap η) W.sub fun _ ↦ hW _
  let h₁ := Sub.homOfLE (FamilyClass.sub_mono hVW)
  have w : a ≫ h₁ = b ≫ c := rfl
  refine ⟨pushout a b, pushout.inl a b, pushout.inr a b, pushout.desc h₁ c w,
    IsPushout.of_hasPushout a b, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _, fun d ↦ ?_⟩
  have hnew : ∀ {F G : listsCat.obj d}, (F ⟶ G) → W.Mem F ∧ ¬ V.Mem F → W.Mem G ∧ ¬ V.Mem G :=
    fun f hF ↦ ⟨W.of_hom f hF.1, fun h ↦ hF.2 ((V.mem_iff_of_hom f).2 h)⟩
  have hnew' : ∀ {x y : CP.obj d}, (x ⟶ y) → ¬ V.Mem ((η.app d).toFunctor.obj x) →
      ¬ V.Mem ((η.app d).toFunctor.obj y) :=
    fun f hx hy ↦ hx ((V.mem_iff_of_hom ((η.app d).toFunctor.map f)).2 hy)
  let W' := nerveSub (A := listsCat.obj d) (fun F ↦ W.Mem F ∧ ¬ V.Mem F) hnew
  let P' := nerveSub (A := CP.obj d) (fun x ↦ ¬ V.Mem ((η.app d).toFunctor.obj x)) hnew'
  -- the cell and the larger subdiagram split off their new components
  have sqP : IsPushout (SSet.Subcomplex.homOfLE (show ⊥ ≤ P' from bot_le))
      (SSet.Subcomplex.homOfLE (show ⊥ ≤ (old η V).set d from bot_le)) P'.ι
      ((old η V).ι.app d) := by
    have hinf : P' ⊓ (old η V).set d = ⊥ := le_bot_iff.1 fun l z hz ↦ hz.1 hz.2
    have hsup : P' ⊔ (old η V).set d = ⊤ :=
      top_le_iff.1 fun l z _ ↦ (em (V.Mem ((η.app d).toFunctor.obj (z.obj 0)))).symm
    exact (isPushout_of_disjoint hinf hsup).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (SSet.Subcomplex.topIso _) rfl rfl rfl rfl
  have sqQ := sqP.paste_vert
    ((IsPushout.of_hasPushout a b).map ((evaluation _ _).obj d)).flip
  have sqW : IsPushout (SSet.Subcomplex.homOfLE (show ⊥ ≤ W' from bot_le))
      (SSet.Subcomplex.homOfLE (show ⊥ ≤ V.sub.set d from bot_le))
      (SSet.Subcomplex.homOfLE (show W' ≤ W.sub.set d from fun l z hz ↦ hz.1))
      (h₁.app d) := by
    refine isPushout_of_disjoint
      (show W' ⊓ V.sub.set d = ⊥ from le_bot_iff.1 fun l z hz ↦ hz.1.2 hz.2) (le_antisymm
      (sup_le (show W' ≤ W.sub.set d from fun l z hz ↦ hz.1)
        (show V.sub.set d ≤ W.sub.set d from fun l z hz ↦ hVW _ hz)) fun l z hz ↦ ?_)
    by_cases h : V.Mem (z.obj 0)
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  let r : (P' : SSet.{0}) ⟶ (W' : SSet.{0}) :=
    restrictNerve (hp := hnew') (hq := hnew) (F := (η.app d).toFunctor) fun x hx ↦ ⟨hW x, hx⟩
  have hr : Canon.IsWeakEquivalence r := isWeakEquivalence_restrict _
    (fun F hF ↦ (hess F hF.1 hF.2).imp fun x ↦ fun ⟨f⟩ ↦
      ⟨fun h ↦ hF.2 ((V.mem_iff_of_hom f).1 h), ⟨f⟩⟩) fun x y hx hy ↦ hhom x y hx hy
  let z : ((⊥ : (nerve (CP.obj d)).Subcomplex) : SSet.{0}) ⟶
      ((⊥ : (nerve (listsCat.obj d)).Subcomplex) : SSet.{0}) :=
    { app := fun _ ↦ ↾fun x ↦ False.elim x.2
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ False.elim x.2 }
  have : IsIso z := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x ↦ False.elim x.2, fun x ↦ False.elim x.2⟩
  refine Canon.IsWeakEquivalence.of_isPushout_map sqQ sqW (a := z) (b := r) (c := 𝟙 _) ?_ ?_ ?_ ?_
    (.of_isIso z) hr (.of_isIso (𝟙 _))
  · ext l x
    exact False.elim x.2
  · ext l x
    exact False.elim x.2
  · refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun t ↦ P'.ι ≫ t)
      (congrArg (fun t ↦ NatTrans.app t d) (pushout.inr_desc h₁ c w))
  · exact (congrArg (fun t ↦ NatTrans.app t d) (pushout.inl_desc h₁ c w)).trans
      (Category.id_comp _).symm

/-- A cell whose old part is local in it attaches by a local inclusion. -/
theorem isLocal_homOfLE_of_cell (hVW : V ≤ W)
    (hW : ∀ {d : Index} (x : CP.obj d), W.Mem ((η.app d).toFunctor.obj x))
    (hess : ∀ {d : Index} (F : listsCat.obj d), W.Mem F → ¬ V.Mem F →
      ∃ x : CP.obj d, Nonempty ((η.app d).toFunctor.obj x ⟶ F))
    (hhom : ∀ {d : Index} (x y : CP.obj d), ¬ V.Mem ((η.app d).toFunctor.obj x) →
      ¬ V.Mem ((η.app d).toFunctor.obj y) →
        Function.Bijective (fun f : x ⟶ y ↦ (η.app d).toFunctor.map f))
    (h : IsLocal (old η V).ι) : IsLocal (Sub.homOfLE (FamilyClass.sub_mono hVW)) := by
  obtain ⟨Q, inl, inr, c, sq, e, -, hc⟩ := exists_comparison hVW hW hess hhom
  rw [← e]
  exact (h.of_isPushout sq).comp
    (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hc d))

end Cell

end CobordismLow.DimensionOne.Cells
