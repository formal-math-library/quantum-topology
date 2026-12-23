import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellData

/-!
# Classes of strings

A class of strings that restriction preserves gives a full subdiagram of a diagram of categories of
strings.  If every string is isomorphic to one in the class and isomorphic points in the class are
equal, the subdiagram is again one of strings, and cell data whose cells lie in the class are cell
data in the subdiagram.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StringClass`, `StringClass.diagram`: classes of strings and their
  subdiagrams.
* `ComparisonTheorems.TCPresentation.StringClass.isStringDiagram`: the subdiagram is one of strings.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Canon

namespace ComparisonTheorems.TCPresentation

/-- A class of strings in a diagram of categories of strings that restriction preserves. -/
structure StringClass (P : TensorMoritaDiagram.{w}) where
  /-- The strings in the class. -/
  mem : ∀ {X}, P.obj X → Prop
  /-- Their restrictions are in the class. -/
  map_mem : ∀ {X Y} (f : X ⟶ Y) {x : P.obj X}, mem x → mem ((P.map f).toFunctor.obj x)

namespace StringClass

variable {P : TensorMoritaDiagram.{w}} (N : StringClass P)

/-- The strings in a class, with all morphisms between them. -/
def Str (X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) : Type w :=
  { x : P.obj X // N.mem x }

instance (X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) : Category.{w} (N.Str X) where
  Hom x y := x.1 ⟶ y.1
  id x := 𝟙 x.1
  comp u v := u ≫ v

variable {N} in
/-- Isomorphic strings in the class are isomorphic in the subdiagram. -/
def isoMk {X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {x y : N.Str X}
    (e : x.1 ≅ y.1) : x ≅ y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The inclusion of the strings in the class. -/
def incl (X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) : N.Str X ⥤ P.obj X where
  obj x := x.1
  map u := u

/-- Restriction of the strings in the class. -/
def restrict {X Y : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    N.Str X ⥤ N.Str Y where
  obj x := ⟨(P.map f).toFunctor.obj x.1, N.map_mem f x.2⟩
  map u := (P.map f).toFunctor.map u
  map_id x := (P.map f).toFunctor.map_id x.1
  map_comp u v := (P.map f).toFunctor.map_comp u v

variable {N} in
/-- Functors to the strings in the class are equal when they are so as functors to all strings. -/
theorem functor_ext {A : Type w} [Category.{w} A]
    {X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {F G : A ⥤ N.Str X}
    (h : F ⋙ N.incl X = G ⋙ N.incl X) : F = G := by
  refine CategoryTheory.Functor.hext (fun x ↦ Subtype.ext (Functor.congr_obj h x)) fun x y u ↦ ?_
  exact congr_arg_heq (fun K : A ⥤ P.obj X ↦ K.map u) h

/-- The diagram of the strings in a class. -/
def diagram : TensorMoritaDiagram.{w} where
  obj X := Cat.of (N.Str X)
  map f := (N.restrict f).toCatHom
  map_id X := by
    refine Cat.Hom.ext (functor_ext ?_)
    have h := congrArg Cat.Hom.toFunctor (P.map_id X)
    exact congrArg (fun K : P.obj X ⥤ P.obj X ↦ N.incl X ⋙ K) h
  map_comp {X Y Z} f g := by
    refine Cat.Hom.ext (functor_ext ?_)
    have h := congrArg Cat.Hom.toFunctor (P.map_comp f g)
    exact congrArg (fun K : P.obj X ⥤ P.obj Z ↦ N.incl X ⋙ K) h

/-- Every string is isomorphic to one in the class, and isomorphic points in it are equal. -/
structure IsNormalForm : Prop where
  /-- Every string is isomorphic to one in the class. -/
  exists_iso : ∀ {X} (x : P.obj X), ∃ y : P.obj X, N.mem y ∧ Nonempty (x ≅ y)
  /-- Isomorphic points in the class are equal. -/
  eq_of_iso : ∀ {γ a} {x y : P.obj (γ, a, op ⦋0⦌)}, N.mem x → N.mem y → Nonempty (x ≅ y) → x = y

variable {N}

/-- An isomorphism in the subdiagram is one of strings. -/
def ofIso {X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {x y : N.Str X} (e : x ≅ y) :
    x.1 ≅ y.1 where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- A morphism in the subdiagram that is an isomorphism of strings is an isomorphism. -/
theorem isIso_of_isIso {X : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {x y : N.Str X}
    (u : x ⟶ y) (h : @IsIso (P.obj X) _ x.1 y.1 u) : IsIso u :=
  (isoMk (@asIso (P.obj X) _ x.1 y.1 u h)).isIso_hom

/-- An edge in the class is invertible in the subdiagram exactly when it is so in the diagram. -/
theorem isInvertibleString_iff (hN : N.IsNormalForm) {γ : SegalGamma} {a : SimplexCategoryᵒᵖ}
    (f : (N.diagram.column γ a).obj (op ⦋1⦌)) :
    IsInvertibleString (N.diagram.column γ a) f ↔
      IsInvertibleString (P.column γ a) (Subtype.val (p := N.mem) f) := by
  constructor
  · rintro ⟨⟨s, z, ⟨e₁⟩, ⟨e₂⟩⟩, t, z', ⟨e₃⟩, ⟨e₄⟩⟩
    exact ⟨⟨s.1, z.1, ⟨ofIso e₁⟩, ⟨ofIso e₂⟩⟩, t.1, z'.1, ⟨ofIso e₃⟩, ⟨ofIso e₄⟩⟩
  · rintro ⟨⟨s, z, ⟨e₁⟩, ⟨e₂⟩⟩, t, z', ⟨e₃⟩, ⟨e₄⟩⟩
    obtain ⟨s', hs, ⟨u⟩⟩ := hN.exists_iso s
    obtain ⟨y, hy, ⟨v⟩⟩ := hN.exists_iso z
    obtain ⟨t', ht, ⟨u'⟩⟩ := hN.exists_iso t
    obtain ⟨y', hy', ⟨v'⟩⟩ := hN.exists_iso z'
    exact ⟨⟨⟨s', hs⟩, ⟨y, hy⟩, ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u.symm ≪≫ e₁)⟩,
        ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u.symm ≪≫ e₂ ≪≫
          (restrictFunctor (P.column γ a) _).mapIso v)⟩⟩,
      ⟨t', ht⟩, ⟨y', hy'⟩, ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u'.symm ≪≫ e₃)⟩,
      ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u'.symm ≪≫ e₄ ≪≫
        (restrictFunctor (P.column γ a) _).mapIso v')⟩⟩

/-- The columns of the subdiagram are simplicial categories of strings. -/
theorem isStringColumn (hN : N.IsNormalForm) {γ : SegalGamma} {a : SimplexCategoryᵒᵖ}
    (h : IsStringColumn (P.column γ a)) : IsStringColumn (N.diagram.column γ a) where
  isThin x y := h.isThin x.1 y.1
  isGroupoid := ⟨fun {x y} u => isIso_of_isIso u (h.isGroupoid.all_isIso (X := x.1) (Y := y.1) u)⟩
  exists_lift i x y e := ⟨x, ⟨Iso.refl x⟩,
    Subtype.ext (hN.eq_of_iso (N.map_mem _ x.2) y.2 ⟨ofIso e⟩)⟩
  hom_ext {n x y} u v h₁ h₂ := h.hom_ext (x := x.1) (y := y.1) u v h₁ h₂
  exists_hom {n x y} u v := h.exists_hom (x := x.1) (y := y.1) u v
  exists_obj {n} x y e := by
    obtain ⟨z, ⟨e₁⟩, ⟨e₂⟩⟩ := h.exists_obj x.1 y.1 (congrArg Subtype.val e)
    obtain ⟨z', hz, ⟨u⟩⟩ := hN.exists_iso z
    exact ⟨⟨z', hz⟩, ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u.symm ≪≫ e₁)⟩,
      ⟨isoMk ((restrictFunctor (P.column γ a) _).mapIso u.symm ≪≫ e₂)⟩⟩

/-- The subdiagram is a diagram of strings. -/
theorem isStringDiagram (hN : N.IsNormalForm) (h : P.IsStringDiagram) :
    N.diagram.IsStringDiagram where
  isStringColumn γ a := isStringColumn hN (h.isStringColumn γ a)
  isInvertibleString γ f := (isInvertibleString_iff hN f).2 (h.isInvertibleString γ f.1)
  isGroupoid γ b := ⟨fun {x y} u =>
    isIso_of_isIso u ((h.isGroupoid γ b).all_isIso (X := x.1) (Y := y.1) u)⟩

end StringClass

end ComparisonTheorems.TCPresentation

end
