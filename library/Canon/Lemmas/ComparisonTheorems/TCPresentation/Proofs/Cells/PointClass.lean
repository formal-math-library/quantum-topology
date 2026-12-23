import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Anchor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.StringClass

/-!
# Strings with given vertices

A class of points in a diagram of categories of strings gives the class of the strings all of whose
vertices are in it.  Cell data whose points are in the class are cell data in the subdiagram of
these strings.

## Main definitions

* `ComparisonTheorems.TCPresentation.PointClass`, `PointClass.strings`: classes of points and of strings
  between them.
* `ComparisonTheorems.TCPresentation.PointClass.cellData`: cell data in the subdiagram.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.TensorMoritaDiagram

namespace ComparisonTheorems.TCPresentation

attribute [local instance] BimoduleCategory.regular

/-- A class of points in a diagram of categories of strings, preserved by restriction in the other
directions. -/
structure PointClass (P : TensorMoritaDiagram.{w}) where
  /-- The points in the class. -/
  mem : ∀ {γ a}, P.obj (γ, a, op ⦋0⦌) → Prop
  /-- Their restrictions are in the class. -/
  map_mem : ∀ {γ γ' a a'} (f : γ ⟶ γ') (g : a ⟶ a') {x : P.obj (γ, a, op ⦋0⦌)}, mem x →
    mem ((P.map (X := (γ, a, op ⦋0⦌)) (Y := (γ', a', op ⦋0⦌)) (f, g, 𝟙 _)).toFunctor.obj x)

namespace PointClass

variable {P : TensorMoritaDiagram.{w}} (N : PointClass P)

/-- A vertex of a string. -/
abbrev vertex {γ : SegalGamma} {a b : SimplexCategoryᵒᵖ} (i : b ⟶ op ⦋0⦌) (x : P.obj (γ, a, b)) :
    P.obj (γ, a, op ⦋0⦌) :=
  (P.map (X := (γ, a, b)) (Y := (γ, a, op ⦋0⦌)) (𝟙 γ, 𝟙 a, i)).toFunctor.obj x

omit N in
/-- Restricting a string twice is restricting it along the composite. -/
theorem map_map_obj {X Y Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : P.obj X) : (P.map g).toFunctor.obj ((P.map f).toFunctor.obj x) =
      (P.map (f ≫ g)).toFunctor.obj x :=
  (Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_comp f g)) x).symm

/-- The strings all of whose vertices are in a class of points. -/
def strings : StringClass P where
  mem {X} x := ∀ i : X.2.2 ⟶ op ⦋0⦌, N.mem (vertex i x)
  map_mem {X Y} f {x} hx i := by
    have h := N.map_mem f.1 f.2.1 (hx (f.2.2 ≫ i))
    rw [vertex, map_map_obj] at h ⊢
    convert h using 4
    all_goals exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

variable {N}

/-- A point in the class is a string in it. -/
theorem mem_strings_of_mem {m a : ℕ} {x : P.cat m a 0} (h : N.mem x) : N.strings.mem x := by
  intro i
  obtain rfl : i = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact (congrArg N.mem (Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (P.map_id (SegalGamma.mk m, op ⦋a⦌, op ⦋0⦌))) x)).mpr h

/-- A string is in the class when two restrictions that cover its vertices are. -/
theorem mem_strings_of_cover {m a b b₁ b₂ : ℕ} (g₁ : (⦋b₁⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (g₂ : (⦋b₂⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (hg : ∀ p, (∃ r, g₁.toOrderHom r = p) ∨ ∃ r, g₂.toOrderHom r = p) {x : P.cat m a b}
    (h₁ : N.strings.mem ((P.restrB m a g₁).obj x)) (h₂ : N.strings.mem ((P.restrB m a g₂).obj x)) :
    N.strings.mem x := fun i => by
  have key : ∀ {b' : ℕ} (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
      (_ : N.strings.mem ((P.restrB m a g).obj x)) (r : Fin (b' + 1)),
      g.toOrderHom r = i.unop.toOrderHom 0 → N.mem (vertex i x) := fun {b'} g h r hr => by
    have hi : i = g.op ≫ (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r).op := by
      refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun q => ?_)))
      obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hr.symm
    have := h (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r).op
    rw [vertex, map_map_obj] at this
    rw [hi, vertex]
    convert this using 4
    exact Prod.ext (by simp) (Prod.ext (by simp) rfl)
  rcases hg (i.unop.toOrderHom 0) with ⟨r, hr⟩ | ⟨r, hr⟩
  exacts [key g₁ h₁ r hr, key g₂ h₂ r hr]

/-- An edge is in the class when its two ends are. -/
theorem mem_strings_of_ends {m a : ℕ} {x : P.cat m a 1}
    (h₁ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 1)).obj x))
    (h₀ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 0)).obj x)) : N.strings.mem x :=
  mem_strings_of_cover _ _ GammaSpace.cover_edge h₁ h₀

/-- A triangle is in the class when its two outer faces are. -/
theorem mem_strings_of_triangle {m a : ℕ} {x : P.cat m a 2}
    (h₂ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 2)).obj x))
    (h₀ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 0)).obj x)) : N.strings.mem x :=
  mem_strings_of_cover _ _ GammaSpace.cover_triangle h₂ h₀

/-- A tetrahedron is in the class when its two outer faces are. -/
theorem mem_strings_of_tetrahedron {m a : ℕ} {x : P.cat m a 3}
    (h₃ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 3)).obj x))
    (h₀ : N.strings.mem ((P.restrB m a (SimplexCategory.δ 0)).obj x)) : N.strings.mem x :=
  mem_strings_of_cover _ _ (fun p => by
    fin_cases p
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩, Or.inr ⟨2, rfl⟩]) h₃ h₀

section CellData

variable {k : Type w} [Field k] (d : TensorMoritaCellData k P)

/-- The points of cell data are in a class of points. -/
structure HasCells (N : PointClass P) : Prop where
  /-- The objects of finite tensor categories are in the class. -/
  obj : ∀ C, N.mem (d.obj C)
  /-- The edges of finite bimodule categories are in the class. -/
  bimodule : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier), N.mem (d.bimodule M)
  /-- The triangles of relative tensor products are in the class. -/
  bimoduleComp : ∀ {C D E : FiniteTensorCat.{w, w, w + 1} k}
      {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
      {N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
      {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
      (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N'.carrier R.carrier)
      (hB : B.toBalancedFunctor.IsRelativeTensor), N.mem (d.bimoduleComp B hB)
  /-- The pairs of products of finite tensor categories are in the class. -/
  objProd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
    (e : FiniteTensorCat.ExternalProduct C C' Q), N.mem (d.objProd e)
  /-- The pairs of products of bimodule categories are in the class. -/
  bimoduleProd : ∀ {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R), N.mem (d.bimoduleProd e)

variable {d}

namespace HasCells

variable (h : HasCells d N)

include h

/-- The string of a bimodule functor is in the class. -/
theorem functor {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier) :
    N.strings.mem ((d.functor M M').obj F) :=
  mem_strings_of_ends (by rw [d.functor_source]; exact mem_strings_of_mem (h.bimodule M))
    (by rw [d.functor_target]; exact mem_strings_of_mem (h.bimodule M'))

/-- The triangle of composition of two bimodule functors is in the class. -/
theorem comp {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M M' R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier)
    (G : BimoduleFunctor k C.carrier D.carrier M'.carrier R.carrier) :
    N.strings.mem (d.comp F G) :=
  mem_strings_of_triangle (by rw [(d.comp_faces F G).1]; exact h.functor F)
    (by rw [(d.comp_faces F G).2.1]; exact h.functor G)

/-- The square of a horizontal composite is in the class. -/
theorem horizontal {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {L L' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {R R' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier L.carrier R.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier L'.carrier R'.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier L.carrier L'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
    (t : BimoduleFunctor.HorizontalComposite B B' F G H) : N.strings.mem (d.horizontal t) :=
  mem_strings_of_ends
    (by rw [(d.horizontal_faces t).1]; exact mem_strings_of_mem (h.bimoduleComp _ _))
    (by rw [(d.horizontal_faces t).2.1]; exact mem_strings_of_mem (h.bimoduleComp _ _))

/-- The pair of a product of bimodule functors is in the class. -/
theorem functorProd {C C' Q D D' Q' : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M L : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' L' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k Q.carrier Q'.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD L L' S}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier L.carrier}
    {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier L'.carrier}
    {H : BimoduleFunctor k Q.carrier Q'.carrier R.carrier S.carrier}
    (t : BimoduleFunctor.ExternalProduct eM eN F F' H) : N.strings.mem (d.functorProd t) :=
  mem_strings_of_ends
    (by rw [(d.functorProd_faces t).2.2.2.1]; exact mem_strings_of_mem (h.bimoduleProd _))
    (by rw [(d.functorProd_faces t).2.2.2.2.1]; exact mem_strings_of_mem (h.bimoduleProd _))

end HasCells

/-- Cell data whose points are in a class of points are cell data in the diagram of the strings
between them. -/
def cellData (h : HasCells d N) (hN : N.strings.IsNormalForm) :
    TensorMoritaCellData k N.strings.diagram where
  obj C := ⟨d.obj C, mem_strings_of_mem (h.obj C)⟩
  bimodule M := ⟨d.bimodule M, mem_strings_of_mem (h.bimodule M)⟩
  bimodule_source M := Subtype.ext (d.bimodule_source M)
  bimodule_target M := Subtype.ext (d.bimodule_target M)
  functor M M' :=
    { obj F := ⟨(d.functor M M').obj F, h.functor F⟩
      map η := (d.functor M M').map η
      map_id F := (d.functor M M').map_id F
      map_comp η θ := (d.functor M M').map_comp η θ }
  functor_source F := Subtype.ext (d.functor_source F)
  functor_target F := Subtype.ext (d.functor_target F)
  functor_left F := Subtype.ext (d.functor_left F)
  functor_right F := Subtype.ext (d.functor_right F)
  functor_fixesEnds η := d.functor_fixesEnds η
  exists_obj x := by
    obtain ⟨C, f, h₁, h₀⟩ := d.exists_obj x.1
    exact ⟨C, ⟨f, mem_strings_of_ends (by rw [h₁]; exact x.2)
      (by rw [h₀]; exact mem_strings_of_mem (h.obj C))⟩, Subtype.ext h₁, Subtype.ext h₀⟩
  exists_bimodule x hx₁ hx₀ := by
    obtain ⟨M, f, hf, h₁, h₀, hl, hr⟩ :=
      d.exists_bimodule x.1 (congrArg Subtype.val hx₁) (congrArg Subtype.val hx₀)
    exact ⟨M, ⟨f, mem_strings_of_ends (by rw [h₁]; exact x.2)
      (by rw [h₀]; exact mem_strings_of_mem (h.bimodule M))⟩,
      (StringClass.isInvertibleString_iff hN _).2 hf, Subtype.ext h₁, Subtype.ext h₀,
      Subtype.ext hl, Subtype.ext hr⟩
  exists_functor x h₁ h₀ hl hr := by
    obtain ⟨F, e, he⟩ := d.exists_functor x.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₀)
      (congrArg Subtype.val hl) (congrArg Subtype.val hr)
    exact ⟨F, StringClass.isoMk e, he⟩
  map_bijective F G := d.map_bijective F G
  isInvertibleString_iff F :=
    (StringClass.isInvertibleString_iff hN _).trans (d.isInvertibleString_iff F)
  exists_iso_identity M := by
    obtain ⟨e, he⟩ := d.exists_iso_identity M
    exact ⟨StringClass.isoMk e, he⟩
  exists_regular C := by
    obtain ⟨f, hf, h₁, h₀, hl, hr⟩ := d.exists_regular C
    exact ⟨⟨f, mem_strings_of_ends
        (by rw [h₁]; exact N.strings.map_mem _ (mem_strings_of_mem (h.obj C)))
        (by rw [h₀]; exact mem_strings_of_mem (h.bimodule _))⟩,
      (StringClass.isInvertibleString_iff hN _).2 hf, Subtype.ext h₁, Subtype.ext h₀,
      Subtype.ext hl, Subtype.ext hr⟩
  comp F G := ⟨d.comp F G, h.comp F G⟩
  comp_faces F G := by
    obtain ⟨h₂, h₀, h₁, hl, hr⟩ := d.comp_faces F G
    exact ⟨Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁, Subtype.ext hl, Subtype.ext hr⟩
  comp_assoc F G H := by
    obtain ⟨τ, h₃, h₀, h₂, h₁, hl, hr⟩ := d.comp_assoc F G H
    exact ⟨⟨τ, mem_strings_of_tetrahedron (by rw [h₃]; exact h.comp F G)
        (by rw [h₀]; exact h.comp G H)⟩, Subtype.ext h₃, Subtype.ext h₀, Subtype.ext h₂,
      Subtype.ext h₁, Subtype.ext hl, Subtype.ext hr⟩
  exists_whisker η θ ζ hζ := d.exists_whisker η θ ζ hζ
  bimoduleComp B hB := ⟨d.bimoduleComp B hB, mem_strings_of_mem (h.bimoduleComp B hB)⟩
  bimoduleComp_faces B hB := by
    obtain ⟨h₂, h₀, h₁⟩ := d.bimoduleComp_faces B hB
    exact ⟨Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩
  horizontal t := ⟨d.horizontal t, h.horizontal t⟩
  horizontal_faces t := by
    obtain ⟨h₁, h₀, e₂, e₀, e₁⟩ := d.horizontal_faces t
    exact ⟨Subtype.ext h₁, Subtype.ext h₀, Subtype.ext e₂, Subtype.ext e₀, Subtype.ext e₁⟩
  exists_horizontal_hom t t₁ η θ ζ ht := d.exists_horizontal_hom t t₁ η θ ζ ht
  exists_unit u := by
    obtain ⟨f, h₁, h₀⟩ := d.exists_unit u.1
    exact ⟨⟨f, mem_strings_of_ends (by rw [h₁]; exact N.strings.map_mem _ u.2)
      (by rw [h₀]; exact mem_strings_of_mem (h.obj _))⟩, Subtype.ext h₁, Subtype.ext h₀⟩
  objProd e := ⟨d.objProd e, mem_strings_of_mem (h.objProd e)⟩
  objProd_faces e := by
    obtain ⟨h₁, h₂, h₃⟩ := d.objProd_faces e
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
  bimoduleProd e := ⟨d.bimoduleProd e, mem_strings_of_mem (h.bimoduleProd e)⟩
  bimoduleProd_faces e := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := d.bimoduleProd_faces e
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅⟩
  functorProd t := ⟨d.functorProd t, h.functorProd t⟩
  functorProd_faces t := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := d.functorProd_faces t
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
      Subtype.ext h₆, Subtype.ext h₇⟩
  exists_prod_hom t t' η η' ζ hζ := d.exists_prod_hom t t' η η' ζ hζ

end CellData

end PointClass

end ComparisonTheorems.TCPresentation

end
