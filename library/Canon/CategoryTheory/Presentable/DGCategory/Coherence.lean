import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Mac Lane's rules for an action up to homotopy

A product `t : C ⊗ C ⟶ C` and an action map `a : C ⊗ M ⟶ M` of simplicial sets, with associativity
and unit homotopies, obey Mac Lane's pentagon and triangle rules when these hold in the homotopy
category of `M`, for all vertices of `C` and `M` (`AdditionalLemmas.IsCoherent`). The product acting on
`C` itself is the case of a monoidal structure.

Constant homotopies obey the rules (`AdditionalLemmas.isCoherent_of_const`), and so does the opposite
product with the inverse associativity homotopy (`AdditionalLemmas.isCoherent_reverse`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet SSet.Truncated.HomotopyCategory

namespace AdditionalLemmas

variable {C M X Y : SSet.{u}}

/-- The morphism of the homotopy category of `Y` given by an edge of `Y`. -/
def edgeClass {x y : Y _⦋0⦌} (e : Edge x y) :
    mk (V := (truncation 2).obj Y) x ⟶ mk (V := (truncation 2).obj Y) y :=
  homMk e.toTruncated

/-- The morphism of the homotopy category of `Y` given by the edge `t (e, f)`, for edges `e` of `C`
and `f` of `M`. -/
def mapClass (t : C ⊗ M ⟶ Y) {x x' : C _⦋0⦌} {m m' : M _⦋0⦌} (e : Edge x x') (f : Edge m m') :
    mk (V := (truncation 2).obj Y) (t.app (op ⦋0⦌) (x, m)) ⟶
      mk (V := (truncation 2).obj Y) (t.app (op ⦋0⦌) (x', m')) :=
  homMk ((e.toTruncated.tensor f.toTruncated).map ((truncation 2).map t))

/-- **Mac Lane's rules** for an action `a` of `C` on `M`, where `C` has the product `t` and the
unit `u`: the pentagon, which compares the two ways from `((w x) y) m` to `w (x (y m))`, and the
triangle, which compares the two ways from `(x u) m` to `x m`. Here `α` and `β` are the
associativity homotopies of the product and of the action, and `r` and `l` are the homotopies which
remove the unit from `x u` and from `u m`. The rules are equations in the homotopy category of
`M`. -/
class IsCoherent {t : C ⊗ C ⟶ C} {u : C _⦋0⦌}
    (α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t))
    (r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)) {a : C ⊗ M ⟶ M}
    (β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a))
    (l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M)) : Prop where
  pentagon (w x y : C _⦋0⦌) (m : M _⦋0⦌) :
    mapClass a (α.component (w, x, y)) (.id m) ≫
        edgeClass (β.component (w, t.app (op ⦋0⦌) (x, y), m)) ≫
          mapClass a (.id w) (β.component (x, y, m)) =
      edgeClass (β.component (t.app (op ⦋0⦌) (w, x), y, m)) ≫
        edgeClass (β.component (w, x, a.app (op ⦋0⦌) (y, m)))
  triangle (x : C _⦋0⦌) (m : M _⦋0⦌) :
    edgeClass (β.component (x, (const u : M ⟶ C).app (op ⦋0⦌) m, m)) ≫
        mapClass a (.id x) (l.component m) = mapClass a (r.component x) (.id m)

section Components

/-- The component at `x` of the restriction along `s` of a homotopy is its component at `s x`. -/
theorem edge_component_of_eq {W : SSet.{u}} {s : W ⟶ X} {f g : W ⟶ Y} {a b : X ⟶ Y}
    {H : Homotopy f g} {K : Homotopy a b} (h : H.h = s ▷ Δ[1] ≫ K.h) (x : W _⦋0⦌) :
    (H.component x).edge = (K.component (s.app _ x)).edge := by
  change (yonedaEquiv.symm x ▷ Δ[1] ≫ H.h).app _ (prodStdSimplex.nonDegenerateEquiv₁ 0).1 =
    (yonedaEquiv.symm (s.app _ x) ▷ Δ[1] ≫ K.h).app _ (prodStdSimplex.nonDegenerateEquiv₁ 0).1
  rw [h, ← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]

/-- The components of a homotopy depend only on its map `X ⊗ Δ[1] ⟶ Y`. -/
theorem edge_component_congr {f g a b : X ⟶ Y} {H : Homotopy f g} {K : Homotopy a b}
    (h : H.h = K.h) (x : X _⦋0⦌) : (H.component x).edge = (K.component x).edge := by
  change (yonedaEquiv.symm x ▷ Δ[1] ≫ H.h).app _ _ = (yonedaEquiv.symm x ▷ Δ[1] ≫ K.h).app _ _
  rw [h]

/-- The map of a homotopy that is given by a map. -/
theorem homotopy_mk_h {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ h₁ rel) :
    (RelativeMorphism.Homotopy.mk (f := RelativeMorphism.botEquiv.symm f)
      (g := RelativeMorphism.botEquiv.symm g) h h₀ h₁ rel).h = h := rfl

end Components

section Constant

/-- A composite of three identities is a composite of two. -/
theorem comp_comp_eq_comp_of_eqToHom {D : Type*} [Category* D] {X₁ X₂ X₃ X₄ X₅ : D}
    {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄} {g₁ : X₁ ⟶ X₅} {g₂ : X₅ ⟶ X₄}
    (h₁ : ∃ p, f₁ = eqToHom p) (h₂ : ∃ p, f₂ = eqToHom p) (h₃ : ∃ p, f₃ = eqToHom p)
    (h₄ : ∃ p, g₁ = eqToHom p) (h₅ : ∃ p, g₂ = eqToHom p) : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ := by
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := h₃
  obtain ⟨rfl, rfl⟩ := h₄
  obtain ⟨_, rfl⟩ := h₅
  simp

/-- A composite of two identities is an identity. -/
theorem comp_eq_of_eqToHom {D : Type*} [Category* D] {X₁ X₂ X₃ : D} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {g : X₁ ⟶ X₃} (h₁ : ∃ p, f₁ = eqToHom p) (h₂ : ∃ p, f₂ = eqToHom p)
    (h₃ : ∃ p, g = eqToHom p) : f₁ ≫ f₂ = g := by
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  obtain ⟨_, rfl⟩ := h₃
  simp

/-- A degenerate edge gives an identity of the homotopy category. -/
theorem edgeClass_eq_eqToHom {x y : Y _⦋0⦌} (e : Edge x y) (h : e.edge = Y.σ 0 x) :
    ∃ p, edgeClass e = eqToHom p := by
  obtain rfl : x = y := by
    rw [← e.tgt_eq, h]
    exact (Edge.id x).tgt_eq.symm
  obtain rfl : e = .id x := Edge.ext h
  exact ⟨rfl, homMk_id _⟩

/-- If the edges `e` and `f` are degenerate, then `t (e, f)` gives an identity of the homotopy
category. -/
theorem mapClass_eq_eqToHom (t : C ⊗ M ⟶ Y) {x x' : C _⦋0⦌} {m m' : M _⦋0⦌} (e : Edge x x')
    (f : Edge m m') (he : e.edge = C.σ 0 x) (hf : f.edge = M.σ 0 m) :
    ∃ p, mapClass t e f = eqToHom p := by
  obtain rfl : x = x' := by
    rw [← e.tgt_eq, he]
    exact (Edge.id x).tgt_eq.symm
  obtain rfl : m = m' := by
    rw [← f.tgt_eq, hf]
    exact (Edge.id m).tgt_eq.symm
  obtain rfl : e = .id x := Edge.ext he
  obtain rfl : f = .id m := Edge.ext hf
  exact ⟨rfl, (congrArg homMk (Truncated.Edge.map_id _ _)).trans (homMk_id _)⟩

/-- The components of a constant homotopy are degenerate. -/
theorem edge_component_of_const {f g : X ⟶ Y} (H : Homotopy f g) (h : H.h = fst X Δ[1] ≫ f)
    (x : X _⦋0⦌) : (H.component x).edge = Y.σ 0 (f.app _ x) := by
  simp only [Homotopy.component, Homotopy.toSimplicialObjectHomotopy, h, whiskerRight_fst_assoc,
    yonedaEquiv_symm_comp, NatTrans.comp_app, Monoidal.tensorObj_obj, Functor.Monoidal.fst_app,
    Fin.isValue, Nat.reduceAdd, yonedaEquiv_symm_zero, const_app, TypeCat.ofHom_apply,
    Edge.mk_edge]
  rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

variable {t : C ⊗ C ⟶ C} {u : C _⦋0⦌} {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)} {a : C ⊗ M ⟶ M}
  {β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a)}
  {l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M)}

/-- Constant homotopies obey Mac Lane's rules. -/
theorem isCoherent_of_const (hα : α.h = fst _ _ ≫ (α_ C C C).inv ≫ t ▷ C ≫ t)
    (hr : r.h = fst _ _ ≫ lift (𝟙 C) (const u) ≫ t)
    (hβ : β.h = fst _ _ ≫ (α_ C C M).inv ≫ t ▷ M ≫ a)
    (hl : l.h = fst _ _ ≫ lift (const u) (𝟙 M) ≫ a) : IsCoherent α r β l where
  pentagon w x y m :=
    comp_comp_eq_comp_of_eqToHom
      (mapClass_eq_eqToHom a _ (.id m) (edge_component_of_const α hα (w, x, y)) rfl)
      (edgeClass_eq_eqToHom _ (edge_component_of_const β hβ (w, t.app _ (x, y), m)))
      (mapClass_eq_eqToHom a (.id w) _ rfl (edge_component_of_const β hβ (x, y, m)))
      (edgeClass_eq_eqToHom _ (edge_component_of_const β hβ (t.app _ (w, x), y, m)))
      (edgeClass_eq_eqToHom _ (edge_component_of_const β hβ (w, x, a.app _ (y, m))))
  triangle x m :=
    comp_eq_of_eqToHom
      (edgeClass_eq_eqToHom _
        (edge_component_of_const β hβ (x, (const u : M ⟶ C).app (op ⦋0⦌) m, m)))
      (mapClass_eq_eqToHom a (.id x) _ rfl (edge_component_of_const l hl m))
      (mapClass_eq_eqToHom a _ (.id m) (edge_component_of_const r hr x) rfl)

end Constant

section Reverse

/-- The composite of two edges gives the composite in the homotopy category. -/
theorem edgeClass_comp {x y z : Y _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : Edge.CompStruct e f g) : edgeClass e ≫ edgeClass f = edgeClass g :=
  homMk_comp_homMk h.toTruncated

/-- The functor in two variables that `t` induces on homotopy categories. -/
def hoMap (t : C ⊗ M ⟶ Y) : ((truncation 2).obj C).HomotopyCategory ×
    ((truncation 2).obj M).HomotopyCategory ⥤ ((truncation 2).obj Y).HomotopyCategory :=
  BinaryProduct.inverse ((truncation 2).obj C) ((truncation 2).obj M) ⋙
    Truncated.mapHomotopyCategory ((truncation 2).map t)

set_option backward.isDefEq.respectTransparency.types false in
/-- If `e` and `e'` compose to an identity, so do `t (e, m)` and `t (e', m)`. -/
theorem mapClass_comp_id_left (t : C ⊗ M ⟶ Y) {x x' : C _⦋0⦌} {e : Edge x x'} {e' : Edge x' x}
    (h : edgeClass e ≫ edgeClass e' = 𝟙 _) (m : M _⦋0⦌) :
    mapClass t e (.id m) ≫ mapClass t e' (.id m) = 𝟙 _ :=
  ((hoMap t).map_comp (Prod.mkHom (edgeClass e) (𝟙 (mk (V := (truncation 2).obj M) m)))
    (Prod.mkHom (edgeClass e') (𝟙 (mk (V := (truncation 2).obj M) m)))).symm.trans
      ((congrArg (hoMap t).map (Prod.ext h (Category.comp_id _))).trans ((hoMap t).map_id _))

set_option backward.isDefEq.respectTransparency.types false in
/-- If `e` and `e'` compose to an identity, so do `t (x, e)` and `t (x, e')`. -/
theorem mapClass_comp_id_right (t : C ⊗ M ⟶ Y) (x : C _⦋0⦌) {m m' : M _⦋0⦌} {e : Edge m m'}
    {e' : Edge m' m} (h : edgeClass e ≫ edgeClass e' = 𝟙 _) :
    mapClass t (.id x) e ≫ mapClass t (.id x) e' = 𝟙 _ :=
  ((hoMap t).map_comp (Prod.mkHom (𝟙 (mk (V := (truncation 2).obj C) x)) (edgeClass e))
    (Prod.mkHom (𝟙 (mk (V := (truncation 2).obj C) x)) (edgeClass e'))).symm.trans
      ((congrArg (hoMap t).map (Prod.ext (Category.comp_id _) h)).trans ((hoMap t).map_id _))

/-- A pentagon of isomorphisms may be read backwards. -/
theorem comp_comp_eq_comp {D : Type*} [Category* D] {X₁ X₂ X₃ X₄ X₅ : D} {f₁ : X₁ ⟶ X₂}
    {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄} {g₁ : X₁ ⟶ X₅} {g₂ : X₅ ⟶ X₄} (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂)
    {f₁' : X₂ ⟶ X₁} {f₂' : X₃ ⟶ X₂} {f₃' : X₄ ⟶ X₃} {g₁' : X₅ ⟶ X₁} {g₂' : X₄ ⟶ X₅}
    (h₁ : f₁' ≫ f₁ = 𝟙 _) (h₂ : f₂' ≫ f₂ = 𝟙 _) (h₃ : f₃' ≫ f₃ = 𝟙 _) (h₄ : g₁ ≫ g₁' = 𝟙 _)
    (h₅ : g₂ ≫ g₂' = 𝟙 _) : f₃' ≫ f₂' ≫ f₁' = g₂' ≫ g₁' := by
  have k : (f₃' ≫ f₂' ≫ f₁') ≫ g₁ ≫ g₂ = 𝟙 _ := by
    simp only [← h, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  rw [← Category.comp_id (f₃' ≫ f₂' ≫ f₁'), ← h₄, ← Category.comp_id g₁, Category.assoc, ← h₅,
    ← Category.id_comp (g₂' ≫ g₁'), ← k]
  simp only [Category.assoc]

/-- A morphism cancels against an inverse. -/
theorem comp_comp_eq {D : Type*} [Category* D] {X₁ X₂ X₃ : D} {g : X₁ ⟶ X₂} {f : X₂ ⟶ X₁}
    (h : g ≫ f = 𝟙 _) (k : X₁ ⟶ X₃) : g ≫ f ≫ k = k := by
  rw [← Category.assoc, h, Category.id_comp]

/-- A morphism with an inverse on each side has the left inverse as a right inverse. -/
theorem comp_eq_id {D : Type*} [Category* D] {X₁ X₂ : D} {f g : X₁ ⟶ X₂} {k : X₂ ⟶ X₁}
    (h : f ≫ k = 𝟙 _) (h' : k ≫ g = 𝟙 _) : k ≫ f = 𝟙 _ := by
  obtain rfl : g = f := by rw [← Category.comp_id f, ← h', ← Category.assoc, h, Category.id_comp]
  exact h'

variable {t : C ⊗ C ⟶ C} {u : C _⦋0⦌} {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)} {l : Homotopy (lift (const u) (𝟙 C) ≫ t) (𝟙 C)}

/-- If a product obeys Mac Lane's rules, so does the opposite product, with the inverse of the
associativity homotopy and with the two unit homotopies exchanged. -/
theorem isCoherent_reverse (h : IsCoherent α r α l)
    {γ : Homotopy (C ◁ t ≫ t) ((α_ C C C).inv ≫ t ▷ C ≫ t)}
    (h₁ : ∀ x, edgeClass (α.component x) ≫ edgeClass (γ.component x) = 𝟙 _)
    (h₂ : ∀ x, edgeClass (γ.component x) ≫ edgeClass (α.component x) = 𝟙 _)
    {α' : Homotopy ((α_ C C C).inv ≫ (lift (snd C C) (fst C C) ≫ t) ▷ C ≫
      lift (snd C C) (fst C C) ≫ t)
        (C ◁ (lift (snd C C) (fst C C) ≫ t) ≫ lift (snd C C) (fst C C) ≫ t)}
    (h₃ : ∀ x y z : C _⦋0⦌, (α'.component (x, y, z)).edge = (γ.component (z, y, x)).edge)
    {r' : Homotopy (lift (𝟙 C) (const u) ≫ lift (snd C C) (fst C C) ≫ t) (𝟙 C)}
    {l' : Homotopy (lift (const u) (𝟙 C) ≫ lift (snd C C) (fst C C) ≫ t) (𝟙 C)}
    (h₄ : ∀ x : C _⦋0⦌, (r'.component x).edge = (l.component x).edge)
    (h₅ : ∀ x : C _⦋0⦌, (l'.component x).edge = (r.component x).edge) :
    IsCoherent α' r' α' l' where
  pentagon w x y m := by
    have e₁ : α'.component (w, x, y) = γ.component (y, x, w) := Edge.ext (h₃ w x y)
    have e₂ : α'.component (w, t.app (op ⦋0⦌) (y, x), m) =
      γ.component (m, t.app (op ⦋0⦌) (y, x), w) := Edge.ext (h₃ _ _ _)
    have e₃ : α'.component (x, y, m) = γ.component (m, y, x) := Edge.ext (h₃ _ _ _)
    have e₄ : α'.component (t.app (op ⦋0⦌) (x, w), y, m) =
      γ.component (m, y, t.app (op ⦋0⦌) (x, w)) := Edge.ext (h₃ _ _ _)
    have e₅ : α'.component (w, x, t.app (op ⦋0⦌) (m, y)) =
      γ.component (t.app (op ⦋0⦌) (m, y), x, w) := Edge.ext (h₃ _ _ _)
    have c₁ := congrArg (fun e => mapClass t (.id m) e) e₁
    have c₂ := congrArg edgeClass e₂
    have c₃ := congrArg (fun e => mapClass t e (.id w)) e₃
    have c₄ := congrArg edgeClass e₄
    have c₅ := congrArg edgeClass e₅
    exact (congrArg₂ (· ≫ ·) c₁ (congrArg₂ (· ≫ ·) c₂ c₃)).trans ((comp_comp_eq_comp
      (h.pentagon m y x w) (mapClass_comp_id_left t (h₂ (m, y, x)) w) (h₂ _)
        (mapClass_comp_id_right t m (h₂ (y, x, w))) (h₁ _) (h₁ _)).trans
          (congrArg₂ (· ≫ ·) c₄ c₅).symm)
  triangle x m := by
    have e₁ : α'.component (x, (const u : C ⟶ C).app (op ⦋0⦌) m, m) =
      γ.component (m, (const u : C ⟶ C).app (op ⦋0⦌) m, x) := Edge.ext (h₃ _ _ _)
    have e₂ : l'.component m = r.component m := Edge.ext (h₅ m)
    have e₃ : r'.component x = l.component x := Edge.ext (h₄ x)
    have c₁ := congrArg edgeClass e₁
    have c₂ := congrArg (fun e => mapClass t e (.id x)) e₂
    have c₃ := congrArg (fun e => mapClass t (.id m) e) e₃
    exact ((congrArg₂ (· ≫ ·) c₁ (c₂.trans (h.triangle m x).symm)).trans
      (comp_comp_eq (h₂ _) _)).trans c₃.symm

end Reverse

end AdditionalLemmas
