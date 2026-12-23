import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Sheaves that are compatible with inverse images

Let `W` be a class of morphisms of a site, for example the étale morphisms. A sheaf is cartesian, if
for every morphism `f : p ⟶ q` its restriction to the neighbourhoods of `p` is the inverse image of
its restriction to the neighbourhoods of `q`. The extension of a cartesian sheaf to a larger site is
cartesian.

## Main definitions

* `CategoryTheory.Presheaf.IsCartesian J W K`: the presheaf of modules `K` is cartesian.

## Main results

* `CategoryTheory.Presheaf.IsCartesian.extend`
-/

universe w t v₂ v₁ u₂ u₁

open CategoryTheory Opposite

namespace CategoryTheory.Presheaf

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {R : Type t} [Ring R]

section

variable (W : MorphismProperty C) (K : Cᵒᵖ ⥤ ModuleCat.{w} R) {p q : C} (f : p ⟶ q)

/-- The morphisms to `p` along which a section on `p` becomes the inverse image of a section on a
neighbourhood of `q`. -/
def sectionSieve (t : K.obj (op p)) : Sieve p where
  arrows p' a := ∃ (q' : C) (b : q' ⟶ q) (g : p' ⟶ q') (s : K.obj (op q')), W b ∧ a ≫ f = g ≫ b ∧
    K.map a.op t = K.map g.op s
  downward_closed := by
    rintro p' p'' a ⟨q', b, g, s, hb, e, h⟩ a'
    exact ⟨q', b, a' ≫ g, s, hb, by simp [e], by simp [h]⟩

/-- The morphisms to `p` that factor through a neighbourhood of `q` on which a section vanishes. -/
def vanishingSieve (s : K.obj (op q)) : Sieve p where
  arrows p' a := ∃ (q' : C) (b : q' ⟶ q) (g : p' ⟶ q'), W b ∧ a ≫ f = g ≫ b ∧ K.map b.op s = 0
  downward_closed := by
    rintro p' p'' a ⟨q', b, g, hb, e, h⟩ a'
    exact ⟨q', b, a' ≫ g, hb, by simp [e], h⟩

end

/-- A presheaf of modules on a site is cartesian for a class `W` of morphisms, if for every morphism
`f : p ⟶ q` the sections on `p` come locally from sections on neighbourhoods of `q`, and a section
on `q` with inverse image zero vanishes locally on neighbourhoods of `q`. -/
structure IsCartesian (J : GrothendieckTopology C) (W : MorphismProperty C)
    (K : Cᵒᵖ ⥤ ModuleCat.{w} R) : Prop where
  sectionSieve_mem {p q : C} (f : p ⟶ q) (t : K.obj (op p)) : sectionSieve W K f t ∈ J p
  vanishingSieve_mem {p q : C} (f : p ⟶ q) (s : K.obj (op q)) (h : K.map f.op s = 0) :
    vanishingSieve W K f s ∈ J p

/-- A presheaf is cartesian, if an isomorphic one is. -/
theorem IsCartesian.of_iso {J : GrothendieckTopology C} {W : MorphismProperty C}
    {K K' : Cᵒᵖ ⥤ ModuleCat.{w} R} (hK : IsCartesian J W K) (i : K ≅ K') : IsCartesian J W K' where
  sectionSieve_mem {p q} f t := by
    refine J.superset_covering ?_ (hK.sectionSieve_mem f (i.inv.app _ t))
    rintro p' a ⟨q', b, g, s, hb, e, h⟩
    refine ⟨q', b, g, i.hom.app _ s, hb, e, ?_⟩
    have h' := congrArg (i.hom.app _) h
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h'
    simpa using h'
  vanishingSieve_mem {p q} f s hs := by
    refine J.superset_covering ?_ (hK.vanishingSieve_mem f (i.inv.app _ s) ?_)
    · rintro p' a ⟨q', b, g, hb, e, h⟩
      have h' := congrArg (i.hom.app _) h
      rw [NatTrans.naturality_apply, map_zero] at h'
      exact ⟨q', b, g, hb, e, by simpa using h'⟩
    · rw [← NatTrans.naturality_apply, hs, map_zero]

section Extension

variable {G : C ⥤ D} {L : Cᵒᵖ ⥤ ModuleCat.{w} R} {M : Dᵒᵖ ⥤ ModuleCat.{w} R}

section

variable (W : MorphismProperty C) (η : L ⟶ G.op ⋙ M) {P : D} {r : C} (x : P ⟶ G.obj r)

/-- The morphisms to `P` along which a section on `P` becomes the inverse image of a section on a
neighbourhood of `r`. -/
def extensionSieve (m : M.obj (op P)) : Sieve P where
  arrows P' a := ∃ (q : C) (b : q ⟶ r) (y : P' ⟶ G.obj q) (s : L.obj (op q)), W b ∧
    a ≫ x = y ≫ G.map b ∧ M.map a.op m = M.map y.op (η.app (op q) s)
  downward_closed := by
    rintro P' P'' a ⟨q, b, y, s, hb, e, h⟩ a'
    exact ⟨q, b, a' ≫ y, s, hb, by simp [e], by simp [h]⟩

variable (L) in
/-- The morphisms to `P` that factor through a neighbourhood of `r` on which a section vanishes. -/
def factorSieve (s : L.obj (op r)) : Sieve P where
  arrows P' a := ∃ (q : C) (b : q ⟶ r) (y : P' ⟶ G.obj q), W b ∧ a ≫ x = y ≫ G.map b ∧
    L.map b.op s = 0
  downward_closed := by
    rintro P' P'' a ⟨q, b, y, hb, e, h⟩ a'
    exact ⟨q, b, a' ≫ y, hb, by simp [e], h⟩

end

/-- The morphisms along which a section on `D` becomes the inverse image of a section on `C`. -/
def inducedSieve (η : L ⟶ G.op ⋙ M) {P : D} (m : M.obj (op P)) : Sieve P where
  arrows P' a := ∃ (q : C) (y : P' ⟶ G.obj q) (s : L.obj (op q)),
    M.map a.op m = M.map y.op (η.app (op q) s)
  downward_closed := by
    rintro P' P'' a ⟨q, y, s, h⟩ a'
    exact ⟨q, a' ≫ y, s, by simp [h]⟩

/-- A presheaf `M` is locally the extension of a presheaf `L` along a functor, if its sections come
locally from sections of `L`, and a section of `L` that vanishes in `M` vanishes locally in `L`. -/
structure IsLocalExtension (J : GrothendieckTopology D) (η : L ⟶ G.op ⋙ M) : Prop where
  inducedSieve_mem {P : D} (m : M.obj (op P)) : inducedSieve η m ∈ J P
  factorSieve_mem {P : D} {r : C} (x : P ⟶ G.obj r) (s : L.obj (op r))
    (h : M.map x.op (η.app (op r) s) = 0) : factorSieve L ⊤ x s ∈ J P

/-- The morphisms to `P` along which two morphisms to the image of a functor factor through a common
one. -/
def commonSieve (G : C ⥤ D) {P : D} {r r' : C} (x : P ⟶ G.obj r) (x' : P ⟶ G.obj r') : Sieve P where
  arrows P' a := ∃ (q : C) (b : q ⟶ r) (b' : q ⟶ r') (y : P' ⟶ G.obj q), a ≫ x = y ≫ G.map b ∧
    a ≫ x' = y ≫ G.map b'
  downward_closed := by
    rintro P' P'' a ⟨q, b, b', y, h, h'⟩ a'
    exact ⟨q, b, b', a' ≫ y, by simp [h], by simp [h']⟩

variable {J : GrothendieckTopology C} {J' : GrothendieckTopology D} {W : MorphismProperty C}
  {η : L ⟶ G.op ⋙ M}

theorem map_extension_apply (η : L ⟶ G.op ⋙ M) {q r : C} (f : q ⟶ r) (s : L.obj (op r)) :
    η.app (op q) (L.map f.op s) = M.map (G.map f).op (η.app (op r) s) :=
  NatTrans.naturality_apply η f.op s

/-- A section of a local extension of a cartesian sheaf comes locally from a neighbourhood of any
given object. -/
theorem IsCartesian.extensionSieve_mem (hL : IsCartesian J W L) (hη : IsLocalExtension J' η)
    (hG : CoverPreserving J J' G) (h : ∀ {P : D} {r r' : C} (x : P ⟶ G.obj r) (x' : P ⟶ G.obj r'),
      commonSieve G x x' ∈ J' P) {P : D} {r : C} (x : P ⟶ G.obj r) (m : M.obj (op P)) :
    extensionSieve W η x m ∈ J' P := by
  refine J'.transitive (hη.inducedSieve_mem m) _ ?_
  rintro P₁ a₁ ⟨r₁, y₁, s₁, h₁⟩
  refine J'.transitive (h y₁ (a₁ ≫ x)) _ ?_
  rintro P₂ a₂ ⟨r₂, b₂, b₂', y₂, h₂, h₂'⟩
  refine J'.superset_covering ?_ (J'.pullback_stable y₂
    (hG.cover_preserve (hL.sectionSieve_mem b₂' (L.map b₂.op s₁))))
  rintro P₃ a₃ ⟨r₃, c₃, y₃, ⟨q, b, g, s, hb, e, h₃⟩, e'⟩
  refine ⟨q, b, y₃ ≫ G.map g, s, hb, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [h₂', reassoc_of% e', ← G.map_comp, e, G.map_comp]
  · have e₁ := congrArg (M.map y₃.op) (congrArg (η.app _) h₃)
    simp only [map_extension_apply, ← Functor.map_comp_apply, ← op_comp] at e₁ ⊢
    rw [← e₁, G.map_comp, ← reassoc_of% e', ← h₂]
    simp [h₁]

/-- A section of a cartesian sheaf that vanishes in a local extension vanishes locally on
neighbourhoods. -/
theorem IsCartesian.factorSieve_mem (hL : IsCartesian J W L) (hη : IsLocalExtension J' η)
    (hG : CoverPreserving J J' G) {P : D} {r : C} (x : P ⟶ G.obj r) (s : L.obj (op r))
    (h : M.map x.op (η.app (op r) s) = 0) : factorSieve L W x s ∈ J' P := by
  refine J'.transitive (hη.factorSieve_mem x s h) _ ?_
  rintro P₁ a₁ ⟨r₁, b₁, y₁, -, h₁, h₂⟩
  refine J'.superset_covering ?_ (J'.pullback_stable y₁
    (hG.cover_preserve (hL.vanishingSieve_mem b₁ s h₂)))
  rintro P₂ a₂ ⟨r₂, c₂, y₂, ⟨q, b, g, hb, e, h₃⟩, e'⟩
  refine ⟨q, b, y₂ ≫ G.map g, hb, ?_, h₃⟩
  simp only [Category.assoc]
  rw [h₁, reassoc_of% e', ← G.map_comp, e, G.map_comp]

/-- The extension of a cartesian sheaf to a larger site is cartesian. -/
theorem IsCartesian.extend {W' : MorphismProperty D} [W'.IsStableUnderComposition]
    (hL : IsCartesian J W L) (hη : IsLocalExtension J' η) (hG : CoverPreserving J J' G)
    (h : ∀ {P : D} {r r' : C} (x : P ⟶ G.obj r) (x' : P ⟶ G.obj r'), commonSieve G x x' ∈ J' P)
    (hW : ∀ {P : D} {q r : C} (x : P ⟶ G.obj r) (b : q ⟶ r), W b →
      ∃ (P' : D) (a : P' ⟶ P) (y : P' ⟶ G.obj q), W' a ∧ IsPullback a y x (G.map b))
    (hJ' : ∀ {P : D} {S : Sieve P}, S ∈ J' P → Sieve.generate (fun _ a ↦ S a ∧ W' a) ∈ J' P) :
    IsCartesian J' W' M where
  sectionSieve_mem {P Q} f t := by
    refine J'.transitive (J'.pullback_stable f (hJ' (hη.inducedSieve_mem (0 : M.obj (op Q))))) _ ?_
    rintro P₁ a₁ ⟨Q₁, g₁, a, ⟨⟨r, y, -, -⟩, ha⟩, e₁⟩
    refine J'.superset_covering ?_ (hL.extensionSieve_mem hη hG h (g₁ ≫ y) (M.map a₁.op t))
    rintro P₂ a₂ ⟨q, b, y₂, s, hb, e₂, h₁⟩
    obtain ⟨Q₂, a₃, y₃, ha₃, h₂⟩ := hW y b hb
    refine ⟨Q₂, a₃ ≫ a, h₂.lift (a₂ ≫ g₁) y₂ (by simpa using e₂), M.map y₃.op (η.app _ s),
      W'.comp_mem _ _ ha₃ ha, by simp [e₁], ?_⟩
    rw [op_comp, Functor.map_comp_apply, h₁, ← Functor.map_comp_apply, ← op_comp, h₂.lift_snd]
  vanishingSieve_mem {P Q} f s hs := by
    refine J'.transitive (J'.pullback_stable f (hJ' (hη.inducedSieve_mem s))) _ ?_
    rintro P₁ a₁ ⟨Q₁, g₁, a, ⟨⟨r, y, s₁, h₁⟩, ha⟩, e₁⟩
    have h₂ : M.map (g₁ ≫ y).op (η.app (op r) s₁) = 0 := by
      rw [op_comp, Functor.map_comp_apply, ← h₁, ← Functor.map_comp_apply, ← op_comp, e₁]
      simp [hs]
    refine J'.superset_covering ?_ (hL.factorSieve_mem hη hG _ _ h₂)
    rintro P₂ a₂ ⟨q, b, y₂, hb, e₂, h₃⟩
    obtain ⟨Q₂, a₃, y₃, ha₃, h₄⟩ := hW y b hb
    refine ⟨Q₂, a₃ ≫ a, h₄.lift (a₂ ≫ g₁) y₂ (by simpa using e₂), W'.comp_mem _ _ ha₃ ha,
      by simp [e₁], ?_⟩
    rw [op_comp, Functor.map_comp_apply, h₁, ← Functor.map_comp_apply, ← op_comp, h₄.w, op_comp,
      Functor.map_comp_apply, ← map_extension_apply, h₃]
    simp

end Extension

end CategoryTheory.Presheaf
