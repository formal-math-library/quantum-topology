import Canon.CategoryTheory.FiberedCategory.Representable
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Bounds.Basic

/-!
# Tests for representable morphisms of categories over a base
-/

namespace CategoryTheory.BasedFunctor.RepresentableSanity

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

open IsRepresentable

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : BasedCategory.{v₂, u₂} 𝒮}
  {𝒴 : BasedCategory.{v₃, u₃} 𝒮} {𝒵 : BasedCategory.{v₄, u₄} 𝒮}

/-- Conjugating by two isomorphisms and composing with the second gives back the composite. -/
theorem comp_inv_comp_hom {C : Type u₁} [Category.{v₁} C] {A B A' B' : C} (i : A ≅ B)
    (i' : A' ≅ B') (m : B ⟶ B') : (i.hom ≫ m ≫ i'.inv) ≫ i'.hom = i.hom ≫ m := by
  simp

/-- A morphism that two isomorphisms carry to `m` is the conjugate of `m`. -/
theorem eq_comp_inv_of_comp_hom {C : Type u₁} [Category.{v₁} C] {A B A' B' : C} (i : A ≅ B)
    (i' : A' ≅ B') (m : B ⟶ B') (k : A ⟶ A') (h : k ≫ i'.hom = i.hom ≫ m) :
    k = i.hom ≫ m ≫ i'.inv := by
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section FiberProduct

variable {t : 𝒳 ⥤ᵇ 𝒴} {y : 𝒵 ⥤ᵇ 𝒴}

/-- The object of the 2-fibered product with components `a` and `b` and the isomorphism `e`. -/
def objMk (a : 𝒳.obj) (b : 𝒵.obj) (e : t.obj a ≅ y.obj b)
    (h : 𝒴.p.IsHomLift (𝟙 (𝒵.p.obj b)) e.hom) : FiberProduct t y :=
  ⟨a, b, e, h⟩

/-- The morphism of the 2-fibered product with components `a` and `b`. -/
def homMk {X X' : FiberProduct t y} (a : X.fst ⟶ X'.fst) (b : X.snd ⟶ X'.snd)
    (h : t.map a ≫ X'.iso.hom = X.iso.hom ≫ y.map b) : X ⟶ X' :=
  ⟨(a, b), h⟩

/-- The projection of the 2-fibered product to `𝒳`. -/
def fstFunctor (t : 𝒳 ⥤ᵇ 𝒴) (y : 𝒵 ⥤ᵇ 𝒴) : FiberProduct t y ⥤ 𝒳.obj where
  obj X := X.fst
  map f := f.fst

/-- The isomorphism of an object of the 2-fibered product lies over the identity of the object
under its component in `𝒵`. -/
theorem fiberProduct_isHomLift (X : FiberProduct t y) :
    𝒴.p.IsHomLift (𝟙 (𝒵.p.obj X.snd)) X.iso.hom :=
  X.2.2.2

/-- A morphism of the 2-fibered product is determined by its two components. -/
theorem fiberProduct_hom_ext {X X' : FiberProduct t y} {f f' : X ⟶ X'} (h₁ : f.fst = f'.fst)
    (h₂ : f.snd = f'.snd) : f = f' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The two components of an object of the 2-fibered product lie over the same object of the
base. -/
theorem fiberProduct_p_fst (X : FiberProduct t y) : 𝒳.p.obj X.fst = 𝒵.p.obj X.snd := by
  have := fiberProduct_isHomLift X
  rw [← t.w_obj]
  exact IsHomLift.domain_eq 𝒴.p (𝟙 (𝒵.p.obj X.snd)) X.iso.hom

/-- The two components of a morphism of the 2-fibered product lie over the same arrow of the
base. -/
theorem fiberProduct_p_map_fst {X X' : FiberProduct t y} (f : X ⟶ X') :
    𝒳.p.map f.fst =
      eqToHom (fiberProduct_p_fst X) ≫ 𝒵.p.map f.snd ≫ eqToHom (fiberProduct_p_fst X').symm := by
  have h1 := fiberProduct_isHomLift X
  have h2 := fiberProduct_isHomLift X'
  have h := congrArg 𝒴.p.map f.w
  rw [Functor.map_comp, Functor.map_comp,
    IsHomLift.fac' 𝒴.p (𝟙 (𝒵.p.obj X.snd)) X.iso.hom,
    IsHomLift.fac' 𝒴.p (𝟙 (𝒵.p.obj X'.snd)) X'.iso.hom] at h
  have ht := Functor.congr_hom t.w f.fst
  have hy := Functor.congr_hom y.w f.snd
  simp only [Functor.comp_map] at ht hy
  rw [ht, hy] at h
  simp only [Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h
  rw [h]
  simp

/-- The square of the two projections commutes up to a natural isomorphism whose components lie
over identities of the base. -/
theorem fiberProduct_square (t : 𝒳 ⥤ᵇ 𝒴) (y : 𝒵 ⥤ᵇ 𝒴) :
    ∃ α : fstFunctor t y ⋙ t.toFunctor ≅ FiberProduct.sndFunctor t y ⋙ y.toFunctor,
      ∀ X, 𝒴.p.IsHomLift (𝟙 ((fiberProduct t y).p.obj X)) (α.hom.app X) :=
  ⟨NatIso.ofComponents (fun X => X.iso) (fun f => f.w), fiberProduct_isHomLift⟩

/-- The 2-fibered product receives every such square: morphisms `f` to `𝒳` and `g` to `𝒵` with a
natural isomorphism `t ∘ f ≅ y ∘ g` lying over identities factor through it, with projections
`f` and `g`. -/
theorem fiberProduct_lift {𝒲 : BasedCategory.{v₅, u₅} 𝒮} (t : 𝒳 ⥤ᵇ 𝒴) (y : 𝒵 ⥤ᵇ 𝒴)
    (f : 𝒲 ⥤ᵇ 𝒳) (g : 𝒲 ⥤ᵇ 𝒵) (α : f.toFunctor ⋙ t.toFunctor ≅ g.toFunctor ⋙ y.toFunctor)
    (hα : ∀ w, 𝒴.p.IsHomLift (𝟙 (𝒲.p.obj w)) (α.hom.app w)) :
    ∃ L : 𝒲 ⥤ᵇ fiberProduct t y, L.toFunctor ⋙ fstFunctor t y = f.toFunctor ∧
      L.toFunctor ⋙ FiberProduct.sndFunctor t y = g.toFunctor :=
  ⟨{ toFunctor :=
      { obj := fun w => objMk (f.obj w) (g.obj w) (α.app w) (by rw [g.w_obj w]; exact hα w)
        map := fun φ => homMk (f.map φ) (g.map φ) (α.hom.naturality φ)
        map_id := fun w => fiberProduct_hom_ext (f.toFunctor.map_id w) (g.toFunctor.map_id w)
        map_comp := fun φ ψ =>
          fiberProduct_hom_ext (f.toFunctor.map_comp φ ψ) (g.toFunctor.map_comp φ ψ) }
     w := g.w }, rfl, rfl⟩

/-- In a 2-fibered product along an identity, a morphism is determined by its component in `𝒵`:
the other component is its image conjugated by the two isomorphisms. -/
theorem fiberProduct_id_hom_fst (y : 𝒵 ⥤ᵇ 𝒴) {X X' : FiberProduct (𝟭 𝒴) y} (f : X ⟶ X') :
    f.fst = X.iso.hom ≫ y.map f.snd ≫ X'.iso.inv :=
  eq_comp_inv_of_comp_hom X.iso X'.iso (y.map f.snd) f.fst f.w

end FiberProduct

/-- A morphism that is fully faithful and reaches every object of the target up to an
isomorphism over an identity (an equivalence over the base) is representable: the projection of
each base change to a slice onto that slice is an equivalence. -/
theorem isRepresentable_of_fullyFaithful (t : 𝒳 ⥤ᵇ 𝒴) [t.toFunctor.Full] [t.toFunctor.Faithful]
    (h : ∀ b : 𝒴.obj, ∃ (a : 𝒳.obj) (e : t.obj a ≅ b), 𝒴.p.IsHomLift (𝟙 (𝒴.p.obj b)) e.hom) :
    IsRepresentable t := by
  intro S y
  refine ⟨S, ⟨FiberProduct.sndFunctor t y, rfl⟩, ?_⟩
  change (FiberProduct.sndFunctor t y).IsEquivalence
  refine { faithful := ⟨fun {X X'} f f' hf => ?_⟩, full := ⟨fun {X X'} b => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · have hf' : f.snd = f'.snd := hf
    refine fiberProduct_hom_ext (t.toFunctor.map_injective ?_) hf'
    have h1 := f.w
    have h2 := f'.w
    rw [hf'] at h1
    exact (cancel_mono X'.iso.hom).1 (h1.trans h2.symm)
  · change X.snd ⟶ X'.snd at b
    exact ⟨homMk (t.toFunctor.preimage (X.iso.hom ≫ y.map b ≫ X'.iso.inv)) b (by
      rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]), rfl⟩
  · obtain ⟨a, e, he⟩ := h (y.obj z)
    exact ⟨objMk a z e (by rw [← y.w_obj z]; exact he), ⟨Iso.refl _⟩⟩

/-- The identity of any category over the base is representable. -/
theorem id_isRepresentable (𝒴 : BasedCategory.{v₃, u₃} 𝒮) : IsRepresentable (𝟭 𝒴) := by
  have : (𝟭 𝒴).toFunctor.Full := inferInstanceAs (𝟭 𝒴.obj).Full
  have : (𝟭 𝒴).toFunctor.Faithful := inferInstanceAs (𝟭 𝒴.obj).Faithful
  exact isRepresentable_of_fullyFaithful (𝟭 𝒴) fun b => ⟨b, Iso.refl b, IsHomLift.id rfl⟩

/-- A representable morphism has no stabilizers: in each base change to a slice, a morphism is
determined by its component in the slice. -/
theorem faithful_sndFunctor_of_isRepresentable {t : 𝒳 ⥤ᵇ 𝒴} (ht : IsRepresentable t) (S : 𝒮)
    (y : space S ⥤ᵇ 𝒴) : (FiberProduct.sndFunctor t y).Faithful := by
  obtain ⟨T, F, hF⟩ := ht S y
  have hT : (space T).p.Faithful := (inferInstance : (Over.forget T).Faithful)
  have h1 : (F.toFunctor ⋙ (space T).p).Faithful := Functor.Faithful.comp _ _
  rw [F.w] at h1
  have h2 : (FiberProduct.sndFunctor t y ⋙ (space S).p).Faithful := h1
  exact Functor.Faithful.of_comp (FiberProduct.sndFunctor t y) (space S).p

section Classifying

universe w

variable (𝒮) (G : Type w) [Group G]

/-- The base as a category over itself: the terminal one, each fibre a point. -/
abbrev point : BasedCategory.{v₁, u₁} 𝒮 :=
  BasedCategory.ofFunctor (𝟭 𝒮)

/-- The classifying category of the group `G` over the base: the objects of `𝒮`, a morphism being
a morphism of `𝒮` with an element of `G`, so that every object has the automorphisms `G` over
its identity. -/
abbrev classifying : BasedCategory.{max v₁ w, u₁} 𝒮 :=
  BasedCategory.ofFunctor (Prod.fst 𝒮 (SingleObj G))

/-- The morphism from the classifying category of `G` to the base. -/
abbrev classifyingToPoint : classifying 𝒮 G ⥤ᵇ point 𝒮 where
  toFunctor := Prod.fst 𝒮 (SingleObj G)
  w := Functor.comp_id _

/-- Over a nonempty base, the morphism from the classifying category of a group `G` to the base
is representable exactly when `G` is trivial: its fibre over a slice `𝒮/S` is the classifying
category of `G` over `𝒮/S`, with stabilizer `G`. -/
theorem classifyingToPoint_isRepresentable_iff [Nonempty 𝒮] :
    IsRepresentable (classifyingToPoint 𝒮 G) ↔ Subsingleton G := by
  constructor
  · intro h
    obtain ⟨S⟩ := ‹Nonempty 𝒮›
    let y : space S ⥤ᵇ point 𝒮 := { toFunctor := Over.forget S, w := Functor.comp_id _ }
    have hf := faithful_sndFunctor_of_isRepresentable h S y
    let X : FiberProduct (classifyingToPoint 𝒮 G) y :=
      objMk (S, SingleObj.star G) (Over.mk (𝟙 S)) (Iso.refl S) (IsHomLift.id rfl)
    let φ : G → (X ⟶ X) := fun g => homMk (𝟙 S, g) (𝟙 _) rfl
    refine ⟨fun g g' => ?_⟩
    have h1 : φ g = φ g' := hf.map_injective rfl
    exact congrArg (fun f : X ⟶ X => f.fst.2) h1
  · intro hG
    have : (classifyingToPoint 𝒮 G).toFunctor.Faithful :=
      ⟨fun {X Y} f f' hf => Prod.ext hf (Subsingleton.elim (α := G) _ _)⟩
    have : (classifyingToPoint 𝒮 G).toFunctor.Full :=
      ⟨fun {X Y} f => ⟨(f, (1 : G)), rfl⟩⟩
    exact isRepresentable_of_fullyFaithful _ fun b =>
      ⟨(b, SingleObj.star G), Iso.refl b, IsHomLift.id rfl⟩

/-- In the fibre of the classifying category of `G` over a slice, the morphisms between two
objects are the morphisms of the slice between their components, each with an arbitrary element
of `G`. -/
theorem classifying_hom_existsUnique (S : 𝒮) (y : space S ⥤ᵇ point 𝒮)
    (X X' : FiberProduct (classifyingToPoint 𝒮 G) y) (b : X.snd ⟶ X'.snd) (g : G) :
    ∃! f : X ⟶ X', f.snd = b ∧ f.fst.2 = g := by
  refine ⟨homMk (X.iso.hom ≫ y.map b ≫ X'.iso.inv, g) b
    (comp_inv_comp_hom X.iso X'.iso (y.map b)), ⟨rfl, rfl⟩, ?_⟩
  rintro f ⟨rfl, rfl⟩
  refine fiberProduct_hom_ext (Prod.ext ?_ rfl) rfl
  have h : f.fst.1 ≫ X'.iso.hom = X.iso.hom ≫ y.map f.snd := f.w
  exact (cancel_mono X'.iso.hom).1 (h.trans (comp_inv_comp_hom X.iso X'.iso (y.map f.snd)).symm)

end Classifying

/-- The morphism of slices `𝒮/A ⥤ᵇ 𝒮/B` given by an arrow `A ⟶ B` of the base. -/
abbrev spaceMap {A B : 𝒮} (f : A ⟶ B) : space A ⥤ᵇ space B where
  toFunctor := Over.map f
  w := Over.mapForget_eq f

section Order

variable {α : Type u₁} [PartialOrder α]

/-- In a slice of a partial order, objects with the same source are equal. -/
theorem over_eq_of_left_eq {b : α} {x x' : Over b} (h : x.left = x'.left) : x = x' := by
  obtain ⟨l, ⟨⟨⟩⟩, f⟩ := x
  obtain ⟨l', ⟨⟨⟩⟩, f'⟩ := x'
  subst h
  congr 1
  exact Subsingleton.elim (α := l ⟶ b) f f'

/-- In a slice of a partial order, parallel morphisms are equal. -/
theorem over_hom_subsingleton {b : α} (x x' : Over b) : Subsingleton (x ⟶ x') :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

/-- Over a partial order there is a morphism of slices `α/a ⥤ᵇ α/b` exactly when `a ≤ b`: the
slices embed the base, covariantly. -/
theorem nonempty_space_functor_iff {a b : α} : Nonempty (space a ⥤ᵇ space b) ↔ a ≤ b := by
  constructor
  · rintro ⟨g⟩
    have h1 := leOfHom (g.obj (Over.mk (𝟙 a))).hom
    have h2 : (g.obj (Over.mk (𝟙 a))).left = a := g.w_obj _
    rwa [h2] at h1
  · exact fun h => ⟨spaceMap (homOfLE h)⟩

/-- Over a partial order, the 2-fibered product of two slices `α/a` and `α/s` over a third has an
object exactly when `a` and `s` have a common lower bound. -/
theorem nonempty_fiberProduct_iff {a b s : α} (g : space a ⥤ᵇ space b) (y : space s ⥤ᵇ space b) :
    Nonempty (FiberProduct g y) ↔ ∃ c, c ≤ a ∧ c ≤ s := by
  constructor
  · rintro ⟨X⟩
    have h3 : X.fst.left = X.snd.left := fiberProduct_p_fst X
    exact ⟨X.snd.left, h3 ▸ leOfHom X.fst.hom, leOfHom X.snd.hom⟩
  · rintro ⟨c, hca, hcs⟩
    have e : g.obj (Over.mk (homOfLE hca)) = y.obj (Over.mk (homOfLE hcs)) :=
      over_eq_of_left_eq ((g.w_obj (Over.mk (homOfLE hca))).trans
        (y.w_obj (Over.mk (homOfLE hcs))).symm)
    exact ⟨objMk (Over.mk (homOfLE hca)) (Over.mk (homOfLE hcs)) (eqToIso e)
      (IsHomLift.eqToHom_codomain_lift_id e (y.w_obj _))⟩

/-- Over a partial order, the fibre of a morphism of slices `α/a ⥤ᵇ α/b` over `α/s` is the
category of common lower bounds of `a` and `s`: it is equivalent to the slice `α/T` exactly when
`T` is the greatest lower bound of `a` and `s`. -/
theorem exists_isEquivalence_space_iff_isGLB {a b s T : α} (g : space a ⥤ᵇ space b)
    (y : space s ⥤ᵇ space b) :
    (∃ F : fiberProduct g y ⥤ᵇ space T, F.toFunctor.IsEquivalence) ↔ IsGLB {a, s} T := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨?_, ?_⟩
    · have : F.toFunctor.EssSurj := hF.essSurj
      obtain ⟨X₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F.toFunctor) (Over.mk (𝟙 T))
      have h1 : (F.obj X₀).left = T := ((Over.forget T).mapIso e).to_eq
      have h2 : (F.obj X₀).left = X₀.snd.left := F.w_obj X₀
      have h3 : X₀.fst.left = X₀.snd.left := fiberProduct_p_fst X₀
      intro c hc
      rcases hc with rfl | rfl
      · rw [← h1, h2, ← h3]
        exact leOfHom X₀.fst.hom
      · rw [← h1, h2]
        exact leOfHom X₀.snd.hom
    · intro c hc
      have hca : c ≤ a := hc (by simp)
      have hcs : c ≤ s := hc (by simp)
      have e : g.obj (Over.mk (homOfLE hca)) = y.obj (Over.mk (homOfLE hcs)) :=
        over_eq_of_left_eq ((g.w_obj (Over.mk (homOfLE hca))).trans
          (y.w_obj (Over.mk (homOfLE hcs))).symm)
      let X : FiberProduct g y :=
        objMk (Over.mk (homOfLE hca)) (Over.mk (homOfLE hcs)) (eqToIso e)
          (IsHomLift.eqToHom_codomain_lift_id e (y.w_obj _))
      have h4 : (F.obj X).left = c := F.w_obj X
      rw [← h4]
      exact leOfHom (F.obj X).hom
  · intro hT
    have key : ∀ X : FiberProduct g y, X.snd.left ≤ T := fun X => hT.2 (by
      have h3 : X.fst.left = X.snd.left := fiberProduct_p_fst X
      intro c hc
      rcases hc with rfl | rfl
      · rw [← h3]
        exact leOfHom X.fst.hom
      · exact leOfHom X.snd.hom)
    have hsub : ∀ X X' : FiberProduct g y, Subsingleton (X ⟶ X') := fun X X' =>
      ⟨fun f f' => fiberProduct_hom_ext ((over_hom_subsingleton _ _).elim _ _)
        ((over_hom_subsingleton _ _).elim _ _)⟩
    let F : fiberProduct g y ⥤ᵇ space T :=
      { toFunctor :=
          { obj := fun X => Over.mk (homOfLE (key X))
            map := fun f => Over.homMk f.snd.left (Subsingleton.elim _ _)
            map_id := fun X => (over_hom_subsingleton _ _).elim _ _
            map_comp := fun f f' => (over_hom_subsingleton _ _).elim _ _ }
        w := rfl }
    refine ⟨F, { faithful := ⟨fun _ => (hsub _ _).elim _ _⟩,
                 full := ⟨fun {X X'} k => ⟨?_, (over_hom_subsingleton _ _).elim _ _⟩⟩,
                 essSurj := ⟨fun z => ?_⟩ }⟩
    · have h3 : X.fst.left = X.snd.left := fiberProduct_p_fst X
      have h3' : X'.fst.left = X'.snd.left := fiberProduct_p_fst X'
      have hk : X.snd.left ≤ X'.snd.left := leOfHom k.left
      exact homMk (Over.homMk (homOfLE (by rw [h3, h3']; exact hk)) (Subsingleton.elim _ _))
        (Over.homMk (homOfLE hk) (Subsingleton.elim _ _)) ((over_hom_subsingleton _ _).elim _ _)
    · have hz : z.left ≤ T := leOfHom z.hom
      have hza : z.left ≤ a := hz.trans (hT.1 (by simp))
      have hzs : z.left ≤ s := hz.trans (hT.1 (by simp))
      have e : g.obj (Over.mk (homOfLE hza)) = y.obj (Over.mk (homOfLE hzs)) :=
        over_eq_of_left_eq ((g.w_obj (Over.mk (homOfLE hza))).trans
          (y.w_obj (Over.mk (homOfLE hzs))).symm)
      exact ⟨objMk (Over.mk (homOfLE hza)) (Over.mk (homOfLE hzs)) (eqToIso e)
        (IsHomLift.eqToHom_codomain_lift_id e (y.w_obj _)), ⟨eqToIso (over_eq_of_left_eq rfl)⟩⟩

/-- Over a partial order, a morphism of slices `α/a ⥤ᵇ α/b` is representable exactly when `a` has
a greatest lower bound with every `s ≤ b`. -/
theorem isRepresentable_iff_exists_isGLB {a b : α} (g : space a ⥤ᵇ space b) :
    IsRepresentable g ↔ ∀ s ≤ b, ∃ T, IsGLB {a, s} T := by
  constructor
  · intro h s hs
    obtain ⟨T, hT⟩ := h s (spaceMap (homOfLE hs))
    exact ⟨T, (exists_isEquivalence_space_iff_isGLB g _).1 hT⟩
  · intro h S y
    have hS : S ≤ b := by
      have h1 := leOfHom (y.obj (Over.mk (𝟙 S))).hom
      have h2 : (y.obj (Over.mk (𝟙 S))).left = S := y.w_obj _
      rwa [h2] at h1
    obtain ⟨T, hT⟩ := h S hS
    exact ⟨T, (exists_isEquivalence_space_iff_isGLB g y).2 hT⟩

/-- Where greatest lower bounds exist, as among the open sets of a topological space, every
morphism of slices is representable, the fibre over `α/s` being the slice of `a ⊓ s`. -/
theorem isRepresentable_of_semilatticeInf {β : Type u₁} [SemilatticeInf β] {a b : β}
    (g : space a ⥤ᵇ space b) : IsRepresentable g :=
  (isRepresentable_iff_exists_isGLB g).2 fun s _ => ⟨a ⊓ s, isGLB_pair⟩

/-- The one-point subset `{i}` of a two-point set, among its nonempty subsets ordered by
inclusion. -/
def onePoint (i : Bool) : {s : Set Bool // s.Nonempty} :=
  ⟨{i}, Set.singleton_nonempty i⟩

/-- The whole two-point set among its nonempty subsets. -/
def twoPoint : {s : Set Bool // s.Nonempty} :=
  ⟨Set.univ, Set.univ_nonempty⟩

/-- A one-point subset lies in the whole set. -/
theorem onePoint_le (i : Bool) : onePoint i ≤ twoPoint :=
  fun _ _ => Set.mem_univ _

/-- Among the nonempty subsets of a two-point set, the 2-fibered product of the two points over
the whole set has no object. -/
theorem isEmpty_fiberProduct_onePoint :
    IsEmpty (FiberProduct (spaceMap (homOfLE (onePoint_le true)))
      (spaceMap (homOfLE (onePoint_le false)))) := by
  refine not_nonempty_iff.1 fun h => ?_
  obtain ⟨c, h1, h2⟩ := (nonempty_fiberProduct_iff _ _).1 h
  obtain ⟨x, hx⟩ := c.2
  exact Bool.noConfusion ((h1 hx : x = true).symm.trans (h2 hx))

/-- Among the nonempty subsets of a two-point set the inclusion of one point in the whole set is
not representable: its fibre over the other point is empty, and no slice is empty. -/
theorem not_isRepresentable_onePoint :
    ¬IsRepresentable (spaceMap (homOfLE (onePoint_le true))) := fun h => by
  obtain ⟨T, hT⟩ := (isRepresentable_iff_exists_isGLB _).1 h (onePoint false) (onePoint_le false)
  obtain ⟨x, hx⟩ := T.2
  have h1 : x = true := hT.1 (Set.mem_insert _ _) hx
  have h2 : x = false := hT.1 (Set.mem_insert_of_mem _ rfl) hx
  exact Bool.noConfusion (h1.symm.trans h2)

end Order

section Contractible

/-- Two objects with exactly one morphism between any two (a contractible groupoid), as a
category over the one-point base. -/
abbrev twoObjects : BasedCategory.{0, 0} (Discrete PUnit.{1}) :=
  BasedCategory.ofFunctor ((Functor.const (Codiscrete Bool)).obj ⟨⟨⟩⟩)

/-- The inclusion of the object `true` of the contractible groupoid on two objects. -/
abbrev trueObject : point (Discrete PUnit.{1}) ⥤ᵇ twoObjects where
  toFunctor := (Functor.const (Discrete PUnit.{1})).obj ⟨true⟩
  w := Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The inclusion of one object of the contractible groupoid on two objects is representable,
being an equivalence: its fibre over the other object consists of the isomorphism between the
two, although no object is sent to that object itself. -/
theorem trueObject_isRepresentable : IsRepresentable trueObject := by
  have : trueObject.toFunctor.Faithful :=
    ⟨fun {X Y : Discrete PUnit.{1}} (f f' : X ⟶ Y) _ => Subsingleton.elim f f'⟩
  have : trueObject.toFunctor.Full :=
    ⟨fun {X Y : Discrete PUnit.{1}} _ => ⟨eqToHom (Subsingleton.elim X Y), rfl⟩⟩
  exact isRepresentable_of_fullyFaithful _ fun b =>
    ⟨⟨⟨⟩⟩, ⟨⟨⟩, ⟨⟩, rfl, rfl⟩, IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)⟩

end Contractible

end CategoryTheory.BasedFunctor.RepresentableSanity
