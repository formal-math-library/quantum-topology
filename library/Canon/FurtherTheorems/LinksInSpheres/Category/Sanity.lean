/-
Tests of the category of links in 3-spheres and of link homologies.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Isomorphism
import Canon.FurtherTheorems.LinksInSpheres.Category
import Canon.FurtherTheorems.LinksInSpheres.Cobordism.Sanity

/-!
# Tests of the category of links in 3-spheres

* Isotopic cobordisms are one morphism, the cylinder is the identity, and gluing is composition.
  Every assignment with these properties factors through the category in exactly one way.
* Two cobordisms are one morphism exactly if a diffeomorphism of their 4-manifolds that is the
  identity near the ends carries one to the other.
* Framed links that correspond under a diffeomorphism of the 3-spheres are isomorphic, so a link
  homology has isomorphic groups on them.
* One link homology has the integers on the empty link and zero on all others; it has the value 1 on
  the cobordisms without a surface and 0 on the others.  So link homologies see the surfaces.
* The maps of a link homology are not all zero unless its groups are, and the groups may have
  torsion.
-/

noncomputable section

namespace FurtherTheorems.LinksInSpheres.CategorySanity

open CategoryTheory FoamCat DirectSum
open scoped Manifold ContDiff

variable {X Y Z : LinkInSphere}

/-- Isotopic cobordisms are the same morphism. -/
theorem mk_eq_mk_of_equiv {C C' : Cobordism X Y} (h : C.Equiv C') : Hom.mk C = Hom.mk C' :=
  Quotient.sound (.rel _ _ (Or.inl h))

/-- Two cobordisms are the same morphism exactly if they correspond under a diffeomorphism that is
the identity near the ends. -/
theorem mk_eq_mk_iff (C C' : Cobordism X Y) : Hom.mk C = Hom.mk C' ↔ C.DiffeomorphicRel C' :=
  Quotient.eq.trans Cobordism.eqvGen_iff

/-- The cylinder represents the identity. -/
theorem mk_cylinder (X : LinkInSphere) : Hom.mk (Cobordism.cylinder X) = 𝟙 X :=
  Hom.mk_cylinder X

/-- The composite is represented by every gluing. -/
theorem mk_comp_mk {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z} {C : Cobordism X Z}
    (h : C₁.IsGluing C₂ C) : (Hom.mk C₁ ≫ Hom.mk C₂ : X ⟶ Z) = Hom.mk C :=
  Hom.comp_eq h

/-- An assignment of morphisms to cobordisms that does not change under isotopy, with the identity
for the cylinders and the composites for the gluings, is a functor on the category of links in
3-spheres, and only one. -/
theorem existsUnique_functor {D : Type*} [Category* D] (obj : LinkInSphere → D)
    (map : ∀ {X Y : LinkInSphere}, Cobordism X Y → (obj X ⟶ obj Y))
    (h_equiv : ∀ {X Y : LinkInSphere} {C C' : Cobordism X Y}, C.Equiv C' → map C = map C')
    (h_id : ∀ X : LinkInSphere, map (Cobordism.cylinder X) = 𝟙 (obj X))
    (h_comp : ∀ {X Y Z : LinkInSphere} {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z}
      {C : Cobordism X Z}, C₁.IsGluing C₂ C → map C = map C₁ ≫ map C₂) :
    ∃! F : LinkInSphere ⥤ D, ∃ h : ∀ X, F.obj X = obj X, ∀ {X Y : LinkInSphere} (C : Cobordism X Y),
      F.map (Hom.mk C) = eqToHom (h X) ≫ map C ≫ eqToHom (h Y).symm := by
  have key : ∀ {X Y : LinkInSphere} (C C' : Cobordism X Y), setoid X Y C C' → map C = map C' := by
    intro X Y C C' h
    induction h with
    | rel C C' h =>
      exact h.elim h_equiv fun ⟨_, _, _, h, h'⟩ => (h_comp h).trans (h_comp h').symm
    | refl C => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  let F : LinkInSphere ⥤ D :=
    { obj := obj
      map := Quotient.lift map key
      map_id := fun X => (congrArg (Quotient.lift map key) (mk_cylinder X).symm).trans (h_id X)
      map_comp := fun f g => by
        obtain ⟨C₁, rfl⟩ := Hom.exists_rep f
        obtain ⟨C₂, rfl⟩ := Hom.exists_rep g
        obtain ⟨C, hC⟩ := C₁.exists_isGluing C₂
        exact (congrArg (Quotient.lift map key) (mk_comp_mk hC)).trans (h_comp hC) }
  refine ⟨F, ⟨fun _ => rfl, fun C => ((Category.id_comp _).trans (Category.comp_id _)).symm⟩,
    fun G ⟨h, hG⟩ => CategoryTheory.Functor.ext h fun X Y f => ?_⟩
  obtain ⟨C, rfl⟩ := Hom.exists_rep f
  exact hG C

/-- A link homology has isomorphic groups on links in 3-spheres that correspond, with their
framings, under an orientation-preserving diffeomorphism. -/
theorem nonempty_equiv (F : LinkHomology)
    (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (hg : X.sphere.orientation.Preserves Y.sphere.orientation g)
    (ht : X.link.IsMappedTo g Y.link) :
    Nonempty ((⨁ p, (F.obj X).part p) ≃+ ⨁ p, (F.obj Y).part p) := by
  obtain ⟨u⟩ := nonempty_iso g hg ht
  let v := F.mapIso u
  exact ⟨{ toFun := v.hom.toLinearMap
           invFun := v.inv.toLinearMap
           left_inv := fun x => congrArg (fun f => f.toLinearMap x) v.hom_inv_id
           right_inv := fun x => congrArg (fun f => f.toLinearMap x) v.inv_hom_id
           map_add' := map_add _ }⟩

/-- The class has no surface. -/
def IsVoid (f : X ⟶ Y) : Prop :=
  ∃ C : Cobordism X Y, Hom.mk C = f ∧ C.surface.carrier = ∅

/-- Isotopic cobordisms have no surface together. -/
theorem isVoid_mk (C : Cobordism X Y) : IsVoid (Hom.mk C) ↔ C.surface.carrier = ∅ := by
  refine ⟨fun ⟨C', h, h'⟩ => ?_, fun h => ⟨C, rfl, h⟩⟩
  obtain ⟨ψ, ⟨-, -, -, hc, -⟩, -⟩ := (mk_eq_mk_iff C' C).1 h
  rw [← hc, h', Set.image_empty]

/-- A composite has no surface if neither part has one. -/
theorem isVoid_comp (f : X ⟶ Y) (g : Y ⟶ Z) : IsVoid (f ≫ g) ↔ IsVoid f ∧ IsVoid g := by
  obtain ⟨C₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨C₂, rfl⟩ := Hom.exists_rep g
  obtain ⟨C, hC⟩ := C₁.exists_isGluing C₂
  refine (iff_of_eq (congrArg IsVoid (mk_comp_mk hC))).trans ?_
  obtain ⟨j₁, j₂, ⟨-, hc, -⟩, -⟩ := hC
  rw [isVoid_mk, isVoid_mk, isVoid_mk, hc, Set.union_empty_iff, Set.image_eq_empty,
    Set.image_eq_empty]

open Classical in
/-- The value `1` of the classes without a surface, and `0` of the others. -/
def value (f : X ⟶ Y) : ℤ := if IsVoid f then 1 else 0

/-- It is multiplicative. -/
theorem value_comp (f : X ⟶ Y) (g : Y ⟶ Z) : value (f ≫ g) = value f * value g := by
  unfold value
  rw [isVoid_comp]
  split_ifs <;> simp_all

/-- The value of the identity on the left. -/
theorem value_id_mul (f : X ⟶ Y) : value (𝟙 X) * value f = value f := by
  rw [← value_comp, Category.id_comp]

/-- The value of the identity on the right. -/
theorem value_mul_id (f : X ⟶ Y) : value f * value (𝟙 Y) = value f := by
  rw [← value_comp, Category.comp_id]

/-- The group of a link: the integers for the empty link, and zero for the others. -/
def group (X : LinkInSphere) : Submodule ℤ ℤ := Submodule.span ℤ {value (𝟙 X)}

/-- Multiplication by the value of a class. -/
def groupMap (f : X ⟶ Y) : group X →ₗ[ℤ] group Y :=
  (LinearMap.mulLeft ℤ (value f)).restrict fun x hx => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨value f * a, by
      rw [LinearMap.mulLeft_apply, smul_eq_mul, smul_eq_mul]
      linear_combination a * value_mul_id f - a * value_id_mul f⟩

/-- The link homology that sees whether there is a surface. -/
def voidHomology : LinkHomology where
  obj X := ⟨fun _ => ModuleCat.of ℤ (group X)⟩
  map f := ⟨DirectSum.lmap fun _ => groupMap f, 0, fun i x => by
    rw [add_zero]
    exact ⟨_, DirectSum.lmap_lof _ _ _⟩⟩
  map_id X := BigradedModule.Hom.ext (by
    refine Eq.trans (congrArg DirectSum.lmap (funext fun _ => ?_)) DirectSum.lmap_id
    ext ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change value (𝟙 X) * (a * value (𝟙 X)) = a * value (𝟙 X)
    linear_combination a * value_mul_id (𝟙 X))
  map_comp f g := BigradedModule.Hom.ext (by
    refine Eq.trans (congrArg DirectSum.lmap (funext fun _ => ?_)) (DirectSum.lmap_comp _ _)
    ext x
    change value (f ≫ g) * x = value g * (value f * x)
    rw [value_comp, mul_comm (value f), mul_assoc])

/-- Link homologies see the surfaces: there are cobordisms of the empty link in one 4-manifold with
different maps. -/
theorem exists_map_ne (X : LinkInSphere) (hX : X.link.tangents = ∅) :
    ∃ (F : LinkHomology) (C C' : Cobordism X X), C.space = C'.space ∧
      F.map (Hom.mk C) ≠ F.map (Hom.mk C') := by
  obtain ⟨C, C', h, hC, hC', -⟩ := CobordismSanity.exists_not_equiv X hX
  refine ⟨voidHomology, C, C', h, fun he => ?_⟩
  have h1 : value (Hom.mk C) = 1 := if_pos ((isVoid_mk C).2 hC)
  have h0 : value (Hom.mk C') = 0 := if_neg fun h => hC'.ne_empty ((isVoid_mk C').1 h)
  let x : group X := ⟨value (𝟙 X), Submodule.mem_span_singleton_self _⟩
  have key := fun f : X ⟶ X => DirectSum.lmap_lof (fun _ => groupMap f) (0 : ℤ × ℤ) x
  have h2 := congrArg (fun f : voidHomology.obj X ⟶ voidHomology.obj X => f.toLinearMap
    (lof ℤ (ℤ × ℤ) (fun _ => group X) 0 x)) he
  have h3 := congrArg Subtype.val (DirectSum.of_injective (β := fun _ : ℤ × ℤ => group X) 0
    ((key _).symm.trans (h2.trans (key _))))
  change value (Hom.mk C) * value (𝟙 X) = value (Hom.mk C') * value (𝟙 X) at h3
  rw [value_mul_id, value_mul_id, h1, h0] at h3
  exact one_ne_zero h3

/-- Zero maps are not functorial: if all maps of a link homology are zero, so are its groups. -/
theorem subsingleton_of_map_eq_zero (F : LinkHomology)
    (h : ∀ {X Y : LinkInSphere} (f : X ⟶ Y), (F.map f).toLinearMap = 0) (X : LinkInSphere) :
    Subsingleton (⨁ p, (F.obj X).part p) := by
  have h1 : ∀ x : ⨁ p, (F.obj X).part p, x = 0 := fun x => by
    have h1 := congrArg (fun f : F.obj X ⟶ F.obj X => f.toLinearMap x) (F.map_id X)
    simp only [h] at h1
    exact h1.symm
  exact ⟨fun x y => (h1 x).trans (h1 y).symm⟩

/-- The groups of a link homology may have torsion. -/
theorem exists_torsion : ∃ F : LinkHomology, ∀ X p, Nonempty ((F.obj X).part p ≃+ ZMod 2) :=
  ⟨(Functor.const LinkInSphere).obj ⟨fun _ => ModuleCat.of ℤ (ZMod 2)⟩, fun _ _ =>
    ⟨AddEquiv.refl _⟩⟩

end FurtherTheorems.LinksInSpheres.CategorySanity

end
