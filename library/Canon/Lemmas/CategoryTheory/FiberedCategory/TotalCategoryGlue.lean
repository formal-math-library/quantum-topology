import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Morphisms of the total category of a prestack glue

## Main results

* `CategoryTheory.Pseudofunctor.CoGrothendieck.gluesHom_forget`: if the morphisms between the
  restrictions of two objects of a pseudofunctor form sheaves, then the morphisms of its total
  category glue uniquely along covering sieves.
-/

open CategoryTheory Functor Opposite Bicategory

noncomputable section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

section

variable {X Y Z : C} {M : F.obj ⟨op X⟩} {N : F.obj ⟨op Y⟩} {P : F.obj ⟨op Z⟩}

/-- A morphism of the total category, given by a morphism of the base and one of the fibre. -/
def homMk (f : X ⟶ Y) (m : M ⟶ (F.map f.op.toLoc).toFunctor.obj N) :
    (⟨X, M⟩ : ∫ᶜ F) ⟶ ⟨Y, N⟩ :=
  ⟨f, m⟩

theorem homMk_injective (f : X ⟶ Y) : Function.Injective (homMk (M := M) (N := N) f) :=
  fun _ _ h ↦ (Hom.congr h).trans (Category.comp_id _)

theorem homMk_comp_homMk (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h)
    (m : M ⟶ (F.map f.op.toLoc).toFunctor.obj N) (n : N ⟶ (F.map g.op.toLoc).toFunctor.obj P) :
    homMk f m ≫ homMk g n = homMk h (m ≫ (F.map f.op.toLoc).toFunctor.map n ≫
      (F.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc (by subst w; rfl)).inv.toNatTrans.app P) := by
  subst w
  exact congrArg (fun e ↦ homMk (f ≫ g) (m ≫ (F.map f.op.toLoc).toFunctor.map n ≫
    e.inv.toNatTrans.app P)) (F.mapComp'_eq_mapComp g.op.toLoc f.op.toLoc).symm

end

variable {S S' U U' : C} {M N : F.obj ⟨op S⟩}

variable (M) in
/-- The morphism from the restriction along a composite to the restriction along the second map. -/
def restrictionMap (f : U ⟶ S) (u : U' ⟶ U) (f' : U' ⟶ S) (h : u ≫ f = f') :
    domainCartesianLift M f' ⟶ domainCartesianLift M f :=
  homMk u ((F.mapComp' f.op.toLoc u.op.toLoc f'.op.toLoc (by subst h; rfl)).hom.toNatTrans.app M)

theorem restrictionMap_comp_homMk (f : U ⟶ S) (u : U' ⟶ U) (f' : U' ⟶ S) (h : u ≫ f = f')
    (φ : (F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N) :
    restrictionMap M f u f' h ≫ homMk f φ = homMk f' (pullHom φ u f' f') :=
  homMk_comp_homMk u f f' h _ _

set_option backward.isDefEq.respectTransparency false in
theorem restrictionMap_comp_cartesianLift (f : U ⟶ S) (u : U' ⟶ U) (f' : U' ⟶ S) (h : u ≫ f = f') :
    restrictionMap M f u f' h ≫ cartesianLift M f = cartesianLift M f' := by
  refine (restrictionMap_comp_homMk f u f' h (𝟙 _)).trans (congrArg (homMk f') ?_)
  simp [pullHom, ← Cat.Hom₂.comp_app]

/-- A morphism over a composite factors uniquely through a restriction of the target. -/
theorem existsUnique_lift (B : F.obj ⟨op S'⟩) (g : S ⟶ S') {c : ∫ᶜ F}
    (χ : c ⟶ (⟨S', B⟩ : ∫ᶜ F)) (w : c.base ⟶ S) (h : χ.base = w ≫ g) :
    ∃! χ' : c ⟶ domainCartesianLift B g, χ'.base = w ∧ χ' ≫ cartesianLift B g = χ := by
  have := isStronglyCartesian_homCartesianLift B g
  have : IsHomLift (forget F) χ.base χ := IsHomLift.map (forget F) χ
  obtain ⟨χ', ⟨h₁, h₂⟩, h₃⟩ := IsStronglyCartesian.universal_property (forget F) g
    (cartesianLift B g) w χ.base h χ
  refine ⟨χ', ⟨?_, h₂⟩, fun χ'' ⟨e₁, e₂⟩ ↦ h₃ χ'' ⟨e₁ ▸ IsHomLift.map (forget F) χ'', e₂⟩⟩
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) c (domainCartesianLift B g) w χ' h₁).symm

/-- The morphisms from a restriction are given by the morphisms between restrictions. -/
theorem existsUnique_homMk (B : F.obj ⟨op S'⟩) (g : S ⟶ S') (f : U ⟶ S)
    (χ : domainCartesianLift M f ⟶ (⟨S', B⟩ : ∫ᶜ F)) (h : χ.base = f ≫ g) :
    ∃! φ, homMk (N := (F.map g.op.toLoc).toFunctor.obj B) f φ ≫ cartesianLift B g = χ := by
  obtain ⟨⟨b, φ⟩, ⟨hb, h₁⟩, h₂⟩ := existsUnique_lift B g χ f h
  obtain rfl : f = b := hb.symm
  exact ⟨φ, h₁, fun φ' h' ↦ homMk_injective _ (h₂ (homMk f φ') ⟨rfl, h'⟩)⟩

/-- **The morphisms of the total category of a prestack glue.** -/
theorem gluesHom_forget (J : GrothendieckTopology C) [F.IsPrestack J] :
    (forget F).GluesHom J := by
  rintro ⟨S, A⟩ ⟨S', B⟩ (g : S ⟶ S') (R : Sieve S) (hR : R ∈ J S) m hm hm'
  let a₀ := cartesianLift A (𝟙 S)
  have := isStronglyCartesian_homCartesianLift A (𝟙 S)
  have : IsIso a₀ := IsStronglyCartesian.isIso_of_base_isIso (forget F) (𝟙 S) _
  have hmc {c : ∫ᶜ F} {φ φ' : c ⟶ ⟨S, A⟩} (h : φ = φ') (hφ : R φ.base) (hφ' : R φ'.base) :
      m c φ hφ = m c φ' hφ' := by
    subst h
    rfl
  -- the family as a family of sections of the sheaf of morphisms
  choose x hx hx' using fun (U : C) (f : U ⟶ S) (hf : R f) ↦
    existsUnique_homMk B g f (m _ (cartesianLift A f) hf) (hm _ _ _)
  have hxc {U U' : C} (f : U ⟶ S) (hf : R f) (u : U' ⟶ U) (f' : U' ⟶ S) (h : u ≫ f = f')
      (hf' : R f') : pullHom (x U f hf) u f' f' = x U' f' hf' := by
    refine hx' _ _ _ _ ?_
    dsimp only
    rw [← restrictionMap_comp_homMk f u f' h, Category.assoc, hx]
    exact (hm' _ _ _ _ _).trans (hmc (restrictionMap_comp_cartesianLift f u f' h) _ _)
  have hR' : (Sieve.overEquiv (Over.mk (𝟙 S))).symm R ∈ J.over S (Over.mk (𝟙 S)) := by
    rwa [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
  have hR'' {T : Over S} {t : T ⟶ Over.mk (𝟙 S)}
      (ht : (Sieve.overEquiv (Over.mk (𝟙 S))).symm R t) : R T.hom :=
    ((Category.comp_id _).symm.trans (Over.w t) : t.left = T.hom) ▸ ht
  obtain ⟨s, hs, hs'⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 (IsPrestack.isSheaf J A
    ((F.map g.op.toLoc).toFunctor.obj B)) _ hR' (fun T t ht ↦ x T.left T.hom (hR'' ht))
    ((Presieve.compatible_iff_sieveCompatible _).2 fun T T' t u ht ↦
      (hxc T.hom (hR'' ht) u.left T'.hom (Over.w u) _).symm)
  have hi : (inv a₀).base = 𝟙 S :=
    (Category.id_comp _).symm.trans (congrArg Hom.base (IsIso.hom_inv_id a₀))
  refine ⟨inv a₀ ≫ homMk (𝟙 S) s ≫ cartesianLift B g, ⟨?_, ?_⟩, ?_⟩
  · change (inv a₀).base ≫ 𝟙 S ≫ g = g
    rw [hi, Category.id_comp, Category.id_comp]
  · intro c φ hφ
    obtain ⟨θ, ⟨-, hθ⟩, -⟩ := existsUnique_lift A φ.base φ (𝟙 _) (Category.id_comp _).symm
    have h₁ : pullHom s φ.base φ.base φ.base = x _ φ.base hφ :=
      hs (Over.homMk φ.base : Over.mk φ.base ⟶ Over.mk (𝟙 S)) hφ
    have h₂ : φ ≫ inv a₀ = θ ≫ restrictionMap A (𝟙 S) φ.base φ.base (Category.comp_id _) := by
      rw [IsIso.comp_inv_eq, Category.assoc, restrictionMap_comp_cartesianLift, hθ]
    rw [← Category.assoc, h₂, Category.assoc, ← Category.assoc (restrictionMap _ _ _ _ _),
      restrictionMap_comp_homMk, h₁]
    exact (congrArg (θ ≫ ·) (hx _ _ hφ)).trans ((hm' _ _ _ _ _).trans (hmc hθ _ _))
  · rintro n' ⟨hn, hn'⟩
    obtain ⟨s', h₁, -⟩ := existsUnique_homMk B g (𝟙 S) (a₀ ≫ n') (congrArg (𝟙 S ≫ ·) hn)
    rw [← hs' s' fun T t ht ↦ hx' _ _ (hR'' ht) _ ?_]
    · exact ((IsIso.inv_comp_eq _).2 h₁).symm
    · refine (congrArg (· ≫ cartesianLift B g) (restrictionMap_comp_homMk (𝟙 S) t.left T.hom
        (Over.w t) s').symm).trans ?_
      rw [Category.assoc, h₁, ← Category.assoc, restrictionMap_comp_cartesianLift]
      exact hn' _ _ _

end CategoryTheory.Pseudofunctor.CoGrothendieck
