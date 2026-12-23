import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# The total category of a pseudofunctor with values in groupoids

A pseudofunctor with values in groupoids is the same as a category fibred in groupoids, its total
category. A transformation of pseudofunctors that is fully faithful on the fibres is fully faithful
on the total categories.

## Main results

* `CategoryTheory.Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget`: the total category is
  fibred in groupoids.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.full_map`,
  `CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map`: the functor of the total categories.
* `CategoryTheory.Limits.BinaryFan.nonempty_isLimit_map`: a criterion for a fully faithful functor
  to preserve a product.
-/

open CategoryTheory Limits Bicategory Opposite

noncomputable section

universe v u

namespace CategoryTheory

namespace Pseudofunctor.CoGrothendieck

variable {𝒮 : Type*} [Category* 𝒮] {F G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v, u}}

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- A morphism is the composite of one over an identity and of a cartesian lift. -/
theorem ι_map_comp_cartesianLift {a b : ∫ᶜ F} (f : a ⟶ b) :
    (ι F a.base).map f.fiber ≫ cartesianLift b.fiber f.base = f := by
  refine Hom.ext _ _ (Category.id_comp _) ?_
  change (f.fiber ≫ _) ≫ (F.map (𝟙 a.base).op.toLoc).toFunctor.map (𝟙 _) ≫
    (F.mapComp f.base.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app _ = _
  simp [F.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso, ← Cat.Hom₂.comp_app]

/-- The total category of a pseudofunctor with values in groupoids is fibred in groupoids. -/
theorem isFiberedInGroupoids_forget (h : ∀ T : 𝒮, IsGroupoid (F.obj (.mk (op T)))) :
    (forget F).IsFiberedInGroupoids where
  exists_lift {a R} f := ⟨_, cartesianLift a.fiber f, isHomLift_cartesianLift a.fiber f⟩
  isStronglyCartesian {a} := by
    rintro ⟨T, b⟩ f
    have := (h a.base).all_isIso f.fiber
    let e := (ι F a.base).map f.fiber
    have : (forget F).IsHomLift (𝟙 a.base) e := .map e
    have h₁ := isStronglyCartesian_homCartesianLift b f.base
    have h₂ : (forget F).IsStronglyCartesian (𝟙 a.base ≫ f.base) (e ≫ cartesianLift b f.base) :=
      @Functor.IsStronglyCartesian.comp _ _ _ _ (forget F) _ _ _ _ _ _ _ _ _ _ _ h₁
    rw [ι_map_comp_cartesianLift, Category.id_comp] at h₂
    exact h₂

variable (α : Pseudofunctor.StrongTrans F G)

theorem full_map (h : ∀ T, (α.app T).toFunctor.Full) : (map α).Full where
  map_surjective {a b} f := by
    obtain ⟨g, hg⟩ := (α.app ⟨op a.base⟩).toFunctor.map_surjective
      (f.fiber ≫ (α.naturality f.base.op.toLoc).inv.toNatTrans.app b.fiber)
    refine ⟨⟨f.base, g⟩, Hom.ext _ _ rfl ?_⟩
    change (α.app _).toFunctor.map g ≫
      (α.naturality f.base.op.toLoc).hom.toNatTrans.app b.fiber = f.fiber ≫ 𝟙 _
    rw [hg]
    exact (Category.assoc _ _ _).trans (congrArg (f.fiber ≫ ·)
      congr(($((α.naturality f.base.op.toLoc).inv_hom_id)).toNatTrans.app b.fiber))

theorem faithful_map (h : ∀ T, (α.app T).toFunctor.Faithful) : (map α).Faithful where
  map_injective {a b} f g e := by
    obtain ⟨h₁, h₂⟩ := (Hom.ext_iff _ _).1 e
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    obtain rfl : f₁ = g₁ := h₁
    refine congrArg (Hom.mk f₁) ((α.app _).toFunctor.map_injective ?_)
    rw [← cancel_mono ((α.naturality f₁.op.toLoc).hom.toNatTrans.app b.fiber)]
    exact h₂.trans (Category.comp_id _)

/-- If the target has its values in groupoids, every object with a morphism to one in the image is
isomorphic to one in the image. -/
theorem nonempty_iso_map_obj (h : ∀ T : 𝒮, IsGroupoid (G.obj (.mk (op T)))) {a : ∫ᶜ F} {b : ∫ᶜ G}
    (f : b ⟶ (map α).obj a) :
    Nonempty (b ≅ (map α).obj (domainCartesianLift a.fiber f.base)) := by
  have := isFiberedInGroupoids_forget h
  obtain ⟨e, he, -⟩ := Functor.exists_lift_of_fibered (p := forget G)
    ((map α).map (cartesianLift a.fiber f.base)) f (𝟙 _) (Category.id_comp _)
  have : IsIso ((forget G).map e) := by
    rw [he]
    exact inferInstanceAs (IsIso (𝟙 b.base))
  exact ⟨@asIso _ _ _ _ e (Functor.isIso_of_isIso_map (p := forget G) e)⟩

end Pseudofunctor.CoGrothendieck

namespace Limits

variable {C D : Type*} [Category* C] [Category* D] {x y c : C} {a : c ⟶ x} {b : c ⟶ y}

/-- An object with two morphisms is a product if and only if every pair of morphisms factors
uniquely. -/
theorem BinaryFan.nonempty_isLimit_iff : Nonempty (IsLimit (BinaryFan.mk a b)) ↔
    ∀ (z : C) (u : z ⟶ x) (v : z ⟶ y), ∃! m : z ⟶ c, m ≫ a = u ∧ m ≫ b = v := by
  refine ⟨fun ⟨h⟩ z u v ↦ ?_, fun h ↦ ⟨BinaryFan.isLimitMk (fun s ↦ (h _ s.fst s.snd).choose)
    (fun s ↦ (h _ s.fst s.snd).choose_spec.1.1) (fun s ↦ (h _ s.fst s.snd).choose_spec.1.2)
    fun s m h₁ h₂ ↦ (h _ s.fst s.snd).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩
  obtain ⟨m, h₁, h₂⟩ := BinaryFan.IsLimit.lift' h u v
  exact ⟨m, ⟨h₁, h₂⟩,
    fun n hn ↦ BinaryFan.IsLimit.hom_ext h (hn.1.trans h₁.symm) (hn.2.trans h₂.symm)⟩

/-- A fully faithful functor preserves the product of two objects, if all objects with a morphism to
the image of one of them are in the image. -/
theorem BinaryFan.nonempty_isLimit_map (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : ∀ {z : D}, (z ⟶ F.obj x) → ∃ z', Nonempty (z ≅ F.obj z'))
    (h : Nonempty (IsLimit (BinaryFan.mk a b))) :
    Nonempty (IsLimit (BinaryFan.mk (F.map a) (F.map b))) := by
  rw [BinaryFan.nonempty_isLimit_iff] at h ⊢
  intro z u v
  obtain ⟨z, ⟨e⟩⟩ := hF u
  obtain ⟨u', hu⟩ := F.map_surjective (e.inv ≫ u)
  obtain ⟨v', hv⟩ := F.map_surjective (e.inv ≫ v)
  obtain ⟨m, ⟨rfl, rfl⟩, hm⟩ := h z u' v'
  refine ⟨e.hom ≫ F.map m, ⟨?_, ?_⟩, fun n ⟨hn, hn'⟩ ↦ ?_⟩
  · rw [Category.assoc, ← F.map_comp, hu, e.hom_inv_id_assoc]
  · rw [Category.assoc, ← F.map_comp, hv, e.hom_inv_id_assoc]
  · obtain ⟨n', hn''⟩ := F.map_surjective (e.inv ≫ n)
    rw [← hm n' ⟨F.map_injective ?_, F.map_injective ?_⟩, hn'', e.hom_inv_id_assoc]
    · rw [F.map_comp, hn'', hu, Category.assoc, hn]
    · rw [F.map_comp, hn'', hv, Category.assoc, hn']

end Limits

end CategoryTheory
