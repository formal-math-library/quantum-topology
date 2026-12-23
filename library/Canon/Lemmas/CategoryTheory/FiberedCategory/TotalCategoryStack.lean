import Canon.Lemmas.CategoryTheory.FiberedCategory.StackDescent
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategory
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategoryGlue
import Canon.Lemmas.FurtherNotions.SieveDescent.Family
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# The total category of a stack

A pseudofunctor with values in groupoids is a stack if and only if its total category is a stack in
groupoids.

## Main results

* `CategoryTheory.Pseudofunctor.CoGrothendieck.isStackInGroupoids_forget`: the total category of a
  stack.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.isStackInGroupoids_forget_iff`: the equivalence.
-/

open CategoryTheory Functor Opposite Bicategory

noncomputable section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open FurtherNotions.SieveDescent

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {S : C} {R : Sieve S}

/-- The comparison maps of the descent data of an object over the base. -/
theorem comparison_ofObj (N : F.obj ⟨op S⟩) {a b : R.arrows.category} (g : a ⟶ b) :
    comparison (DescentData.ofObj N) g = (F.mapComp' b.obj.hom.op.toLoc g.hom.left.op.toLoc
      a.obj.hom.op.toLoc (congrArg (·.op.toLoc) (Over.w g.hom))).inv.toNatTrans.app N := by
  have h : (F.mapComp' a.obj.hom.op.toLoc (𝟙 a.obj.left).op.toLoc
      a.obj.hom.op.toLoc).hom.toNatTrans.app N ≫ (idIso F _).hom = 𝟙 _ :=
    (congrArg (· ≫ (idIso F _).hom) (mapComp'_comp_id_hom_app F a.obj.hom.op.toLoc N)).trans
      (Cat.Hom.inv_hom_id_toNatTrans_app _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))

/-- Objects of a stack over the members of a covering sieve, with compatible isomorphisms between
their restrictions, are the restrictions of an object over the base. -/
theorem exists_object_of_family [F.IsStack J] (hR : R ∈ J S)
    {M : ∀ a : R.arrows.category, F.obj ⟨op a.obj.left⟩}
    (τ : ∀ {a b : R.arrows.category} (g : a ⟶ b),
      M a ⟶ (F.map g.hom.left.op.toLoc).toFunctor.obj (M b))
    [∀ {a b : R.arrows.category} (g : a ⟶ b), IsIso (τ g)]
    (hτ : ∀ {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c),
      homMk g.hom.left (τ g) ≫ homMk h.hom.left (τ h) = homMk (g ≫ h).hom.left (τ (g ≫ h))) :
    ∃ (N : F.obj ⟨op S⟩) (φ : ∀ a, M a ⟶ (F.map a.obj.hom.op.toLoc).toFunctor.obj N),
      ∀ {a b : R.arrows.category} (g : a ⟶ b),
        homMk g.hom.left (τ g) ≫ homMk b.obj.hom (φ b) = homMk a.obj.hom (φ a) := by
  let θ {a b : R.arrows.category} (g : a ⟶ b) :
      (F.map g.hom.left.op.toLoc).toFunctor.obj (M b) ⟶ M a := inv (τ g)
  have hθ {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c) :
      θ (g ≫ h) = (F.mapComp' h.hom.left.op.toLoc g.hom.left.op.toLoc
        (g ≫ h).hom.left.op.toLoc rfl).hom.toNatTrans.app (M c) ≫
      (F.map g.hom.left.op.toLoc).toFunctor.map (θ h) ≫ θ g := by
    have e := homMk_injective _ ((homMk_comp_homMk _ _ _ rfl _ _).symm.trans (hτ g h))
    refine (IsIso.eq_inv_of_hom_inv_id ?_).symm
    rw [← e]
    simp [θ]
  have := IsStack.essSurj_of_sieve F R hR
  let e := (F.toDescentData fun a : R.arrows.category ↦ a.obj.hom).objObjPreimageIso
    (descentData θ hθ)
  refine ⟨_, fun a ↦ e.inv.hom a, fun {a b} g ↦ ?_⟩
  have h₁ := comparison_naturality e.inv g
  rw [comparison_descentData] at h₁
  refine (homMk_comp_homMk _ _ _ (Over.w g.hom) _ _).trans (congrArg (homMk a.obj.hom) ?_)
  rw [← comparison_ofObj]
  exact (congrArg (τ g ≫ ·) h₁).trans (IsIso.hom_inv_id_assoc (τ g) _)

/-- **The objects of the total category of a stack in groupoids glue.** -/
theorem gluesObj_forget (hF : ∀ T, IsGroupoid (F.obj ⟨op T⟩)) [F.IsStack J] :
    (forget F).GluesObj J := by
  intro S R hR D hD _
  have := isFiberedInGroupoids_forget hF
  -- replace the objects of the family by isomorphic ones over the members of the sieve
  let e (a : R.arrows.category) : a.obj.left ⟶ (D.obj a).base := eqToHom (congr_obj hD a).symm
  let M (a : R.arrows.category) : F.obj ⟨op a.obj.left⟩ :=
    (F.map (e a).op.toLoc).toFunctor.obj (D.obj a).fiber
  let c (a : R.arrows.category) : (⟨a.obj.left, M a⟩ : ∫ᶜ F) ⟶ D.obj a :=
    cartesianLift (D.obj a).fiber (e a)
  have (a : R.arrows.category) : IsIso (c a) := by
    have : IsIso ((forget F).map (c a)) :=
      inferInstanceAs (IsIso (eqToHom (congr_obj hD a).symm))
    exact isIso_of_isIso_map (p := forget F) (c a)
  have h₁ {a b : R.arrows.category} (g : a ⟶ b) :
      ∃ τ : M a ⟶ (F.map g.hom.left.op.toLoc).toFunctor.obj (M b),
        homMk g.hom.left τ ≫ c b = c a ≫ D.map g := by
    obtain ⟨⟨f, τ⟩, ⟨hf, h⟩, -⟩ := existsUnique_lift (D.obj b).fiber (e b) (c a ≫ D.map g)
      g.hom.left ((congrArg (e a ≫ ·) (congr_hom hD g)).trans
        ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)))
    obtain rfl : f = g.hom.left := hf
    exact ⟨τ, h⟩
  choose τ hτ using @h₁
  have {a b : R.arrows.category} (g : a ⟶ b) : IsIso (τ g) := (hF _).all_isIso _
  obtain ⟨N, φ, hφ⟩ := exists_object_of_family hR τ fun {a b c'} g h ↦ by
    rw [← cancel_mono (c c'), Category.assoc, hτ, hτ, ← Category.assoc, hτ, Category.assoc,
      D.map_comp]
  refine ⟨⟨S, N⟩, rfl, fun a ↦ inv (c a) ≫ homMk a.obj.hom (φ a), fun a ↦ ?_,
    fun a ↦ IsFiberedInGroupoids.isStronglyCartesian _, fun {a b} g ↦ ?_⟩
  · have h : (forget F).map (inv (c a)) = eqToHom (congr_obj hD a) :=
      ((forget F).map_inv (c a)).trans (inv_eqToHom (congr_obj hD a).symm)
    exact (congrArg (· ≫ a.obj.hom) h).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · change D.map g ≫ inv (c b) ≫ homMk b.obj.hom (φ b) = inv (c a) ≫ homMk a.obj.hom (φ a)
    rw [← hφ g, ← Category.assoc, IsIso.eq_inv_comp, ← Category.assoc, ← Category.assoc, ← hτ,
      Category.assoc (homMk _ _), IsIso.hom_inv_id, Category.comp_id]

/-- **The total category of a stack in groupoids is a stack in groupoids.** -/
theorem isStackInGroupoids_forget (hF : ∀ T, IsGroupoid (F.obj ⟨op T⟩)) (J : GrothendieckTopology C)
    [F.IsStack J] : (forget F).IsStackInGroupoids J :=
  have := isFiberedInGroupoids_forget hF
  isStackInGroupoids_of_descent (gluesHom_forget J) (gluesObj_forget hF)

/-- Isomorphisms that respect the comparison maps of descent data are an isomorphism of descent
data. -/
def isoOfComparison {D D' : F.DescentData fun a : R.arrows.category ↦ a.obj.hom}
    (e : ∀ a, D.obj a ≅ D'.obj a) (he : ∀ {a b : R.arrows.category} (g : a ⟶ b),
      (F.map g.hom.left.op.toLoc).toFunctor.map (e b).hom ≫ comparison D' g =
        comparison D g ≫ (e a).hom) : D ≅ D' :=
  DescentData.isoMk e fun Y q a b f g hf hg ↦ by
    have h := map_transition (comparison D) (comparison D') (fun a ↦ (e a).hom) he
      (arrow (a := point q f hf) f hf) (arrow (a := point q f hf) g hg)
    rw [transition_comparison, transition_comparison] at h
    exact h

theorem exists_homMk_eq {X Y : C} {M : F.obj ⟨op X⟩} {N : F.obj ⟨op Y⟩}
    {m : (⟨X, M⟩ : ∫ᶜ F) ⟶ ⟨Y, N⟩} {f : X ⟶ Y} (h : m.base = f) : ∃ τ, homMk f τ = m := by
  subst h
  exact ⟨m.fiber, rfl⟩

theorem homMk_comp_homMk_id {X : C} {L : F.obj ⟨op X⟩} {M N : F.obj ⟨op S⟩} (g : X ⟶ S)
    (m : L ⟶ (F.map g.op.toLoc).toFunctor.obj M) (k : M ⟶ (F.map (𝟙 S).op.toLoc).toFunctor.obj N) :
    homMk g m ≫ homMk (𝟙 S) k =
      homMk g (m ≫ (F.map g.op.toLoc).toFunctor.map (k ≫ (idIso F N).hom)) := by
  refine (homMk_comp_homMk _ _ _ (Category.comp_id g) _ _).trans (congrArg (homMk g) ?_)
  rw [Functor.map_comp]
  exact congrArg (m ≫ _ ≫ ·) (mapComp'_inv_app_id g N)

/-- Morphisms of descent data come from a unique morphism, if the morphisms of the total category
glue. -/
theorem existsUnique_map_eq (hm : (forget F).GluesHom J) (hR : R ∈ J S) {M N : F.obj ⟨op S⟩}
    (ψ : DescentData.ofObj (f := fun a : R.arrows.category ↦ a.obj.hom) M ⟶ DescentData.ofObj N) :
    ∃! φ : M ⟶ N, ∀ a : R.arrows.category,
      (F.map a.obj.hom.op.toLoc).toFunctor.map φ = ψ.hom a := by
  let x {X : C} (f : X ⟶ S) (hf : R f) : (F.map f.op.toLoc).toFunctor.obj M ⟶
    (F.map f.op.toLoc).toFunctor.obj N := ψ.hom (R.arrows.categoryMk f hf)
  have hx {X' X : C} (g : X' ⟶ X) (f : X ⟶ S) (hf : R f) :
      (F.map g.op.toLoc).toFunctor.map (x f hf) ≫
          (F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).inv.toNatTrans.app N =
        (F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).inv.toNatTrans.app M ≫
          x (g ≫ f) (R.downward_closed hf g) := by
    have h := comparison_naturality ψ (arrow (a := R.arrows.categoryMk (g ≫ f)
      (R.downward_closed hf g)) (b := R.arrows.categoryMk f hf) g rfl)
    rw [comparison_ofObj, comparison_ofObj] at h
    exact h
  obtain ⟨⟨b, k⟩, ⟨hk, hk'⟩, hu⟩ := hm (a := ⟨S, M⟩) (b := ⟨S, N⟩) (𝟙 S) R hR
    (fun c φ h ↦ homMk φ.base (φ.fiber ≫ x φ.base h))
    (fun c φ h ↦ (Category.comp_id _).symm) fun c c' χ φ h ↦ by
      have h' : (χ ≫ φ).fiber = _ := homMk_injective _ (homMk_comp_homMk _ _ _ rfl χ.fiber φ.fiber)
      refine (homMk_comp_homMk _ _ _ rfl χ.fiber _).trans (congrArg (homMk _) ?_)
      rw [Functor.map_comp, Category.assoc, h', Category.assoc, Category.assoc]
      exact congrArg (χ.fiber ≫ (F.map χ.base.op.toLoc).toFunctor.map φ.fiber ≫ ·) (hx _ _ h)
  obtain rfl : b = 𝟙 S := hk
  refine ⟨k ≫ (idIso F N).hom, fun a ↦ ?_, fun φ h ↦ ?_⟩
  · have h := (homMk_comp_homMk_id a.obj.hom (𝟙 _) k).symm.trans
      (hk' _ (cartesianLift M a.obj.hom) a.property)
    exact (cancel_epi _).1 (homMk_injective _ h)
  · rw [← Iso.comp_inv_eq]
    refine homMk_injective _ (hu (homMk (𝟙 S) (φ ≫ (idIso F N).inv)) ⟨rfl, fun c χ hχ ↦ ?_⟩)
    refine (homMk_comp_homMk_id χ.base χ.fiber _).trans ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (homMk χ.base) (congrArg (χ.fiber ≫ ·) (h (R.arrows.categoryMk χ.base hχ)))

/-- Descent data come from an object over the base, if the objects of the total category glue. -/
theorem nonempty_iso_ofObj (hF : ∀ T, IsGroupoid (F.obj ⟨op T⟩)) (ho : (forget F).GluesObj J)
    (hR : R ∈ J S) (D : F.DescentData fun a : R.arrows.category ↦ a.obj.hom) :
    ∃ N, Nonempty (DescentData.ofObj N ≅ D) := by
  have := isFiberedInGroupoids_forget hF
  let E : R.arrows.category ⥤ ∫ᶜ F :=
    { obj a := ⟨a.obj.left, D.obj a⟩
      map g := homMk g.hom.left (inv (comparison D g))
      map_id a := congrArg (homMk (𝟙 a.obj.left)) (IsIso.inv_eq_of_hom_inv_id ((congrArg (· ≫ _)
        (apply_id (comparison D) comparison_comp a)).trans (idIso F (D.obj a)).hom_inv_id))
      map_comp {a b c} g h := by
        refine Eq.trans (congrArg (homMk _) ?_) (homMk_comp_homMk _ _ _ rfl _ _).symm
        refine IsIso.inv_eq_of_hom_inv_id ?_
        rw [comparison_comp]
        simp }
  obtain ⟨⟨S', N⟩, (rfl : S' = S), φ, hφ, -, hnat⟩ := ho R hR E rfl
    fun _ _ _ ↦ IsFiberedInGroupoids.isStronglyCartesian _
  have h (a : R.arrows.category) :
      ∃ τ : D.obj a ⟶ (F.map a.obj.hom.op.toLoc).toFunctor.obj N, homMk a.obj.hom τ = φ a :=
    exists_homMk_eq ((hφ a).trans ((Category.id_comp _).trans (Category.comp_id _)))
  choose τ hτ using h
  have (a : R.arrows.category) : IsIso (τ a) := (hF _).all_isIso _
  refine ⟨N, ⟨(isoOfComparison (D := D) (D' := DescentData.ofObj N)
    (fun a ↦ @asIso _ _ _ _ (τ a) (this a)) fun {a b} g ↦ ?_).symm⟩⟩
  rw [comparison_ofObj]
  have h := hnat g
  rw [← hτ, ← hτ] at h
  exact (IsIso.inv_comp_eq _).1
    (homMk_injective _ ((homMk_comp_homMk _ _ _ (Over.w g.hom) _ _).symm.trans h))

/-- **Stacks and total categories**: a pseudofunctor with values in groupoids is a stack if and only
if its total category is a stack in groupoids. -/
theorem isStackInGroupoids_forget_iff (hF : ∀ T, IsGroupoid (F.obj ⟨op T⟩)) :
    (forget F).IsStackInGroupoids J ↔ F.IsStack J := by
  refine ⟨fun h ↦ .of_isStackFor fun S R hR ↦ ⟨?_⟩, fun h ↦ isStackInGroupoids_forget hF J⟩
  exact {
    faithful := ⟨fun {M N} φ φ' e ↦ (existsUnique_map_eq h.gluesHom hR
      ((F.toDescentData _).map φ)).unique (fun _ ↦ rfl) fun a ↦ congr(($e).hom a).symm⟩
    full := ⟨fun ψ ↦
      have ⟨φ, hφ, _⟩ := existsUnique_map_eq h.gluesHom hR ψ
      ⟨φ, DescentData.hom_ext hφ⟩⟩
    essSurj := ⟨nonempty_iso_ofObj hF h.gluesObj hR⟩ }

end CategoryTheory.Pseudofunctor.CoGrothendieck
