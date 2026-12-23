import Canon.Lemmas.ComplementaryLemmas.ClassifyingStack.Glue
import Mathlib.Algebra.Group.Action.TransferInstance
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Descent for torsors

Torsors under a sheaf of groups `𝒢` on any site form a stack. The torsor glued from a
descent datum has as sections the compatible families of sections; `𝒢` acts simply transitively on
them, so they form a small set.

## Main definitions

* `ComplementaryLemmas.SheafTorsor.gluedTorsor`: the torsor glued from a descent datum.

## Main results

* `ComplementaryLemmas.SheafTorsor.isStack`: **torsors under a sheaf of groups form a stack.**
-/

noncomputable section

universe t w v u

open CategoryTheory Bicategory Opposite CategoryTheory.PresheafOfGroups Pseudofunctor

namespace ComplementaryLemmas.SheafTorsor

attribute [local instance] groupoid mulActionSections

/-- Compatible sections of a sheaf over the objects of a cover dense subcategory which map to `T`
come from a section over `T`. -/
theorem exists_section {W D : Type*} [Category* W] [Category* D] {K : GrothendieckTopology D}
    (G : W ⥤ D) [G.IsCoverDense K] {ℱ : Dᵒᵖ ⥤ Type*} (hℱ : Presheaf.IsSheaf K ℱ) {T : D}
    (x : ∀ Y (_ : G.obj Y ⟶ T), ℱ.obj (op (G.obj Y)))
    (hx : ∀ {Y Z} (g : G.obj Z ⟶ G.obj Y) (c : G.obj Y ⟶ T), ℱ.map g.op (x Y c) = x Z (g ≫ c)) :
    ∃ t, ∀ Y c, ℱ.map c.op t = x Y c := by
  let π (p : Σ Y, (G.obj Y ⟶ T)) : G.obj p.1 ⟶ T := p.2
  have h : Presieve.IsSheafFor ℱ (Presieve.ofArrows _ π) := by
    rw [Presieve.isSheafFor_iff_generate]
    refine (isSheaf_iff_isSheaf_of_type _ _).1 hℱ _
      (K.superset_covering ?_ (G.is_cover_of_isCoverDense K T))
    rintro Z _ ⟨⟨Y, a, c, rfl⟩⟩
    exact ⟨_, a, c, .mk (⟨Y, c⟩ : Σ Y, (G.obj Y ⟶ T)), rfl⟩
  obtain ⟨t, ht, -⟩ := Presieve.isSheafFor_arrows_iff _ _ |>.1 h (fun p ↦ x p.1 p.2)
    (fun p q Z a b hab ↦ Functor.IsCoverDense.ext G ⟨ℱ, hℱ⟩ Z fun Y c ↦ by
      change ℱ.map c.op (ℱ.map a.op _) = ℱ.map c.op (ℱ.map b.op _)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hx, hx,
        Category.assoc, Category.assoc]
      exact congrArg (fun k ↦ x Y (c ≫ k)) hab)
  exact ⟨t, fun Y c ↦ ht ⟨Y, c⟩⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

section Glue

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (D : (pseudofunctor J 𝒢).DescentData f)

/-- The action of the sections of `𝒢` on the compatible families. -/
@[implicit_reducible]
def mulActionGlued (T : (Over S)ᵒᵖ) :
    MulAction (((Over.forget S).op ⋙ 𝒢).obj T) ((glued D).obj T) where
  smul γ s := ⟨fun Y c ↦ (show 𝒢.obj (op Y.2.left) from 𝒢.map (Quiver.Hom.op c.left) γ) • s.1 Y c,
    fun Y Z g c ↦ by
      rw [transition_smul, s.2]
      exact congrArg₂ _ (ConcreteCategory.congr_hom (𝒢.map_comp (Quiver.Hom.op c.left)
        (Quiver.Hom.op g.left)) γ).symm rfl⟩
  one_smul s := Subtype.ext (funext₂ fun Y c ↦
    (congrArg₂ _ (map_one (𝒢.map (Quiver.Hom.op c.left)).hom) rfl).trans (one_smul _ (s.1 Y c)))
  mul_smul γ γ' s := Subtype.ext (funext₂ fun Y c ↦
    (congrArg₂ _ (map_mul (𝒢.map (Quiver.Hom.op c.left)).hom γ γ') rfl).trans
      (mul_smul _ _ (s.1 Y c)))

attribute [local instance] mulActionGlued

/-- The restriction of compatible families is equivariant. -/
theorem map_smul_glued {T T' : (Over S)ᵒᵖ} (k : T ⟶ T') (γ : ((Over.forget S).op ⋙ 𝒢).obj T)
    (s : (glued D).obj T) : (glued D).map k (γ • s) =
      (((Over.forget S).op ⋙ 𝒢).map k).hom γ • (glued D).map k s :=
  Subtype.ext (funext₂ fun _ c ↦ congrArg₂ _ (ConcreteCategory.congr_hom
    (𝒢.map_comp k.unop.left.op (Quiver.Hom.op c.left)) γ) rfl)

/-- The sections of `𝒢` act simply transitively on the compatible families. -/
theorem existsUnique_smul_glued (hf : Sieve.ofArrows X f ∈ J S)
    (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) {T : (Over S)ᵒᵖ} (s s' : (glued D).obj T) :
    ∃! γ : ((Over.forget S).op ⋙ 𝒢).obj T, γ • s = s' := by
  have := isCoverDense_membersFunctor hf
  have h := (Over.forget S).op_comp_isSheaf (J.over S) J ⟨𝒢 ⋙ forget GrpCat, h𝒢⟩
  choose γ hγ hγ' using fun (Y : Members f) (c : (membersFunctor f).obj Y ⟶ T.unop) ↦
    existsUnique_smul (s.1 Y c) (s'.1 Y c)
  obtain ⟨δ, hδ⟩ := exists_section (membersFunctor f) h γ fun {Y Z} g c ↦ hγ' Z (g ≫ c) _ (by
    change (show 𝒢.obj (op Z.2.left) from 𝒢.map (Quiver.Hom.op g.left) (γ Y c)) • _ = _
    rw [← s.2, ← s'.2, ← transition_smul, hγ])
  refine ⟨δ, Subtype.ext (funext₂ fun Y c ↦ ?_), fun δ' hδ' ↦ ?_⟩
  · exact (congrArg₂ _ (hδ Y c) rfl).trans (hγ Y c)
  · refine Functor.IsCoverDense.ext (membersFunctor f) ⟨_, h⟩ T.unop fun Y c ↦ ?_
    refine Eq.trans (hγ' Y c _ ?_) (hδ Y c).symm
    exact congrArg (fun s ↦ s.1 Y c) hδ'

/-- The compatible families over `T` form a small set, as the sections of `𝒢` act simply
transitively on them. -/
theorem small_glued (hf : Sieve.ofArrows X f ∈ J S)
    (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) : FunctorToTypes.Small.{w} (glued D) := by
  intro T
  by_cases h : Nonempty ((glued D).obj T)
  · obtain ⟨s⟩ := h
    exact small_of_surjective (α := ((Over.forget S).op ⋙ 𝒢).obj T) (f := fun γ ↦ γ • s)
      fun s' ↦ (existsUnique_smul_glued D hf h𝒢 s s').exists
  · have := not_nonempty_iff.1 h
    infer_instance

/-- There are compatible families locally. -/
theorem locallyNonempty_glued (hf : Sieve.ofArrows X f ∈ J S) (T : Over S) :
    Sieve.generate (fun Y (_ : Y ⟶ T) ↦ Nonempty ((glued D).obj (op Y))) ∈ (J.over S) T := by
  have := isCoverDense_membersFunctor hf
  refine (J.over S).transitive ((membersFunctor f).is_cover_of_isCoverDense (J.over S) T) _ ?_
  rintro Z _ ⟨⟨Y, a, c, rfl⟩⟩
  rw [Sieve.pullback_comp]
  refine (J.over S).pullback_stable a ?_
  refine (J.over S).superset_covering ?_ ((J.over_map_coverPreserving (f Y.1)).cover_preserve
    ((torsor (D.obj Y.1)).locallyNonempty Y.2))
  rintro V _ ⟨_, _, b, ⟨U, g, k, ⟨x⟩, rfl⟩, rfl⟩
  exact ⟨_, b ≫ (Over.map (f Y.1)).map g, (Over.map (f Y.1)).map k ≫ c,
    ⟨(gluedEquiv D ⟨Y.1, U⟩).symm x⟩, by simp⟩

/-- The torsor glued from a descent datum. -/
def gluedTorsor (hf : Sieve.ofArrows X f ∈ J S) (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) :
    SheafTorsor (J.over S) ((Over.forget S).op ⋙ 𝒢) :=
  have := small_glued D hf h𝒢
  letI inst (T : (Over S)ᵒᵖ) : MulAction (((Over.forget S).op ⋙ 𝒢).obj T)
      ((FunctorToTypes.shrink.{w} (glued D)).obj T) :=
    (equivShrink ((glued D).obj T)).symm.mulAction _
  { obj := FunctorToTypes.shrink.{w} (glued D)
    isSheaf := by
      rw [isSheaf_iff_isSheaf_of_type]
      exact Presieve.isSheaf_of_nat_equiv (fun T ↦ equivShrink ((glued D).obj (op T)))
        (fun T T' k s ↦ congrArg (fun s ↦ equivShrink _ ((glued D).map k.op s))
          (Equiv.symm_apply_apply _ s).symm) (isSheaf_glued D)
    mulAction := inst
    map_smul k γ s := congrArg (equivShrink _)
      ((congrArg ((glued D).map k) (Equiv.symm_apply_apply _ _)).trans
        ((map_smul_glued D k γ _).trans (congrArg _ (Equiv.symm_apply_apply _ _).symm)))
    isPretransitive T := ⟨fun s s' ↦ by
      obtain ⟨γ, hγ, -⟩ := existsUnique_smul_glued D hf h𝒢 ((equivShrink _).symm s)
        ((equivShrink _).symm s')
      exact ⟨γ, (congrArg (equivShrink _) hγ).trans (Equiv.apply_symm_apply _ _)⟩⟩
    eq_one_of_smul_eq γ s h := (existsUnique_smul_glued D hf h𝒢 _ _).unique
      ((Equiv.symm_apply_apply _ _).symm.trans (congrArg (equivShrink _).symm h))
      (one_smul _ ((equivShrink _).symm s))
    locallyNonempty T := by
      refine (J.over S).superset_covering ?_ (locallyNonempty_glued D hf T)
      rintro V _ ⟨U, g, k, ⟨s⟩, rfl⟩
      exact ⟨U, g, k, ⟨equivShrink _ s⟩, rfl⟩ }

/-- Every descent datum comes from a torsor. -/
theorem essSurj_toDescentData (hf : Sieve.ofArrows X f ∈ J S)
    (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) :
    ((pseudofunctor J 𝒢).toDescentData f).EssSurj where
  mem_essImage D := by
    have := small_glued D hf h𝒢
    let P : (pseudofunctor J 𝒢).obj (.mk (op S)) := gluedTorsor D hf h𝒢
    let E (i : ι) (U : Over (X i)) : (torsor P).obj.obj (op ((Over.map (f i)).obj U)) ≃
        (torsor (D.obj i)).obj.obj (op U) :=
      (equivShrink ((glued D).obj (op ((Over.map (f i)).obj U)))).symm.trans (gluedEquiv D ⟨i, U⟩)
    have hE {i j : ι} {U : Over (X i)} {V : Over (X j)}
        (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U)
        (s : (torsor P).obj.obj (op ((Over.map (f i)).obj U))) :
        E j V ((torsor P).obj.map g.op s) = transition D g (E i U s) := by
      let s₀ : (glued D).obj (op ((Over.map (f i)).obj U)) := (equivShrink _).symm s
      have h₁ : (equivShrink _).symm ((torsor P).obj.map g.op s) = (glued D).map g.op s₀ :=
        Equiv.symm_apply_apply _ _
      refine (congrArg (gluedEquiv D ⟨j, V⟩) h₁).trans (Eq.trans ?_
        (s₀.2 (Y := ⟨i, U⟩) (Z := ⟨j, V⟩) g (𝟙 _)).symm)
      exact congrArg (s₀.1 ⟨j, V⟩) ((Category.id_comp g).trans (Category.comp_id g).symm)
    let e (i : ι) : (DescentData.ofObj (f := f) P).obj i ⟶ D.obj i :=
      homMk (NatIso.ofComponents (fun U ↦ (E i U.unop).toIso) (by
        intro U V g
        ext s
        exact (hE ((Over.map (f i)).map g.unop) s).trans
          (ConcreteCategory.congr_hom (transition_map_map D g.unop) _))) (by
        intro U γ s
        let s₀ : (glued D).obj (op ((Over.map (f i)).obj U)) := (equivShrink _).symm s
        exact (congrArg (gluedEquiv D ⟨i, U⟩) (Equiv.symm_apply_apply _ _)).trans
          (congrArg₂ _ (ConcreteCategory.congr_hom (𝒢.map_id (op U.left)) γ) rfl))
    exact ⟨P, ⟨DescentData.isoMk (fun i ↦ @asIso _ _ _ _ (e i) (isIso (e i)))
      fun Y q i j f₁ f₂ h₁ h₂ ↦ comm_of_transition e (fun {i j U V} g ↦ by
        ext s
        exact (congrArg (E j V) (transition_ofObj P g s)).trans (hE g s)) q f₁ f₂ h₁ h₂⟩⟩

end Glue

/-- **Torsors under a sheaf of groups form a stack**: the isomorphisms between two torsors over `S`
form a sheaf on the objects over `S`, and torsors over the members of a covering sieve of `S` with
isomorphisms where they meet come from a torsor over `S`. -/
theorem isStack (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) :
    (stack J 𝒢).toPseudofunctor'.IsStack J where
  toIsPrestack := isPrestack_pseudofunctor J 𝒢
  essSurj_of_sieve R hR := essSurj_toDescentData (by
    rwa [Sieve.ofArrows_category', Sieve.generate_sieve]) h𝒢

end ComplementaryLemmas.SheafTorsor
