import Canon.Bridge.Proofs.InfinityCat.NerveCone.PullbackCone
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.DiagramShapes
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ProductShapes
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeNerve
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.SectionKan.StageReflections

/-!
# Left Kan extensions keep the projections to the cells coCartesian

Let `t` be a section over the stage of a wide subcategory with colimit cones at time `1`, which
sends the maps to the parts to coCartesian edges.  If the active objects below `b` split along
`ρ` into families of those below `c`, of which one is initial, the cone at `c` pulled back along
the projection to one family member is a colimit cone, and so `t` sends `ρ j` at time `1` to a
coCartesian edge (Lurie, *Higher algebra*, the proof of Proposition 3.1.3.3).

## Main results

* `InfinityCat.SectionKan.isCoCartesianEdge_top_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {O : B → Prop} {W act : MorphismProperty B}
  [W.IsMultiplicative] (hO : ∀ a, O a) (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f)

section

variable (O W act) (c : B)

/-- The active objects over `c`, as active objects at time `0` over `c` at time `1`. -/
def activeBack : ActiveParts.Active W act c ⥤ (activeBelow O W act c).FullSubcategory where
  obj A := ⟨CostructuredArrow.mk (Y := (activeSrc W act c hO).obj A)
    ⟨A.obj.hom, Fin.zero_le _, fun h ↦ absurd h (not_isBottom_top O W c)⟩, A.property⟩
  map k := ObjectProperty.homMk (CostructuredArrow.homMk ((activeSrc W act c hO).map k)
    (Stage.hom_ext (CostructuredArrow.w k.hom)))

instance : (activeBack O W act hO c).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext
    (congrArg (fun k ↦ k.hom.left.hom.1) h))

instance : (activeBack O W act hO c).Full where
  map_surjective k := ⟨ObjectProperty.homMk (ActiveParts.Below.homMk k.hom.left.hom.1
      (k.hom.left.hom.2.2 rfl) (congrArg Subtype.val (CostructuredArrow.w k.hom))),
    ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (Stage.hom_ext rfl)))⟩

/-- It is bijective on objects. -/
theorem bijective_activeBack : Function.Bijective (activeBack O W act hO c).obj := by
  refine ⟨fun A A' h ↦ ?_, fun A ↦ ?_⟩
  · obtain ⟨⟨⟨a⟩, ⟨⟨⟩⟩, f⟩, hA⟩ := A
    obtain ⟨⟨⟨a'⟩, ⟨⟨⟩⟩, f'⟩, hA'⟩ := A'
    simp only [activeBack] at h
    cases h
    rfl
  · obtain ⟨⟨⟨⟨a, s, hs⟩, hg⟩, ⟨⟨⟩⟩, f⟩, hA⟩ := A
    obtain rfl : s = 0 := hg
    exact ⟨⟨ActiveParts.Below.mk f.1, hA⟩, rfl⟩

end

variable {X : SSet.{u}} {p : X ⟶ nerve B} (hp : IsCoCartesianFibration p) {b c : B} {m : ℕ}
  (ρ : Fin m → (b ⟶ c))

include hO hp in
/-- **The projections to the cells stay coCartesian.** -/
theorem isCoCartesianEdge_top_of_isColimitOver (hsplit : (ActiveParts.split F ρ).IsEquivalence)
    {z : ActiveParts.Active W act c} (hz : IsInitial z) (t : nerve (Stage O W) ⟶ X)
    (ht : t ≫ p = nerveMap (Stage.proj O W))
    (hcart : ∀ j A, IsCoCartesianEdge p ((nerveMap (Stage.bottom O W) ≫ t).app _
      (ComposableArrows.mk₁ ((toSlot hO F ρ j).app A))))
    (hcol : ∀ q, ¬ Stage.IsBottom O W q → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ q)) ≫ t))
    (j : Fin m) :
    IsCoCartesianEdge p ((nerveMap (Stage.top O W) ≫ t).app _ (ComposableArrows.mk₁ (ρ j))) := by
  have := hp.1
  let K := (activeBelow O W act b).FullSubcategory
  let E : K ⥤ ∀ _ : Fin m, ActiveParts.Active W act c :=
    toActive act ((Stage.top O W).obj b) ⋙ ActiveParts.split F ρ
  have : E.IsEquivalence := by
    have := isEquivalence_toActive.{0, u} act hO (not_isBottom_top O W b)
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this hsplit
  let S := slot (O := O) F ρ j
  let γA : Join K (Fin 1) ⥤ Stage O W := Reflective.inclFull (activeBelow O W act b) 0 ⋙
    KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ ((Stage.top O W).obj b))
  let γc : Join (ActiveParts.Active W act c) (Fin 1) ⥤ Stage O W :=
    Join.mapPair (activeBack O W act hO c) (𝟭 _) ⋙ Reflective.inclFull (activeBelow O W act c) 0 ⋙
      KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ ((Stage.top O W).obj c))
  let γB : Join K (Fin 1) ⥤ Stage O W := Join.mapPair S (𝟭 _) ⋙ γc
  have hA : NerveCone.IsColimitOver p (nerveMap γA ≫ t) :=
    Reflective.isColimitOver_restrict (hasReflections_isActiveBelow hO (not_isBottom_top O W b) F)
      (hcol _ (not_isBottom_top O W b))
  have hC : NerveCone.IsColimitOver p (nerveMap γc ≫ t) :=
    (NerveCone.isColimitOver_comp_iff (activeBack O W act hO c)
      (bijective_activeBack O W act hO c)).2
      (Reflective.isColimitOver_restrict (hasReflections_isActiveBelow hO (not_isBottom_top O W c) F)
        (hcol _ (not_isBottom_top O W c)))
  have hB : NerveCone.IsColimitOver p (nerveMap γB ≫ t) := by
    refine hC.mapPair (Φ := S) hp (γ := γc ⋙ Stage.proj O W) (fun Y _ k x hk ↦ ?_)
      (by rw [Category.assoc, ht]; rfl)
    obtain ⟨H, eH, -⟩ := id hk.exists_homotopy
    have hk₁ : ι₁ ≫ k = SSet.const x := eH ▸ H.h₁
    have h := (DiagramShapes.isColimitCylinder_toFactors_iff E
      (k := piShape.proj (fun _ : Fin m ↦ nerve (ActiveParts.Active W act c)) j ▷ Δ[1] ≫ k)
      (z := x) (by rw [ι₁_comp_assoc, hk₁, comp_const])).2
      (isColimitCylinder_piSSetProj (L := fun _ : Fin m ↦ nerve (ActiveParts.Active W act c))
        (fun _ y ↦ DiagramShapes.isColimitCylinder_const_nerve_of_isInitial hz Y y) j hk)
    rw [← comp_whiskerRight_assoc, DiagramShapes.toFactors_proj] at h
    exact h
  let τ : γA ⟶ γB :=
    { app := fun x ↦ match x with
        | .left k => (Stage.bottom O W).map ((toSlot hO F ρ j).app k)
        | .right l => eqToHom (by
            obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
            rfl) ≫ (Stage.top O W).map (ρ j) ≫ eqToHom (by
            obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
            rfl)
      naturality := fun x y f ↦ by
        cases f with
        | left k k' g =>
          exact congrArg (Stage.bottom O W).map ((toSlot hO F ρ j).naturality g)
        | right l l' g =>
          obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : l' = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
          change γA.map (𝟙 _) ≫ _ = _ ≫ γB.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        | edge k l =>
          obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
          refine Stage.hom_ext ?_
          change (k.obj.hom.1 ≫ 𝟙 b) ≫ 𝟙 b ≫ ρ j ≫ 𝟙 c =
            ((toSlot hO F ρ j).app k).hom.1 ≫ (activeTarget W act c hO).app (S.obj k) ≫ 𝟙 c
          rw [Category.comp_id, Category.id_comp]
          exact (congrArg (· ≫ ρ j) (Category.comp_id k.obj.hom.1)).trans
            ((toSlot_comp_activeTarget hO F ρ j k).trans
              (congrArg (_ ≫ ·) (Category.comp_id _).symm)) }
  have h := NerveCone.isCoCartesianEdge_app_apex τ hp t hA hB fun k ↦ by
    refine Eq.mpr (congrArg (IsCoCartesianEdge p) ?_) (hcart j k)
    exact congrArg (t.app _) (nerveMap_app_mk₁ (Stage.bottom O W) _).symm
  refine Eq.mpr (congrArg (IsCoCartesianEdge p) ?_) h
  refine congrArg (t.app _) ((nerveMap_app_mk₁ (Stage.top O W) (ρ j)).trans
    (congrArg ComposableArrows.mk₁ ?_))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.SectionKan
