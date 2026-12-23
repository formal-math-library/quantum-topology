import Canon.Bridge.Proofs.InfinityCat.NerveCone.TransportColimit
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport
import Canon.Lemmas.InfinityCat.SectionKan.StageReflections

/-!
# The colimit cones of a Kan extension from a wide subcategory

A section `a` over the subcategory that sends the maps to the parts to coCartesian edges has, at
an object `b` at time `1`, a transported diagram on the active objects whose images under the
functors associated to the `ρ j : b ⟶ c` are the one diagram transported to `c`, restricted
along the parts.  If diagrams of this kind have colimits preserved by all associated functors,
there is a colimit cone over the fibration at `b` (Lurie, *Higher algebra*, the proof of
Proposition 3.1.3.3).

## Main definitions and results

* `InfinityCat.SectionKan.HasPreservedColimits`
* `InfinityCat.SectionKan.exists_isColimitOver_stage`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {O : B → Prop} {W act : MorphismProperty B}
  [W.IsMultiplicative] {X : SSet.{u}} {p : X ⟶ nerve B} (hp : IsCoCartesianFibration p)
  (hO : ∀ a, O a) (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f)
  {b c : B} {ι : Type*} (ρ : ι → (b ⟶ c))

variable (p) in
/-- Diagrams on the active objects below `b` whose images along every `ρ j` are one diagram on
those below `c`, restricted to the parts, have colimits, preserved by all associated functors. -/
def HasPreservedColimits : Prop :=
  ∀ (d : nerve (activeBelow O W act b).FullSubcategory ⟶
      (fibre p (nerveEquiv.symm b) : SSet.{u}))
    (d' : nerve (ActiveParts.Active W act c) ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u})),
    (∀ j {G : (fibre p (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm c)},
      IsAssociatedFunctor p (nerve.edgeMk (ρ j)) G →
        AreNaturallyEquivalent (d ≫ G) (nerveMap (slot F ρ j) ≫ d')) →
    (∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z) ∧
      ∀ {t : B} (φ : b ⟶ t)
        {G : (fibre p (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
        IsAssociatedFunctor p (nerve.edgeMk φ) G → PreservesColimitOf G d

include hp in
/-- **The colimit cone at `b`** of a section over the subcategory that sends the maps to the
parts to coCartesian edges. -/
theorem exists_isColimitOver_stage (a : nerve (Stage.Bottom O W) ⟶ X)
    (ha : a ≫ p = nerveMap (Stage.bottom O W ⋙ Stage.proj O W))
    (hcart : ∀ j A,
      IsCoCartesianEdge p (a.app _ (ComposableArrows.mk₁ ((toSlot hO F ρ j).app A))))
    (hcolim : HasPreservedColimits (O := O) p F ρ) :
    ∃ G : nerve (Join (KanExtension.Below (Stage.IsBottom O W) ((Stage.top O W).obj b)) (Fin 1)) ⟶
        X,
      G ≫ p = nerveMap (KanExtension.cone (Stage.IsBottom O W)
          (ComposableArrows.mk₀ ((Stage.top O W).obj b))) ≫ nerveMap (Stage.proj O W) ∧
        nerveMap (Join.inclLeft _ (Fin 1)) ≫ G = nerveMap (CostructuredArrow.proj _ _) ≫ a ∧
          NerveCone.IsColimitOver p G := by
  have := hp.1
  let γ : Join (KanExtension.Below (Stage.IsBottom O W) ((Stage.top O W).obj b)) (Fin 1) ⥤ B :=
    KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ ((Stage.top O W).obj b)) ⋙
      Stage.proj O W
  let P := activeBelow O W act b
  -- the transport to the fibre over `b`
  obtain ⟨h, hh, h₀, hc⟩ := hp.exists_lift_nerveHomotopy (belowTarget O W act b)
    (nerveMap (belowSrc O W act b) ≫ a) (by rw [Category.assoc, ha]; rfl)
  obtain ⟨d, hd⟩ : ∃ d : nerve P.FullSubcategory ⟶ (fibre p (nerveEquiv.symm b) : SSet.{u}),
      d ≫ (fibre p _).ι = ι₁ ≫ h :=
    ⟨Subcomplex.lift (ι₁ ≫ h) (range_le_fibre p _ _ (by
      rw [Category.assoc, hh, ι₁_nerveHomotopy, nerveMap_const])), Subcomplex.lift_ι _ _⟩
  -- the transport to the fibre over `c`
  obtain ⟨g, hg, hg₀, hgc⟩ := hp.exists_lift_nerveHomotopy (activeTarget W act c hO)
    (nerveMap (activeSrc W act c hO) ≫ a) (by rw [Category.assoc, ha]; rfl)
  obtain ⟨d', hd'⟩ : ∃ d' : nerve (ActiveParts.Active W act c) ⟶
      (fibre p (nerveEquiv.symm c) : SSet.{u}), d' ≫ (fibre p _).ι = ι₁ ≫ g :=
    ⟨Subcomplex.lift (ι₁ ≫ g) (range_le_fibre p _ _ (by
      rw [Category.assoc, hg, ι₁_nerveHomotopy, nerveMap_const])), Subcomplex.lift_ι _ _⟩
  obtain ⟨hcol, hpres⟩ := hcolim d d' fun j G hG ↦ by
    let η := toSlot hO F ρ j
    let S := slot (O := O) F ρ j
    refine hp.areNaturallyEquivalent_transport_square
      (η := Functor.whiskerRight η (Stage.bottom O W ⋙ Stage.proj O W))
      (α := belowTarget O W act b) (β := Functor.whiskerLeft S (activeTarget W act c hO))
      (fun A ↦ toSlot_comp_activeTarget hO F ρ j A) hh (hη := nerveHomotopy η ≫ a)
      (hβ := nerveMap S ▷ Δ[1] ≫ g) ?_ ?_ ?_ ?_ hc ?_ ?_ hd.symm ?_ hG
    · rw [Category.assoc, ha]
      exact nerveHomotopy_whiskerRight η _
    · rw [Category.assoc, hg]
      exact nerveMap_whiskerRight_nerveHomotopy S _
    · rw [ι₀_nerveHomotopy_assoc, h₀]
    · rw [ι₁_nerveHomotopy_assoc, ι₀_comp_assoc, hg₀]
      rfl
    · intro k
      obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective k
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
      exact hcart j A
    · intro k
      rw [lift_whiskerRight_assoc, const_comp]
      exact hgc _
    · rw [ι₁_comp_assoc, Category.assoc, hd']
  -- the cone on the active objects
  have hI : belowSrc O W act b ⋙ Stage.bottom O W ⋙ Stage.proj O W =
      Join.inclLeft P.FullSubcategory (Fin 1) ⋙ Reflective.inclFull P 0 ⋙ γ :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  let α : Join.inclLeft P.FullSubcategory (Fin 1) ⋙ Reflective.inclFull P 0 ⋙ γ ⟶
      (Functor.const _).obj b := eqToHom hI.symm ≫ belowTarget O W act b
  have hα : ∀ A, α.app A = A.obj.hom.1 := fun A ↦ by
    change (eqToHom hI.symm).app A ≫ A.obj.hom.1 = _
    rw [eqToHom_app]
    exact Category.id_comp _
  obtain ⟨G₁, hG₁d, hG₁p, hG₁⟩ := NerveCone.exists_isColimitOver_of_preservesColimitOf hp
    (γ := Reflective.inclFull P 0 ⋙ γ) (s := b) rfl (α := α) (fun A ↦ (hα A).trans
      ((Category.comp_id A.obj.hom.1).symm.trans (Category.comp_id _).symm))
    (h := h) (by rw [hh]; exact nerveHomotopy_congr hI rfl fun A ↦ heq_of_eq (hα A).symm)
    h₀ hc hd.symm hcol hpres
  obtain ⟨G, -, hGd, hGp, hG⟩ := Reflective.exists_isColimitOver_extension
    (hasReflections_isActiveBelow hO (not_isBottom_top O W b) F) G₁
    (nerveMap (CostructuredArrow.proj _ _) ≫ a) (nerveMap γ) hG₁p (by rw [Category.assoc, ha]; rfl) (hG₁d.trans rfl).symm hG₁
  exact ⟨G, hGp, hGd, hG⟩

end InfinityCat.SectionKan
