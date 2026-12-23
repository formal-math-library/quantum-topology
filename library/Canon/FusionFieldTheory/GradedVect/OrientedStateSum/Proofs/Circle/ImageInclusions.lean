/-
Maps with paths of their images under an inclusion of components of the targets.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReadingFibres
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# Images under inclusions of components

An inclusion of components at every object gives one on maps of diagrams and on cobar
constructions, as a simplex with a vertex in the image has all its vertices there.  Paths between
points of a union of components stay in it, so the maps with paths of their images in the targets
and those with paths of their images in a larger union of components are the same.

## Main results

* `CobordismLow.DualLink.IsComponentInclusion.mapSpace_postcomp`: **maps into components.**
* `CobordismLow.DualLink.IsComponentInclusion.injectiveReplacement_map`: **cobar constructions.**
* `FusionFieldTheory.CircleValue.bijective_imageFibreInclusion`: **images.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLow.DualLink.IsComponentInclusion

variable {A X : SSet.{0}} {i : A ⟶ X}

/-- A map of a simplex with one vertex in the image has each vertex there. -/
theorem app_vertex_mem_range (hi : IsComponentInclusion i) {n : SimplexCategory}
    (h : SSet.stdSimplex.obj n ⟶ X) (v w : (SSet.stdSimplex.obj n : SSet.{0}) _⦋0⦌)
    (hv : h.app (op ⦋0⦌) v ∈ Set.range (i.app (op ⦋0⦌))) :
    h.app (op ⦋0⦌) w ∈ Set.range (i.app (op ⦋0⦌)) := by
  refine (hi.mem_range_of_π₀_eq ?_).1 hv
  have hs : ∀ u : (SSet.stdSimplex.obj n : SSet.{0}) _⦋0⦌, ∃ k,
      u = vertex (n := n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) k := fun u ↦ by
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective u
    refine ⟨f.toOrderHom 0, ?_⟩
    rw [SimplexCategory.eq_const_of_zero f]
    exact congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id _).symm
  obtain ⟨k, rfl⟩ := hs v
  obtain ⟨k', rfl⟩ := hs w
  have := congrArg (SSet.mapπ₀ h) (π₀_mk_vertex_eq (SSet.stdSimplex.objEquiv.symm (𝟙 n)) k k')
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this

variable {J : Type} [SmallCategory J] {Y Y' : J ⥤ SSet.{0}} {b : Y ⟶ Y'}

/-- An inclusion of components at every object is one on maps of diagrams. -/
theorem mapSpace_postcomp (hb : ∀ j, IsComponentInclusion (b.app j)) (F : J ⥤ SSet.{0}) :
    IsComponentInclusion (Canon.mapSpace.postcomp F b) := by
  refine ⟨fun l φ ψ h ↦ NatTrans.ext (funext fun j ↦ ?_), fun {m} φ v ⟨ψ, hψ⟩ ↦ ?_⟩
  · have := (hb j).mono
    exact (cancel_mono (b.app j)).1 (NatTrans.congr_app h j)
  have hlift : ∀ j, ∃ k : F.obj j ⊗ Δ[m] ⟶ Y.obj j, k ≫ b.app j = φ.app j := fun j ↦ by
    refine (hb j).exists_lift _ fun ⟨x, c⟩ ↦ ?_
    let c₀ : (Δ[m] : SSet.{0}) _⦋0⦌ :=
      (SSet.stdSimplex.map v).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have hw : (lift (SSet.const x) (𝟙 _) ≫ φ.app j).app (op ⦋0⦌) c ∈
        Set.range ((b.app j).app (op ⦋0⦌)) := by
      refine (hb j).app_vertex_mem_range _ c₀ c
        ⟨(ψ.app j).app (op ⦋0⦌) (x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), ?_⟩
      exact (congrArg (fun t : F ⋙ tensorRight (SSet.stdSimplex.obj ⦋0⦌) ⟶ Y' ↦
        (t.app j).app (op ⦋0⦌) (x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) hψ).trans
        (congrArg (fun t ↦ (φ.app j).app (op ⦋0⦌) (t, c₀)) (const_app_vertex x c₀)).symm
    exact (congrArg (fun t ↦ (φ.app j).app (op ⦋0⦌) (t, c)) (const_app_vertex x c)) ▸ hw
  choose k hk using hlift
  refine ⟨{ app := k, naturality := fun j j' a ↦ ?_ }, NatTrans.ext (funext hk)⟩
  have := (hb j').mono
  rw [← cancel_mono (b.app j'), Category.assoc, hk, Category.assoc, b.naturality,
    ← Category.assoc (k j), hk]
  exact φ.naturality a

/-- An inclusion of components at every object is one on cobar constructions. -/
theorem injectiveReplacement_map (hb : ∀ j, IsComponentInclusion (b.app j)) (j : J) :
    IsComponentInclusion ((Canon.InjectiveReplacement.map b).app j) := by
  refine ⟨fun l y y' h ↦ Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_,
    fun {l} y v ⟨ψ, hψ⟩ ↦ ?_⟩
  · have := (hb σ.right).mono
    exact (cancel_mono (b.app σ.right)).1
      (congrArg (fun z ↦ Canon.InjectiveReplacement.Family.app z σ a) h)
  have hlift : ∀ ⦃m : ℕ⦄ (σ : ComposableArrows J m) (a : j ⟶ σ.left),
      ∃ k : SSet.stdSimplex.obj ⦋l⦌ ⊗ Δ[m] ⟶ Y.obj σ.right,
        k ≫ b.app σ.right = Canon.InjectiveReplacement.Family.app y σ a := fun m σ a ↦ by
    refine (hb _).exists_lift _ fun ⟨c, t⟩ ↦ ?_
    let c₀ : (SSet.stdSimplex.obj ⦋l⦌ : SSet.{0}) _⦋0⦌ :=
      (SSet.stdSimplex.map v).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have hw : (lift (𝟙 _) (SSet.const t) ≫
        Canon.InjectiveReplacement.Family.app y σ a).app (op ⦋0⦌) c ∈
        Set.range ((b.app σ.right).app (op ⦋0⦌)) := by
      refine (hb _).app_vertex_mem_range _ c₀ c
        ⟨(Canon.InjectiveReplacement.Family.app ψ σ a).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), t), ?_⟩
      exact (congrArg (fun z ↦ (Canon.InjectiveReplacement.Family.app z σ a).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), t)) hψ).trans
        (congrArg (fun t' ↦ (Canon.InjectiveReplacement.Family.app y σ a).app (op ⦋0⦌) (c₀, t'))
          (const_app_vertex t c₀)).symm
    exact (congrArg (fun t' ↦ (Canon.InjectiveReplacement.Family.app y σ a).app (op ⦋0⦌) (c, t'))
      (const_app_vertex t c)) ▸ hw
  choose k hk using hlift
  refine ⟨⟨fun m σ a ↦ k σ a, fun m N σ a θ ↦ ?_⟩,
    Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ hk σ a⟩
  have := (hb σ.right).mono
  rw [← cancel_mono (b.app σ.right)]
  simp only [Category.assoc, b.naturality]
  rw [hk, ← Category.assoc (k _ _), hk]
  exact Canon.InjectiveReplacement.Family.app_restrict y σ a θ

end CobordismLow.DualLink.IsComponentInclusion

namespace FusionFieldTheory.CircleValue

open CobordismLow CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)

variable {L C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : Local.Diagram 1}
  (Γ : model L ⟶ model C) (b : model C ⟶ model C') {φ : forgetLast ⋙ F ⟶ model C}
  {φ' : forgetLast ⋙ F ⟶ model C'}

/-- Maps with paths of their images, with the paths moved along a map of the targets. -/
def imageFibreInclusion (h : φ ≫ b = φ') : imageFibre Γ φ ⟶ imageFibre (Γ ≫ b) φ' :=
  hoPullback.map (𝟙 _) (𝟙 _) (Canon.mapSpace.postcomp (forgetLast ⋙ F) b)
    (by ext l x; exact Category.assoc _ _ _)
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.postcomp_ofHom, h])

/-- The inclusion is natural in the curves. -/
theorem imageFibreInclusion_map {F' : Local.Diagram 1} (f : F' ⟶ F) (h : φ ≫ b = φ')
    {χ : forgetLast ⋙ F' ⟶ model C} {χ' : forgetLast ⋙ F' ⟶ model C'}
    (hf : Functor.whiskerLeft forgetLast f ≫ φ = χ)
    (hf' : Functor.whiskerLeft forgetLast f ≫ φ' = χ') :
    imageFibreMap Γ f hf ≫ imageFibreInclusion Γ b (φ := χ)
        (show χ ≫ b = χ' by rw [← hf, Category.assoc, h, hf']) =
      imageFibreInclusion Γ b h ≫ imageFibreMap (Γ ≫ b) f hf' := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  simp only [Category.comp_id, Category.id_comp]
  congr 1

variable {b} in
/-- **Images in components.** An inclusion of components changes no component of the maps with
paths of their images. -/
theorem bijective_imageFibreInclusion (hb : ∀ d, IsComponentInclusion (b.app d))
    (h : φ ≫ b = φ') : Function.Bijective (SSet.mapπ₀ (imageFibreInclusion Γ b h)) := by
  have hid : ∀ S : SSet.{0}, IsComponentInclusion (𝟙 S) := fun S ↦
    ⟨fun _ _ _ h ↦ h, fun s _ _ ↦ ⟨s, rfl⟩⟩
  have hiso : IsIso (imageFibreInclusion Γ b h) :=
    IsComponentInclusion.isIso_hoPullback_map (hid _) (hid _)
      (IsComponentInclusion.mapSpace_postcomp hb (forgetLast ⋙ F)) _ _
      (fun y ↦ ⟨y, rfl⟩) fun x _ ↦ ⟨x, rfl⟩
  exact ⟨fun x y hxy ↦ by
      have := congrArg (SSet.mapπ₀ (inv (imageFibreInclusion Γ b h))) hxy
      simpa only [← SSet.mapπ₀_comp_apply, IsIso.hom_inv_id, SSet.mapπ₀_id_apply] using this,
    fun y ↦ ⟨SSet.mapπ₀ (inv (imageFibreInclusion Γ b h)) y, by
      rw [← SSet.mapπ₀_comp_apply, IsIso.inv_hom_id, SSet.mapπ₀_id_apply]⟩⟩

end FusionFieldTheory.CircleValue

end
