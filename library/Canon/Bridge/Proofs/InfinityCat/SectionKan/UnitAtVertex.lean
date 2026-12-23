import Canon.Bridge.Proofs.InfinityCat.SectionKan.Adjunction
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Proofs.AdjunctionUnit
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# The unit at a vertex that agrees with the relatively initial one

In the setting of the adjunction of restriction from enough relatively initial vertices, let `m`
be a vertex of `M` such that edges to `m` from relatively initial vertices over degenerate edges
become invertible under the coreflection.  Then the component at `m` of the transformation gives
a universal arrow from the image of `m`.

## Main results

* `InfinityCat.homMk_componentEdge_comp`: naturality of components in the homotopy category.
* `InfinityCat.SectionKan.isUniversalArrow_componentEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- A homotopy is natural along edges in the homotopy category. -/
theorem homMk_componentEdge_comp {X Y : SSet.{u}} [Quasicategory Y] (H : X ⊗ Δ[1] ⟶ Y)
    {q₀ q₁ : X ⟶ Y} (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) {x x' : X _⦋0⦌} (e : Edge x x') :
    HomotopyCategory.homMk (e.map q₀).toTruncated ≫
        HomotopyCategory.homMk (componentEdge H h₀ h₁ x').toTruncated =
      HomotopyCategory.homMk (componentEdge H h₀ h₁ x).toTruncated ≫
        HomotopyCategory.homMk (e.map q₁).toTruncated := by
  subst h₀ h₁
  exact (HomotopyCategory.homMk_comp_homMk (homotopyUpper H e).toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk (homotopyLower H e).toTruncated).symm

/-- Renaming the ends of an edge keeps the invertibility of its image. -/
theorem isIso_homMk_map_ofEq {X Y : SSet.{u}} [Quasicategory Y] (f : X ⟶ Y) {a b a' : X _⦋0⦌}
    (e : Edge a b) (h : a' = a)
    (hiso : IsIso (HomotopyCategory.homMk ((e.ofEq h.symm rfl).map f).toTruncated)) :
    IsIso (HomotopyCategory.homMk (e.map f).toTruncated) := by
  subst h
  exact hiso

namespace SectionKan

open KanExtensions

variable {A B : SSet.QCat.{u}} {M : SSet.{u}} [Quasicategory M]

/-- **The component at a vertex that agrees with the initial one is a universal arrow.** -/
theorem isUniversalArrow_componentEdge (ρ : M ⟶ A.obj) (j : M ⟶ B.obj) (r : B.obj ⟶ M)
    (T : M ⊗ Δ[1] ⟶ M) (g : A.obj _⦋0⦌ → M _⦋0⦌) (hg : ∀ a, ρ.app _ (g a) = a)
    (hgi : ∀ a, IsInitialOver ρ (g a))
    (hr : r ≫ j = 𝟙 _) (T₀ : ι₀ ≫ T = 𝟙 M) (T₁ : ι₁ ≫ T = j ≫ r)
    (hTj : T ≫ j = fst _ _ ≫ j) (hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r)
    (H₀ : ι₀ ≫ T ≫ ρ = ρ) (H₁ : ι₁ ≫ T ≫ ρ = j ≫ r ≫ ρ) (m : M _⦋0⦌)
    (hinv : ∀ e : Edge (g (ρ.app _ m)) m, ρ.app _ e.edge = (Edge.id (ρ.app _ m)).edge →
      have := B.property
      IsIso (HomotopyCategory.homMk (e.map j).toTruncated)) :
    IsUniversalArrow (G := r ≫ ρ) (d := j.app _ m) (componentEdge (T ≫ ρ) H₀ H₁ m) := by
  have := A.property
  have := B.property
  obtain ⟨L, hL, hLg⟩ := exists_section_of_initial ρ g hg hgi
  have hLi : ∀ a, IsInitialOver ρ (L.app _ a) := fun a ↦ (hLg a).symm ▸ hgi a
  obtain ⟨ε, ε₀, ε₁, Lε₀, Lε₁, hερ, hLε⟩ := exists_counit_of_section ρ L hL hLi
  have ερ₀ : ι₀ ≫ ε ≫ ρ = ρ := by rw [hερ, ι₀_fst_assoc]
  have ερ₁ : ι₁ ≫ ε ≫ ρ = ρ := by rw [hερ, ι₁_fst_assoc]
  obtain ⟨adj, hunit⟩ := exists_adjunction_of_section ρ L j r ε T hL hr ε₀ ε₁ T₀ T₁ ερ₀ ερ₁ Lε₀
    Lε₁ (cylinderHom_eq_id_of_eq hερ _ _) hLε hTj hrT (ObjectProperty.homMk (L ≫ j))
    (ObjectProperty.homMk (r ≫ ρ)) rfl rfl
  obtain ⟨-, -, hu⟩ := adj.isUnitTransformation_unit
  obtain ⟨η, hη, huniv⟩ := hu (ρ.app _ m)
  let m' : M _⦋0⦌ := L.app _ (ρ.app _ m)
  let e : Edge m' m := componentEdge ε ε₀ ε₁ m
  have hm₀ : m' = g (ρ.app _ m) := hLg _
  have he : ρ.app _ e.edge = (Edge.id (ρ.app _ m)).edge := by
    refine Eq.trans ?_ (component_fst_comp ρ m)
    rw [← hερ, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (ρ.app _) (component_eq_app_σ ε m).symm
  have : IsIso (HomotopyCategory.homMk (e.map j).toTruncated) :=
    isIso_homMk_map_ofEq j e hm₀.symm (hinv (e.ofEq hm₀ rfl) he)
  have hm' : ρ.app _ m' = ρ.app _ m := ConcreteCategory.congr_hom (NatTrans.congr_app hL _) _
  have key : ∀ {a : A.obj _⦋0⦌} (h : a = ρ.app _ m) (f : Edge a (ρ.app _ m))
      {z : A.obj _⦋0⦌} (g : Edge a z) (g' : Edge (ρ.app _ m) z),
      f.edge = (Edge.id (ρ.app _ m)).edge → g.edge = g'.edge →
      ∀ {z' : A.obj _⦋0⦌} (c : Edge (ρ.app _ m) z') (γ : Edge z z'),
        HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk c.toTruncated =
          HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk γ.toTruncated →
        HomotopyCategory.homMk g'.toTruncated ≫ HomotopyCategory.homMk γ.toTruncated =
          HomotopyCategory.homMk c.toTruncated := by
    intro a h f z g g' hf hg z' c γ hnat
    subst h
    obtain rfl : f = Edge.id _ := Edge.ext hf
    obtain rfl : g = g' := Edge.ext hg
    exact hnat.symm.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _))
  have huniv' : IsUniversalArrow (G := r ≫ ρ) (d := j.app _ m') η := huniv
  refine IsUniversalArrow.of_homMk_eq huniv' (e.map j) ?_
  refine key hm' (e.map ρ) (componentEdge (T ≫ ρ) H₀ H₁ m') η he ?_
    (componentEdge (T ≫ ρ) H₀ H₁ m) ((e.map j).map (r ≫ ρ))
    (homMk_componentEdge_comp (T ≫ ρ) H₀ H₁ e)
  refine Eq.trans ?_ hη.symm
  refine (component_eq_app_σ (T ≫ ρ) m').symm.trans ?_
  have e₁ : lift (SSet.const (ρ.app _ m)) (𝟙 Δ[1]) ≫ L ▷ Δ[1] =
      lift (SSet.const m') (𝟙 Δ[1]) := by rw [lift_whiskerRight, const_comp]
  rw [hunit]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc, ← e₁]

end SectionKan

end InfinityCat
