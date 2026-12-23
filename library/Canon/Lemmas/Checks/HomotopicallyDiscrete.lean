import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.StableMappingClass.PositiveBoundary.ComponentUnion

/-!
# Homotopically discrete spaces, path component by path component

The notion `HigherCat.IsHomotopicallyDiscrete` asks that the map from a simplicial set to its set of
path components is a weak homotopy equivalence. That is the case exactly when each path component,
a simplicial subset, is weakly contractible.

## Main results

* `Checks.isHomotopicallyDiscrete_iff_forall_component`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  StableMappingClass.PositiveBoundary

namespace Checks

variable (K : SSet.{u})

/-- A simplicial set is the coproduct of its path components. -/
theorem isIso_sigmaDesc_component :
    IsIso (sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι) := by
  have : ∀ L, IsIso ((sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι).app L) :=
    fun L => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun σ => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · obtain ⟨c, ⟨x, hx⟩⟩ := x
    obtain ⟨d, ⟨y, hy⟩⟩ := y
    obtain rfl : x = y := h
    obtain rfl : c = d := (hx 0).symm.trans (hy 0)
    rfl
  · exact ⟨⟨SSet.π₀.mk (vertex (n := L.unop) σ 0), ⟨σ, fun i => π₀_mk_vertex_eq σ i 0⟩⟩, rfl⟩

/-- **Each path component is weakly contractible:** this is what homotopically discrete means. -/
theorem isHomotopicallyDiscrete_iff_forall_component : IsHomotopicallyDiscrete K ↔
    ∀ c : SSet.π₀ K, IsWeakEquivalence (toUnit (componentsSubcomplex K {c} : SSet.{u})) := by
  refine ⟨fun h c => ?_, fun h => (isWeakEquivalence_toComponents_iff_exists K).2 ?_⟩
  · let B : (discrete.obj (SSet.π₀ K)).Subcomplex :=
      { obj := fun _ => {c}
        map := fun _ _ h => h }
    let t : K ⟶ discrete.obj (SSet.π₀ K) := discreteHomEquiv.symm id
    have happ (L : SimplexCategoryᵒᵖ) (σ : K.obj L) :
        t.app L σ = SSet.π₀.mk (vertex (n := L.unop) σ 0) := rfl
    let f : (componentsSubcomplex K {c} : SSet.{u}) ⟶ (B : SSet.{u}) :=
      { app := fun L => ↾fun σ => ⟨_, (happ L σ.1).trans (σ.2 0)⟩
        naturality := fun L L' θ => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
          (NatTrans.naturality_apply t θ σ.1) }
    have hf : IsWeakEquivalence f :=
      IsComponentUnion.isWeakEquivalence_lift (B := B) (fun _ _ _ h => h) h f rfl fun L σ =>
        ⟨fun hσ => (happ L σ).trans (hσ 0), fun hσ => mem_componentsSubcomplex_of_vertex 0 hσ⟩
    have : ∀ L, IsIso ((toUnit (B : SSet.{u})).app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun x y _ => Subtype.ext (x.2.trans y.2.symm), fun _ => ⟨⟨c, rfl⟩, rfl⟩⟩
    have : IsIso (toUnit (B : SSet.{u})) := NatIso.isIso_of_isIso_app _
    rw [← comp_toUnit f]
    exact hf.comp (isWeakEquivalence_of_isIso _)
  · have := isIso_sigmaDesc_component K
    let q : sigmaSSet (fun _ : SSet.π₀ K => 𝟙_ SSet.{u}) ⟶ discrete.obj (SSet.π₀ K) :=
      { app := fun L => ↾fun x => x.1
        naturality := fun _ _ _ => rfl }
    have : ∀ L, IsIso (q.app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun ⟨c, _⟩ ⟨d, _⟩ h => by obtain rfl : c = d := h; rfl, fun c => ⟨⟨c, ⟨⟩⟩, rfl⟩⟩
    have : IsIso q := NatIso.isIso_of_isIso_app _
    exact ⟨_, inv (sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι) ≫
      sigmaMap (fun c => toUnit (componentsSubcomplex K {c} : SSet.{u})) ≫ q,
      (isWeakEquivalence_of_isIso _).comp
        ((isWeakEquivalence_sigmaMap _ h).comp (isWeakEquivalence_of_isIso q))⟩

end Checks
