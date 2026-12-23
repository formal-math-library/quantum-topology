import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Sections as total sections

A section over a small simplicial set is a total section, and the cocone of a total section on a
slice ends constant at the value at the vertex.

## Main definitions

* `Canon.RelativeExtension.PartialSection.ofSection`

## Main results

* `Canon.RelativeExtension.ι₁_comp_sliceCocone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (collapseMap)

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I]

namespace PartialSection

variable {X₀ : SSet.{0}} {p₀ : X₀ ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A section over a small simplicial set as a total section. -/
noncomputable def ofSection (s : NerveSection p₀ F) :
    PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True :=
  ofNerveSection (j := 𝟙 X₀) (s : NerveSection (𝟙 X₀ ≫ p₀) F) (fun _ _ _ h ↦ h)
    fun σ _ ↦ ⟨σ.down, rfl⟩

theorem ofSection_val (s : NerveSection p₀ F) {c : I} {m : SimplexCategoryᵒᵖ}
    (x : (over (upMap.{u} p₀) c : SSet.{u}).obj m) :
    (ofSection s).val c x trivial = (F.map (lastHom x)).app m (s.app (under x).down) :=
  (ofNerveSection_val (p₀ := p₀) (j := 𝟙 X₀) (S := fun {_} _ ↦ True)
    (s : NerveSection (𝟙 X₀ ≫ p₀) F) (fun _ _ _ h ↦ h) (fun σ _ ↦ ⟨σ.down, rfl⟩) x trivial
    (under x).down rfl).trans
      (congrArg (fun f ↦ (F.map f).app m (s.app (under x).down)) (Category.id_comp _))

theorem ofSection_toNerveSection (s : NerveSection p₀ F) :
    (ofSection s).toNerveSection = s := by
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
  refine (ofSection_val s _).trans ?_
  refine Eq.trans (congrArg (fun f ↦ (F.map f).app m (s.app x))
    (lastHom_mk (p := upMap.{u} p₀) (m := m) ⟨x⟩ (𝟙 _))) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _

end PartialSection

variable {X : SSet.{u}} {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop}

/-- The simplex of a slice over an object ends at the vertex. -/
theorem map_last_extendOver {x : X _⦋0⦌} {c : I} (h : vertexObj p x ⟶ c) {m : SimplexCategoryᵒᵖ}
    (σ : (slice P x : SSet.{u}).obj m) :
    (over p c : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op (extendOver p h σ) =
      mk p x h := by
  have key : ∀ (y : X _⦋0⦌) (φ : vertexObj p y ⟶ c), y = x → (∃ q, φ = eqToHom q ≫ h) →
      mk p y φ = mk p x h := by
    rintro y φ rfl ⟨q, rfl⟩
    exact congrArg (mk p y) ((congrArg (· ≫ h) (eqToHom_refl _ q)).trans (Category.id_comp h))
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p
    (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op σ.1.1 rfl
  refine (map_mk _ _ _).trans (key _ _ σ.1.2 ⟨q.trans (last_obj p σ), ?_⟩)
  exact (congrArg (· ≫ _) hq).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ h) (eqToHom_trans _ _)))

/-- The cocone of a total section ends at the value at the vertex. -/
theorem ι₁_comp_sliceCocone (Φ : PartialSection p F fun {_} _ ↦ True) (x : X _⦋0⦌) {c : I}
    (h : vertexObj p x ⟶ c) :
    SSet.ι₁ ≫ sliceCocone p (P := P) Φ x h = SSet.const (vertexValue p Φ x h) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  refine Eq.trans ?_
    (Φ.val_map (SimplexCategory.const m.unop ⦋0⦌ 0).op (mk p x h) trivial trivial)
  refine Φ.val_congr ?_ _ trivial
  refine Eq.trans ?_ (congrArg ((over p c : SSet.{u}).map _) (map_last_extendOver h σ))
  refine Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _)
  refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ (extendOver p h σ))
    (Quiver.Hom.unop_inj ?_)
  ext i : 3
  show (if (1 : Fin 2) = 0 then i.castSucc else Fin.last _) = Fin.last _
  exact if_neg (by decide)

end Canon.RelativeExtension
