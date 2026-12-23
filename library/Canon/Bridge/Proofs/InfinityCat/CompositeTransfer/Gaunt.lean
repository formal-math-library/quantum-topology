import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveMapping
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Natural equivalences into the nerve of a skeletal category of finite ordinals

In a category whose isomorphisms are identities naturally equivalent maps into the nerve are
equal; the opposite of `Δⁿ` is such a category.

## Main results

* `InfinityCat.eq_of_areNaturallyEquivalent_nerve_of_gaunt`
* `InfinityCat.eq_of_areNaturallyEquivalent_nDelta`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {n : ℕ} {A : SSet.{u}}

/-- Isomorphisms of `Δⁿ` are identities. -/
theorem DeltaN.eq_eqToHom_of_isIso {X Y : DeltaN.{u} n} (f : X ⟶ Y) [IsIso f] :
    ∃ h : X = Y, f = eqToHom h := by
  have hk : ∀ k, IsIso (f k) := fun k =>
    ⟨inv f k, congrFun (IsIso.hom_inv_id f) k, congrFun (IsIso.inv_hom_id f) k⟩
  obtain ⟨I⟩ := X
  obtain ⟨J⟩ := Y
  obtain rfl : I = J := funext fun k => by
    have := hk k
    have h₁ := SimplexCategory.len_le_of_mono (f k)
    have h₂ := SimplexCategory.len_le_of_epi (f k)
    exact SimplexCategory.ext (le_antisymm h₁ h₂)
  refine ⟨rfl, funext fun k => ?_⟩
  have := hk k
  exact SimplexCategory.eq_id_of_isIso (f k)

variable {J D : Type u} [Category.{0} D]

/-- Maps into the nerve of a category whose isomorphisms are identities are equal if they are
naturally equivalent. -/
theorem eq_of_areNaturallyEquivalent_nerve_of_gaunt
    (hD : ∀ {x y : D} (f : x ⟶ y), IsIso f → ∃ h : x = y, f = eqToHom h)
    {f g : A ⟶ nerve D} (h : AreNaturallyEquivalent f g) : f = g := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_
  obtain ⟨k⟩ := m
  induction k using SimplexCategory.rec with | _ k => ?_
  let ψ : nerve (InducedCategory (Fin (k + 1)) (ULift.down.{u})) ⟶ A :=
    { app := fun d => ↾fun c => A.map (Quiver.Hom.op (X := d.unop) (Y := ⦋k⦌)
        (SimplexCategory.Hom.mk
          ⟨fun i => (c.obj i).down, fun i j hij => leOfHom (c.map (homOfLE hij)).hom⟩)) a
      naturality := fun d d' g => ConcreteCategory.hom_ext _ _ fun c =>
        (congrArg (fun t => A.map t a) (show _ = Quiver.Hom.op (X := d.unop) (Y := ⦋k⦌)
          (SimplexCategory.Hom.mk
            ⟨fun i => (c.obj i).down, fun i j hij => leOfHom (c.map (homOfLE hij)).hom⟩) ≫ g
          from rfl)).trans (A.map_comp_apply _ g a) }
  let c₀ : (nerve (InducedCategory (Fin (k + 1)) (ULift.down.{u}))) _⦋k⦌ :=
    { obj := fun i => ULift.up i
      map := fun φ => InducedCategory.homMk φ }
  have hc₀ : ψ.app (op ⦋k⦌) c₀ = a :=
    (congrArg (fun t : (⦋k⦌ : SimplexCategory) ⟶ ⦋k⦌ => A.map t.op a)
      (SimplexCategory.Hom.ext _ _ rfl)).trans (A.map_id_apply (op ⦋k⦌) a)
  suffices e : ψ ≫ f = ψ ≫ g by
    rw [← hc₀]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋k⦌)) c₀
  obtain ⟨H, h₀, h₁, hH⟩ := AreNaturallyEquivalent.comp_left h ψ
  obtain ⟨F, G, α, rfl⟩ := exists_eq_nerveHomotopy H
  rw [ι₀_nerveHomotopy] at h₀
  rw [ι₁_nerveHomotopy] at h₁
  rw [isInvertibleTransformation_nerveHomotopy_iff] at hH
  have hobj : ∀ j, F.obj j = G.obj j := fun j => (hD (α.app j) (hH j)).1
  have happ : ∀ j, α.app j = eqToHom (hobj j) := fun j => (hD (α.app j) (hH j)).2
  have hFG : F = G := CategoryTheory.Functor.ext hobj fun x y φ => by
    have e := α.naturality φ
    rw [happ, happ] at e
    rw [← Category.assoc, ← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← h₀, ← h₁, hFG]

/-- Naturally equivalent maps into the nerve of the opposite of `Δⁿ` are equal. -/
theorem eq_of_areNaturallyEquivalent_nDelta {f g : A ⟶ NDelta.{u} n}
    (h : AreNaturallyEquivalent f g) : f = g :=
  eq_of_areNaturallyEquivalent_nerve_of_gaunt (fun {x y} φ _ => by
    obtain ⟨e, he⟩ := DeltaN.eq_eqToHom_of_isIso φ.unop
    exact ⟨(congrArg op e).symm, Quiver.Hom.unop_inj (by rw [he, eqToHom_unop])⟩) h

end InfinityCat
