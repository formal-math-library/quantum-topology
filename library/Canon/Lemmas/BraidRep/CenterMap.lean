import Canon.Lemmas.BraidRep.Basic
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Braid group actions in the centre under a monoidal functor

Let `G : 𝒜 ⥤ ℬ` be a monoidal functor, `T` an object of the Drinfeld centre of `𝒜` and `T'` an
object of the centre of `ℬ` whose underlying object is isomorphic to the image of that of `T`.
If the half-braiding of `T'` at its own underlying object is the image of that of `T`, then the
braid group actions on the tensor powers of `T'` are the images under `G` of those on the tensor
powers of `T`, through the comparison isomorphisms `BraidRep.centerPowIso`
(`BraidRep.center_rep_map`).  For a faithful `G`, finiteness of the braid group images passes
from `T'` to `T` (`BraidRep.finite_range_rep_center_of_map`).
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ v₂ u₂

namespace BraidRep

section Center

open Functor.LaxMonoidal

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜]
variable {ℬ : Type u₂} [Category.{v₂} ℬ] [MonoidalCategory ℬ]

/-- For a monoidal functor `G : 𝒜 ⥤ ℬ`, an object `T` of the centre of `𝒜` and an object `T'` of
the centre of `ℬ` with `e : T'.1 ≅ G.obj T.1`: the comparison isomorphism between the underlying
object of the `n`-th tensor power of `T'` and the image under `G` of the underlying object of
the `n`-th tensor power of `T`. -/
noncomputable def centerPowIso (G : 𝒜 ⥤ ℬ) [G.Monoidal] (T : Center 𝒜) (T' : Center ℬ)
    (e : T'.1 ≅ G.obj T.1) :
    (n : ℕ) → ((tensorPow T' n).1 ≅ G.obj (tensorPow T n).1)
  | 0 => Functor.Monoidal.εIso G
  | n + 1 => (e ⊗ᵢ centerPowIso G T T' e n) ≪≫ Functor.Monoidal.μIso G T.1 (tensorPow T n).1

/-- In the centre, the braiding of the first two factors of `Z ⊗ (Z ⊗ Y)` is, on underlying
objects, the half-braiding of `Z` at itself applied to the first two factors. -/
theorem braidFirst_hom_f (Z Y : Center 𝒜) :
    (braidFirst Z Y).hom.f =
      (α_ Z.1 Z.1 Y.1).inv ≫ (Z.2.β Z.1).hom ▷ Y.1 ≫ (α_ Z.1 Z.1 Y.1).hom := by
  rw [braidFirst_hom, Center.comp_f, Center.comp_f, Center.associator_inv_f,
    Center.associator_hom_f, Center.whiskerRight_f]
  rfl

/-- If the half-braiding of `T'` at its own underlying object is the image of that of `T`, the
same holds for the half-braidings applied to the first two of three factors. -/
theorem map_halfBraiding_first (G : 𝒜 ⥤ ℬ) [G.Monoidal] (T : Center 𝒜) (T' : Center ℬ)
    (e : T'.1 ≅ G.obj T.1)
    (h : (T'.2.β T'.1).hom ≫ (e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1 =
      (e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1 ≫ G.map (T.2.β T.1).hom)
    {Y' : ℬ} {Y : 𝒜} (τ : Y' ⟶ G.obj Y) :
    ((α_ T'.1 T'.1 Y').inv ≫ (T'.2.β T'.1).hom ▷ Y' ≫ (α_ T'.1 T'.1 Y').hom) ≫
        (e.hom ⊗ₘ ((e.hom ⊗ₘ τ) ≫ μ G T.1 Y)) ≫ μ G T.1 (T.1 ⊗ Y) =
      ((e.hom ⊗ₘ ((e.hom ⊗ₘ τ) ≫ μ G T.1 Y)) ≫ μ G T.1 (T.1 ⊗ Y)) ≫
        G.map ((α_ T.1 T.1 Y).inv ≫ (T.2.β T.1).hom ▷ Y ≫ (α_ T.1 T.1 Y).hom) := by
  have key : (e.hom ⊗ₘ ((e.hom ⊗ₘ τ) ≫ μ G T.1 Y)) ≫ μ G T.1 (T.1 ⊗ Y) =
      (α_ T'.1 T'.1 Y').inv ≫ (((e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1) ⊗ₘ τ) ≫
        μ G (T.1 ⊗ T.1) Y ≫ G.map (α_ T.1 T.1 Y).hom := by
    have h1 : (e.hom ⊗ₘ ((e.hom ⊗ₘ τ) ≫ μ G T.1 Y)) =
        (e.hom ⊗ₘ (e.hom ⊗ₘ τ)) ≫ G.obj T.1 ◁ μ G T.1 Y := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : (((e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1) ⊗ₘ τ) =
        ((e.hom ⊗ₘ e.hom) ⊗ₘ τ) ≫ μ G T.1 T.1 ▷ G.obj Y := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h1, h2, Category.assoc, whiskerLeft_μ_comp_μ, Category.assoc,
      associator_inv_naturality_assoc]
  have h3 : (T'.2.β T'.1).hom ▷ Y' ≫ (((e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1) ⊗ₘ τ) =
      (((e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1) ⊗ₘ τ) ≫ G.map (T.2.β T.1).hom ▷ G.obj Y := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, h, Category.assoc]
  rw [key]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h3, μ_natural_left_assoc, ← G.map_comp, ← G.map_comp, Iso.hom_inv_id_assoc]

/-- If the half-braiding of `T'` at its own underlying object is the image of that of `T`, the
generators of the braid group actions on the tensor powers of `T'` are the images under `G` of
those on the tensor powers of `T`. -/
theorem center_gen_map (G : 𝒜 ⥤ ℬ) [G.Monoidal] (T : Center 𝒜) (T' : Center ℬ)
    (e : T'.1 ≅ G.obj T.1)
    (h : (T'.2.β T'.1).hom ≫ (e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1 =
      (e.hom ⊗ₘ e.hom) ≫ μ G T.1 T.1 ≫ G.map (T.2.β T.1).hom) :
    ∀ (n : ℕ) (i : Fin n),
      (gen T' n i).hom.f ≫ (centerPowIso G T T' e (n + 1)).hom =
        (centerPowIso G T T' e (n + 1)).hom ≫ G.map (gen T n i).hom.f
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [gen_zero, gen_zero, braidFirst_hom_f, braidFirst_hom_f]
      exact map_halfBraiding_first G T T' e h (centerPowIso G T T' e n).hom
    | succ j =>
      have ih := center_gen_map G T T' e h n j
      change T'.1 ◁ (gen T' n j).hom.f ≫ (e.hom ⊗ₘ (centerPowIso G T T' e (n + 1)).hom) ≫
          μ G T.1 (tensorPow T (n + 1)).1 =
        ((e.hom ⊗ₘ (centerPowIso G T T' e (n + 1)).hom) ≫ μ G T.1 (tensorPow T (n + 1)).1) ≫
          G.map (T.1 ◁ (gen T n j).hom.f)
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ih, Category.assoc,
        ← μ_natural_right, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- If the half-braiding of `T'` at its own underlying object is the image of that of `T`, the
braid group actions on the tensor powers of `T'` are the images under `G` of those on the
tensor powers of `T`. -/
theorem center_rep_map (G : 𝒜 ⥤ ℬ) [G.Monoidal] (T : Center 𝒜) (T' : Center ℬ)
    (e : T'.1 ≅ G.obj T.1)
    (h : (T'.2.β T'.1).hom ≫ (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ G T.1 T.1 =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ G T.1 T.1 ≫ G.map (T.2.β T.1).hom)
    (n : ℕ) (b : Braid.BraidGroup n) :
    (rep T' n b).hom.f ≫ (centerPowIso G T T' e n).hom =
      (centerPowIso G T T' e n).hom ≫ G.map (rep T n b).hom.f := by
  cases n with
  | zero =>
    change 𝟙 _ ≫ _ = _ ≫ G.map (𝟙 _)
    rw [Category.id_comp, G.map_id, Category.comp_id]
  | succ n =>
    have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n + 1))) := by
      rw [Braid.BraidGroup.closure_range_σ]
      exact Subgroup.mem_top b
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [rep_σ, rep_σ]
      exact center_gen_map G T T' e h n i
    | one =>
      rw [map_one, map_one]
      change 𝟙 _ ≫ _ = _ ≫ G.map (𝟙 _)
      rw [Category.id_comp, G.map_id, Category.comp_id]
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul]
      change ((rep T' (n + 1) y).hom.f ≫ (rep T' (n + 1) x).hom.f) ≫ _ =
        _ ≫ G.map ((rep T (n + 1) y).hom.f ≫ (rep T (n + 1) x).hom.f)
      rw [Category.assoc, hx, reassoc_of% hy, G.map_comp]
    | inv x _ hx =>
      rw [map_inv, map_inv]
      change (rep T' (n + 1) x).inv.f ≫ _ = _ ≫ G.map (rep T (n + 1) x).inv.f
      have h1 : (rep T' (n + 1) x).inv.f ≫ (rep T' (n + 1) x).hom.f = 𝟙 _ :=
        congrArg Center.Hom.f (rep T' (n + 1) x).inv_hom_id
      have h2 : (rep T (n + 1) x).hom.f ≫ (rep T (n + 1) x).inv.f = 𝟙 _ :=
        congrArg Center.Hom.f (rep T (n + 1) x).hom_inv_id
      calc (rep T' (n + 1) x).inv.f ≫ (centerPowIso G T T' e (n + 1)).hom
          = (rep T' (n + 1) x).inv.f ≫ (centerPowIso G T T' e (n + 1)).hom ≫
              G.map ((rep T (n + 1) x).hom.f ≫ (rep T (n + 1) x).inv.f) := by
            rw [h2, G.map_id, Category.comp_id]
        _ = (rep T' (n + 1) x).inv.f ≫ ((rep T' (n + 1) x).hom.f ≫
              (centerPowIso G T T' e (n + 1)).hom) ≫ G.map (rep T (n + 1) x).inv.f := by
            rw [hx, G.map_comp, Category.assoc]
        _ = (centerPowIso G T T' e (n + 1)).hom ≫ G.map (rep T (n + 1) x).inv.f := by
            rw [Category.assoc, reassoc_of% h1]

/-- With a faithful functor, finiteness of the braid group images passes from `T'` to `T`. -/
theorem finite_range_rep_center_of_map (G : 𝒜 ⥤ ℬ) [G.Monoidal] [G.Faithful] (T : Center 𝒜)
    (T' : Center ℬ) (e : T'.1 ≅ G.obj T.1)
    (h : (T'.2.β T'.1).hom ≫ (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ G T.1 T.1 =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ G T.1 T.1 ≫ G.map (T.2.β T.1).hom)
    (n : ℕ) (hfin : (Set.range (rep T' n)).Finite) : (Set.range (rep T n)).Finite := by
  classical
  have key : ∀ b c : Braid.BraidGroup n, rep T' n b = rep T' n c → rep T n b = rep T n c := by
    intro b c hbc
    apply Iso.ext
    apply Center.ext
    apply G.map_injective
    have hb := center_rep_map G T T' e h n b
    have hc := center_rep_map G T T' e h n c
    rw [hbc] at hb
    have := hb.symm.trans hc
    exact (cancel_epi (centerPowIso G T T' e n).hom).1 this
  let F : Aut (tensorPow T' n) → Aut (tensorPow T n) := fun a =>
    if ha : ∃ b, rep T' n b = a then rep T n ha.choose else 1
  refine (hfin.image F).subset ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨rep T' n b, Set.mem_range_self b, ?_⟩
  have hex : ∃ c, rep T' n c = rep T' n b := ⟨b, rfl⟩
  change (if ha : ∃ c, rep T' n c = rep T' n b then rep T n ha.choose else 1) = rep T n b
  rw [dif_pos hex]
  exact key _ _ hex.choose_spec

end Center

end BraidRep
