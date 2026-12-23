/-
Local homology maps of maps with an isolated preimage, and their independence of the window.
-/
import Canon.Lemmas.Export.LocalDegreeSign

/-!
# Local maps on different windows

A map which is continuous on an open window `U` about `x` and sends no other point of `U` to the
image of `x` induces a map of local homology at `x`.  A class on one window with prescribed
images gives one on every other window.

## Main results

* `Export.exists_window_class`: a pair of prescribed images passes from one window to another.
* `Export.window_image_neg`: opposite images in the source have opposite images in the target.
-/

open AlgebraicTopology CategoryTheory Set Topology

universe u

namespace Export

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The map of local homology at `w` of a map which sends no other point to `y`. -/
noncomputable def pointMap {W : Type u} [TopologicalSpace W] (g : C(W, N)) (w : W) {y : N}
    (hne : MapsTo g ({w}ᶜ : Set W) ({y}ᶜ : Set N)) (i : ℕ) :
    homologyAlong ℤ ({w} : Set W) i ⟶ homologyAlong ℤ ({y} : Set N) i :=
  relativeHomology.map ℤ g (subset_univ ({w}ᶜ : Set W)) (subset_univ ({y}ᶜ : Set N))
    (mapsTo_univ _ _) hne i

/-- The inclusion of a window, as a map of pairs at a point of it. -/
noncomputable def inclMap (U : Set M) {x : M} (hx : x ∈ U) (i : ℕ) :
    homologyAlong ℤ ({(⟨x, hx⟩ : U)} : Set U) i ⟶ homologyAlong ℤ ({x} : Set M) i :=
  pointMap (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) ⟨x, hx⟩
    (fun _ hp h => hp (Subtype.ext h)) i

/-- Two composites with the same underlying map agree on local homology. -/
theorem pointMap_map_eq {W₁ W₂ W : Type u} [TopologicalSpace W₁] [TopologicalSpace W₂]
    [TopologicalSpace W] {i₁ : W → W₁} (h₁ : Continuous i₁) (h₁' : Function.Injective i₁)
    {i₂ : W → W₂} (h₂ : Continuous i₂) (h₂' : Function.Injective i₂) (g₁ : C(W₁, N))
    (g₂ : C(W₂, N)) (hg : ∀ v, g₁ (i₁ v) = g₂ (i₂ v)) (w : W) {y : N}
    (hne₁ : MapsTo g₁ ({i₁ w}ᶜ : Set W₁) ({y}ᶜ : Set N))
    (hne₂ : MapsTo g₂ ({i₂ w}ᶜ : Set W₂) ({y}ᶜ : Set N)) (γ : homologyAlong ℤ ({w} : Set W) n) :
    (pointMap g₁ (i₁ w) hne₁ n).hom ((homologyAlong.map ℤ i₁ h₁ h₁' w n).hom γ) =
      (pointMap g₂ (i₂ w) hne₂ n).hom ((homologyAlong.map ℤ i₂ h₂ h₂' w n).hom γ) :=
  relativeHomology.map_map_eq_map_map ℤ (⟨i₁, h₁⟩ : C(W, W₁)) g₁ (⟨i₂, h₂⟩ : C(W, W₂)) g₂
    (ContinuousMap.ext hg) (subset_univ _) (subset_univ _) (subset_univ _) (subset_univ _)
    _ _ _ _ _ _ _ _ n γ

/-- **Independence of the window.** A class on one window with given images in the source and
the target gives one on every other window. -/
theorem exists_window_class [T2Space M] {f : M → N} {x : M} {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ V) {gU : C(U, N)} {gV : C(V, N)}
    (hgU : ∀ p : U, gU p = f p) (hgV : ∀ p : V, gV p = f p)
    (hneU : MapsTo gU ({(⟨x, hxU⟩ : U)}ᶜ : Set U) ({f x}ᶜ : Set N))
    (hneV : MapsTo gV ({(⟨x, hxV⟩ : V)}ᶜ : Set V) ({f x}ᶜ : Set N))
    {a : homologyAlong ℤ ({x} : Set M) n} {b : homologyAlong ℤ ({f x} : Set N) n}
    (α : homologyAlong ℤ ({(⟨x, hxU⟩ : U)} : Set U) n)
    (ha : (inclMap U hxU n).hom α = a)
    (hb : (pointMap gU (⟨x, hxU⟩ : U) hneU n).hom α = b) :
    ∃ β : homologyAlong ℤ ({(⟨x, hxV⟩ : V)} : Set V) n,
      (inclMap V hxV n).hom β = a ∧ (pointMap gV (⟨x, hxV⟩ : V) hneV n).hom β = b := by
  let iU : ↥(U ∩ V) → U := fun y => ⟨y.1, y.2.1⟩
  let iV : ↥(U ∩ V) → V := fun y => ⟨y.1, y.2.2⟩
  have hiU : IsOpenEmbedding iU := IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
    (show IsOpenEmbedding (Subtype.val : ↥(U ∩ V) → M) from
      (hU.inter hV).isOpenEmbedding_subtypeVal)
  have hiV : IsOpenEmbedding iV := IsOpenEmbedding.of_comp _ hV.isOpenEmbedding_subtypeVal
    (show IsOpenEmbedding (Subtype.val : ↥(U ∩ V) → M) from
      (hU.inter hV).isOpenEmbedding_subtypeVal)
  obtain ⟨γ, hγ⟩ := (homologyAlong.bijective_map ℤ iU hiU ⟨x, hxU, hxV⟩ n).2 α
  refine ⟨(homologyAlong.map ℤ iV hiV.continuous hiV.injective ⟨x, hxU, hxV⟩ n).hom γ, ?_, ?_⟩
  · refine Eq.trans ?_ ha
    rw [← hγ]
    exact pointMap_map_eq hiV.continuous hiV.injective hiU.continuous hiU.injective
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) (fun _ => rfl) ⟨x, hxU, hxV⟩
      (fun _ hp h => hp (Subtype.ext h)) (fun _ hp h => hp (Subtype.ext h)) γ
  · refine Eq.trans ?_ hb
    rw [← hγ]
    exact pointMap_map_eq hiV.continuous hiV.injective hiU.continuous hiU.injective gV gU
      (fun v => (hgV (iV v)).trans (hgU (iU v)).symm) ⟨x, hxU, hxV⟩ hneV hneU γ

/-- Two classes with opposite images in the source have opposite images in the target. -/
theorem window_image_neg [T2Space M] {f : M → N} {x : M} {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ V) {gU : C(U, N)} {gV : C(V, N)}
    (hgU : ∀ p : U, gU p = f p) (hgV : ∀ p : V, gV p = f p)
    (hneU : MapsTo gU ({(⟨x, hxU⟩ : U)}ᶜ : Set U) ({f x}ᶜ : Set N))
    (hneV : MapsTo gV ({(⟨x, hxV⟩ : V)}ᶜ : Set V) ({f x}ᶜ : Set N))
    {a : homologyAlong ℤ ({x} : Set M) n} {b b' : homologyAlong ℤ ({f x} : Set N) n}
    (α : homologyAlong ℤ ({(⟨x, hxU⟩ : U)} : Set U) n) (β : homologyAlong ℤ ({(⟨x, hxV⟩ : V)} : Set V) n)
    (ha : (inclMap U hxU n).hom α = a)
    (hb : (pointMap gU (⟨x, hxU⟩ : U) hneU n).hom α = b)
    (ha' : (inclMap V hxV n).hom β = -a)
    (hb' : (pointMap gV (⟨x, hxV⟩ : V) hneV n).hom β = b') : b' = -b := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_window_class hU hV hxU hxV hgU hgV hneU hneV α ha hb
  have hinj : Function.Injective (inclMap V hxV n).hom :=
    (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M)) hV.isOpenEmbedding_subtypeVal ⟨x, hxV⟩
      isClosed_singleton (fun _ hp h => hp (Subtype.ext h)) n).1
  have e : β = -γ := hinj (ha'.trans ((map_neg _ γ).trans (congrArg Neg.neg hγ)).symm)
  rw [← hb', e, map_neg, hγ']

end Export
