/-
Germs of sections of Godement's resolution.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic

/-!
# Germs of sections of Godement's resolution

A discontinuous section has a value at each point, and its germ at a point is given by its values
near the point.  So the canonical truncations of a complex of presheaves are conditions on the germs
of the sections of Godement's resolutions of its terms.

## Main definitions

* `FurtherNotions.DeligneWeight.germAt F x` and `FurtherNotions.DeligneWeight.valueAt F x`: the germ of a
  global section of `F` and the value of a discontinuous section at the point `x`.
* `FurtherNotions.DeligneWeight.stalkTruncation d m b q x`: the canonical truncation `τ≤m` in the stalks
  of Godement's resolutions.

## Main results

* `FurtherNotions.DeligneWeight.germAt_mem_stalkTruncation_iff`: the germ of a section belongs to the
  truncation if the values near the point do.
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopCat.Presheaf TopologicalSpace Topology
open scoped AlgebraicGeometry

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {X : TopCat.{0}}

section Germs

variable {F F' : RationalPresheaf X} {x : X}

theorem stalkMap_comp {F'' : RationalPresheaf X} (φ : F ⟶ F') (ψ : F' ⟶ F'') (s : F.stalk x) :
    stalkMap ψ x (stalkMap φ x s) = stalkMap (φ ≫ ψ) x s :=
  (ConcreteCategory.congr_hom ((stalkFunctor _ x).map_comp φ ψ) s).symm

theorem stalkMap_zero (s : F.stalk x) : stalkMap (0 : F ⟶ F') x s = 0 := by
  obtain ⟨V, hV, a, rfl⟩ := exists_germ_eq F s
  rw [stalkMap_germ]
  exact map_zero (F'.germ V x hV).hom

variable (F x) in
/-- The germ of a global section at a point. -/
abbrev germAt : F.obj (op ⊤) →ₗ[ℚ] F.stalk x :=
  (F.germ ⊤ x trivial).hom

variable (F x) in
/-- The value of a discontinuous section at a point. -/
def valueAt : (discontinuous F).obj (op ⊤) →ₗ[ℚ] F.stalk x :=
  LinearMap.proj (⟨x, trivial⟩ : (⊤ : Opens X))

theorem germAt_app (φ : F ⟶ F') (s : F.obj (op ⊤)) :
    germAt F' x (φ.app (op ⊤) s) = stalkMap φ x (germAt F x s) :=
  (stalkMap_germ φ (U := ⊤) trivial s).symm

/-- The germ of a discontinuous section is zero if the section is zero near the point. -/
theorem germAt_eq_zero_iff {s : (discontinuous F).obj (op ⊤)} :
    germAt (discontinuous F) x s = 0 ↔ ∀ᶠ y in 𝓝 x, valueAt F y s = 0 := by
  constructor
  · intro h
    obtain ⟨V, hV, hx, hs⟩ :=
      exists_restrict_eq_zero (F := discontinuous F) (U := ⊤) (x := x) trivial h
    exact Filter.mem_of_superset (V.isOpen.mem_nhds hx) fun y hy => congrFun hs (⟨y, hy⟩ : V)
  · intro h
    obtain ⟨V, hVN, hV, hx⟩ := mem_nhds_iff.1 h
    have h1 := (discontinuous F).germ_res_apply (homOfLE le_top : (⟨V, hV⟩ : Opens X) ⟶ ⊤) x hx s
    have h2 : (discontinuous F).map (homOfLE le_top : (⟨V, hV⟩ : Opens X) ⟶ ⊤).op s = 0 :=
      funext fun y => hVN y.2
    rw [germAt, ← h1, h2]
    exact map_zero ((discontinuous F).germ ⟨V, hV⟩ x hx).hom

/-- A section whose germ at a point is zero has the germ zero near it. -/
theorem eventually_germAt_eq_zero {s : F.obj (op ⊤)} (h : germAt F x s = 0) :
    ∀ᶠ y in 𝓝 x, germAt F y s = 0 := by
  have h1 := germAt_app (x := x) (toDiscontinuous F) s
  rw [h, map_zero] at h1
  exact germAt_eq_zero_iff.1 h1

/-- If all sections extend to the space, each germ is that of a global section. -/
theorem surjective_germAt
    (h : ∀ U : Opens X, Function.Surjective (F.map (homOfLE (le_top : U ≤ ⊤)).op)) :
    Function.Surjective (germAt F x) := by
  intro r
  obtain ⟨U, hU, t, rfl⟩ := exists_germ_eq F r
  obtain ⟨s, rfl⟩ := h U t
  exact ⟨s, (F.germ_res_apply (homOfLE le_top) x hU s).symm⟩

open Classical in
/-- Discontinuous sections extend to the space. -/
theorem surjective_discontinuous_map (U : Opens X) :
    Function.Surjective ((discontinuous F).map (homOfLE (le_top : U ≤ ⊤)).op) := fun t =>
  ⟨fun y => if h : y.1 ∈ U then (t : ∀ y : U, F.stalk y.1) ⟨y.1, h⟩ else 0,
    funext fun y => dif_pos y.2⟩

theorem surjective_germAt_discontinuous : Function.Surjective (germAt (discontinuous F) x) :=
  surjective_germAt surjective_discontinuous_map

/-- A section whose germ in a direct image is zero has the germ zero at each point above. -/
theorem germAt_eq_zero_of_pushforward {U : TopCat.{0}} {j : U ⟶ X} {F : RationalPresheaf U} {y : U}
    {s : F.obj (op ⊤)} (h : germAt (j _* F) (j y) s = 0) : germAt F y s = 0 :=
  (ConcreteCategory.congr_hom (stalkPushforward_germ _ j F ⊤ y trivial) s).symm.trans
    ((congrArg (F.stalkPushforward _ j y) h).trans (map_zero (F.stalkPushforward _ j y).hom))

/-- Each germ of the direct image of discontinuous sections is that of a global section. -/
theorem surjective_germAt_pushforward {U : TopCat.{0}} (j : U ⟶ X) (F : RationalPresheaf U) :
    Function.Surjective (germAt (j _* discontinuous F) x) :=
  surjective_germAt fun V => surjective_discontinuous_map ((Opens.map j).obj V)

end Germs

variable {A : ℕ → RationalPresheaf X} (d : ∀ q, A q ⟶ A (q + 1))

/-- The canonical truncation in the stalks of Godement's resolutions of the terms of a complex: all
elements in the terms below `m`, those that the coboundary kills in the term `m`, and zero above.
For `m = ⊤` there is no condition. -/
def stalkTruncation (m : WithTop ℤ) (b q : ℕ) (x : X) :
    Submodule ℚ ((godement (A q) b).stalk x) where
  carrier := {s | (m < (q : ℤ) → s = 0) ∧ (m = (q : ℤ) → stalkMap (godementMap (d q) b) x s = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => map_zero _⟩
  add_mem' hs ht := ⟨fun h => by simp [hs.1 h, ht.1 h], fun h => by simp [hs.2 h, ht.2 h]⟩
  smul_mem' a s hs := ⟨fun h => by simp [hs.1 h], fun h => by simp [hs.2 h]⟩

variable {d}

section Truncation

variable {m m' : WithTop ℤ} {b q : ℕ} {x : X}

theorem stalkTruncation_mono (h : m ≤ m') :
    stalkTruncation d m b q x ≤ stalkTruncation d m' b q x := fun s hs =>
  ⟨fun hq => hs.1 (h.trans_lt hq), fun hq => by
    obtain rfl | h := h.eq_or_lt
    · exact hs.2 hq
    · rw [hs.1 (hq ▸ h), map_zero]⟩

/-- The coboundary of the coefficients respects the truncations. -/
theorem stalkMap_godementMap_mem (hd : ∀ q, d q ≫ d (q + 1) = 0)
    {s : (godement (A q) b).stalk x} (hs : s ∈ stalkTruncation d m b q x) :
    stalkMap (godementMap (d q) b) x s ∈ stalkTruncation d m b (q + 1) x := by
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    have h1 := WithTop.coe_lt_coe.1 h
    rcases eq_or_ne m q with rfl | hq
    · exact hs.2 rfl
    · rw [hs.1 (WithTop.coe_lt_coe.2 (by omega)), map_zero]
  · rw [stalkMap_comp, ← godementMap_comp, hd, godementMap_zero, stalkMap_zero]

/-- The coboundaries of Godement's resolutions respect the truncations. -/
theorem stalkMap_godementCoboundary_mem {s : (godement (A q) b).stalk x}
    (hs : s ∈ stalkTruncation d m b q x) :
    stalkMap (godementCoboundary (A q) b) x s ∈ stalkTruncation d m (b + 1) q x := by
  refine ⟨fun h => by rw [hs.1 h, map_zero], fun h => ?_⟩
  rw [stalkMap_comp, ← godementMap_comp_godementCoboundary, ← stalkMap_comp, hs.2 h, map_zero]

/-- The germ of a section of Godement's resolution belongs to the truncation if the values near the
point do. -/
theorem germAt_mem_stalkTruncation_iff {s : (godement (A q) (b + 1)).obj (op ⊤)} :
    germAt (godement (A q) (b + 1)) x s ∈ stalkTruncation d m (b + 1) q x ↔
      ∀ᶠ y in 𝓝 x, valueAt (godement (A q) b) y s ∈ stalkTruncation d m b q y := by
  constructor
  · intro h
    rcases lt_trichotomy m (q : ℤ) with hm | hm | hm
    · filter_upwards [germAt_eq_zero_iff.1 (h.1 hm)] with y hy
      rw [hy]
      exact zero_mem _
    · have h1 := h.2 hm
      rw [← germAt_app] at h1
      filter_upwards [germAt_eq_zero_iff.1 h1] with y hy
      exact ⟨fun h => (h.ne hm).elim, fun _ => hy⟩
    · exact .of_forall fun y => ⟨fun h => (h.not_gt hm).elim, fun h => (hm.ne' h).elim⟩
  · refine fun h => ⟨fun hm => germAt_eq_zero_iff.2 (h.mono fun y hy => hy.1 hm), fun hm => ?_⟩
    rw [← germAt_app]
    exact germAt_eq_zero_iff.2 (h.mono fun y hy => hy.2 hm)

/-- A section whose germ at a point belongs to the truncation has its germs near the point in the
truncation. -/
theorem eventually_germAt_mem {s : (godement (A q) b).obj (op ⊤)}
    (h : germAt (godement (A q) b) x s ∈ stalkTruncation d m b q x) :
    ∀ᶠ y in 𝓝 x, germAt (godement (A q) b) y s ∈ stalkTruncation d m b q y := by
  rcases lt_trichotomy m (q : ℤ) with hm | hm | hm
  · exact (eventually_germAt_eq_zero (h.1 hm)).mono fun y hy => by
      rw [hy]
      exact zero_mem _
  · have h1 := h.2 hm
    rw [← germAt_app] at h1
    exact (eventually_germAt_eq_zero h1).mono fun y hy =>
      ⟨fun h => (h.ne hm).elim, fun _ => (germAt_app _ _).symm.trans hy⟩
  · exact .of_forall fun y => ⟨fun h => (h.not_gt hm).elim, fun h => (hm.ne' h).elim⟩

end Truncation

end FurtherNotions.DeligneWeight

end
