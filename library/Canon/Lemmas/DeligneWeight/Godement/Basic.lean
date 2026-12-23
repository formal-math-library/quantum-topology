/-
Exactness properties of Godement's resolution.
-/
import Canon.FurtherNotions.DeligneWeight.Godement

/-!
# Godement's resolution is exact

The discontinuous sections of presheaves form an exact functor: a sequence that is exact on stalks
becomes exact on the sections over every open set.  Godement's resolution of a presheaf is exact on
stalks, because a cocycle is near each point the coboundary of its value there.

## Main definitions

* `ComparisonTheorems.DeligneWeight.IsStalkExact φ ψ`: the sequence of the maps `φ` and `ψ` is exact on
  stalks.

## Main results

* `ComparisonTheorems.DeligneWeight.godementCoboundary_comp`: Godement's resolution is a complex.
* `ComparisonTheorems.DeligneWeight.IsStalkExact.exists_discontinuousMap_eq`: exactness of the functor.
* `ComparisonTheorems.DeligneWeight.isStalkExact_godementCoboundary`: exactness of the resolution.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X : TopCat.{0}} {F F' F'' : RationalPresheaf X}

/-- The map of the stalks at `x` that a map of presheaves gives. -/
abbrev stalkMap (φ : F ⟶ F') (x : X) : F.stalk x →ₗ[ℚ] F'.stalk x :=
  ((stalkFunctor (ModuleCat ℚ) x).map φ).hom

/-- The map of the stalks sends the germ of a section to the germ of its image. -/
theorem stalkMap_germ (φ : F ⟶ F') {U : Opens X} {x : X} (hx : x ∈ U) (s : F.obj (op U)) :
    stalkMap φ x (F.germ U x hx s) = F'.germ U x hx (φ.app (op U) s) :=
  stalkFunctor_map_germ_apply U x hx φ s

/-- A section whose germ at a point is zero is zero near it. -/
theorem exists_restrict_eq_zero {U : Opens X} {x : X} (hx : x ∈ U) {s : F.obj (op U)}
    (h : F.germ U x hx s = 0) : ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧
      F.map (homOfLE hV).op s = 0 := by
  obtain ⟨V, hV, i, i', he⟩ := germ_eq F x hx hx s 0 (h.trans (map_zero (F.germ U x hx).hom).symm)
  exact ⟨V, i.le, hV, he.trans (map_zero (F.map i'.op).hom)⟩

/-- The germs of the image of a section are the images of its germs. -/
theorem comp_toDiscontinuous (φ : F ⟶ F') :
    φ ≫ toDiscontinuous F' = toDiscontinuous F ≫ discontinuousMap φ :=
  NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun x =>
    (stalkMap_germ φ x.2 s).symm

/-- The discontinuous sections are a functor. -/
theorem discontinuousMap_comp (φ : F ⟶ F') (ψ : F' ⟶ F'') :
    discontinuousMap (φ ≫ ψ) = discontinuousMap φ ≫ discontinuousMap ψ :=
  NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun x =>
    ConcreteCategory.congr_hom ((stalkFunctor _ x.1).map_comp φ ψ) (s x)

/-- The discontinuous sections take the zero map to the zero map. -/
theorem discontinuousMap_zero : discontinuousMap (0 : F ⟶ F') = 0 := by
  refine NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s =>
    funext fun x => ?_
  obtain ⟨V, hV, a, ha⟩ := exists_germ_eq F (s x)
  change stalkMap (0 : F ⟶ F') x.1 (s x) = 0
  rw [← ha, stalkMap_germ]
  exact map_zero (F'.germ V x.1 hV).hom

/-- Two coboundaries of Godement's resolution in a row are zero. -/
theorem godementCoboundary_comp (F : RationalPresheaf X) (n : ℕ) :
    godementCoboundary F n ≫ godementCoboundary F (n + 1) = 0 := by
  induction n with
  | zero =>
    change toDiscontinuous F ≫
      (toDiscontinuous (discontinuous F) - discontinuousMap (toDiscontinuous F)) = 0
    rw [Preadditive.comp_sub, comp_toDiscontinuous, sub_self]
  | succ n ih =>
    change godementCoboundary F (n + 1) ≫ (toDiscontinuous (godement F (n + 2)) -
      discontinuousMap (godementCoboundary F (n + 1))) = 0
    rw [Preadditive.comp_sub, comp_toDiscontinuous, ← Preadditive.sub_comp]
    change (toDiscontinuous (godement F (n + 1)) - (toDiscontinuous (godement F (n + 1)) -
      discontinuousMap (godementCoboundary F n))) ≫ _ = 0
    rw [sub_sub_cancel, ← discontinuousMap_comp, ih, discontinuousMap_zero]

/-- The map of resolutions commutes with the coboundaries. -/
theorem godementMap_comp_godementCoboundary (φ : F ⟶ F') (n : ℕ) :
    godementMap φ n ≫ godementCoboundary F' n = godementCoboundary F n ≫ godementMap φ (n + 1) := by
  induction n with
  | zero => exact comp_toDiscontinuous φ
  | succ n ih =>
    change discontinuousMap (godementMap φ n) ≫ (toDiscontinuous (godement F' (n + 1)) -
      discontinuousMap (godementCoboundary F' n)) = (toDiscontinuous (godement F (n + 1)) -
      discontinuousMap (godementCoboundary F n)) ≫ discontinuousMap (godementMap φ (n + 1))
    rw [Preadditive.comp_sub, Preadditive.sub_comp, ← discontinuousMap_comp,
      ← discontinuousMap_comp, ih, ← comp_toDiscontinuous]
    rfl

/-- The map of resolutions is a functor. -/
theorem godementMap_comp (φ : F ⟶ F') (ψ : F' ⟶ F'') (n : ℕ) :
    godementMap (φ ≫ ψ) n = godementMap φ n ≫ godementMap ψ n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg discontinuousMap ih).trans (discontinuousMap_comp _ _)

/-- The map of resolutions of the zero map is zero. -/
theorem godementMap_zero : ∀ n, godementMap (0 : F ⟶ F') n = 0
  | 0 => rfl
  | n + 1 => (congrArg discontinuousMap (godementMap_zero n)).trans discontinuousMap_zero

/-- The sequence of presheaves `F' → F → F''` is **exact on stalks** at `F`. -/
def IsStalkExact (φ : F' ⟶ F) (ψ : F ⟶ F'') : Prop :=
  ∀ x, Function.Exact (stalkMap φ x) (stalkMap ψ x)

/-- A complex is exact on stalks if each germ that goes to zero comes from a germ. -/
theorem isStalkExact_of_comp_eq_zero {φ : F' ⟶ F} {ψ : F ⟶ F''} (w : φ ≫ ψ = 0)
    (h : ∀ x (s : F.stalk x), stalkMap ψ x s = 0 → ∃ r, stalkMap φ x r = s) :
    IsStalkExact φ ψ := by
  refine fun x s => ⟨h x s, fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨U, hU, r, rfl⟩ := exists_germ_eq F' r
  rw [← hr, stalkMap_germ, stalkMap_germ]
  exact (congrArg _ (congrArg (fun φ => φ.app (op U) r) w)).trans (map_zero (F''.germ U x hU).hom)

/-- A complex is exact on stalks if a section that goes to zero comes from a section near each
point. -/
theorem isStalkExact_of_exists {φ : F' ⟶ F} {ψ : F ⟶ F''} (w : φ ≫ ψ = 0)
    (h : ∀ (U : Opens X) (s : F.obj (op U)), ψ.app (op U) s = 0 → ∀ x ∈ U,
      ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧ ∃ r, φ.app (op V) r = F.map (homOfLE hV).op s) :
    IsStalkExact φ ψ := by
  refine isStalkExact_of_comp_eq_zero w fun x s hs => ?_
  obtain ⟨U, hU, s, rfl⟩ := exists_germ_eq F s
  rw [stalkMap_germ] at hs
  obtain ⟨V, hVU, hV, he⟩ := exists_restrict_eq_zero hU hs
  obtain ⟨W, hWV, hW, r, hr⟩ := h V (F.map (homOfLE hVU).op s)
    ((NatTrans.naturality_apply ψ _ s).trans he) x hV
  refine ⟨F'.germ W x hW r, ?_⟩
  rw [stalkMap_germ, hr, germ_res_apply, germ_res_apply]

namespace IsStalkExact

variable {φ : F' ⟶ F} {ψ : F ⟶ F''} (h : IsStalkExact φ ψ)

include h

/-- In a sequence that is exact on stalks a section that goes to zero comes from a section near each
point. -/
theorem exists_restrict_eq {U : Opens X} {s : F.obj (op U)} (hs : ψ.app (op U) s = 0) {x : X}
    (hx : x ∈ U) : ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧
      ∃ r, φ.app (op V) r = F.map (homOfLE hV).op s := by
  obtain ⟨r, hr⟩ := (h x (F.germ U x hx s)).1 ((stalkMap_germ ψ hx s).trans
    ((congrArg _ hs).trans (map_zero (F''.germ U x hx).hom)))
  obtain ⟨W, hW, r, rfl⟩ := exists_germ_eq F' r
  rw [stalkMap_germ] at hr
  obtain ⟨V, hV, i, i', he⟩ := germ_eq F x hW hx _ _ hr
  exact ⟨V, i'.le, hV, F'.map i.op r, (NatTrans.naturality_apply φ i.op r).trans he⟩

/-- **The discontinuous sections are an exact functor**: a sequence that is exact on stalks becomes
exact on the sections over every open set. -/
theorem exists_discontinuousMap_eq {U : (Opens X)ᵒᵖ} {s : (discontinuous F).obj U}
    (hs : (discontinuousMap ψ).app U s = 0) : ∃ r, (discontinuousMap φ).app U r = s := by
  choose r hr using fun x : U.unop => (h x.1 (s x)).1 (congrFun hs x)
  exact ⟨r, funext hr⟩

/-- The discontinuous sections keep exactness on stalks. -/
theorem discontinuousMap : IsStalkExact (discontinuousMap φ) (discontinuousMap ψ) :=
  isStalkExact_of_exists (NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext
    fun s => funext fun x => (h x.1).apply_apply_eq_zero (s x)) fun U s hs x hx => ⟨U, le_rfl, hx, by
    obtain ⟨r, hr⟩ := h.exists_discontinuousMap_eq hs
    exact ⟨r, hr.trans (ConcreteCategory.congr_hom ((discontinuous F).map_id (op U)) s).symm⟩⟩

/-- Godement's resolutions keep exactness on stalks. -/
theorem godementMap (n : ℕ) : IsStalkExact (godementMap φ n) (godementMap ψ n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.discontinuousMap

end IsStalkExact

/-- The value of a coboundary at a point is the germ of the section there, less the coboundary of
its value. -/
theorem godementCoboundary_succ_apply (F : RationalPresheaf X) (n : ℕ) {U : Opens X}
    (t : ∀ x : U, (godement F n).stalk x.1) (x : U) :
    ((godementCoboundary F (n + 1)).app (op U) t : ∀ x : U, (godement F (n + 1)).stalk x.1) x =
      (godement F (n + 1)).germ U x.1 x.2 t - stalkMap (godementCoboundary F n) x.1 (t x) :=
  rfl

/-- **Godement's resolution is exact on stalks.** -/
theorem isStalkExact_godementCoboundary (F : RationalPresheaf X) (n : ℕ) :
    IsStalkExact (godementCoboundary F n) (godementCoboundary F (n + 1)) := by
  refine isStalkExact_of_comp_eq_zero (godementCoboundary_comp F n) fun x s hs => ?_
  obtain ⟨U, hU, t, rfl⟩ := exists_germ_eq (godement F (n + 1)) s
  rw [stalkMap_germ] at hs
  obtain ⟨V, hVU, hV, he⟩ := exists_restrict_eq_zero hU hs
  exact ⟨(t : ∀ x : U, (godement F n).stalk x.1) ⟨x, hU⟩, (sub_eq_zero.1
    ((godementCoboundary_succ_apply F n t ⟨x, hU⟩).symm.trans (congrFun he ⟨x, hV⟩))).symm⟩

end ComparisonTheorems.DeligneWeight
