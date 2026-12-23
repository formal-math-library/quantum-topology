/-
Pieces of the pull-back of a covering map.
-/
import Canon.Lemmas.Covering.QuotientPullback
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Equiv

/-!
# Pieces of the pull-back of a covering map

Let `p₀ : E₀ → X` be a map, `g : U → X` a continuous map, and `{(u, e) | g u = p₀ e}` the
pull-back, which projects to `U`.

* `pullbackSelfHomeomorph`: a homeomorphism `ρ` of `U` with `g ∘ ρ = g` lifts to the
  homeomorphism `(u, e) ↦ (ρ u, e)` of the pull-back.
* `isPathConnected_preimage_fst_pullback`: when `p₀` is a covering map, the part of the pull-back
  over a set `A` is path connected as soon as the part over a subset `T` is, and every point of
  `A` is joined inside `A` to a point of `T`.
* `pullbackHomotopyEquivOfDeformation`: the part of the pull-back over a set `W` that deforms,
  along the fibres of a projection `π : W → Y` through which `g` factors on `W`, onto a copy of
  `Y`, is homotopy equivalent to the pull-back of `p₀` to `Y`.
-/

open Topology Set
open scoped unitInterval

variable {U X E₀ Y : Type*} [TopologicalSpace U] [TopologicalSpace E₀] [TopologicalSpace Y]
  {g : U → X} {p₀ : E₀ → X}

/-- A homeomorphism `ρ` of `U` with `g ∘ ρ = g` lifts to the homeomorphism `(u, e) ↦ (ρ u, e)`
of the pull-back `{(u, e) | g u = p₀ e}`. -/
def pullbackSelfHomeomorph (ρ : U ≃ₜ U) (hρ : ∀ u, g (ρ u) = g u) :
    {z : U × E₀ // g z.1 = p₀ z.2} ≃ₜ {z : U × E₀ // g z.1 = p₀ z.2} where
  toFun z := ⟨(ρ z.1.1, z.1.2), (hρ _).trans z.2⟩
  invFun z := ⟨(ρ.symm z.1.1, z.1.2),
    ((hρ (ρ.symm z.1.1)).symm.trans (congrArg g (ρ.apply_symm_apply _))).trans z.2⟩
  left_inv _ := Subtype.ext (Prod.ext (ρ.symm_apply_apply _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (ρ.apply_symm_apply _) rfl)
  continuous_toFun := Continuous.subtype_mk
    ((ρ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    ((ρ.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

/-- The lifted homeomorphism covers `ρ`. -/
@[simp]
theorem pullbackSelfHomeomorph_apply_fst (ρ : U ≃ₜ U) (hρ : ∀ u, g (ρ u) = g u)
    (z : {z : U × E₀ // g z.1 = p₀ z.2}) :
    (pullbackSelfHomeomorph ρ hρ z).1.1 = ρ z.1.1 :=
  rfl

/-- The lifted homeomorphism does not change the second coordinate. -/
@[simp]
theorem pullbackSelfHomeomorph_apply_snd (ρ : U ≃ₜ U) (hρ : ∀ u, g (ρ u) = g u)
    (z : {z : U × E₀ // g z.1 = p₀ z.2}) :
    (pullbackSelfHomeomorph ρ hρ z).1.2 = z.1.2 :=
  rfl

/-- The lifted homeomorphism carries the part of the pull-back over a set `A` onto the part over
`ρ '' A`. -/
theorem pullbackSelfHomeomorph_image_preimage (ρ : U ≃ₜ U) (hρ : ∀ u, g (ρ u) = g u)
    (A : Set U) :
    pullbackSelfHomeomorph ρ hρ '' ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' A)
      = (fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' (ρ '' A) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1.1, hw, rfl⟩
  · rintro ⟨u, hu, hz⟩
    refine ⟨(pullbackSelfHomeomorph ρ hρ).symm z, ?_,
      (pullbackSelfHomeomorph ρ hρ).apply_symm_apply z⟩
    have hz' : ρ u = z.1.1 := hz
    change ρ.symm z.1.1 ∈ A
    rw [← hz', ρ.symm_apply_apply]
    exact hu

/-- **Path connected pieces of a pull-back.**  Let `p₀ : E₀ → X` be a covering map and
`g : U → X` a continuous map.  If the part of the pull-back `{(u, e) | g u = p₀ e}` over a subset
`T` of `A` is path connected, and every point of `A` is joined inside `A` to a point of `T`, then
the part of the pull-back over `A` is path connected. -/
theorem isPathConnected_preimage_fst_pullback [TopologicalSpace X] (hp₀ : IsCoveringMap p₀)
    (hg : Continuous g)
    {A T : Set U} (hTA : T ⊆ A)
    (hT : IsPathConnected ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' T))
    (hA : ∀ u ∈ A, ∃ u' ∈ T, JoinedIn A u u') :
    IsPathConnected ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' A) := by
  obtain ⟨t₀, ht₀, hjoin⟩ := hT
  refine ⟨t₀, hTA ht₀, fun z hz => ?_⟩
  obtain ⟨u', hu', γ, hγ⟩ := hA z.1.1 hz
  -- lift the image of the path under `g`, starting at the second coordinate
  let c : C(I, X) := ⟨fun t => g (γ t), hg.comp γ.continuous⟩
  have hc0 : c 0 = p₀ z.1.2 := by
    change g (γ 0) = _
    rw [γ.source]
    exact z.2
  have hΓ : ∀ t, p₀ (hp₀.liftPath c z.1.2 hc0 t) = g (γ t) := fun t =>
    congrFun (hp₀.liftPath_lifts c z.1.2 hc0) t
  let z' : {z : U × E₀ // g z.1 = p₀ z.2} :=
    ⟨(u', hp₀.liftPath c z.1.2 hc0 1), by rw [hΓ 1, γ.target]⟩
  have h1 : JoinedIn ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' A) z z' :=
    ⟨{ toFun := fun t => ⟨(γ t, hp₀.liftPath c z.1.2 hc0 t), (hΓ t).symm⟩
       continuous_toFun := Continuous.subtype_mk
        (γ.continuous.prodMk (hp₀.liftPath c z.1.2 hc0).continuous) _
       source' := Subtype.ext (Prod.ext γ.source (hp₀.liftPath_zero c z.1.2 hc0))
       target' := Subtype.ext (Prod.ext γ.target rfl) }, fun t => hγ t⟩
  have h2 : JoinedIn ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' A) t₀ z' :=
    (hjoin (y := z') hu').mono (preimage_mono hTA)
  exact h2.trans h1.symm

/-- **The part of a pull-back over a deformation retract.**  Let `W` be a subset of `U` with a
projection `π : W → Y` through which `g : U → X` factors on `W`, as `ι ∘ π` for a map
`ι : Y → X`; let `j : Y → U` be a section of `π` with values in `W`, and let `S` be a deformation
of `W`, along the fibres of `π`, from the identity to `j ∘ π`.  Then the part over `W` of the
pull-back `{(u, e) | g u = p₀ e}` is homotopy equivalent to the pull-back
`{(y, e) | ι y = p₀ e}`, by the map `(y, e) ↦ (j y, e)`. -/
def pullbackHomotopyEquivOfDeformation {ι : Y → X} {W : Set U} (j : C(Y, U))
    (hjW : ∀ y, j y ∈ W) (hgj : ∀ y, g (j y) = ι y) (π : C(W, Y)) (hπ : ∀ w : W, ι (π w) = g w)
    (hπj : ∀ y, π ⟨j y, hjW y⟩ = y) (S : C(I × W, W)) (hS0 : ∀ w, S (0, w) = w)
    (hS1 : ∀ w, (S (1, w) : U) = j (π w)) (hSπ : ∀ t w, π (S (t, w)) = π w) :
    ContinuousMap.HomotopyEquiv {z : Y × E₀ // ι z.1 = p₀ z.2}
      ((fun z : {z : U × E₀ // g z.1 = p₀ z.2} => z.1.1) ⁻¹' W) where
  toFun := ⟨fun z => ⟨⟨(j z.1.1, z.1.2), (hgj _).trans z.2⟩, hjW _⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _) _⟩
  invFun := ⟨fun z => ⟨(π ⟨z.1.1.1, z.2⟩, z.1.1.2), (hπ _).trans z.1.2⟩,
    Continuous.subtype_mk
      ((π.continuous.comp (Continuous.subtype_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _⟩
  left_inv :=
    ⟨{ toFun := fun p => p.2
       continuous_toFun := continuous_snd
       map_zero_left := fun z => Subtype.ext (Prod.ext (hπj z.1.1).symm rfl)
       map_one_left := fun _ => rfl }⟩
  right_inv := by
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p => ⟨⟨((S (p.1, ⟨p.2.1.1.1, p.2.2⟩) : U), p.2.1.1.2),
            (hπ _).symm.trans ((congrArg ι (hSπ _ _)).trans ((hπ _).trans p.2.1.2))⟩,
          (S (p.1, ⟨p.2.1.1.1, p.2.2⟩)).2⟩
        continuous_toFun := ?_
        map_zero_left := fun z => ?_
        map_one_left := fun z => ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_subtype_val.comp (S.continuous.comp (continuous_fst.prodMk
          (Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))) _)))
      · exact continuous_snd.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))
    · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (hS0 _)) rfl))
    · exact Subtype.ext (Subtype.ext (Prod.ext (hS1 _) rfl))
