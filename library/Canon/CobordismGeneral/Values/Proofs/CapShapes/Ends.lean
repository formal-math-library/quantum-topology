import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary

/-!
# The ends of the cube in a complete target

At an end of the cube a complete target is constant in the remaining directions.  So if maps out
of two directions into constant complete targets do not distinguish `s` from `t`, maps out of the
cube times `s` do not distinguish it from the faces over `s` or over `t` at an end of the cube.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_fixIndex_zero_map`: the ends are constant.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_cubeSide`: the ends are free.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismGeneral.Generation (cubeFaces cubeWith cubeWith_le)
open CobordismLow.Local (vertexIndex)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Restriction along a cobase change of a map which restricts by a weak equivalence is one. -/
theorem isWeakEquivalence_precomp_of_cobaseChange {N : ℕ} {Z : Local.Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z) {P Q R S : Local.Diagram N} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) [Mono a]
    (hb : Canon.IsWeakEquivalence (mapSpace.precomp b Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp c Z) :=
  have := Canon.mapSpace.kanComplex hZ (X := P)
  have := Canon.mapSpace.kanComplex hZ (X := R)
  have := Canon.mapSpace.fibration_precomp a hZ
  hb.of_isPullback (Canon.mapSpace.isPullback_precomp sq Z)

/-- With first index a point a complete target is constant. -/
theorem isWeakEquivalence_fixIndex_zero_map {m : ℕ} {Z : Local.Diagram (m + 1)}
    (hc : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {k k' : Fin m → SimplexCategory} (g : k' ⟶ k) :
    Canon.IsWeakEquivalence ((fixIndex (.mk 0) m ⋙ Z).map (vertexIndex 1 g)) :=
  (isWeakEquivalence_iff _).2 <| DualPart.isWeakEquivalence_map_of_globular
    (X := (Functor.curry.obj Z).obj (1 : ℕ)) (i := 0) ((hc.1.1 (1 : ℕ)).2 0)
    ((consIndex (.mk 0) m).map g) (fun _ h ↦ absurd h (Fin.not_lt_zero _)) rfl rfl

/-- A constant diagram is constant in its last two directions. -/
theorem isWeakEquivalence_lastTwo_map : ∀ (j : ℕ) {Z : Local.Diagram (j + 2)},
    (∀ {k k' : Fin (j + 2) → SimplexCategory} (g : k' ⟶ k),
      Canon.IsWeakEquivalence (Z.map (vertexIndex 1 g))) →
    ∀ {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k),
      Canon.IsWeakEquivalence ((lastTwo j ⋙ Z).map (vertexIndex 1 g))
  | 0, _, h, _, _, g => h g
  | j + 1, Z, h, _, _, g =>
    isWeakEquivalence_lastTwo_map j (Z := fixIndex (.mk 1) (j + 2) ⋙ Z)
      (fun g ↦ h ((consIndex (.mk 1) (j + 2)).map g)) g

variable {t s : LowerSet (Local.Face 1 Local.pairIndex)}

/-- **The ends of the cube are free.** If no constant complete target in two directions
distinguishes `s` from `t`, then no complete target distinguishes the cube times `s` from the
faces over `s` or over `t` at an end of the cube. -/
theorem isWeakEquivalence_precomp_cubeSide (hst : s ≤ t)
    (h : ∀ Z : Local.Diagram 2, Canon.IsInjectivelyFibrant Z →
      IsSymmetricMonoidalComplete (Functor.curry.obj Z) →
      (∀ {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k),
        Canon.IsWeakEquivalence (Z.map (vertexIndex 1 g))) →
      Canon.IsWeakEquivalence
        (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono hst)) Z)) :
    ∀ (j : ℕ) {Z : Local.Diagram (j + 2)}, Canon.IsInjectivelyFibrant Z →
      IsSymmetricMonoidalComplete (Functor.curry.obj Z) →
      Canon.IsWeakEquivalence (mapSpace.precomp (cubeSide hst j) Z)
  | 0, Z, hZ, hc => by
    have : IsIso (cubeSide hst 0) :=
      ⟨Local.Sub.homOfLE (Local.part_mono fun _ hG ↦ hG.2.resolve_right id), rfl, rfl⟩
    exact (Local.isLocal_of_isIso _).isWeakEquivalence_precomp_of_fibrant hZ
      (by exact Local.isTarget_of_isSymmetricMonoidalComplete hc)
  | j + 1, Z, hZ, hc => by
    have extruded : ∀ (q : SimplexCategory) {X Y : Local.Diagram (j + 2)} (α : X ⟶ Y),
        Canon.IsWeakEquivalence (mapSpace.precomp α (fixIndex q (j + 2) ⋙ Z)) →
        Canon.IsWeakEquivalence (mapSpace.precomp ((extrude q (j + 2)).map α) Z) :=
      fun q X Y α hα ↦ by
        have := (Canon.IsWeakEquivalence.of_isIso (extrudeMaps q Y Z).hom).comp hα
        rw [extrudeMaps_precomp] at this
        exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 this
    obtain ⟨hZ₁, hc₁⟩ := isInjectivelyFibrant_and_complete_fixIndex hZ hc (.mk 1)
    obtain ⟨hZ₀, hc₀⟩ := isInjectivelyFibrant_and_complete_fixIndex hZ hc (.mk 0)
    -- at an end the relative faces are all faces over `t`
    have hend : Canon.IsWeakEquivalence (mapSpace.precomp
        (Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s)))
          (fixIndex (.mk 0) (j + 2) ⋙ Z)) := by
      have h₁ := isWeakEquivalence_precomp_cubeSide hst h j hZ₀ hc₀
      have h₂ : Canon.IsWeakEquivalence
          (mapSpace.precomp (cubePartMap j hst) (fixIndex (.mk 0) (j + 2) ⋙ Z)) := by
        have := (Canon.IsWeakEquivalence.of_isIso (cubeTwoMaps j _ _).hom).comp
          (h _ (isInjectivelyFibrant_lastTwo j hZ₀)
            (isSymmetricMonoidalComplete_curry_lastTwo hc₀)
            (isWeakEquivalence_lastTwo_map j fun g ↦ isWeakEquivalence_fixIndex_zero_map hc g))
        rw [cubeTwoMaps_precomp] at this
        exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 this
      have h₃ :=
        ((Local.isLocal_of_isIso (cubeAll t j)).isWeakEquivalence_precomp_of_fibrant hZ₀
          (Local.isTarget_of_isSymmetricMonoidalComplete hc₀)).comp h₂
      rw [← mapSpace.precomp_comp, ← cubeSide_cubeAll hst j, mapSpace.precomp_comp] at h₃
      exact (Canon.IsWeakEquivalence.comp_iff_left h₁).1 h₃
    let u : (Local.part (cubeWith j t s)).toDiagram ⟶ (innerPart j t s).toDiagram :=
      Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s))) _ fun z ↦ z.2
    have : IsIso u := Local.Sub.isIso_lift _ _ _
      (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
      fun z hz ↦ ⟨⟨z.1, hz⟩, rfl⟩
    have hinner : Canon.IsWeakEquivalence
        (mapSpace.precomp (innerPart j t s).ι (fixIndex (.mk 0) (j + 2) ⋙ Z)) := by
      have e : u ≫ (innerPart j t s).ι =
          Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s)) := Local.Sub.lift_ι _ _ _
      rw [← e, mapSpace.precomp_comp] at hend
      exact (Canon.IsWeakEquivalence.comp_iff_left
        ((Local.isLocal_of_isIso u).isWeakEquivalence_precomp_of_fibrant hZ₀
          (Local.isTarget_of_isSymmetricMonoidalComplete hc₀))).1 hend
    let s' := innerPart j t s
    have h₁ : edgeSide s' ≤ edgeFirst s' := fun _ _ _ h ↦ Or.inr h
    have h₂ : edgeFirst s' ≤ edgeCorner s' := fun _ _ _ h ↦ h.imp (fun hk ↦ ⟨0, hk⟩) id
    obtain ⟨_, _, sq₁⟩ := exists_isPushout_addEnd (V := edgeSide s') 0 h₁ le_rfl
      (fun _ hk ↦ Or.inl hk) (fun _ _ hs ↦ hs) fun _ hz ↦ hz.symm
    obtain ⟨_, _, sq₂⟩ := exists_isPushout_addEnd (V := edgeFirst s') 1 h₂ h₁
      (fun _ hk ↦ Or.inl ⟨_, hk⟩)
      (fun z hk hz ↦ hz.resolve_left fun h0 ↦ absurd ((hk 0).symm.trans (h0 0)) (by decide))
      fun z hz ↦ by
        rcases hz with ⟨x, hx⟩ | hs
        · match x, hx with
          | (0 : Fin 2), hx => exact Or.inl (Or.inl hx)
          | (1 : Fin 2), hx => exact Or.inr hx
        · exact Or.inl (Or.inr hs)
    have hcorner : Canon.IsWeakEquivalence (mapSpace.precomp (edgeToCorner s') Z) := by
      have e : edgeToCorner s' =
          (edgeToSide s' ≫ Local.Sub.homOfLE h₁) ≫ Local.Sub.homOfLE h₂ :=
        (cancel_mono (edgeCorner s').ι).1 rfl
      rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp]
      exact (isWeakEquivalence_precomp_of_cobaseChange hZ sq₂ (extruded _ _ hinner)).comp
        ((isWeakEquivalence_precomp_of_cobaseChange hZ sq₁ (extruded _ _ hinner)).comp
          ((Local.isLocal_of_isIso (edgeToSide s')).isWeakEquivalence_precomp_of_fibrant hZ
            (Local.isTarget_of_isSymmetricMonoidalComplete hc)))
    have e : cubeSide hst (j + 1) = (extrude (.mk 1) (j + 2)).map (cubeSide hst j) ≫
        (extrude (.mk 1) (j + 2)).map u ≫ edgeToCorner s' ≫ cornerPart j t s :=
      congrArg (_ ≫ ·) ((cancel_mono (Local.part (cubeWith (j + 1) t s)).ι).1 rfl)
    rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact ((((Local.isLocal_of_isIso (cornerPart j t s)).isWeakEquivalence_precomp_of_fibrant hZ
      (Local.isTarget_of_isSymmetricMonoidalComplete hc)).comp hcorner).comp
        ((Local.isLocal_of_isIso ((extrude (.mk 1) (j + 2)).map u)
          ).isWeakEquivalence_precomp_of_fibrant hZ
          (Local.isTarget_of_isSymmetricMonoidalComplete hc))).comp
            (extruded _ _ (isWeakEquivalence_precomp_cubeSide hst h j hZ₁ hc₁))

end CobordismGeneral.Values
