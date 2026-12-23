import Canon.FactorizationHomology.CollarShift
import Canon.Lemmas.FactorizationHomology.CollarPush

/-!
# Tests for pushing a surface along a collar

* On the plane, with the identity as collar, the push by `β` is `(x, y) ↦ (β x, y)`; the push by
  the squeeze keeps the plane below `x = 2`, so it is not onto, while the identity pushes nothing.
* In any surface the push fixes the points outside the half-collar `0 ≤ x`, and it is
  `(x, y) ↦ (β x, y)` in the collar.
* Pushes compose as the maps of the line do.
* The push is the only self-map of `S` that is the product in the collar and fixes the other
  points; it determines `β`; its image is everything off the collar and, in the collar, the
  points with first coordinate among the values of `β`.
* The push is isotopic to the identity of `S` through maps that fix the points off the
  half-collar.
-/

namespace CollarShiftSanity

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Surface IncreasingMap

/-- The identity of the plane marks the interval at the end `x = +∞`. -/
theorem proper_id : IsProperAtEnd (𝟙 (Surface.plane.{u} false)) := fun t => by
  rw [show Hom.toContinuousMap (𝟙 (Surface.plane.{u} false)) ''
      {p | t ≤ ModelDisk.toPlane p 0} = {p | t ≤ ModelDisk.toPlane p 0} from Set.image_id _]
  exact isClosed_le continuous_const ((continuous_apply (0 : Fin 2)).comp
    ((PiLp.continuous_ofLp 2 _).comp ModelDisk.continuous_toPlane))

/-- On the plane the push moves the first coordinate alone. -/
theorem toPlane_push (β : IncreasingMap) (hβ : β.FixesNonpos) (p : Surface.plane.{u} false) :
    ModelDisk.toPlane (Hom.toContinuousMap (push (𝟙 _) proper_id β hβ) p) 0 =
        β (ModelDisk.toPlane p 0) ∧
      ModelDisk.toPlane (Hom.toContinuousMap (push (𝟙 _) proper_id β hβ) p) 1 =
        ModelDisk.toPlane p 1 := by
  have h : push (𝟙 (Surface.plane.{u} false)) proper_id β hβ = planeProd β IncreasingMap.id :=
    ((Category.id_comp _).symm.trans (comp_push _ proper_id β hβ)).trans (Category.comp_id _)
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The squeezed plane stays below `x = 2`, so the push is not onto. -/
theorem not_surjective_push_squeeze :
    (∀ p : Surface.plane.{u} false, ModelDisk.toPlane
        (Hom.toContinuousMap (push (𝟙 _) proper_id squeeze fixesNonpos_squeeze) p) 0 < 2) ∧
      ¬ Function.Surjective
        (Hom.toContinuousMap (push (𝟙 (Surface.plane.{u} false)) proper_id squeeze
          fixesNonpos_squeeze)) := by
  have hlt : ∀ p : Surface.plane.{u} false, ModelDisk.toPlane
      (Hom.toContinuousMap (push (𝟙 _) proper_id squeeze fixesNonpos_squeeze) p) 0 < 2 :=
    fun p => (toPlane_push squeeze fixesNonpos_squeeze p).1.trans_lt (squeeze_lt _)
  refine ⟨hlt, fun hs => ?_⟩
  obtain ⟨p, hp⟩ := hs (ModelDisk.ofPlane !₂[(3 : ℝ), 0])
  have h := hlt p
  rw [hp, ModelDisk.toPlane_ofPlane] at h
  exact absurd h (by norm_num)

/-- Outside the half-collar the push fixes every point, and in the collar it is the product of
`β` and the identity. -/
theorem push_collar {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ : β.FixesNonpos) :
    c ≫ push c hc β hβ = planeProd β IncreasingMap.id ≫ c ∧
      ∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap (push c hc β hβ) q = q :=
  ⟨comp_push c hc β hβ, fun _ hq => extend_of_notMem c _ _ _ _ hq⟩

/-- Pushing by the identity is the identity, and pushes compose. -/
theorem push_id_comp {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β β' : IncreasingMap) (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos) :
    push c hc IncreasingMap.id fixesNonpos_id = 𝟙 S ∧
      push c hc β hβ ≫ push c hc β' hβ' = push c hc (β.comp β') (hβ.comp hβ') :=
  ⟨push_id c hc, push_comp c hc β β' hβ hβ'⟩

/-- A map that is the product in the collar and fixes the other points is the push. -/
theorem push_unique {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ : β.FixesNonpos) (f : S → S)
    (h₁ : ∀ p, f (Hom.toContinuousMap c p) =
      Hom.toContinuousMap c (Hom.toContinuousMap (planeProd β IncreasingMap.id) p))
    (h₂ : ∀ q, q ∉ Set.range (Hom.toContinuousMap c) → f q = q) :
    ∀ q, Hom.toContinuousMap (push c hc β hβ) q = f q := by
  intro q
  by_cases hq : q ∈ Set.range (Hom.toContinuousMap c)
  · obtain ⟨p, rfl⟩ := hq
    exact (extend_apply c _ _ _ _ p).trans (h₁ p).symm
  · exact (extend_of_notMem c _ _ _ _ fun h => hq (Set.image_subset_range _ _ h)).trans
      (h₂ q hq).symm

/-- A point of the collar is in the image of the push exactly when its first coordinate is a
value of `β`, and every point off the collar is. -/
theorem range_push {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ : β.FixesNonpos) :
    (∀ p, Hom.toContinuousMap c p ∈ Set.range (Hom.toContinuousMap (push c hc β hβ)) ↔
        ModelDisk.toPlane p 0 ∈ Set.range β) ∧
      ∀ q, q ∉ Set.range (Hom.toContinuousMap c) →
        q ∈ Set.range (Hom.toContinuousMap (push c hc β hβ)) := by
  have hfix : ∀ q, q ∉ Set.range (Hom.toContinuousMap c) →
      Hom.toContinuousMap (push c hc β hβ) q = q := fun q hq =>
    extend_of_notMem c _ _ _ _ fun h => hq (Set.image_subset_range _ _ h)
  refine ⟨fun p => ⟨?_, ?_⟩, fun q hq => ⟨q, hfix q hq⟩⟩
  · rintro ⟨q, hq⟩
    obtain ⟨p', rfl⟩ : q ∈ Set.range (Hom.toContinuousMap c) := by
      by_contra h
      exact h ⟨p, (hq.symm.trans (hfix q h))⟩
    have h : Hom.toContinuousMap (planeProd β IncreasingMap.id) p' = p :=
      Hom.injective c ((extend_apply c _ _ _ _ p').symm.trans hq)
    exact ⟨ModelDisk.toPlane p' 0, by rw [← h]; rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Hom.toContinuousMap c (ModelDisk.ofPlane !₂[x, ModelDisk.toPlane p 1]), ?_⟩
    refine (extend_apply c _ _ _ _ _).trans (congrArg _ ?_)
    have h : ModelDisk.toPlane (Hom.toContinuousMap (planeProd β IncreasingMap.id)
        (ModelDisk.ofPlane !₂[x, ModelDisk.toPlane p 1])) = ModelDisk.toPlane p :=
      PiLp.ext (Fin.forall_fin_two.2 ⟨hx, rfl⟩)
    exact (ModelDisk.ofPlane_toPlane _).symm.trans
      ((congrArg ModelDisk.ofPlane h).trans (ModelDisk.ofPlane_toPlane p))

/-- Pushes by different maps differ. -/
theorem push_injective {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β β' : IncreasingMap) (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos)
    (h : push c hc β hβ = push c hc β' hβ') : β = β' := by
  refine IncreasingMap.ext fun x => ?_
  have hp : Hom.toContinuousMap (planeProd β IncreasingMap.id) (ModelDisk.ofPlane.{u} !₂[x, 0]) =
      Hom.toContinuousMap (planeProd β' IncreasingMap.id) (ModelDisk.ofPlane.{u} !₂[x, 0]) :=
    Hom.injective c (((extend_apply c _ _ _ _ _).symm.trans
      (congrArg (fun f => Hom.toContinuousMap f (Hom.toContinuousMap c _)) h)).trans
        (extend_apply c _ _ _ _ _))
  exact congrArg (fun q => ModelDisk.toPlane q 0) hp

/-- The pushed surface is isotopic to the surface, by an isotopy that fixes the points off the
half-collar. -/
theorem push_isotopic {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ : β.FixesNonpos) :
    ∃ γ : Path (𝟙 S) (push c hc β hβ), ∀ t q,
      q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap (γ t) q = q :=
  ⟨{ toFun := fun t => push c hc (mix t IncreasingMap.id β) (fixesNonpos_id.mix hβ t)
     continuous_toFun := continuous_push c hc _ (fixesNonpos_id.mix hβ)
       (continuous_mix IncreasingMap.id β)
     source' := (push_congr c hc (mix_zero _ _) _ fixesNonpos_id).trans (push_id c hc)
     target' := push_congr c hc (mix_one _ _) _ _ },
    fun t _ hq => extend_of_notMem c (planeProd (mix t IncreasingMap.id β) IncreasingMap.id) _
      (hc 0) (planeProd_apply_of_fixesNonpos (fixesNonpos_id.mix hβ t)) hq⟩

end CollarShiftSanity
