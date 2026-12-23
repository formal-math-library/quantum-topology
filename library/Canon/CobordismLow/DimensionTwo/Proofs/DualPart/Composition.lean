import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjointable
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# Composites of adjointable morphisms

In a complete bisimplicial Segal space, if the short sides of a triangle are right adjoints then
so is the long side, its left adjoint being the long side of a triangle on the two left adjoints:
the adjunctions compose in the homotopy bicategory of the pinned space. Read backwards, this is
the same statement for left adjoints. So adjointable morphisms are closed under composition.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell_composite`
* `CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell_composite_left`
* `CobordismLow.DimensionTwo.DualPart.isAdjointable_composite`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hc₁ in
/-- Pinned edges joined by an invertible cell lie over edges in one path component. -/
theorem π₀_mapPoint_eq_of_iso {f g : levelPoint (pinned Y) 1}
    (e : (⟨f⟩ : HoPoint ((isPinned_pinned hrows hcols).segal 1)) ≅ ⟨g⟩) :
    SSet.π₀.mk (mapPoint (pinnedι Y) f) = SSet.π₀.mk (mapPoint (pinnedι Y) g) :=
  π₀_eq_of_isIso_arrow hc₁ ((HoPoint.arrow e.hom).map ((pinnedι Y).app (op ⦋1⦌)))
    (((HoPoint.isIso_iff e.hom).1 inferInstance).map _)

include hc₂ in
/-- An adjunction cell whose right adjoint is, up to a path, under a pinned edge gives an
adjunction of the pinned space on that edge. -/
theorem exists_adjunction_of_edge {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    {z : levelPoint Y 4} (hz : AdmitsAdjoints.IsAdjunctionCell Y z)
    (he : SSet.π₀.mk (edgeOf Y z 2 3) = SSet.π₀.mk (mapPoint (pinnedι Y) c.edge)) :
    ∃ (f : b ⟶ a) (g : a ⟶ b), SSet.π₀.mk g.edge = SSet.π₀.mk c.edge ∧
      SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk (edgeOf Y z 1 2) ∧
      Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨ω, α, β, _, _, η, ε, rfl, hω, hd⟩ :=
    exists_pinned_adjunction hrows hcols hc₂ hz c.edge he.symm
  obtain ⟨b', a', f, g, hf, hg, adj⟩ :=
    exists_adjunction (h := isMarked_pinned hrows hcols) hd
  have e : SSet.π₀.mk g.edge = SSet.π₀.mk c.edge := hg ▸ hω
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := g.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : b' = b := g.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  refine ⟨f, g, e, ?_, adj⟩
  rw [hf]
  exact congrArg SSet.π₀.mk (edgeOf_map (pinnedι Y) ω 1 2).symm

include hrows hcols hc₁ hc₂ in
/-- If the short sides of a triangle are right adjoints then so is its long side, with left
adjoint the long side of a triangle on the two left adjoints. -/
theorem exists_isAdjunctionCell_composite {s : levelPoint Y 2} {z₁ z₂ : levelPoint Y 4}
    (hz₁ : AdmitsAdjoints.IsAdjunctionCell Y z₁)
    (e₁ : SSet.π₀.mk (edgeOf Y z₁ 2 3) = SSet.π₀.mk (edgeOf Y s 0 1))
    (hz₂ : AdmitsAdjoints.IsAdjunctionCell Y z₂)
    (e₂ : SSet.π₀.mk (edgeOf Y z₂ 2 3) = SSet.π₀.mk (edgeOf Y s 1 2)) :
    ∃ (ω : levelPoint Y 4) (t : levelPoint Y 2), AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (edgeOf Y s 0 2) ∧
      SSet.π₀.mk (edgeOf Y t 0 1) = SSet.π₀.mk (edgeOf Y z₂ 1 2) ∧
      SSet.π₀.mk (edgeOf Y t 1 2) = SSet.π₀.mk (edgeOf Y z₁ 1 2) ∧
      SSet.π₀.mk (edgeOf Y t 0 2) = SSet.π₀.mk (edgeOf Y ω 1 2) := by
  obtain ⟨s', rfl, -⟩ := exists_pinned_point s
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) s))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  have over : ∀ {N : ℕ} (x : levelPoint (pinned Y) N) (i j : Fin (N + 1)),
      mapPoint (pinnedι Y) (edgeOf (pinned Y) x i j) = edgeOf Y (mapPoint (pinnedι Y) x) i j :=
    fun x i j => (edgeOf_map (pinnedι Y) x i j).symm
  let h := isMarked_pinned hrows hcols
  let c₁ : (⟨markAt (pinnedMark Y) s' 0⟩ : MarkedBicat h) ⟶ ⟨markAt (pinnedMark Y) s' 1⟩ :=
    simplexArr s' (by decide)
  let c₂ : (⟨markAt (pinnedMark Y) s' 1⟩ : MarkedBicat h) ⟶ ⟨markAt (pinnedMark Y) s' 2⟩ :=
    simplexArr s' (by decide)
  obtain ⟨f₁, g₁, hg₁, hf₁, ⟨adj₁⟩⟩ := exists_adjunction_of_edge hrows hcols hc₂ c₁ hz₁
    (e₁.trans (congrArg SSet.π₀.mk (over s' 0 1).symm))
  obtain ⟨f₂, g₂, hg₂, hf₂, ⟨adj₂⟩⟩ := exists_adjunction_of_edge hrows hcols hc₂ c₂ hz₂
    (e₂.trans (congrArg SSet.π₀.mk (over s' 1 2).symm))
  obtain ⟨ω, hω, hω₁, hω₂⟩ := exists_isAdjunctionCell (adj₂.comp adj₁)
  have image : ∀ {x : levelPoint (pinned Y) 1} {y : levelPoint (pinned Y) 1},
      SSet.π₀.mk x = SSet.π₀.mk y →
      SSet.π₀.mk (mapPoint (pinnedι Y) x) = SSet.π₀.mk (mapPoint (pinnedι Y) y) := fun e =>
    π₀_mk_app_eq (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) e
  obtain ⟨A⟩ : Nonempty ((⟨edgeOf _ s' 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ g₁.point) :=
    HoPoint.nonempty_iso_of_π₀_eq hg₁.symm
  obtain ⟨B⟩ : Nonempty ((⟨edgeOf _ s' 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ g₂.point) :=
    HoPoint.nonempty_iso_of_π₀_eq hg₂.symm
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) A.hom B.hom
  have long : SSet.π₀.mk (mapPoint (pinnedι Y) (edgeOf (pinned Y) s' 0 2)) =
      SSet.π₀.mk (mapPoint (pinnedι Y) (compArr g₁ g₂).edge) :=
    π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso (bracket _ _ A.hom B.hom))
  refine ⟨mapPoint (pinnedι Y) ω, mapPoint (pinnedι Y) (filler f₂ f₁),
    UnitCounitCell.map (pinnedι Y) hω, ?_, ?_, ?_, ?_⟩
  · rw [← over, ← over]
    exact (image hω₂).trans long.symm
  · rw [← over, ← hf₂]
    exact π₀_mapPoint_eq_of_iso hrows hcols hc₁ (fillerFirst f₂ f₁)
  · rw [← over, ← hf₁]
    exact π₀_mapPoint_eq_of_iso hrows hcols hc₁ (fillerSecond f₂ f₁)
  · rw [← over, ← over]
    exact (image hω₁).symm

variable (Y) in
/-- A space read backwards twice is the space. -/
def unreverse : reverseFirst.obj (reverseFirst.obj Y) ⟶ Y where
  app a := 𝟙 (Y.obj a)
  naturality a b θ := by
    have e : SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop) = θ.unop := by
      ext i : 3
      simp
    change Y.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op ≫ 𝟙 _ =
      𝟙 _ ≫ Y.map θ
    rw [e, Category.comp_id, Category.id_comp, Quiver.Hom.op_unop]

include hrows hcols hc₁ hc₂ in
/-- If the short sides of a triangle are left adjoints then so is its long side, with right
adjoint the long side of a triangle on the two right adjoints. -/
theorem exists_isAdjunctionCell_composite_left {s : levelPoint Y 2} {z₁ z₂ : levelPoint Y 4}
    (hz₁ : AdmitsAdjoints.IsAdjunctionCell Y z₁)
    (e₁ : SSet.π₀.mk (edgeOf Y z₁ 1 2) = SSet.π₀.mk (edgeOf Y s 0 1))
    (hz₂ : AdmitsAdjoints.IsAdjunctionCell Y z₂)
    (e₂ : SSet.π₀.mk (edgeOf Y z₂ 1 2) = SSet.π₀.mk (edgeOf Y s 1 2)) :
    ∃ (ω : levelPoint Y 4) (t : levelPoint Y 2), AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (edgeOf Y s 0 2) ∧
      SSet.π₀.mk (edgeOf Y t 0 1) = SSet.π₀.mk (edgeOf Y z₂ 2 3) ∧
      SSet.π₀.mk (edgeOf Y t 1 2) = SSet.π₀.mk (edgeOf Y z₁ 2 3) ∧
      SSet.π₀.mk (edgeOf Y t 0 2) = SSet.π₀.mk (edgeOf Y ω 2 3) := by
  let R := reverseFirst.obj Y
  obtain ⟨w₁, hw₁, p₁, q₁⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc₂ hz₁
  obtain ⟨w₂, hw₂, p₂, q₂⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc₂ hz₂
  have rev : ∀ (x : levelPoint Y 2) {i j : Fin 3}, i ≤ j →
      edgeOf R x i j = edgeOf Y x j.rev i.rev := fun x _ _ h => edgeOf_reverseFirst x h
  obtain ⟨ω, t, hω, h, t₁, t₂, t₀⟩ := exists_isAdjunctionCell_composite (Y := R) (s := s)
    (isSegalSpace_reverseFirst_row hrows) (isSegalSpace_reverseFirst_column hcols) hc₁ hc₂ hw₂
    (q₂.trans (e₂.trans
      (congrArg SSet.π₀.mk (rev s (show (0 : Fin 3) ≤ 1 by decide)).symm))) hw₁
    (q₁.trans (e₁.trans
      (congrArg SSet.π₀.mk (rev s (show (1 : Fin 3) ≤ 2 by decide)).symm)))
  obtain ⟨ω', hω', k₁, k₂⟩ := exists_isAdjunctionCell_reverseFirst
    (isSegalSpace_reverseFirst_row hrows) (isSegalSpace_reverseFirst_column hcols) hc₂ hω
  have back : ∀ i j : Fin 5, SSet.π₀.mk (edgeOf Y (mapPoint (unreverse Y) ω') i j) =
      SSet.π₀.mk (edgeOf (reverseFirst.obj R) ω' i j) := fun i j =>
    congrArg SSet.π₀.mk (edgeOf_map (unreverse Y) ω' i j)
  refine ⟨mapPoint (unreverse Y) ω', t, UnitCounitCell.map (unreverse Y) hω', ?_, ?_, ?_, ?_⟩
  · exact (back 1 2).trans (k₁.trans (h.trans (congrArg SSet.π₀.mk (rev s (by decide)))))
  · exact (congrArg SSet.π₀.mk (rev t (by decide : (1 : Fin 3) ≤ 2)).symm).trans (t₂.trans p₂)
  · exact (congrArg SSet.π₀.mk (rev t (by decide : (0 : Fin 3) ≤ 1)).symm).trans (t₁.trans p₁)
  · exact (congrArg SSet.π₀.mk (rev t (by decide : (0 : Fin 3) ≤ 2)).symm).trans
      (t₀.trans ((back 2 3).trans k₂).symm)

include hrows hcols hc₁ hc₂ in
/-- Adjointable morphisms are closed under composition. -/
theorem isAdjointable_composite {s : levelPoint Y 2} (h₁ : IsAdjointable Y (edgeOf Y s 0 1))
    (h₂ : IsAdjointable Y (edgeOf Y s 1 2)) : IsAdjointable Y (edgeOf Y s 0 2) := by
  refine ⟨{g | ∃ s : levelPoint Y 2, IsAdjointable Y (edgeOf Y s 0 1) ∧
    IsAdjointable Y (edgeOf Y s 1 2) ∧ SSet.π₀.mk (edgeOf Y s 0 2) = SSet.π₀.mk g},
    ⟨s, h₁, h₂, rfl⟩, ?_⟩
  rintro g ⟨s, h₁, h₂, hg⟩
  constructor
  · obtain ⟨z₁, hz₁, e₁, i₁⟩ := h₁.exists_right
    obtain ⟨z₂, hz₂, e₂, i₂⟩ := h₂.exists_right
    obtain ⟨ω, t, hω, hs, t₁, t₂, t₀⟩ :=
      exists_isAdjunctionCell_composite_left hrows hcols hc₁ hc₂ hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, hs.trans hg, t, i₂.congr t₁.symm, i₁.congr t₂.symm, t₀⟩
  · obtain ⟨z₁, hz₁, e₁, i₁⟩ := h₁.exists_left
    obtain ⟨z₂, hz₂, e₂, i₂⟩ := h₂.exists_left
    obtain ⟨ω, t, hω, hs, t₁, t₂, t₀⟩ :=
      exists_isAdjunctionCell_composite hrows hcols hc₁ hc₂ hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, hs.trans hg, t, i₂.congr t₁.symm, i₁.congr t₂.symm, t₀⟩

end CobordismLow.DimensionTwo.DualPart
