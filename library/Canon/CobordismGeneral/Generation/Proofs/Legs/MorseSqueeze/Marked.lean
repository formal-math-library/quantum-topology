import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Cut
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Natural
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Window
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlot

/-!
# The families of a slot of the Morse step, squeezed at a margin

In the new families of a slot of the Morse step each member has one centre, natural in the
simplices.  On the families marked by margins the squeeze about the centres, of the window by the
fifth power and the rows by the square of the margin, deforms forgetting the margins within the
slot.  At its end the member over the span lies over the ball of the margin.

## Main definitions

* `CobordismGeneral.Generation.morseSlotCentre`, `morseSlotMargins`: centres and margins.
* `CobordismGeneral.Generation.morseSqueezedMap`: the squeeze of the marked families.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.mem_ball_of_mem_span`: over the squeezed span the
  member lies over the ball.
* `CobordismGeneral.Generation.isHomotopic_morseSqueezedMap`: the squeeze is homotopic to
  forgetting the margins, which is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Metric Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open CobordismGeneral.Sites (gridOf familyOf)
open Opens (fieldBord)
open Local (Index Sub boundary part)

section Span

variable {n m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {k : ℕ}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : C(Canon.TopologicalSimplex a.len, Ambient (n + 1))}

/-- **Over the squeezed span the member lies over the ball of the margin.** -/
theorem HasMorseCentre.mem_ball_of_mem_span (h : HasMorseCentre σ c k)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ c k s (ρ s))
    {β α : C(Canon.TopologicalSimplex a.len, ℝ)} (hβ : ∀ s, β s ∈ Ioc (0 : ℝ) 1)
    (hα : ∀ s, α s ∈ Ioc (0 : ℝ) 1) (hβρ : ∀ s, β s = ρ s ^ 5) (hαρ : ∀ s, α s = ρ s ^ 2)
    {s : Canon.TopologicalSimplex a.len} {e : Ambient (n + 1)} (he : (e, s) ∈ σ.family.total)
    (hspan : e.2 ∈
      (morseSqueezedGrid (foldDir n k) hβ hα (gridOf σ.family.intervals) (pointTimes c)).span s) :
    ∃ y ∈ ball (0 : Coord (n + 1)) (ρ s),
      (y, s) ∈ coordDomain σ c ∧ coordPoint σ c (y, s) = e := by
  have hends := morseSqueezedGrid_eq hβ hα (i₀ := foldDir n k)
    (D := gridOf σ.family.intervals) (v := pointTimes c)
  refine h.mem_ball (hρ s) he (fun i hi hi' ↦ ?_) ?_
  · have hi₀ := hspan i
    rw [(hends i 0 s).1, (hends i (Fin.last _) s).2, (squeezeFactor_one s).2 i hi hi', hαρ] at hi₀
    exact Ioo_subset_Icc_self hi₀
  · obtain ⟨h₁, h₂⟩ := hspan (Fin.last n)
    rw [(hends _ 0 s).1, (squeezeFactor_one s).1, hβρ] at h₁
    rw [(hends _ (Fin.last _) s).2, (squeezeFactor_one s).1, hβρ] at h₂
    have h₁' : (c s).2 (Fin.last n) + ρ s ^ 5 * ((σ.family.intervals (Fin.last n)).lo 0 s -
      (c s).2 (Fin.last n)) < e.2 (Fin.last n) := h₁
    have h₂' : e.2 (Fin.last n) < (c s).2 (Fin.last n) + ρ s ^ 5 *
      ((σ.family.intervals (Fin.last n)).hi (Fin.last _) s - (c s).2 (Fin.last n)) := h₂
    simp only [signedLast, kernelSign, upperLevel]
    split_ifs <;> nlinarith

end Span

variable {n k : ℕ} (hk : k ≤ n + 1) {d : Index (n + 1)}
  (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

/-- The new families of a slot of the Morse step. -/
abbrev morseSlot : SSet.{0} :=
  Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
    (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t

/-- They are families. -/
abbrev morseSlotFamilies : morseSlot hk t ⟶ (fieldBord (labelType (n + 1))).obj d :=
  (isCentredStep_morseStep hk).slotFamilies t (𝟙 _)

/-- The families of a slot have natural sections of centres. -/
theorem exists_morseSlotCentre :
    ∃ c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (morseSlot hk t).obj L →
        C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)),
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (morseSlot hk t).obj L) (q : Point (n + 1) L.unop.len),
        IsCentre (familyOf (morseSlotFamilies hk t) x) q.1 q.2 ↔ q.1 = c x q.2) ∧
      ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (morseSlot hk t).obj L) s,
        c ((morseSlot hk t).map f x) s = c x (Canon.TopologicalSimplex.map f.unop s) :=
  exists_natural_centres _ fun _ x ↦ by
    obtain ⟨-, hF, p, hp⟩ := (mem_newPart_morseStep_iff hk x.1.1).1 x.1.2
    exact exists_centre_morseFormPart hk hF _ _ hp

/-- The centres of the families of a slot. -/
def morseSlotCentre ⦃L : SimplexCategoryᵒᵖ⦄ (x : (morseSlot hk t).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)) :=
  (exists_morseSlotCentre hk t).choose x

/-- They are the centres. -/
theorem isCentre_iff_morseSlotCentre {L : SimplexCategoryᵒᵖ} (x : (morseSlot hk t).obj L)
    (q : Point (n + 1) L.unop.len) :
    IsCentre (familyOf (morseSlotFamilies hk t) x) q.1 q.2 ↔
      q.1 = morseSlotCentre hk t x q.2 :=
  (exists_morseSlotCentre hk t).choose_spec.1 x q

/-- They are natural in the simplices. -/
theorem morseSlotCentre_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (morseSlot hk t).obj L) (s : Canon.TopologicalSimplex L'.unop.len) :
    morseSlotCentre hk t ((morseSlot hk t).map f x) s =
      morseSlotCentre hk t x (Canon.TopologicalSimplex.map f.unop s) :=
  (exists_morseSlotCentre hk t).choose_spec.2 f x s

/-- The families of a slot have Morse centres. -/
theorem hasMorseCentre_morseSlot {L : SimplexCategoryᵒᵖ} (x : (morseSlot hk t).obj L) :
    HasMorseCentre (familyOf (morseSlotFamilies hk t) x) (morseSlotCentre hk t x) k where
  form := ((mem_newPart_morseStep_iff hk x.1.1).1 x.1.2).2.1
  continuous := map_continuous _
  isCentre s := (isCentre_iff_morseSlotCentre hk t x (_, s)).2 rfl

/-- **The margins of the families of a slot.** -/
def morseSlotMargins : CobordismLow.Sites.Margins (morseSlot hk t) :=
  morseMargins (morseSlotFamilies hk t) k (morseSlotCentre hk t)
    (fun _ x ↦ hasMorseCentre_morseSlot hk t x) fun _ _ f x s ↦ morseSlotCentre_map hk t f x s

/-- The factor of the windows of marked families: the fifth power of the margin. -/
def markedWindowFactor ⦃L : SimplexCategoryᵒᵖ⦄ (z : (morseSlotMargins hk t).marked.obj L) :
    C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
  z.1.2 ^ 5

/-- The factor of the rows of marked families: the square of the margin. -/
def markedRowFactor ⦃L : SimplexCategoryᵒᵖ⦄ (z : (morseSlotMargins hk t).marked.obj L) :
    C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
  z.1.2 ^ 2

/-- The margin of a marked family is allowed. -/
theorem allowsMargin_marked {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) (s : Canon.TopologicalSimplex L.unop.len) :
    AllowsMargin (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) k s
      (z.1.2 s) :=
  z.2 s

/-- The factor of a window is positive and at most one. -/
theorem markedWindowFactor_mem {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) (s : Canon.TopologicalSimplex L.unop.len) :
    markedWindowFactor hk t z s ∈ Ioc (0 : ℝ) 1 :=
  have h := (allowsMargin_marked hk t z s).1
  ⟨pow_pos h.1 5, pow_le_one₀ h.1.le h.2.1.le⟩

/-- The factor of the rows is positive and at most one. -/
theorem markedRowFactor_mem {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) (s : Canon.TopologicalSimplex L.unop.len) :
    markedRowFactor hk t z s ∈ Ioc (0 : ℝ) 1 :=
  have h := (allowsMargin_marked hk t z s).1
  ⟨pow_pos h.1 2, pow_le_one₀ h.1.le h.2.1.le⟩

/-- **The marked families squeezed at their margins.** -/
def morseSqueezedMap : (morseSlotMargins hk t).marked ⟶ morseSlot hk t :=
  (isCentredStep_morseStep hk).morseSqueezeMap (Tower.isHereditary_singleSub _) t
    (fun _ hp ↦ isCentre_of_not_isCriticalIn (p := ⟨_, hp.1⟩) hp.2)
    (morseSlotMargins hk t).proj k (fun _ z ↦ morseSlotCentre hk t z.1.1)
    (markedWindowFactor hk t) (markedRowFactor hk t)
    (fun _ z ↦ markedWindowFactor_mem hk t z) (fun _ z ↦ markedRowFactor_mem hk t z)
    (fun _ z ↦ isCentre_iff_morseSlotCentre hk t z.1.1)
    (fun _ _ f z ↦ morseSlotCentre_map hk t f z.1.1) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    fun _ z s ↦ (hasMorseCentre_morseSlot hk t z.1.1).hasNarrowFold (allowsMargin_marked hk t z s)

/-- **The squeeze is homotopic to forgetting the margins**, within the slot. -/
theorem isHomotopic_morseSqueezedMap :
    Canon.IsHomotopic (morseSlotMargins hk t).proj (morseSqueezedMap hk t) :=
  (isCentredStep_morseStep hk).isHomotopic_morseSqueezeMap _ t
    (fun _ hp ↦ isCentre_of_not_isCriticalIn (p := ⟨_, hp.1⟩) hp.2) _ k _ _ _ _ _ _ _ _ _ _

end CobordismGeneral.Generation
