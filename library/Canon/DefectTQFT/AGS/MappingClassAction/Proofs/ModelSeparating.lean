import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ChordBand
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.MarkedTwists
import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist

/-!
# The separating twists of the standard surface on the loops of the standard graph

The curve over the chord behind the hole `i` cuts off the first `i + 1` handles.  In the marking by
the loops of the standard graph it represents the inverse of the loop around these handles, and
for the orientation of the collar the left-handed twist about it induces the twist about that
loop.

## Main results

* `DefectTQFT.AGS.tupleMarking_initialBoundary`
* `DefectTQFT.AGS.map_tupleMarking_twistSeparating`
* `DefectTQFT.AGS.exists_leftTwist_chordCurve`,
  `DefectTQFT.AGS.loopRepresents_chordBand_initialBoundary`
-/

namespace DefectTQFT.AGS

open Set Function
open scoped Manifold ContDiff
open Canon.HandlebodyProfile Canon.StandardSurface Canon.CharacterVariety.HandlebodyDensity
open Canon.SurfaceWord

noncomputable section

variable {G : Type*} [Group G] {g m : ℕ}

/-- The loop around the first handles goes to the comparison of the two sheets there. -/
theorem tupleMarking_initialBoundary (P : Tuple G) (h : m ≤ g) :
    tupleMarking P (initialBoundary h) = prefixProd P.y m * (prefixProd P.x m)⁻¹ := by
  have e : (tupleMarking P).comp (handleInclusion h) = tupleMarking (g := m) P := by
    refine hom_ext_handle fun i => ?_
    obtain ⟨a₁, b₁⟩ := tupleMarking_handle P (Fin.castLE h i)
    obtain ⟨a₂, b₂⟩ := tupleMarking_handle P i
    obtain ⟨c, d⟩ := handleInclusion_handle h i
    simp only [MonoidHom.comp_apply, c, d, a₁, b₁, a₂, b₂, Fin.val_castLE, and_self]
  rw [initialBoundary, ← MonoidHom.comp_apply, e, tupleMarking_boundaryWord,
    Tuple.lift_standard_orientableWord]

/-- A map that conjugates the loops of the handles behind the first `m` by the loop comparing the
sheets there is the twist about the loop around the first `m` handles, up to a conjugation. -/
theorem map_tupleMarking_twistSeparating {P : Tuple G} (h : m ≤ g) (a : G →* G) (D : G)
    (hx : ∀ l < g, a (P.x l) = if l < m then P.x l else D * P.x l * D⁻¹)
    (hs : ∀ l < g, a (P.s l) = if l < m then P.s l else D * P.s l * D⁻¹)
    (hD : prefixProd P.x m * D * (prefixProd P.x m)⁻¹ =
      (tupleMarking P (initialBoundary h))⁻¹) :
    a.comp (tupleMarking P) = (tupleMarking P).comp
      (MulAut.conj (initialBoundary h)⁻¹ * twistSeparating h).toMonoidHom := by
  have hlow : ∀ l ≤ m, a (prefixProd P.x l) = prefixProd P.x l := fun l hl => by
    rw [map_prefixProd]
    exact prefixProd_congr fun j hj => (hx j (by omega)).trans (if_pos (by omega))
  have hhigh : ∀ l, m ≤ l → l ≤ g → a (prefixProd P.x l) =
      (tupleMarking P (initialBoundary h))⁻¹ * prefixProd P.x l * D⁻¹ := by
    intro l hml
    induction l, hml using Nat.le_induction with
    | base =>
      intro _
      rw [hlow m le_rfl, ← hD]
      group
    | succ l hml ih =>
      intro hl
      rw [prefixProd_succ, map_mul, ih (by omega), hx l hl, if_neg (by omega)]
      group
  refine hom_ext_handle fun j => ?_
  obtain ⟨hA, hB⟩ := tupleMarking_handle P j
  obtain ⟨tA, tB⟩ := twistSeparating_apply h j
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply, MulAut.conj_apply,
    tA, tB]
  by_cases hj : (j : ℕ) < m
  · simp only [if_pos hj, map_mul, map_inv, hA, hB, hlow _ hj.le, hx _ j.2, hs _ j.2]
    constructor <;> group
  · simp only [if_neg hj, map_mul, map_inv, hA, hB, hhigh _ (not_lt.1 hj) j.2.le, hx _ j.2,
      hs _ j.2]
    constructor <;> group

variable {i : ℕ}

/-- The crossings in the two orders are inverse. -/
theorem crossing_inv (q q' : Bool × Bool) (k : ℕ) :
    (crossing g q q' k)⁻¹ = crossing g q' q k := by
  have h1 : crossing g q q k = 1 := mul_eq_left.1 (crossing_mul q q q k)
  exact inv_eq_of_mul_eq_one_right ((crossing_mul q q' q k).trans h1)

/-- The loop along the curve over the chord in the marking. -/
theorem prefixProd_mul_chordLoop (h : i < g) :
    prefixProd (loops g).x (i + 1) * chordLoop g i true * (prefixProd (loops g).x (i + 1))⁻¹ =
      (modelMarking g (initialBoundary (show i + 1 ≤ g from h)))⁻¹ := by
  rw [modelMarking, tupleMarking_initialBoundary, prefixProd_upperLoop, prefixProd_lowerLoop h,
    chordLoop, if_pos rfl, ← crossing_inv (true, true) (false, true)]
  group

/-- The curve over the chord represents the inverse of the loop around the handles before it. -/
theorem loopRepresents_chordBand_initialBoundary (h : i < g) :
    Canon.LoopRepresents (fun u => chordBand g i (u, 0))
      (modelMarking g (initialBoundary (show i + 1 ≤ g from h)))⁻¹ :=
  (loopRepresents_chordBand h).of_isConj (isConj_iff.2 ⟨_, prefixProd_mul_chordLoop h⟩)

/-- The twist over the chord behind a hole. -/
theorem exists_leftTwist_chordCurve (h : i < g) :
    ∃ F : Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
      Surface.IsLeftDehnTwist (leftOrientation g) (range fun u : ℝ => chordBand g i (u, 0))
          (QuotientGroup.mk F) ∧
        (F : Surface g ≃ₜ Surface g).Induces (modelMarking g)
          (twistSeparating (show i + 1 ≤ g from h)) := by
  have he := isAnnularBand_chordBand h
  obtain ⟨hb, hact⟩ := map_crossing_chordBand h (-1)
  have hcr : ∀ q q' : Bool × Bool, ∀ l ≤ g, loopAction (bandTwist he (-1)) hb (crossing g q q' l) =
      if l ≤ i then crossing g q q' l
      else chordLoop g i q.1 * crossing g q q' l * (chordLoop g i q'.1)⁻¹ := fun q q' l hl =>
    (hact q q' l hl).trans (by simp)
  have key : chordLoop g i false * (crossing g (true, true) (false, true) (i + 1))⁻¹ =
      (crossing g (true, true) (false, true) (i + 1))⁻¹ * chordLoop g i true := by
    simp only [chordLoop, if_true, Bool.false_eq_true, if_false,
      ← crossing_inv (true, true) (false, true)]
    group
  set a : MulAut (LoopGroup g) := loopAut (bandTwist he (-1)) hb
  have hx : ∀ l < g, a.toMonoidHom ((loops g).x l) = if l < i + 1 then (loops g).x l else
      chordLoop g i true * (loops g).x l * (chordLoop g i true)⁻¹ := fun l hl => by
    rw [MulEquiv.coe_toMonoidHom]
    show loopAction _ hb (upperLoop g l) = _
    rw [upperLoop, map_mul, map_inv, hcr _ _ _ hl.le, hcr _ _ _ hl]
    rcases lt_trichotomy l i with hl' | rfl | hl'
    · simp [hl'.le, show l + 1 ≤ i by omega, show l < i + 1 by omega, loops, upperLoop]
    · simp only [le_refl, if_true, lt_add_one, if_neg (show ¬l + 1 ≤ l by omega), loops, upperLoop,
        mul_inv_rev, inv_inv, ← mul_assoc]
      rw [mul_assoc (crossing g _ _ l), key]
      group
    · simp only [if_neg (show ¬l ≤ i by omega), if_neg (show ¬l + 1 ≤ i by omega),
        if_neg (show ¬l < i + 1 by omega), loops, upperLoop]
      group
  have hs : ∀ l < g, a.toMonoidHom ((loops g).s l) = if l < i + 1 then (loops g).s l else
      chordLoop g i true * (loops g).s l * (chordLoop g i true)⁻¹ := fun l hl => by
    rw [MulEquiv.coe_toMonoidHom]
    show loopAction _ hb (arcLoop g l) = _
    rw [arcLoop, map_inv, hcr _ _ _ hl.le]
    by_cases hl' : l ≤ i
    · simp [hl', show l < i + 1 by omega, loops, arcLoop]
    · simp only [if_neg hl', if_neg (show ¬l < i + 1 by omega), loops, arcLoop]
      group
  refine ⟨toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1)),
    isLeftDehnTwist_bandTwist he (isOrientationPreserving_chordBand h), ?_⟩
  have hind := induces_modelMarking (induces_loopAut (φ := bandTwist he (-1)) (fun _ => rfl) hb)
    (map_tupleMarking_twistSeparating (show i + 1 ≤ g from h) a.toMonoidHom _ hx hs
      (prefixProd_mul_chordLoop h))
  have hfin := hind.conj_mul (initialBoundary (show i + 1 ≤ g from h))
  rwa [map_inv, mul_inv_cancel_left] at hfin

end

end DefectTQFT.AGS
