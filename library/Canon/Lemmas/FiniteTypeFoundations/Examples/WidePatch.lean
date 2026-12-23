/-
The patch which fixes the boundary orientation may reach to the line at one third.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# A wider patch

The box over `(-1, 1) × (1/3, 1)` gives the same condition on a parametrised boundary as the one
over `(-1, 1) × (1/2, 1)`: a homeomorphism of the model carries one patch to the other.

## Main results

* `FiniteTypeFoundations.WidePatch.preservesBoundaryOrientation_iff_wide`.
-/

noncomputable section

namespace FiniteTypeFoundations.WidePatch

open AlgebraicTopology Set Topology TopManifold LocalDegree

/-- The half-open box over the wider patch. -/
def wideBox : Set Space :=
  {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 3) 1 ∧ q 2 ∈ Ioc 0 1}

/-- Raises the second coordinate one third to one half. -/
def up (y : ℝ) : ℝ := max y (min (2 * y - 1 / 6) (3 * y / 4 + 1 / 4))
/-- The inverse of `up`. -/
def down (y : ℝ) : ℝ := min y (max (y / 2 + 1 / 12) (4 * y / 3 - 1 / 3))
/-- Moves the second coordinate. -/
def move (u : ℝ → ℝ) (q : Space) : Space := !₂[q 0, u (q 1), q 2]

/-- `down` undoes `up`. -/
theorem down_up (y : ℝ) : down (up y) = y := by simp only [up, down]; grind
/-- `up` undoes `down`. -/
theorem up_down (y : ℝ) : up (down y) = y := by simp only [up, down]; grind

/-- Inverse moves cancel. -/
theorem move_move {u v : ℝ → ℝ} (h : ∀ y, u (v y) = y) (q : Space) : move u (move v q) = q := by
  ext i; fin_cases i <;> simp [move, h]

/-- A continuous move is continuous. -/
theorem continuous_move {u : ℝ → ℝ} (hu : Continuous u) : Continuous (move u) := by
  unfold move; fun_prop

/-- Such a move keeps the model. -/
theorem move_mem {u : ℝ → ℝ} (h₀ : ∀ y ≤ 1 / 6, u y = y) (h₁ : u 1 = 1)
    (h₂ : ∀ y ≤ 1, u y ≤ 1) (h₃ : ∀ y, 1 / 6 ≤ y → 1 / 6 ≤ u y)
    {g f : ℕ} {q : Space} (hq : q ∈ modelSurface g f) : move u q ∈ modelSurface g f := by
  have key : ∀ {n : ℕ} {q : Space}, q ∈ standardSurface n → move u q ∈ standardSurface n := by
    rintro n q ⟨h0, h1, h2, ht⟩
    obtain ⟨ha, hb⟩ := abs_le.1 h1
    rcases le_or_gt (q 1) (1 / 6) with hy | hy
    · have : move u q = q := by ext i; fin_cases i <;> simp [move, h₀ _ hy]
      rw [this]; exact ⟨h0, h1, h2, ht⟩
    rcases ht with ⟨hz, -⟩ | ⟨i, hi⟩
    · have := h₃ _ hy.le
      refine ⟨by simpa [move] using h0,
        abs_le.2 ⟨by simp [move]; linarith, by simpa [move] using h₂ _ hb⟩,
        by simpa [move] using h2, Or.inl ⟨by simpa [move] using hz, fun i => ?_⟩⟩
      refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      simp [move]; nlinarith
    · have : q 1 ^ 2 ≤ (1 / 12) ^ 2 := hi ▸ le_add_of_nonneg_left (sq_nonneg _)
      nlinarith
  rcases hq with (⟨x, hx, rfl⟩ | ⟨hm, hz⟩) | ⟨x, hx, rfl⟩
  · exact Or.inl (Or.inl ⟨_, key hx, by ext i; fin_cases i <;> simp [move, vertical]⟩)
  · have h0' : |q 0| ≤ 1 := (le_max_left |q 0| |q 1|).trans_eq hm
    have ha := abs_le.1 ((le_max_right |q 0| |q 1|).trans_eq hm)
    have hu : |u (q 1)| ≤ 1 := abs_le.2 ⟨by
      rcases le_or_gt (q 1) (1 / 6) with hy | hy
      · rw [h₀ _ hy]; exact ha.1
      · linarith [h₃ _ hy.le], h₂ _ ha.2⟩
    refine Or.inl (Or.inr ⟨?_, by simpa [move] using hz⟩)
    rcases max_choice |q 0| |q 1| with e | e <;> rw [e] at hm
    · simpa [move, hm] using hu
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hm with h | h
      · simpa [move, h, h₁] using h0'
      · simpa [move, h, h₀ (-1) (by norm_num)] using h0'
  · exact Or.inr ⟨_, key hx, by ext i; fin_cases i <;> simp [move, vertical]⟩

/-- The open box under the wider patch. -/
def inner : Set Space := move up ⁻¹' patchInterior

/-- The wider patch gives the same condition on a cobordism. -/
theorem preservesBoundaryOrientation_iff_wide {g f : ℕ} {M : Type} [TopologicalSpace M]
    [CompactSpace M] (o : TopManifold.Orientation 3 M) (hM : IsTopologicalManifold 3 M)
    {m : C(modelSurface g f, M)} (hm : IsEmbedding m) (hr : range m = manifoldBoundary 3 M) :
    (∃ (ψ : Space → M) (hψ : ContinuousOn ψ wideBox),
      IsOpenEmbedding (wideBox.domRestrict ψ) ∧
      (∀ (p : modelSurface g f) (q : wideBox), (q : Space) 2 = 1 → (p : Space) = q → m p = ψ q) ∧
      ∀ q ∈ wideBox, q 2 < 1 → ∃ h : ψ q ∈ manifoldInterior 3 M,
        HasSimplexClass hψ (ψ q) spaceOrientation
          ((homologyAlong.map ℤ (Subtype.val : manifoldInterior 3 M → M)
            continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom (o.toFun ⟨ψ q, h⟩).val)) ↔
      PreservesBoundaryOrientation o m := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have hsub : patchBox ⊆ wideBox := fun q hq =>
    ⟨hq.1, ⟨by linarith [hq.2.1.1], hq.2.1.2⟩, hq.2.2⟩
  have restrict : ∀ {ψ}, ContinuousOn ψ wideBox → IsOpenEmbedding (wideBox.domRestrict ψ) →
      (∀ (p : modelSurface g f) (q : wideBox), (q : Space) 2 = 1 → (p : Space) = q → m p = ψ q) →
      IsPatch m ψ := fun hψ he hp => by
    refine ⟨hψ.mono hsub, he.comp ⟨IsEmbedding.inclusion hsub, ?_⟩,
      fun p q h e => hp p ⟨q, hsub q.2⟩ h e⟩
    rw [range_inclusion, show {x : wideBox | (x : Space) ∈ patchBox} =
      {x : wideBox | (1 / 2 : ℝ) < (x : Space) 1} from Set.ext fun (x : wideBox) =>
        ⟨fun h => h.2.1.1, fun h => ⟨x.2.1, ⟨h, x.2.2.1.2⟩, x.2.2.2⟩⟩]
    exact isOpen_lt continuous_const ((continuous_coord 1).comp continuous_subtype_val)
  constructor
  · rintro ⟨ψ, hψ, he, hp, hq⟩
    refine FiniteTypeFoundations.preservesBoundaryOrientation_iff.2
      ⟨ψ, restrict hψ he hp, fun q hqD => ?_⟩
    obtain ⟨h, hc⟩ := hq q (hsub (patchInterior_subset hqD)) hqD.2.2.2
    rw [localClass_eq o ⟨ψ q, h⟩] at hc
    exact (hasSimplexClass_iff_carries hψ (injOn_iff_injective.2 he.injective)
      isOpen_patchInterior (patchInterior_subset.trans hsub) hqD _).1 hc
  · intro hp
    obtain ⟨φ, hφ, hc⟩ := FiniteTypeFoundations.preservesBoundaryOrientation_iff.1 hp
    have hu : Continuous up := by unfold up; fun_prop
    have hd : Continuous down := by unfold down; fun_prop
    have hs : ∀ p : modelSurface g f, move down p ∈ modelSurface g f := fun p => move_mem
      (fun y hy => by simp only [down]; grind) (by norm_num [down])
      (fun y hy => by simp only [down]; grind) (fun y hy => by simp only [down]; grind) p.2
    have hs' : ∀ p : modelSurface g f, move up p ∈ modelSurface g f := fun p => move_mem
      (fun y hy => by simp only [up]; grind) (by norm_num [up])
      (fun y hy => by simp only [up]; grind) (fun y hy => by simp only [up]; grind) p.2
    let S : modelSurface g f ≃ₜ modelSurface g f :=
      { toFun := fun p => ⟨_, hs p⟩, invFun := fun p => ⟨_, hs' p⟩
        left_inv := fun p => Subtype.ext (move_move up_down _)
        right_inv := fun p => Subtype.ext (move_move down_up _)
        continuous_toFun := ((continuous_move hd).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_move hu).comp continuous_subtype_val).subtype_mk _ }
    obtain ⟨χ, hχ⟩ := exists_isPatch hM (m := m.comp ⟨S, S.continuous⟩) (hm.comp S.isEmbedding)
      ((S.surjective.range_comp m).trans hr)
    have hbox : ∀ q, q ∈ wideBox ↔ move up q ∈ patchBox := fun q => by
      simp [wideBox, patchBox, move, up]; grind
    let T : wideBox ≃ₜ patchBox := Homeomorph.subtype
      { toFun := move up, invFun := move down
        left_inv := move_move down_up, right_inv := move_move up_down
        continuous_toFun := continuous_move hu, continuous_invFun := continuous_move hd } hbox
    have hi : IsOpen inner := isOpen_patchInterior.preimage (continuous_move hu)
    have hib : inner ⊆ wideBox := fun q hq => (hbox q).2 (patchInterior_subset hq)
    let w := χ ∘ move up
    have hw : ContinuousOn w wideBox :=
      hχ.continuousOn.comp (continuous_move hu).continuousOn fun q hq => (hbox q).1 hq
    have he : IsOpenEmbedding (wideBox.domRestrict w) := hχ.isOpenEmbedding.comp T.isOpenEmbedding
    have hwp : ∀ (p : modelSurface g f) (q : wideBox),
        (q : Space) 2 = 1 → (p : Space) = q → m p = w q := fun p q h e =>
      (congrArg m (S.apply_symm_apply p).symm).trans
        (hχ.eq_param (S.symm p) (T q) h (congrArg (move up) e))
    have hwI : IsPatch m w := restrict hw he hwp
    have hconn : IsPreconnected inner := by
      have e : inner = move down '' patchInterior := (congrFun (Set.image_eq_preimage_of_inverse
        (move_move up_down) (move_move down_up)) patchInterior).symm
      rw [e]
      exact isPreconnected_patchInterior.image _ (continuous_move hd).continuousOn
    have hmaps : MapsTo w inner (manifoldInterior 3 M) := fun q hq => hχ.mapsTo_interior hq
    have hq₀ : (!₂[0, 3 / 4, 1 / 2] : Space) ∈ inner := by
      simp [inner, patchInterior, move, up]; norm_num
    refine ⟨w, hw, he, hwp, fun q hq h2 => ?_⟩
    have hqi : q ∈ inner := ⟨((hbox q).1 hq).1, ((hbox q).1 hq).2.1, hq.2.2.1, h2⟩
    refine ⟨hmaps hqi, ?_⟩
    rw [localClass_eq o ⟨w q, hmaps hqi⟩]
    refine (hasSimplexClass_iff_carries hw (injOn_iff_injective.2 he.injective) hi hib hqi _).2 ?_
    exact LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono hi (subset_univ _))
      (isFamilyOn_localClass o hM) hconn
      (he.comp ⟨IsEmbedding.inclusion hib, by
        rw [range_inclusion]
        exact hi.preimage continuous_subtype_val⟩) hmaps hq₀
      (hwI.carries_of_carries hφ hM (isFamilyOn_localClass o hM) hc patchInterior_nonempty) hqi

end FiniteTypeFoundations.WidePatch

end
