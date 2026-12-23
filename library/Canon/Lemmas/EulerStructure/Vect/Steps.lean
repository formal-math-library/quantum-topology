/-
Relative homotopies of fields as steps of a deformation.
-/
import Canon.Lemmas.EulerStructure.Vect.Radial

/-!
# Steps

A step changes a field without zeros off a given set by a deformation which leaves it as it was
near this set.  A homotopy on a closed set which is stationary where it meets a closed set on
which the field is already the wanted one gives a step after which it is the wanted one on both.

## Main definitions and results

* `EulerVect.Step`, `EulerVect.Step.trans`: steps and their composition.
* `EulerVect.exists_step`: a step from a relative homotopy.
* `EulerVect.continuousOn_ambient_frame`, `EulerVect.framedCoord`: fields in frames.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

/-- The field `g'` comes from `g` by a step: a deformation which does not change it near `Z`. -/
def Step (ι : M → W) (Z : Set M) (g g' : M → E) : Prop :=
  Continuous (fun x => ambient ι x (g' x)) ∧ (∀ x ∉ Z, g' x ≠ 0) ∧
    (∀ z ∈ Z, ∀ᶠ x in 𝓝 z, g' x = g x) ∧ Deformation ι Z g g'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A continuous field without zeros off `Z` comes from itself by a step. -/
theorem Step.refl {Z : Set M} {g : M → E} (hg : Continuous fun x => ambient ι x (g x))
    (hg0 : ∀ x ∉ Z, g x ≠ 0) : Step ι Z g g :=
  ⟨hg, hg0, fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ => g, hg.comp continuous_snd, fun _ => hg0, rfl, rfl⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Steps compose. -/
theorem Step.trans {Z : Set M} {g g' g'' : M → E} (h : Step ι Z g g') (h' : Step ι Z g' g'') :
    Step ι Z g g'' :=
  ⟨h'.1, h'.2.1, fun z hz => ((h'.2.2.1 z hz).and (h.2.2.1 z hz)).mono fun _ hx =>
    hx.1.trans hx.2, h.2.2.2.trans h'.2.2.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A field which near a radial zero is a given one has a radial zero there. -/
theorem IsRadialZero.congr {u u' : M → E} {z : M} (h : IsRadialZero u z)
    (hu : ∀ᶠ x in 𝓝 z, u' x = u x) : IsRadialZero u' z := fun f hf =>
  (h f hf).congr' (hu.mono fun x hx => by simp only [hx]) EventuallyEq.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Homotopies compose. -/
theorem HomotopicOn.trans {A : Set M} {u v w : M → E} (h : HomotopicOn ι A u v)
    (h' : HomotopicOn ι A v w) : HomotopicOn ι A u w := by
  obtain ⟨F, hF, hF0, hFe⟩ := h
  obtain ⟨G, hG, hG0, hGe⟩ := h'
  refine ⟨fun t x => if t ≤ 1 / 2 then F (2 * t) x else G (2 * t - 1) x, ?_, fun t x hx => ?_,
    fun x hx => ⟨by norm_num [(hFe x hx).1], by norm_num [(hGe x hx).2]⟩⟩
  · have h1 : ContinuousOn (fun q : ℝ × M => if q.1 ≤ 1 / 2 then ambient ι q.2 (F (2 * q.1) q.2)
        else ambient ι q.2 (G (2 * q.1 - 1) q.2)) (univ ×ˢ A) := by
      refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
      · have hfr : q.1 = 1 / 2 :=
          frontier_le_subset_eq continuous_fst continuous_const hq.2
        rw [hfr]
        norm_num [(hFe _ hq.1.2).2, (hGe _ hq.1.2).1]
      · exact (hF.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
          fun q hq => ⟨mem_univ _, hq.2⟩).mono inter_subset_left
      · exact (hG.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd).continuousOn fun q hq => ⟨mem_univ _, hq.2⟩).mono inter_subset_left
    refine h1.congr fun q _ => ?_
    dsimp only
    split_ifs <;> rfl
  · dsimp only
    split_ifs
    exacts [hF0 _ x hx, hG0 _ x hx]

/-- **Steps from relative homotopies.**  If `g` is `v` on `A` and a homotopy from `g` to `v` on `B`
stays `v` on `A ∩ B`, a step makes it `v` on `A ∪ B`. -/
theorem exists_step [CompactSpace M] [T2Space M] (hι : IsImmersion E ι) {Z A B : Set M}
    (hZ : IsClosed Z) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint Z (A ∪ B)) {g v : M → E}
    (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hv : Continuous fun x => ambient ι x (v x)) (hgA : EqOn g v A) (F : ℝ → M → E)
    (hF : ContinuousOn (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2)) (Icc 0 1 ×ˢ B))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, F t x ≠ 0) (hFg : ∀ x ∈ B, F 0 x = g x)
    (hFv : ∀ x ∈ B, F 1 x = v x)
    (hFA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A ∩ B, F t x = v x) :
    ∃ g', Step ι Z g g' ∧ EqOn g' v (A ∪ B) := by
  classical
  have hh : HomotopicOn ι (A ∪ B) g v := by
    refine homotopicOn_of_Icc (fun t x => if x ∈ B then F t x else v x) ?_ (fun t ht x hx => ?_)
      (fun x hx => ?_) fun x hx => ?_
    · have hBc : ContinuousOn (fun q : ℝ × M => ambient ι q.2 (if q.2 ∈ B then F q.1 q.2 else v q.2))
          (Icc (0 : ℝ) 1 ×ˢ B) := hF.congr fun q hq => by simp [hq.2]
      have hAc : ContinuousOn (fun q : ℝ × M => ambient ι q.2 (if q.2 ∈ B then F q.1 q.2 else v q.2))
          (Icc (0 : ℝ) 1 ×ˢ A) := (hv.comp continuous_snd).continuousOn.congr fun q hq => by
        by_cases h : q.2 ∈ B
        · simp [h, hFA q.1 hq.1 q.2 ⟨hq.2, h⟩]
        · simp [h]
      rw [prod_union]
      exact hAc.union_of_isClosed hBc (isClosed_Icc.prod hA) (isClosed_Icc.prod hB)
    · split_ifs with h
      · exact hF0 t ht x h
      · have hxA : x ∈ A := hx.resolve_right h
        rw [← hgA hxA]
        exact hg0 x fun hxZ => disjoint_left.1 hd hxZ (Or.inl hxA)
    · split_ifs with h
      · exact hFg x h
      · exact (hgA (hx.resolve_right h)).symm
    · split_ifs with h
      · exact hFv x h
      · rfl
  obtain ⟨g', hg'c, hg'e, hg'Z, hdef⟩ := hι.exists_extension hZ (hA.union hB) hd hg hg0 hh
  refine ⟨g', ⟨hg'c, fun x hx => ?_, hg'Z, hdef⟩, hg'e⟩
  obtain ⟨G, -, hG0, -, hG1⟩ := hdef
  rw [← hG1]
  exact hG0 1 x hx

/-- The coordinates of a field in given frames. -/
def framedCoord (ι : M → W) (A : M → E →L[ℝ] E) (u : M → E) (x : M) : E :=
  pinv (ambient ι x ∘L A x) (ambient ι x (u x))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The frames send the coordinates to the field. -/
theorem apply_framedCoord (hι : IsImmersion E ι) {A : M → E →L[ℝ] E} {x : M}
    (hA : Bijective (A x)) (u : M → E) : A x (framedCoord ι A u x) = u x := by
  obtain ⟨e, he⟩ := hA.surjective (u x)
  rw [framedCoord, ← he]
  show A x (pinv (ambient ι x ∘L A x) ((ambient ι x ∘L A x) e)) = A x e
  have hinj : Injective (ambient ι x ∘L A x) := (hι.injective_ambient x).comp hA.injective
  rw [pinv_apply hinj]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The coordinates of a continuous field in continuous frames are continuous. -/
theorem continuousOn_framedCoord (hι : IsImmersion E ι) {A : M → E →L[ℝ] E} {S : Set M}
    (hAc : ContinuousOn (fun x => ambient ι x ∘L A x) S) (hA : ∀ x ∈ S, Bijective (A x))
    {u : M → E} (hu : Continuous fun x => ambient ι x (u x)) :
    ContinuousOn (framedCoord ι A u) S :=
  (continuousOn_pinv hAc fun x hx => (hι.injective_ambient x).comp (hA x hx).injective).clm_apply
    hu.continuousOn

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Continuous coordinates in continuous frames give a continuous family of vectors. -/
theorem continuousOn_ambient_frame {A : M → E →L[ℝ] E} {S : Set M}
    (hAc : ContinuousOn (fun x => ambient ι x ∘L A x) S) {G : ℝ → M → E}
    (hG : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 1 ×ˢ S)) :
    ContinuousOn (fun q : ℝ × M => ambient ι q.2 (A q.2 (G q.1 q.2))) (Icc 0 1 ×ˢ S) :=
  (hAc.comp continuous_snd.continuousOn fun _ hq => hq.2).clm_apply hG

end EulerVect
