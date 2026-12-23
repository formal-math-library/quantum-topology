/-
The curves of the handles of a surface glued from a tower of equal pieces.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces

/-!
# Curves in a tower of handles

Let a handle be `Q` followed by `P`, glue `h` handles one after another and close the tower by
two bordisms.  Between two neighbouring handles lies a junction, `P` followed by `Q`.  A meridian
`c` and a longitude `d` inside one handle and a curve `v` inside the junction which crosses the
two halves of `d` once and misses those of `c` give the curves of all the handles of the closed
surface.

## Main definitions

* `BordismPresentation.Generation.handleTower T C h`: `h` copies of `T` glued before `C`.
* `BordismPresentation.Generation.towerPiece T C h i`: the `i`-th copy in the tower.
* `BordismPresentation.Generation.handlePiece U E T C g i`: the `i`-th copy in the closed tower.

## Main results

* `BordismPresentation.Generation.exists_junctionPiece`: the junction of two neighbouring copies.
* `BordismPresentation.Generation.exists_isHandleCurves`: the curves of all the handles.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

variable {M N A B : ClosedOrientedManifold 1}

/-- The bordism of `h` copies of `T` glued before `C`. -/
def handleTower (T C : BordismB A A) : ℕ → BordismB A A
  | 0 => C
  | h + 1 => glue T (handleTower T C h)

/-- The `i`-th copy of `T` in the tower. -/
def towerPiece (T C : BordismB A A) :
    ∀ h, Fin h → T.carrier → (handleTower T C h).carrier
  | 0 => fun i => i.elim0
  | h + 1 => Fin.cases (glueL T (handleTower T C h))
      fun i => glueR T (handleTower T C h) ∘ towerPiece T C h i

/-- The `i`-th copy of `T` in the tower closed by `U` and `E`. -/
def handlePiece (U : BordismB M A) (E : BordismB A N) (T C : BordismB A A) (g : ℕ) (i : Fin g) :
    T.carrier → (glue U (glue (handleTower T C g) E)).carrier :=
  glueR U _ ∘ glueL (handleTower T C g) E ∘ towerPiece T C g i

variable (T C : BordismB A A)

/-- A copy in the tower is a piece. -/
theorem isInteriorPiece_towerPiece :
    ∀ (h : ℕ) (i : Fin h), IsInteriorPiece T (handleTower T C h) (towerPiece T C h i)
  | h + 1, i => Fin.cases (isInteriorPiece_glueL _ _)
      (fun j => (isInteriorPiece_glueR _ _).comp (isInteriorPiece_towerPiece h j)) i

/-- A copy meets the incoming end of the tower only in its incoming end. -/
theorem towerPiece_ne_inEnd : ∀ {h : ℕ} (i : Fin h) {x : T.carrier},
    (∀ y, x ≠ T.inCollar (halfLineMk 0, y)) → ∀ y,
      towerPiece T C h i x ≠ (handleTower T C h).inCollar (halfLineMk 0, y)
  | h + 1, i, x, hx, y => by
    obtain ⟨ε, hε, hc⟩ := (isGluing_glueL_glueR T (handleTower T C h)).exists_inCollar
    have e := hc (halfLineMk 0, y)
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
    intro he
    replace he := he.trans e.symm
    induction i using Fin.cases with
    | zero => exact hx y ((isGluing_glueL_glueR _ _).injective_left he)
    | succ j =>
      obtain ⟨z, hz, -⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 he.symm
      exact Set.disjoint_left.1 T.disjoint_range ⟨_, rfl⟩ ⟨_, hz.symm⟩

/-- Off its incoming end every point of a copy lies in that copy only. -/
theorem towerPiece_eq_iff : ∀ {h : ℕ} (i j : Fin h) {x x' : T.carrier},
    (∀ y, x ≠ T.inCollar (halfLineMk 0, y)) → (∀ y, x' ≠ T.inCollar (halfLineMk 0, y)) →
      (towerPiece T C h i x = towerPiece T C h j x' ↔ i = j ∧ x = x')
  | h + 1, i, j, x, x', hx, hx' => by
    refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by rw [e, e']⟩
    have hG := isGluing_glueL_glueR T (handleTower T C h)
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact ⟨rfl, hG.injective_left e⟩
      | succ j =>
        obtain ⟨z, -, hz⟩ := (hG.eq_iff _ _).1 e
        exact absurd hz (towerPiece_ne_inEnd T C j hx' z)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        obtain ⟨z, -, hz⟩ := (hG.eq_iff _ _).1 e.symm
        exact absurd hz (towerPiece_ne_inEnd T C i hx z)
      | succ j =>
        obtain ⟨rfl, rfl⟩ := (towerPiece_eq_iff i j hx hx').1 (hG.injective_right e)
        exact ⟨rfl, rfl⟩

section Junction

variable (Q : BordismB A B) (P : BordismB B A)

/-- **The junction of two neighbouring copies**: `P` followed by `Q` is a piece of the tower,
made of the upper part of the one copy and the lower part of the next. -/
theorem exists_junctionPiece :
    ∀ {h : ℕ} {i j : Fin h}, (i : ℕ) + 1 = j → ∃ f : (glue P Q).carrier →
      (handleTower (glue Q P) C h).carrier, IsInteriorPiece (glue P Q) _ f ∧
      (∀ p, f (glueL P Q p) = towerPiece (glue Q P) C h i (glueR Q P p)) ∧
      ∀ q, f (glueR P Q q) = towerPiece (glue Q P) C h j (glueL Q P q)
  | h + 1, i, j, hij => by
    induction j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := j.isLt; omega⟩
        obtain rfl : j = 0 := Fin.ext (by simpa using hij.symm)
        let X := handleTower (glue Q P) C h
        let a₁ := assocDiffeo P Q (glue P X)
        let a₂ := glueDiffeo (CollarDiffeo.refl P) (assocDiffeo Q P X).symm
        let a₃ := (assocDiffeo Q P (glue (glue Q P) X)).symm
        refine ⟨a₃ ∘ glueR Q _ ∘ a₂ ∘ a₁ ∘ glueL (glue P Q) (glue P X),
          (isInteriorPiece_collarDiffeo a₃).comp ((isInteriorPiece_glueR _ _).comp
            ((isInteriorPiece_collarDiffeo a₂).comp ((isInteriorPiece_collarDiffeo a₁).comp
              (isInteriorPiece_glueL _ _)))), fun p => ?_, fun q => ?_⟩
        · change a₃ (glueR Q _ (a₂ (a₁ (glueL _ _ (glueL P Q p))))) =
            glueL (glue Q P) (glue (glue Q P) X) (glueR Q P p)
          simp only [a₁, a₂, assocDiffeo_left, glueDiffeo_glueL, CollarDiffeo.refl_apply]
          rw [← assocDiffeo_middle Q P (glue (glue Q P) X) p]
          exact CollarDiffeo.symm_apply_apply _ _
        · change a₃ (glueR Q _ (a₂ (a₁ (glueL _ _ (glueR P Q q))))) =
            glueR (glue Q P) (glue (glue Q P) X) (glueL (glue Q P) X (glueL Q P q))
          simp only [a₁, a₂, assocDiffeo_middle, glueDiffeo_glueR]
          have e : (assocDiffeo Q P X).symm (glueL Q (glue P X) q) =
              glueL (glue Q P) X (glueL Q P q) := by
            rw [← assocDiffeo_left Q P X q]
            exact CollarDiffeo.symm_apply_apply _ _
          rw [e, ← assocDiffeo_right Q P (glue (glue Q P) X)]
          exact CollarDiffeo.symm_apply_apply _ _
      | succ i =>
        obtain ⟨f, hf, hP, hQ⟩ := exists_junctionPiece (i := i) (j := j) (by simpa using hij)
        exact ⟨glueR _ _ ∘ f, (isInteriorPiece_glueR _ _).comp hf,
          fun p => congrArg (glueR _ _) (hP p), fun q => congrArg (glueR _ _) (hQ q)⟩

/-- An interior point of a junction comes from `P` and lies off the incoming end of that copy,
or from `Q` and lies off both ends of `Q`. -/
theorem junction_cases {w : (glue P Q).carrier} (hw : (𝓡∂ 2).IsInteriorPoint w) :
    (∃ p, w = glueL P Q p ∧ ∀ y, glueR Q P p ≠ (glue Q P).inCollar (halfLineMk 0, y)) ∨
      ∃ q, w = glueR P Q q ∧ (∀ y, glueL Q P q ≠ (glue Q P).inCollar (halfLineMk 0, y)) ∧
        ∀ y, q ≠ Q.outCollar (halfLineMk 0, y) := by
  obtain ⟨ε, hε, hc⟩ := (isGluing_glueL_glueR Q P).exists_inCollar
  have e : ∀ y, glueL Q P (Q.inCollar (halfLineMk 0, y)) =
      (glue Q P).inCollar (halfLineMk 0, y) :=
    fun y => hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
  have hup : ∀ p y, glueR Q P p ≠ (glue Q P).inCollar (halfLineMk 0, y) := fun p y he => by
    rw [← e] at he
    obtain ⟨z, hz, -⟩ := ((isGluing_glueL_glueR Q P).eq_iff _ _).1 he.symm
    exact Set.disjoint_left.1 Q.disjoint_range ⟨_, rfl⟩ ⟨_, hz.symm⟩
  rcases glue_cases P Q w with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨p, rfl, hup p⟩
  · by_cases hq : ∃ y, q = Q.inCollar (halfLineMk 0, y)
    · obtain ⟨y, rfl⟩ := hq
      exact Or.inl ⟨P.outCollar (halfLineMk 0, y),
        (((isGluing_glueL_glueR P Q).eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm, hup _⟩
    · refine Or.inr ⟨q, rfl, fun y he => hq ⟨y, ?_⟩, notMem_outEnd_of_glueR P Q hw⟩
      rw [← e] at he
      exact (isGluing_glueL_glueR Q P).injective_left he

variable (U : BordismB M A) (E : BordismB A N)

/-- **The curves of the handles**: a meridian and a longitude inside one handle, crossing once,
and a curve inside the junction which crosses both halves of the longitude once and misses those
of the meridian give the curves of all the handles of the closed tower; the curves between
handles are the images under the junctions. -/
theorem exists_isHandleCurves {g : ℕ} {c d : Set (glue Q P).carrier}
    {v : Set (glue P Q).carrier} (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d)
    (hv : IsSimpleClosedCurve v) (hci : ∀ w ∈ c, (𝓡∂ 2).IsInteriorPoint w)
    (hdi : ∀ w ∈ d, (𝓡∂ 2).IsInteriorPoint w) (hvi : ∀ w ∈ v, (𝓡∂ 2).IsInteriorPoint w)
    (hcd : CrossOnce c d) (hvP : CrossOnce (glueL P Q '' (glueR Q P ⁻¹' d)) v)
    (hvQ : CrossOnce v (glueR P Q '' (glueL Q P ⁻¹' d)))
    (hcP : Disjoint v (glueL P Q '' (glueR Q P ⁻¹' c)))
    (hcQ : Disjoint v (glueR P Q '' (glueL Q P ⁻¹' c))) :
    ∃ v' : ℕ → Set (glue U (glue (handleTower (glue Q P) C g) E)).carrier,
      (∀ i j : Fin g, (i : ℕ) + 1 = j → ∃ f, IsInteriorPiece (glue P Q) _ f ∧
        (∀ p, f (glueL P Q p) = handlePiece U E (glue Q P) C g i (glueR Q P p)) ∧
        (∀ q, f (glueR P Q q) = handlePiece U E (glue Q P) C g j (glueL Q P q)) ∧
        v' i = f '' v) ∧
      IsHandleCurves g (fun i => ⋃ hi : i < g, handlePiece U E (glue Q P) C g ⟨i, hi⟩ '' c)
        (fun i => ⋃ hi : i < g, handlePiece U E (glue Q P) C g ⟨i, hi⟩ '' d) v' := by
  classical
  set F := handlePiece U E (glue Q P) C g with hF
  let top : (handleTower (glue Q P) C g).carrier →
      (glue U (glue (handleTower (glue Q P) C g) E)).carrier := glueR U _ ∘ glueL _ E
  have htop : IsInteriorPiece _ _ top :=
    (isInteriorPiece_glueR _ _).comp (isInteriorPiece_glueL _ _)
  have hFp : ∀ i, IsInteriorPiece (glue Q P) _ (F i) := fun i =>
    htop.comp (isInteriorPiece_towerPiece _ _ g i)
  -- a point of a copy off its incoming end lies in that copy only
  have hsep : ∀ (i j : Fin g) (x x' : (glue Q P).carrier),
      (∀ y, x ≠ (glue Q P).inCollar (halfLineMk 0, y)) →
      (∀ y, x' ≠ (glue Q P).inCollar (halfLineMk 0, y)) → F i x = F j x' → i = j ∧ x = x' :=
    fun i j x x' hx hx' e => (towerPiece_eq_iff _ _ i j hx hx').1 (htop.injective e)
  have hlow : ∀ {s : Set (glue Q P).carrier}, (∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) →
      ∀ x ∈ s, ∀ y, x ≠ (glue Q P).inCollar (halfLineMk 0, y) := fun hs x hx =>
    ((isInteriorPoint_iff_notMem _ x).1 (hs x hx)).1
  have hJ : ∀ (i : ℕ) (hi : i + 1 < g), ∃ f : (glue P Q).carrier → _,
      IsInteriorPiece (glue P Q) (glue U (glue (handleTower (glue Q P) C g) E)) f ∧
      (∀ p, f (glueL P Q p) = F ⟨i, by omega⟩ (glueR Q P p)) ∧
      ∀ q, f (glueR P Q q) = F ⟨i + 1, hi⟩ (glueL Q P q) := fun i hi => by
    obtain ⟨f, hf, h1, h2⟩ :=
      exists_junctionPiece C Q P (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl
    exact ⟨top ∘ f, htop.comp hf, fun p => congrArg top (h1 p), fun q => congrArg top (h2 q)⟩
  choose J hJ using hJ
  -- which points of a curve in a copy lie on a junction
  have hpre : ∀ {s : Set (glue Q P).carrier}, (∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) →
      ∀ (i : ℕ) (hi : i + 1 < g) (k : Fin g) (w : (glue P Q).carrier),
      (𝓡∂ 2).IsInteriorPoint w → J i hi w ∈ F k '' s →
      ((k : ℕ) = i ∧ w ∈ glueL P Q '' (glueR Q P ⁻¹' s)) ∨
        ((k : ℕ) = i + 1 ∧ w ∈ glueR P Q '' (glueL Q P ⁻¹' s)) := by
    rintro s hs i hi k w hw ⟨x, hx, e⟩
    rcases junction_cases Q P hw with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq, -⟩
    · rw [(hJ i hi).2.1] at e
      obtain ⟨rfl, rfl⟩ := hsep _ _ _ _ (hlow hs x hx) hp e
      exact Or.inl ⟨rfl, p, hx, rfl⟩
    · rw [(hJ i hi).2.2] at e
      obtain ⟨rfl, rfl⟩ := hsep _ _ _ _ (hlow hs x hx) hq e
      exact Or.inr ⟨rfl, q, hx, rfl⟩
  refine ⟨fun i => ⋃ hi : i + 1 < g, J i hi '' v, fun i j hij => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = i + 1 := hij.symm
    exact ⟨J i hj, (hJ i hj).1, (hJ i hj).2.1, (hJ i hj).2.2, iSup_pos hj⟩
  have hU : ∀ {s : Set (glue Q P).carrier} (i : ℕ) (hi : i < g),
      (⋃ h : i < g, F ⟨i, h⟩ '' s) = F ⟨i, hi⟩ '' s := fun {s} i hi =>
    iSup_pos hi
  have hsepS : ∀ {s s' : Set (glue Q P).carrier}, (∀ w ∈ s, (𝓡∂ 2).IsInteriorPoint w) →
      (∀ w ∈ s', (𝓡∂ 2).IsInteriorPoint w) → ∀ i j : Fin g, i ≠ j →
      Disjoint (F i '' s) (F j '' s') := by
    intro s s' hs hs' i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    exact hij (hsep _ _ _ _ (hlow hs x hx) (hlow hs' x' hx') e.symm).1
  -- a crossing of the curve between two handles with the longitude of either
  have hbv : ∀ (i : ℕ) (hi : i + 1 < g) (k : Fin g) (b' : Set (glue P Q).carrier),
      ((k : ℕ) = i ∧ b' = glueL P Q '' (glueR Q P ⁻¹' d) ∨
        (k : ℕ) = i + 1 ∧ b' = glueR P Q '' (glueL Q P ⁻¹' d)) →
      ∀ w, (𝓡∂ 2).IsInteriorPoint w → (J i hi w ∈ F k '' d ↔ w ∈ b') := by
    intro i hi k b' hk w hw
    constructor
    · intro h
      rcases hpre hdi i hi k w hw h with ⟨e, hw'⟩ | ⟨e, hw'⟩ <;>
        rcases hk with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> first | exact hw' | (exfalso; omega)
    · rcases hk with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> rintro ⟨p, hp, rfl⟩
      · exact ⟨_, hp, by rw [(hJ i hi).2.1]; congr; exact Fin.ext e'⟩
      · exact ⟨_, hp, by rw [(hJ i hi).2.2]; congr; exact Fin.ext e'⟩
  have hcross : ∀ (i : ℕ) (hi : i + 1 < g) (k : Fin g) (b' : Set (glue P Q).carrier),
      ((k : ℕ) = i ∧ b' = glueL P Q '' (glueR Q P ⁻¹' d) ∨
        (k : ℕ) = i + 1 ∧ b' = glueR P Q '' (glueL Q P ⁻¹' d)) →
      CrossOnce b' v → CrossOnce (F k '' d) (J i hi '' v) := by
    intro i hi k b' hk h
    obtain ⟨φ, hφ, hx, hφb, hφv, hsub⟩ :=
      h.exists_chart_subset ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
        fun w hw => hvi w hw.2
    refine (hJ i hi).1.crossOnce (a := J i hi ⁻¹' (F k '' d)) ⟨φ, hφ, ?_, ?_, hφv⟩
      (fun w hw => hvi w hw.2) rfl ((hJ i hi).1.injective.preimage_image v)
      (fun z hz => image_subset_range _ _ hz.2)
    · rw [← hx]
      ext w
      exact and_congr_left fun hw => hbv i hi k b' hk w (hvi w hw)
    · rw [← hφb]
      ext p
      exact hbv i hi k b' hk _ (hsub ⟨p, rfl⟩)
  have hV : ∀ (i : ℕ) (hi : i + 1 < g), (⋃ h : i + 1 < g, J i h '' v) = J i hi '' v :=
    fun i hi => iSup_pos hi
  constructor
  · intro i hi
    simpa only [hU i hi] using (hFp ⟨i, hi⟩).isSimpleClosedCurve hc
  · intro i hi
    simpa only [hU i hi] using (hFp ⟨i, hi⟩).isSimpleClosedCurve hd
  · intro i hi
    simpa only [hV i hi] using (hJ i hi).1.isSimpleClosedCurve hv
  · intro i hi
    simp only [hU i hi]
    exact (hFp ⟨i, hi⟩).crossOnce hcd (fun w hw => hci w hw.1)
      ((hFp ⟨i, hi⟩).injective.preimage_image c) ((hFp ⟨i, hi⟩).injective.preimage_image d)
      fun z hz => image_subset_range _ _ hz.1
  · intro i hi
    simp only [hU i (by omega : i < g), hV i hi]
    exact hcross i hi _ _ (Or.inl ⟨rfl, rfl⟩) hvP
  · intro i hi
    simp only [hU (i + 1) hi, hV i hi]
    exact (hcross i hi _ _ (Or.inr ⟨rfl, rfl⟩) hvQ.symm).symm
  · intro i hi j hj hij
    simp only [hU i hi, hU j hj]
    exact hsepS hci hci _ _ (by simpa using hij)
  · intro i hi j hj hij
    simp only [hU i hi, hU j hj]
    exact hsepS hci hdi _ _ (by simpa using hij)
  · intro i hi j hj
    simp only [hU i hi, hV j hj]
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨w, hw, rfl⟩
    rcases hpre hci j hj _ w (hvi w hw) hz with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Set.disjoint_left.1 hcP hw h, Set.disjoint_left.1 hcQ hw h]
  · intro i hi j hj hij
    simp only [hU i hi, hU j hj]
    exact hsepS hdi hdi _ _ (by simpa using hij)
  · intro i hi j hj hij hij'
    simp only [hU i hi, hV j hj]
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨w, hw, rfl⟩
    rcases hpre hdi j hj _ w (hvi w hw) hz with ⟨e, -⟩ | ⟨e, -⟩
    exacts [hij e, hij' e]
  · intro i hi j hj hij
    simp only [hV i hi, hV j hj]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    rcases junction_cases Q P (hvi w hw) with ⟨p, rfl, hp⟩ | ⟨q, rfl, hq, hq'⟩ <;>
      rcases junction_cases Q P (hvi w' hw') with ⟨p', rfl, hp'⟩ | ⟨r, rfl, hr, hr'⟩ <;>
      simp only [(hJ i hi).2.1, (hJ i hi).2.2, (hJ j hj).2.1, (hJ j hj).2.2] at e <;>
      obtain ⟨e₁, e₂⟩ := hsep _ _ _ _ (by assumption) (by assumption) e
    · exact hij (by simpa [Fin.ext_iff] using e₁.symm)
    · obtain ⟨y, hy, -⟩ := ((isGluing_glueL_glueR Q P).eq_iff _ _).1 e₂
      exact hr' y hy
    · obtain ⟨y, hy, -⟩ := ((isGluing_glueL_glueR Q P).eq_iff _ _).1 e₂.symm
      exact hq' y hy
    · exact hij (by simpa [Fin.ext_iff] using e₁.symm)

end Junction

end BordismPresentation.Generation
