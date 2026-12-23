/-
Tests for the two-term complexes of crossings.
-/
import Canon.FoamCategories.Sl2.CrossingComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.CrossingInverses
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FactorComplexes
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.SaddleDots
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.SaddleMultiples
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweValues
import Canon.Lemmas.FoamCategories.Sl2.WebHom
import Mathlib.Tactic

/-!
# Tests for the complexes of crossings

* The terms, their degrees and their shifts, for both crossings.
* The `I`-shaped web on `1, 1` passes through `2, 0` or `0, 2` and is a ladder from `1, 1` to
  itself; there is none on `2, 0`.
* The differentials are the saddles, whose composite is the difference of the dots. The morphisms
  between the two terms are the integral multiples of the differential, each in one way; so it is
  not `0`, and the complexes are not sums of their terms. The sum of the dots, a foam of degree `2`,
  is a cycle.
* The complexes built on the other `I`-shaped web are isomorphic, so the choice of one is harmless.
* The complexes are the values of the Rickard complexes `T_i 1_λ` and `T_i⁻¹ 1_λ` under the
  foamation 2-functor. They are inverse to each other up to homotopy and are not homotopy
  equivalent.
-/

namespace FoamCat.Sl2.CrossingComplexSanity

open CategoryTheory Limits PresentedBicategory FurtherTheory

noncomputable section

variable {m : ℕ} {ℓ : Labels m}

/-- The crossing of `T_i`: the identity web in degree `0`, the `I`-shaped web shifted by `-1` in
degree `1`, nothing else. -/
theorem terms_pos (a : Step m) (ha : a.1 = 1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty ((crossingComplex a hl hr).X 0 ≅
        (FoamZero.web [] 0 rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))) ∧
      Nonempty ((crossingComplex a hl hr).X 1 ≅
        FoamZero.web (iWord a) (-1) (wordAct_iWord a hl hr)) ∧
      ∀ p : ℤ, p ≠ 0 → p ≠ 1 → IsZero ((crossingComplex a hl hr).X p) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_pos ha]
  exact ⟨⟨HomologicalComplex.doubleXIso₀ _ _⟩,
    ⟨HomologicalComplex.doubleXIso₁ _ _ (by norm_num)⟩,
    fun p => HomologicalComplex.isZero_double_X _ _ p⟩

/-- The crossing of `T_i⁻¹`: the `I`-shaped web shifted by `1` in degree `-1`, the identity web
in degree `0`, nothing else. -/
theorem terms_neg (a : Step m) (ha : a.1 = -1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty ((crossingComplex a hl hr).X (-1) ≅
        FoamZero.web (iWord a) 1 (wordAct_iWord a hl hr)) ∧
      Nonempty ((crossingComplex a hl hr).X 0 ≅
        (FoamZero.web [] 0 rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))) ∧
      ∀ p : ℤ, p ≠ -1 → p ≠ 0 → IsZero ((crossingComplex a hl hr).X p) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_neg (by rw [ha]; decide)]
  exact ⟨⟨HomologicalComplex.doubleXIso₀ _ _⟩,
    ⟨HomologicalComplex.doubleXIso₁ _ _ (by norm_num)⟩,
    fun p => HomologicalComplex.isZero_double_X _ _ p⟩

/-- Both crossings have the same `I`-shaped web: a unit moves to the left and back, so between
`1, 1` it passes through `2, 0`. -/
theorem iWord_values :
    iWord ((1, 0) : Step 2) = iWord ((-1, 0) : Step 2) ∧
      (iWord ((1, 0) : Step 2)).length = 2 ∧
      wordAct Rung.act (iWord ((1, 0) : Step 2)).tail (some ![1, 1]) = some ![2, 0] ∧
      wordAct Rung.act (iWord ((1, 0) : Step 2)) (some ![2, 0]) = none := by
  decide

/-- No multiple of the zip foam but `0` is `0`: with the unzip foam it gives the difference of the
dots. -/
theorem smul_zipFoam_ne_zero (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) {n : ℤ}
    (hn : n ≠ 0) : n • zipFoam a hl hr ≠ 0 := by
  intro h
  have hc : foamCell (some ℓ) [] (.create a.down) [] ∈ cellsDeg (some ℓ) [] (iWord a) (0 - -1) :=
    create_mem_cellsDeg (by
      rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]
      norm_num)
  have key := webHom_eq_iff.1 ((webHom_zsmul n hc).symm.trans (h.trans webHom_zero.symm))
  rw [sub_zero] at key
  exact FreeFoam.smul_create_notMem a.down hl hr hn key

/-- No multiple of the unzip foam but `0` is `0`. -/
theorem smul_unzipFoam_ne_zero (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) {n : ℤ}
    (hn : n ≠ 0) : n • unzipFoam a hl hr ≠ 0 := by
  intro h
  have hc : foamCell (some ℓ) [] (.annihilate a.down) [] ∈ cellsDeg (some ℓ) (iWord a) [] (1 - 0) :=
    annihilate_mem_cellsDeg (by
      rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]
      norm_num)
  have key := webHom_eq_iff.1 ((webHom_zsmul n hc).symm.trans (h.trans webHom_zero.symm))
  rw [sub_zero] at key
  exact FreeFoam.smul_annihilate_notMem a.down hl hr hn key

/-- The composite of the zip and the unzip foams at a node is the difference of the dots of the
two uprights, modulo the relations. -/
theorem saddles_compose (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    foamCell (some ℓ) [] (.create a.down) [] * foamCell (some ℓ) [] (.annihilate a.down) [] -
        (foamCell (some ℓ) [] (.dot a.right) [] - foamCell (some ℓ) [] (.dot a.left) []) ∈
      foamIdeal (some ℓ) [] [] :=
  mem_foamIdeal (Or.inr (Or.inl (.saddle a.down ℓ rfl hl hr)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := iWord a) rfl rfl)
      (foamCell_mem_of_eq rfl rfl))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))

/-- If the morphisms from `A` to `B` are the multiples of `φ`, each in one way, those between the
terms of the complex of `φ` are the multiples of the differential. -/
theorem existsUnique_zsmul_double {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    {A B : V} {φ : A ⟶ B} (hφ : ∀ g : A ⟶ B, ∃ n : ℤ, g = n • φ) (h0 : ∀ n : ℤ, n ≠ 0 → n • φ ≠ 0)
    {j j' : ℤ} (h : (ComplexShape.up ℤ).Rel j j') (hne : j ≠ j')
    (f : (HomologicalComplex.double φ h).X j ⟶ (HomologicalComplex.double φ h).X j') :
    ∃! n : ℤ, f = n • (HomologicalComplex.double φ h).d j j' := by
  have key : ∀ n : ℤ, f = n • (HomologicalComplex.double φ h).d j j' ↔
      (HomologicalComplex.doubleXIso₀ φ h).inv ≫ f ≫ (HomologicalComplex.doubleXIso₁ φ h hne).hom =
        n • φ := fun n => by
    rw [HomologicalComplex.double_d φ h hne, ← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp,
      Iso.inv_comp_eq, ← Iso.eq_comp_inv, Category.assoc]
  obtain ⟨n, hn⟩ := hφ ((HomologicalComplex.doubleXIso₀ φ h).inv ≫ f ≫
    (HomologicalComplex.doubleXIso₁ φ h hne).hom)
  refine ⟨n, (key n).2 hn, fun k hk => ?_⟩
  by_contra hkn
  exact h0 (k - n) (sub_ne_zero.2 hkn) (by rw [sub_smul, ← (key k).1 hk, ← hn, sub_self])

/-- The morphisms between the two terms of the crossing of `T_i` are the integral multiples of the
differential, each in one way. -/
theorem existsUnique_zsmul_d_pos {i : Fin (m - 1)} (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1)
    (f : (crossingComplex ((1, i) : Step m) hl hr).X 0 ⟶
      (crossingComplex ((1, i) : Step m) hl hr).X 1) :
    ∃! n : ℤ, f = n • (crossingComplex ((1, i) : Step m) hl hr).d 0 1 := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨ν, hν, -⟩ := SkewHowe.exists_middle i hl hr
  revert f
  rw [crossingComplex_one hl hr]
  refine existsUnique_zsmul_double (fun g => ?_) (fun n => smul_zipFoam_ne_zero _ hl hr) _
    (by norm_num)
  refine Sl2Foam.exists_smul_create hν ?_ (SkewHowe.create_mem i hl hr) g
  rw [unitShift, Step.target_reverse, Step.source_reverse, show ℓ (downStep i).source = 1 from hl,
    show ℓ (downStep i).target = 1 from hr]
  norm_num

/-- The morphisms between the two terms of the crossing of `T_i⁻¹` are the integral multiples of the
differential, each in one way. -/
theorem existsUnique_zsmul_d_neg {i : Fin (m - 1)} (hl : ℓ (Step.left ((-1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((-1, i) : Step m)) = 1)
    (f : (crossingComplex ((-1, i) : Step m) hl hr).X (-1) ⟶
      (crossingComplex ((-1, i) : Step m) hl hr).X 0) :
    ∃! n : ℤ, f = n • (crossingComplex ((-1, i) : Step m) hl hr).d (-1) 0 := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨ν, hν, hs, ht, -⟩ := SkewHowe.exists_middle i hl hr
  revert f
  rw [crossingComplex_neg_one hl hr]
  refine existsUnique_zsmul_double (fun g => ?_) (fun n => smul_unzipFoam_ne_zero _ hl hr) _
    (by norm_num)
  refine Sl2Foam.exists_smul_annihilate hν ?_ (SkewHowe.annihilate_mem' i hl hr) g
  rw [Step.source_reverse] at hs
  rw [Step.target_reverse] at ht
  rw [unitShift, hs, ht]
  norm_num

/-- The differential of the crossing of `T_i` is not `0`. -/
theorem d_pos_ne_zero {i : Fin (m - 1)} (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    (crossingComplex ((1, i) : Step m) hl hr).d 0 1 ≠ 0 := fun h =>
  one_ne_zero ((existsUnique_zsmul_d_pos hl hr 0).unique (by simp [h]) (zero_smul ℤ _).symm)

/-- The differential of the crossing of `T_i⁻¹` is not `0`. -/
theorem d_neg_ne_zero {i : Fin (m - 1)} (hl : ℓ (Step.left ((-1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((-1, i) : Step m)) = 1) :
    (crossingComplex ((-1, i) : Step m) hl hr).d (-1) 0 ≠ 0 := fun h =>
  one_ne_zero ((existsUnique_zsmul_d_neg hl hr 0).unique (by simp [h]) (zero_smul ℤ _).symm)

/-- The sum of the dots of the two uprights, between shifts of the identity web. -/
def dotSum (a : Step m) (t t' : ℤ) (h : t - t' = 2) :
    (FoamZero.web [] t rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web [] t' rfl :=
  webHom (cellsDeg_of_eq ⟨add_mem (foamCell_mem_cells [] (.dot a.down.source) [])
    (foamCell_mem_cells [] (.dot a.down.target) []), add_mem dot_mem dot_mem⟩ h.symm)

/-- The sum of the dots of two uprights labelled `1` is not `0`. -/
theorem dotSum_ne_zero (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) {t t' : ℤ}
    (h : t - t' = 2) : dotSum (ℓ := ℓ) a t t' h ≠ 0 := fun h0 => by
  have key := webHom_eq_iff.1 (h0.trans webHom_zero.symm)
  rw [sub_zero, ← one_smul ℤ (foamCell _ _ (.dot a.down.source) _),
    ← one_smul ℤ (foamCell _ _ (.dot a.down.target) _)] at key
  exact FreeFoam.smul_dots_notMem (by simp [Step.left, Step.right]) hl hr one_ne_zero 1 key

/-- The zip foam makes the sum of the dots `0`. -/
theorem dotSum_comp_zipFoam (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    dotSum a 2 0 (by norm_num) ≫ zipFoam a hl hr = 0 := by
  refine (webHom_comp (hd := create_mem_cellsDeg (a := a.down) (d := 0 - -1) (by
    rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]
    norm_num))).trans ((webHom_eq_iff.2 ?_).trans webHom_zero)
  rw [sub_zero]
  exact foamIdeal_le_zeroIdeal (FreeFoam.dots_mul_create_mem a.down hl hr)

/-- The sum of the dots makes the unzip foam `0`. -/
theorem unzipFoam_comp_dotSum (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    unzipFoam a hl hr ≫ dotSum a 0 (-2) (by norm_num) = 0 := by
  refine (webHom_comp (hc := annihilate_mem_cellsDeg (a := a.down) (d := 1 - 0) (by
    rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]
    norm_num))).trans ((webHom_eq_iff.2 ?_).trans webHom_zero)
  rw [sub_zero]
  exact foamIdeal_le_zeroIdeal (FreeFoam.annihilate_mul_dots_mem a.down hl hr)

/-- **A cycle of the crossing of `T_i`**: a foam of degree `2` on the identity web, the sum of the
dots, is not `0`, but the differential makes it `0`. -/
theorem exists_cycle_pos (a : Step m) (ha : a.1 = 1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    ∃ g : (FoamZero.web [] 2 rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
        (crossingComplex a hl hr).X 0, g ≠ 0 ∧ g ≫ (crossingComplex a hl hr).d 0 1 = 0 := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_pos ha]
  refine ⟨dotSum a 2 0 (by norm_num) ≫ (HomologicalComplex.doubleXIso₀ _ _).inv, fun h =>
    dotSum_ne_zero a hl hr (by norm_num) ((cancel_mono _).1 (h.trans zero_comp.symm)), ?_⟩
  rw [HomologicalComplex.double_d _ _ (by norm_num), Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, dotSum_comp_zipFoam, zero_comp]

/-- **A cocycle of the crossing of `T_i⁻¹`**: the sum of the dots makes the differential `0`. -/
theorem exists_cocycle_neg (a : Step m) (ha : a.1 = -1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    ∃ g : (crossingComplex a hl hr).X 0 ⟶
        (FoamZero.web [] (-2) rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)),
      g ≠ 0 ∧ (crossingComplex a hl hr).d (-1) 0 ≫ g = 0 := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_neg (by rw [ha]; decide)]
  refine ⟨(HomologicalComplex.doubleXIso₁ _ _ (by norm_num)).hom ≫ dotSum a 0 (-2) (by norm_num),
    fun h => dotSum_ne_zero a hl hr (by norm_num) ((cancel_epi _).1 (h.trans comp_zero.symm)), ?_⟩
  rw [HomologicalComplex.double_d _ _ (by norm_num), Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, unzipFoam_comp_dotSum, comp_zero]

/-- The other `I`-shaped web: a unit moves to the right and back. -/
abbrev otherWord (a : Step m) : List (Rung m) := [.single a.down.reverse, .single a.down]

/-- The other `I`-shaped web joins the uprights labelled `1` to themselves. -/
theorem wordAct_otherWord (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    wordAct Rung.act (otherWord a) (some ℓ) = some ℓ := by
  have h := wordAct_digon_one (b := a.down.reverse) (ℓ := ℓ)
    (by rw [a.down.source_reverse]; exact hr) (by rw [a.down.target_reverse]; exact hl)
  rwa [Step.reverse_reverse] at h

/-- The creation of the other `I`-shaped web has degree `1`. -/
theorem other_create_mem (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    foamCell (some ℓ) [] (.create a.down.reverse) [] ∈
      cellsDeg (some ℓ) [] (otherWord a) (0 - (-1)) := by
  have h := create_mem_cellsDeg (a := a.down.reverse) (ℓ := ℓ) (d := 0 - (-1)) (by
    rw [a.down.source_reverse, a.down.target_reverse, show ℓ a.down.source = 1 from hl,
      show ℓ a.down.target = 1 from hr]
    norm_num)
  simpa only [Step.reverse_reverse] using h

/-- The annihilation of the other `I`-shaped web has degree `1`. -/
theorem other_annihilate_mem (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    foamCell (some ℓ) [] (.annihilate a.down.reverse) [] ∈
      cellsDeg (some ℓ) (otherWord a) [] (1 - 0) := by
  have h := annihilate_mem_cellsDeg (a := a.down.reverse) (ℓ := ℓ) (d := 1 - 0) (by
    rw [a.down.source_reverse, a.down.target_reverse, show ℓ a.down.source = 1 from hl,
      show ℓ a.down.target = 1 from hr]
    norm_num)
  simpa only [Step.reverse_reverse] using h

/-- A sideways move between the two `I`-shaped webs has degree `0`. -/
theorem sideways_mem_deg (b : Step m) (t : ℤ) :
    sideways (some ℓ) b ∈
      cellsDeg (some ℓ) [.single b, .single b.reverse] [.single b.reverse, .single b] (t - t) :=
  cellsDeg_of_eq ⟨sideways_mem_cells b, sideways_mem b⟩ (sub_self t).symm

/-- The morphism of the empty diagram is the identity of the web. -/
theorem webHom_one_eq_id {u : List (Rung m)} (t : ℤ) (h : wordAct Rung.act u (some ℓ) = some ℓ) :
    (webHom (cellsDeg_of_eq (one_mem_cellsDeg (some ℓ) u) (sub_self t).symm) :
      FoamZero.web u t h ⟶ FoamZero.web u t h) = 𝟙 _ :=
  funext fun i => funext fun j => Subtype.ext (oneSum_id_apply _ i j).symm

/-- The two `I`-shaped webs are isomorphic in every shift, by the negatives of the two sideways
moves. -/
theorem exists_otherWeb_iso (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) (t : ℤ) :
    ∃ φ : FoamZero.web (iWord a) t (wordAct_iWord a hl hr) ≅
        FoamZero.web (otherWord a) t (wordAct_otherWord a hl hr),
      φ.hom = webHom (neg_mem (sideways_mem_deg a.down t)) := by
  have hb := sideways_mem_deg (ℓ := ℓ) a.down.reverse t
  rw [Step.reverse_reverse] at hb
  refine ⟨⟨webHom (neg_mem (sideways_mem_deg a.down t)), webHom (neg_mem hb), ?_, ?_⟩, rfl⟩
  · refine webHom_comp.trans (Eq.trans ?_ (webHom_one_eq_id t _))
    exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal (mem_foamIdeal
      (Or.inr (Or.inl (by rw [neg_mul_neg]; exact .square a.down ℓ rfl hl hr)))
      (sub_mem (mul_mem_cells (neg_mem (sideways_mem_cells a.down)) (neg_mem hb.1))
        (one_mem_cells _ _))))
  · refine webHom_comp.trans (Eq.trans ?_ (webHom_one_eq_id t _))
    refine webHom_eq_iff.2 (foamIdeal_le_zeroIdeal (mem_foamIdeal ?_
      (sub_mem (mul_mem_cells (neg_mem hb.1) (neg_mem (sideways_mem_cells a.down)))
        (one_mem_cells _ _))))
    rw [neg_mul_neg]
    have h := LocalRelation.square (x := some ℓ) a.down.reverse ℓ rfl
      (by rw [a.down.source_reverse]; exact hr) (by rw [a.down.target_reverse]; exact hl)
    rw [Step.reverse_reverse] at h
    exact Or.inr (Or.inl h)

/-- For the crossing of `T_i` the choice of the `I`-shaped web is harmless: the complex of the
other web and its zip foam is isomorphic. -/
theorem other_web_pos (a : Step m) (ha : a.1 = 1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    Nonempty (crossingComplex a hl hr ≅ HomologicalComplex.double
      (webHom (hu := (rfl : wordAct Rung.act [] (some ℓ) = some ℓ))
        (hv := wordAct_otherWord a hl hr) (other_create_mem a hl hr))
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_pos ha]
  obtain ⟨φ, hφ⟩ := exists_otherWeb_iso a hl hr (-1)
  refine nonempty_iso_double_of_isZero _ _ _ (HomologicalComplex.doubleXIso₀ _ _)
    (HomologicalComplex.doubleXIso₁ _ _ (by norm_num) ≪≫ φ) ?_
    fun k h h' => HomologicalComplex.isZero_double_X _ _ k h h'
  have key : zipFoam a hl hr ≫ φ.hom = webHom (other_create_mem a hl hr) := by
    rw [hφ, show zipFoam a hl hr = webHom (create_mem_cellsDeg (a := a.down) (d := 0 - (-1))
      (by rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]; norm_num))
      from rfl]
    refine webHom_comp.trans ?_
    refine webHom_eq_iff.2 (foamIdeal_le_zeroIdeal ?_)
    rw [mul_neg, ← neg_add']
    exact neg_mem (FoamRelations.create_sideways _ rfl hl hr)
  rw [HomologicalComplex.double_d _ _ (by norm_num)]
  refine (Iso.inv_hom_id_assoc _ _).trans ?_
  exact (congrArg (fun f => f ≫ _) ((Iso.eq_comp_inv φ).2 key)).trans (Category.assoc _ _ _)

/-- For the crossing of `T_i⁻¹` the choice of the `I`-shaped web is harmless too. -/
theorem other_web_neg (a : Step m) (ha : a.1 = -1) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    Nonempty (crossingComplex a hl hr ≅ HomologicalComplex.double
      (webHom (hv := (rfl : wordAct Rung.act [] (some ℓ) = some ℓ))
        (hu := wordAct_otherWord a hl hr) (other_annihilate_mem a hl hr))
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex, if_neg (by rw [ha]; decide)]
  obtain ⟨φ, hφ⟩ := exists_otherWeb_iso a hl hr 1
  refine nonempty_iso_double_of_isZero _ _ _ (HomologicalComplex.doubleXIso₀ _ _ ≪≫ φ)
    (HomologicalComplex.doubleXIso₁ _ _ (by norm_num)) ?_
    fun k h h' => HomologicalComplex.isZero_double_X _ _ k h h'
  have key : φ.hom ≫ webHom (other_annihilate_mem a hl hr) = unzipFoam a hl hr := by
    rw [hφ, show unzipFoam a hl hr = webHom (annihilate_mem_cellsDeg (a := a.down) (d := 1 - 0)
      (by rw [show ℓ a.down.source = 1 from hl, show ℓ a.down.target = 1 from hr]; norm_num))
      from rfl]
    refine webHom_comp.trans ?_
    refine webHom_eq_iff.2 (foamIdeal_le_zeroIdeal ?_)
    rw [neg_mul, ← neg_add']
    exact neg_mem (FoamRelations.sideways_annihilate _ rfl hl hr)
  rw [HomologicalComplex.double_d _ _ (by norm_num)]
  erw [← key]
  simp

/-- **The complexes are the values of the Rickard complexes**: the foamation 2-functor, with the
parameter set to `0`, sends `T_i 1_λ` and `T_i⁻¹ 1_λ` to them if the two labels are `1`. -/
theorem iso_rickard (a : Step m) (h : (Letter.crossing a).act (some ℓ) = some ℓ)
    (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty ((Letter.crossing a).complex h ≅ crossingComplex a hl hr) :=
  nonempty_crossing_iso a h hl hr

/-- The complex of a crossing as a bounded complex. -/
abbrev bounded (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some ℓ)) :=
  ⟨crossingComplex a hl hr, SkewHowe.isBounded_crossingComplex a hl hr⟩

/-- **The two crossings are inverse to each other** up to homotopy, in either order. -/
theorem hcomp_reverse (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty (HomotopyEquiv (hcompComplex (bounded a hl hr) (bounded a.reverse hl hr)).1
      (identityComplex (FoamZero.obj m (some ℓ))).1) := by
  obtain ⟨e, i⟩ := a
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact SkewHowe.nonempty_crossingComplex_inverse i hl hr
  · exact SkewHowe.nonempty_crossingComplex_inverse_neg hl hr

/-- The complex of `φ : A ⟶ B` in degrees `0`, `1` and that of `ψ : C ⟶ A` in degrees `-1`, `0` are
not homotopy equivalent if `φ` sends no endomorphism of `A` but `0` to `0` and there is no morphism
from `A` to `C` but `0`. -/
theorem isEmpty_homotopyEquiv_double {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    {A B C : V} {φ : A ⟶ B} {ψ : C ⟶ A} (hφ : ∀ g : A ⟶ A, g ≫ φ = 0 → g = 0)
    (hC : ∀ g : A ⟶ C, g = 0) (hA : 𝟙 A ≠ 0) (h₁ : (ComplexShape.up ℤ).Rel 0 1)
    (h₀ : (ComplexShape.up ℤ).Rel (-1) 0) :
    IsEmpty (HomotopyEquiv (HomologicalComplex.double φ h₁) (HomologicalComplex.double ψ h₀)) := by
  refine ⟨fun e => hA ?_⟩
  set K := HomologicalComplex.double φ h₁ with hK
  set L := HomologicalComplex.double ψ h₀ with hL
  set k : K.X 0 ≅ A := HomologicalComplex.doubleXIso₀ φ h₁
  set l : L.X 0 ≅ A := HomologicalComplex.doubleXIso₁ ψ h₀ (by norm_num)
  set c : L.X (-1) ≅ C := HomologicalComplex.doubleXIso₀ ψ h₀
  have hz : IsZero (L.X 1) := HomologicalComplex.isZero_double_X ψ h₀ 1 (by norm_num) (by norm_num)
  have hinv : e.inv.f 0 = 0 := by
    have h := e.inv.comm 0 1
    rw [hz.eq_of_tgt (L.d 0 1) 0, zero_comp, HomologicalComplex.double_d φ h₁ (by norm_num)] at h
    have hg := hφ (l.inv ≫ e.inv.f 0 ≫ k.hom) (by
      rw [← cancel_mono (HomologicalComplex.doubleXIso₁ φ h₁ (by norm_num)).inv]
      simp only [Category.assoc]
      rw [h]
      simp)
    simpa using congrArg (fun g => l.hom ≫ g ≫ k.inv) hg
  have hh := e.homotopyInvHomId.comm 0
  rw [HomologicalComplex.comp_f, hinv, zero_comp, dNext_eq _ h₁, hz.eq_of_tgt (L.d 0 1) 0,
    zero_comp, zero_add, prevD_eq _ h₀] at hh
  have hs : e.homotopyInvHomId.hom 0 (-1) = 0 := by
    have := hC (l.inv ≫ e.homotopyInvHomId.hom 0 (-1) ≫ c.hom)
    simpa using congrArg (fun g => l.hom ≫ g ≫ c.inv) this
  rw [hs, zero_comp, zero_add, HomologicalComplex.id_f] at hh
  rw [← l.inv_hom_id, ← Category.id_comp l.hom, ← hh]
  simp

/-- An endomorphism of the identity web that the zip foam makes zero is zero. -/
theorem eq_zero_of_comp_zipFoam (a : Step m) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1)
    (g : (FoamZero.web [] 0 rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web [] 0 rfl) (hg : g ≫ zipFoam a hl hr = 0) : g = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, g = n • 𝟙 _ := by
    obtain ⟨c, hc, rfl⟩ := exists_webHom g
    obtain ⟨n, hn⟩ := (rigid_nil (some ℓ)).1 c hc
    exact ⟨n, (webHom_eq_iff.2 (foamIdeal_le_zeroIdeal hn)).trans
      ((webHom_zsmul n _).symm.trans (congrArg (n • ·) (webHom_one_eq_id 0 _)))⟩
  by_contra h
  refine smul_zipFoam_ne_zero a hl hr (n := n) (fun h0 => h (by rw [h0, zero_smul])) ?_
  rwa [Preadditive.zsmul_comp, Category.id_comp] at hg

/-- There is no foam from the identity web to the `I`-shaped web shifted by `1`. -/
theorem eq_zero_of_web_shift {i : Fin (m - 1)} (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1)
    (h : wordAct Rung.act (iWord ((-1, i) : Step m)) (some ℓ) = some ℓ)
    (g : FoamZero.web [] 0 rfl ⟶ FoamZero.web (iWord ((-1, i) : Step m)) 1 h) : g = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_webHom g
  obtain ⟨ν, hν, -⟩ := SkewHowe.exists_middle i hl hr
  have h := (rigid_single hν).2 (-2) (by norm_num)
  have hc' := (vanishes_cons_iff (u := []) rfl).1 h (cellsDeg_of_eq hc (by
    rw [unitShift, Step.target_reverse, Step.source_reverse, show ℓ (downStep i).source = 1 from hl,
      show ℓ (downStep i).target = 1 from hr]
    norm_num))
  refine (webHom_eq_iff.2 (foamIdeal_le_zeroIdeal ?_)).trans webHom_zero
  rw [sub_zero]
  exact hc'

/-- **The two crossings differ**: their complexes are not homotopy equivalent. -/
theorem isEmpty_homotopyEquiv {i : Fin (m - 1)} (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1) :
    IsEmpty (HomotopyEquiv (crossingComplex ((1, i) : Step m) hl hr)
      (crossingComplex ((-1, i) : Step m) hl hr)) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  rw [crossingComplex_one hl hr, crossingComplex_neg_one hl hr]
  refine isEmpty_homotopyEquiv_double (eq_zero_of_comp_zipFoam _ hl hr)
    (eq_zero_of_web_shift hl hr _) (fun h => ?_) _ _
  refine smul_zipFoam_ne_zero _ hl hr one_ne_zero ?_
  rw [one_smul]
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)

end

end FoamCat.Sl2.CrossingComplexSanity
