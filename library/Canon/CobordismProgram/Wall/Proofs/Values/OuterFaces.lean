import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairConfiguration
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Mathlib.Order.UpperLower.Principal

/-!
# The faces of an outer cell

Three intervals in the first direction and `c + 1` in the second.  The cut at `2` is valid on the
levels from `1` on and the cut at `1` on the levels `0` and `1`: for `c = 1` this is the region of
a pair.  Faces over the long intervals are graded by their sets of upper levels.  A set of upper
levels with least element `j` is generated, once its faces below and those at the level `j` are
given, by the Segal condition in the second direction.

## Main definitions

* `CobordismProgram.Walls.outerRegion c`, `outerFaces c A`: the faces of the cell, and those whose
  long intervals have upper levels in `A`.
* `CobordismProgram.Walls.partFaceMap`: parts mapped along maps of faces.

## Main results

* `CobordismProgram.Walls.isPushout_partFaceMap`: faces attached along a map of faces.
* `CobordismProgram.Walls.isLocal_part_attach_of_short`: a face attached along a convex part.
* `CobordismProgram.Walls.isLocal_outerFaces_insert`: the Segal step.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismProgram.Walls

section Parts

variable {N r p : ℕ} {k q : Fin N → SimplexCategory}

/-- A part mapped along a map of faces into a part containing its image. -/
def partFaceMap (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) (l : Fin p ↪ Fin r)
    {s' : LowerSet (Local.Face p q)} {s : LowerSet (Local.Face r k)}
    (h : s' ≤ Local.pullFaces v l s) : (Local.part s').toDiagram ⟶ (Local.part s).toDiagram :=
  Local.Sub.lift ((Local.part s').ι ≫ Local.faceMap v l) (Local.part s) fun {d _} z ↦
    (congrArg (· ∈ s) (Local.face_faceHom_comp (d := d) v l z.1)).mpr (h z.2)

/-- **Faces attached along a map of faces.** A part covered by a smaller one and the image of a
part along a map of faces is the pushout along what lies over the smaller one. -/
theorem isPushout_partFaceMap (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1))
    (l : Fin p ↪ Fin r) {s t : LowerSet (Local.Face r k)} {s' t' : LowerSet (Local.Face p q)}
    (hle : s ≤ t) (hle' : s' ≤ t') (hs : s' ≤ Local.pullFaces v l s)
    (ht : t' ≤ Local.pullFaces v l t)
    (hpre : ∀ G ∈ t', Local.embFace v l G ∈ s → G ∈ s')
    (hcover : ∀ H ∈ t, H ∉ s → ∃ G ∈ t', Local.embFace v l G = H) :
    IsPushout (partFaceMap v l hs) (Local.Sub.homOfLE (Local.part_mono hle'))
      (Local.Sub.homOfLE (Local.part_mono hle)) (partFaceMap v l ht) := by
  let φ := (Local.part t').ι ≫ Local.faceMap v l
  have hmem : ∀ {d : Local.Index N} {n : SimplexCategoryᵒᵖ}
      (z : ((Local.part t').toDiagram.obj d).obj n),
      (Local.part t).Mem ((φ.app d).app n z) := fun {d _} z ↦
    (congrArg (· ∈ t) (Local.face_faceHom_comp (d := d) v l z.1)).mpr (ht z.2)
  have sq := Local.Sub.isPushout_attach φ (Local.part_mono hle) hmem (fun {d n} z hz ↦ ?_)
    (fun {d _} y y' _ _ e ↦ Subtype.ext (Local.faceHom_comp_injective (d := d) v l e))
  · let κ : (Local.part s').toDiagram ⟶ (Local.Sub.preimage φ (Local.part s)).toDiagram :=
      Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono hle')) _ fun {d _} z ↦
        (congrArg (· ∈ s) (Local.face_faceHom_comp (d := d) v l z.1)).mpr (hs z.2)
    have : IsIso κ := Local.Sub.isIso_lift _ _ _
      (fun {d n} z z' e ↦ Subtype.ext (congrArg Subtype.val e :)) fun {d n} z hz ↦
        ⟨⟨z.1, hpre _ z.2 ((congrArg (· ∈ s)
          (Local.face_faceHom_comp (d := d) v l z.1)).mp hz)⟩, rfl⟩
    exact sq.of_iso (asIso κ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by simp) (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  · by_cases h : Local.face (d := d) z ∈ s
    · exact Or.inl h
    · obtain ⟨G, hG, e⟩ := hcover _ hz h
      obtain ⟨g, hg⟩ := Local.exists_faceHom_comp (d := d) v l (f := z)
        (e ▸ Local.embFace_mono v l (Local.le_topFace G))
      refine Or.inr ⟨⟨g, ?_⟩, hg⟩
      have hG' : G = Local.face (d := d) g := Local.embFace_injective v l (e.trans
        ((congrArg (Local.face (d := d)) hg.symm).trans (Local.face_faceHom_comp (d := d) v l g)))
      exact show Local.face (d := d) g ∈ t' from hG' ▸ hG

/-- **A face attached along a convex part containing its short faces.** -/
theorem isLocal_part_attach_of_short {s t : LowerSet (Local.Face r k)} (hle : s ≤ t)
    (H : Local.Face r k) (hH : ∀ i, (H.1 i).Nonempty) (hHt : H ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ H)
    (hconv : ∀ G ∈ s, ∀ G' ≤ H, G'.2 ⊆ G.2 →
      (∀ i, ∀ x ∈ G'.1 i, ∃ a ∈ G.1 i, ∃ b ∈ G.1 i, a ≤ x ∧ x ≤ b) → G' ∈ s)
    (hshort : ∀ G ≤ H, G.2.card ≤ 1 →
      (∀ i, ∀ a ∈ G.1 i, ∀ b ∈ G.1 i, ∀ x ∈ H.1 i, a < x → b ≤ x) → G ∈ s) :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono hle)) := by
  have htop := Local.embFace_faceVertices H hH
  have hbelow : ∀ G, Local.embFace (Local.faceVertices H hH) (Local.faceLabels H) G ≤ H :=
    fun G ↦ (Local.embFace_mono _ _ (Local.le_topFace G)).trans htop.le
  refine Local.isLocal_part_attach (Local.faceVertices H hH) (Local.faceLabels H) hle
    (htop.symm ▸ hHt) (fun G hG ↦ (hcover G hG).imp id fun h ↦ h.trans htop.ge)
    (Local.isLocal_part_of_short (fun G hG a b ha hb ↦ ?_) fun G hG ↦ ?_)
  · refine hconv _ hG _ (hbelow _) (Finset.map_subset_map.2 subset_rfl) fun i x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨_, Finset.mem_map_of_mem _ (ha i), _, Finset.mem_map_of_mem _ (hb i),
      (Local.faceVertices H hH i).monotone (Finset.mem_Icc.1 hy).1,
      (Local.faceVertices H hH i).monotone (Finset.mem_Icc.1 hy).2⟩
  · refine hshort _ (hbelow _) ((Finset.card_map _).trans_le hG.1) fun i a ha b hb x hx hax ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 (htop.symm ▸ hx : x ∈
      (Local.embFace (Local.faceVertices H hH) (Local.faceLabels H) (Local.topFace _ _)).1 i)
    have h := hG.2 i y hy z hz
    have hyw : y < w := (Local.faceVertices H hH i).lt_iff_lt.1 hax
    exact (Local.faceVertices H hH i).monotone (Fin.le_def.2 (h.trans (Fin.lt_def.1 hyw)))

end Parts

variable {c : ℕ}

/-- The index of an outer cell. -/
abbrev outerIndex (c : ℕ) : Fin 2 → SimplexCategory := ![⦋3⦌, ⦋c + 1⦌]

/-- The levels from `1` on, counted from `1`. -/
def upperLevels (s : Finset (Fin (c + 2))) : Finset (Fin (c + 1)) :=
  Finset.univ.filter fun i ↦ i.succ ∈ s

/-- Membership among the upper levels. -/
@[simp]
theorem mem_upperLevels {s : Finset (Fin (c + 2))} {i : Fin (c + 1)} :
    i ∈ upperLevels s ↔ i.succ ∈ s := by
  simp [upperLevels]

/-- More levels have more upper levels. -/
theorem upperLevels_mono {s t : Finset (Fin (c + 2))} (h : s ⊆ t) :
    upperLevels s ⊆ upperLevels t :=
  fun _ hi ↦ mem_upperLevels.2 (h (mem_upperLevels.1 hi))

/-- A face over a long interval: labelled, with the first cut and a later one than the middle. -/
def IsLong (G : Local.Face 1 (outerIndex c)) : Prop :=
  0 ∈ G.2 ∧ (0 : Fin 4) ∈ G.1 0 ∧ ((2 : Fin 4) ∈ G.1 0 ∨ (3 : Fin 4) ∈ G.1 0)

/-- Faces above a long one are long. -/
theorem IsLong.mono {G G' : Local.Face 1 (outerIndex c)} (h : IsLong G) (hle : G ≤ G') :
    IsLong G' :=
  ⟨hle.2 h.1, hle.1 0 h.2.1, h.2.2.imp (fun h ↦ hle.1 0 h) fun h ↦ hle.1 0 h⟩

/-- The faces of the cell: the cut at `2` is valid on the levels from `1` on, the cut at `1` on
the first two. -/
def outerRegion (c : ℕ) : LowerSet (Local.Face 1 (outerIndex c)) where
  carrier := {G | 0 ∈ G.2 →
    ((2 : Fin 4) ∈ G.1 0 → (0 : Fin (c + 2)) ∈ G.1 1 →
      ∀ x ∈ (G.1 1 : Finset (Fin (c + 2))), x = 0) ∧
    ((1 : Fin 4) ∈ G.1 0 → ∀ x ∈ (G.1 1 : Finset (Fin (c + 2))), 2 ≤ x.val →
      ∀ y ∈ (G.1 1 : Finset (Fin (c + 2))), y = x)}
  lower' _ _ hle h hl :=
    ⟨fun h2 h0 x hx ↦ (h (hle.2 hl)).1 (hle.1 0 h2) (hle.1 1 h0) x (hle.1 1 hx),
      fun h1 x hx hx2 y hy ↦ (h (hle.2 hl)).2 (hle.1 0 h1) x (hle.1 1 hx) hx2 y (hle.1 1 hy)⟩

/-- The faces of the cell whose long ones have upper levels in `A`. -/
def outerFaces (c : ℕ) (A : LowerSet (Finset (Fin (c + 1)))) :
    LowerSet (Local.Face 1 (outerIndex c)) where
  carrier := {G | G ∈ outerRegion c ∧ (IsLong G → upperLevels (G.1 1) ∈ A)}
  lower' _ _ hle h :=
    ⟨(outerRegion c).lower hle h.1, fun hl ↦
      A.lower (upperLevels_mono (hle.1 1)) (h.2 (hl.mono hle))⟩

/-- Membership among the faces of a grade. -/
theorem mem_outerFaces {A : LowerSet (Finset (Fin (c + 1)))} {G : Local.Face 1 (outerIndex c)} :
    G ∈ outerFaces c A ↔ G ∈ outerRegion c ∧ (IsLong G → upperLevels (G.1 1) ∈ A) :=
  Iff.rfl

/-- Larger grades have more faces. -/
theorem outerFaces_mono {A B : LowerSet (Finset (Fin (c + 1)))} (h : A ≤ B) :
    outerFaces c A ≤ outerFaces c B :=
  fun _ hG ↦ ⟨hG.1, fun hl ↦ h (hG.2 hl)⟩

/-- All faces of the cell. -/
theorem outerFaces_Iic_univ : outerFaces c (LowerSet.Iic Finset.univ) = outerRegion c :=
  SetLike.ext fun _ ↦ ⟨And.left, fun h ↦ ⟨h, fun _ ↦ Finset.subset_univ _⟩⟩

/-- The graded faces, as subdiagrams. -/
def outerSub (c : ℕ) :
    LowerSet (Finset (Fin (c + 1))) →o Local.Sub (Local.corep (Local.Index.mk 1 (outerIndex c))) :=
  ⟨fun A ↦ Local.part (outerFaces c A), fun _ _ h ↦ Local.part_mono (outerFaces_mono h)⟩

/-- The grades keep intersections. -/
theorem outerSub_inf (A B : LowerSet (Finset (Fin (c + 1)))) :
    Local.Sub.inter (outerSub c A) (outerSub c B) ≤ outerSub c (A ⊓ B) :=
  fun _ _ _ h ↦ ⟨h.1.1, fun hl ↦ ⟨h.1.2 hl, h.2.2 hl⟩⟩

/-- The grades keep unions. -/
theorem outerSub_sup (A B : LowerSet (Finset (Fin (c + 1)))) :
    outerSub c (A ⊔ B) ≤ Local.Sub.union (outerSub c A) (outerSub c B) := by
  intro d n z hz
  by_cases hl : IsLong (Local.face (d := d) z)
  · exact (hz.2 hl).imp (fun h ↦ ⟨hz.1, fun _ ↦ h⟩) fun h ↦ ⟨hz.1, fun _ ↦ h⟩
  · exact Or.inl ⟨hz.1, fun h ↦ absurd h hl⟩

/-! ### The Segal step -/

section Step

variable {T : Finset (Fin (c + 1))} {j : Fin (c + 1)}

/-- A face with two levels, one from `2` on, does not see the cut at `1`. -/
theorem one_notMem_of_two_levels {G : Local.Face 1 (outerIndex c)} (hG : G ∈ outerRegion c)
    (hl : 0 ∈ G.2) {x y : Fin (c + 2)} (hx : x ∈ G.1 1) (hy : y ∈ G.1 1) (hne : x ≠ y)
    (hx2 : 2 ≤ x.val) : (1 : Fin 4) ∉ G.1 0 := fun h1 ↦
  hne ((hG hl).2 h1 x hx hx2 y hy).symm

/-- A face with the bottom and another level does not see the cut at `2`. -/
theorem two_notMem_of_bottom {G : Local.Face 1 (outerIndex c)} (hG : G ∈ outerRegion c)
    (hl : 0 ∈ G.2) (h0 : (0 : Fin (c + 2)) ∈ G.1 1) {x : Fin (c + 2)} (hx : x ∈ G.1 1)
    (hne : x ≠ 0) : (2 : Fin 4) ∉ G.1 0 := fun h2 ↦ hne ((hG hl).1 h2 h0 x hx)

/-- The face with given cuts and levels. -/
def outerFace (a : Finset (Fin 4)) (b : Finset (Fin (c + 2))) : Local.Face 1 (outerIndex c) :=
  (fun i ↦ match i with
    | 0 => a
    | 1 => b, Finset.univ)

/-- Being below the face with given cuts and levels. -/
theorem le_outerFace {G : Local.Face 1 (outerIndex c)} {a : Finset (Fin 4)}
    {b : Finset (Fin (c + 2))} (h0 : (G.1 0 : Finset (Fin 4)) ⊆ a)
    (h1 : (G.1 1 : Finset (Fin (c + 2))) ⊆ b) : G ≤ outerFace a b :=
  Prod.le_def.2 ⟨fun i ↦ match i with
    | 0 => h0
    | 1 => h1, Finset.subset_univ _⟩

/-- The levels over a set of upper levels. -/
abbrev levelsOver (T : Finset (Fin (c + 1))) : Finset (Fin (c + 2)) :=
  T.map (Fin.succEmb (c + 1))

/-- A level over a set of upper levels. -/
theorem succ_mem_levelsOver {i : Fin (c + 1)} : i.succ ∈ levelsOver T ↔ i ∈ T :=
  Finset.mem_map' _

/-- The bottom is over no upper level. -/
theorem zero_notMem_levelsOver : (0 : Fin (c + 2)) ∉ levelsOver T := fun h ↦ by
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
  exact Fin.succ_ne_zero i hi

/-- An upper level of a face below one with given levels. -/
theorem mem_of_upper_le {G : Local.Face 1 (outerIndex c)} {a : Finset (Fin 4)}
    (hG : G ≤ outerFace a (insert 0 (levelsOver T))) {i : Fin (c + 1)}
    (hi : i ∈ upperLevels (G.1 1)) : i ∈ T :=
  succ_mem_levelsOver.1 ((Finset.mem_insert.1 (hG.1 1 (mem_upperLevels.1 hi))).resolve_left
    (Fin.succ_ne_zero i))

/-- The levels of a face with given upper levels. -/
theorem mem_insert_zero_levelsOver {s : Finset (Fin (c + 2))} (h : upperLevels s ⊆ T)
    {x : Fin (c + 2)} (hx : x ∈ s) : x ∈ insert 0 (levelsOver T) := by
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ x
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (succ_mem_levelsOver.2 (h (mem_upperLevels.2 hx)))

/-- A level among those over a set and the bottom which is at most `j + 1`, when `j` is least
apart from `0`. -/
theorem mem_pair_of_le (hj : ∀ i ∈ T, i = 0 ∨ j ≤ i) {i : Fin (c + 1)} (hi : i ∈ T) (h : i ≤ j) :
    i ∈ ({0, j} : Finset (Fin (c + 1))) := by
  rcases hj i hi with rfl | h'
  · simp
  · simp [le_antisymm h h']

/-- Cuts without the middle ones. -/
theorem subset_outer_cuts :
    ∀ {a : Finset (Fin 4)}, (1 : Fin 4) ∉ a → (2 : Fin 4) ∉ a → a ⊆ {0, 3} := by
  decide

/-- Cuts without the second. -/
theorem subset_row_cuts : ∀ {a : Finset (Fin 4)}, (1 : Fin 4) ∉ a → a ⊆ {0, 2, 3} := by
  decide

/-- A face spanning a long one is long. -/
theorem isLong_of_hull {G G' : Local.Face 1 (outerIndex c)} (hl : G'.2 ⊆ G.2)
    (hhull : ∀ i, ∀ x ∈ G'.1 i, ∃ a ∈ G.1 i, ∃ b ∈ G.1 i, a ≤ x ∧ x ≤ b) (h : IsLong G') :
    IsLong G := by
  have late : ∀ {x b : Fin 4}, x ≤ b → x = 2 ∨ x = 3 → b = 2 ∨ b = 3 := by decide
  refine ⟨hl h.1, ?_, ?_⟩
  · obtain ⟨a, ha, -, -, hle, -⟩ := hhull 0 _ h.2.1
    exact Fin.le_zero_iff.1 hle ▸ ha
  · obtain ⟨x, hx, hx'⟩ : ∃ x : Fin 4, x ∈ G'.1 0 ∧ (x = 2 ∨ x = 3) :=
      h.2.2.elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) fun h ↦ ⟨3, h, Or.inr rfl⟩
    obtain ⟨-, -, b, hb, -, hxb⟩ := hhull 0 x hx
    rcases late (b := b) hxb hx' with rfl | rfl
    exacts [Or.inl hb, Or.inr hb]

/-- An upper level below one in `{0, j}` is at most `j`. -/
theorem le_of_succ_le {s : Finset (Fin (c + 2))} (hs : upperLevels s ⊆ {0, j}) {i : Fin (c + 1)}
    {b : Fin (c + 2)} (hb : b ∈ s) (h : i.succ ≤ b) : i ≤ j := by
  obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
  · exact absurd (Fin.le_zero_iff.1 h) (Fin.succ_ne_zero i)
  · rcases Finset.mem_insert.1 (hs (mem_upperLevels.2 hb)) with rfl | hb'
    · exact (Fin.succ_le_succ_iff.1 h).trans (Fin.zero_le j)
    · exact (Fin.succ_le_succ_iff.1 h).trans (Finset.mem_singleton.1 hb').le

variable (T j) in
/-- The grade before the step. -/
def stepBase : LowerSet (Finset (Fin (c + 1))) :=
  LowerSet.Iic T ⊔ LowerSet.Iic {0, j}

variable (T j) in
/-- The faces before the step, without the long ones over the bottom and other levels of `T`. -/
def stepCore : LowerSet (Local.Face 1 (outerIndex c)) where
  carrier := {G | G ∈ outerFaces c (stepBase T j) ∧
    (IsLong G → (0 : Fin (c + 2)) ∈ G.1 1 → upperLevels (G.1 1) ⊆ {0, j})}
  lower' _ _ hle h :=
    ⟨(outerFaces c _).lower hle h.1, fun hl h0 ↦
      (upperLevels_mono (hle.1 1)).trans (h.2 (hl.mono hle) (hle.1 1 h0))⟩

/-- The core is part of the grade before the step. -/
theorem stepCore_le : stepCore T j ≤ outerFaces c (stepBase T j) :=
  fun _ h ↦ h.1

/-- The grade before the step is part of the one after it. -/
theorem stepBase_le (hjT : j ∈ T) : stepBase T j ≤ LowerSet.Iic (insert 0 T) :=
  sup_le (LowerSet.Iic_le.2 (Finset.subset_insert 0 T))
    (LowerSet.Iic_le.2 (by simp [Finset.subset_iff, hjT]))

variable (T) in
/-- The row: all cuts but the second, over the upper levels. -/
abbrev stepRow : Local.Face 1 (outerIndex c) :=
  outerFace {0, 2, 3} (levelsOver (insert 0 T))

variable (T j) in
/-- The core with the row. -/
def stepRowCore : LowerSet (Local.Face 1 (outerIndex c)) :=
  stepCore T j ⊔ LowerSet.Iic (stepRow T)

/-- The faces of the row are in the grade after the step. -/
theorem mem_outerFaces_of_le_stepRow {G : Local.Face 1 (outerIndex c)} (hG : G ≤ stepRow T) :
    G ∈ outerFaces c (LowerSet.Iic (insert 0 T)) :=
  ⟨fun _ ↦ ⟨fun _ h0 ↦ absurd (hG.1 1 h0) zero_notMem_levelsOver,
    fun h1 ↦ absurd (hG.1 0 h1) (by decide : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)))⟩,
      fun _ _ hi ↦ succ_mem_levelsOver.1 (hG.1 1 (mem_upperLevels.1 hi))⟩

/-- The core with the row is part of the grade after the step. -/
theorem stepRowCore_le (hjT : j ∈ T) :
    stepRowCore T j ≤ outerFaces c (LowerSet.Iic (insert 0 T)) :=
  sup_le (fun _ hG ↦ ⟨hG.1.1, fun hl ↦ stepBase_le hjT (hG.1.2 hl)⟩)
    fun _ hG ↦ mem_outerFaces_of_le_stepRow hG

variable (hT : (0 : Fin (c + 1)) ∉ T) (hjT : j ∈ T) (hj : ∀ i ∈ T, j ≤ i)

include hT hjT hj

/-- The long faces over the bottom and `T` are generated. -/
theorem isLocal_stepCore :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono (stepCore_le (T := T) (j := j)))) := by
  have hj' : ∀ i ∈ T, i = 0 ∨ j ≤ i := fun i hi ↦ Or.inr (hj i hi)
  refine isLocal_part_attach_of_short stepCore_le (outerFace {0, 3} (insert 0 (levelsOver T)))
    (fun i ↦ match i with
      | 0 => ⟨(0 : Fin 4), (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))⟩
      | 1 => ⟨(0 : Fin (c + 2)), Finset.mem_insert_self _ _⟩) ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ Or.inl ?_⟩
    (fun G hG ↦ ?_) (fun G hG G' hG' hl' hhull ↦ ?_) fun G hG _ hadj ↦ ?_
  · exact fun h ↦ absurd h (by decide : (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
  · exact fun h ↦ absurd h (by decide : (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
  · exact fun i hi ↦ mem_of_upper_le le_rfl hi
  · by_cases h : IsLong G ∧ (0 : Fin (c + 2)) ∈ G.1 1 ∧ ¬ upperLevels (G.1 1) ⊆ {0, j}
    · obtain ⟨hl, h0, hn⟩ := h
      have hu : upperLevels (G.1 1) ⊆ T := (hG.2 hl).resolve_right hn
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hn
      have hx : i.succ ∈ G.1 1 := mem_upperLevels.1 hi
      have h2 := two_notMem_of_bottom hG.1 hl.1 h0 hx (Fin.succ_ne_zero i)
      have hne : i ≠ 0 := fun e ↦ hT (e ▸ hu hi)
      have h1 := one_notMem_of_two_levels hG.1 hl.1 hx h0 (Fin.succ_ne_zero i) (by
        have := Fin.pos_of_ne_zero hne
        simp only [Fin.val_succ]
        omega)
      exact Or.inr (le_outerFace (subset_outer_cuts h1 h2)
        fun x hx ↦ mem_insert_zero_levelsOver hu hx)
    · exact Or.inl ⟨hG, fun hl h0 ↦ not_not.1 fun hn ↦ h ⟨hl, h0, hn⟩⟩
  · have hlong : IsLong G' → IsLong G := isLong_of_hull hl' hhull
    refine ⟨⟨fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hl ↦ Or.inl fun i hi ↦ ?_⟩, fun hl h0 i hi ↦ ?_⟩
    · exact absurd (hG'.1 0 h) (by decide : (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
    · exact absurd (hG'.1 0 h) (by decide : (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
    · exact mem_of_upper_le hG' hi
    · have hiT : i ∈ T := mem_of_upper_le hG' hi
      obtain ⟨a, ha, -, -, h, -⟩ := hhull 1 _ h0
      have h0' : (0 : Fin (c + 2)) ∈ G.1 1 := Fin.le_zero_iff.1 h ▸ ha
      obtain ⟨-, -, b, hb, -, hib⟩ := hhull 1 _ (mem_upperLevels.1 hi)
      refine mem_pair_of_le hj' hiT ?_
      obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
      · exact absurd (Fin.le_zero_iff.1 hib) (Fin.succ_ne_zero i)
      · have hb' := hG.2 (hlong hl) h0' (mem_upperLevels.2 hb)
        rcases Finset.mem_insert.1 hb' with rfl | hb'
        · exact (Fin.succ_le_succ_iff.1 hib).trans (Fin.zero_le j)
        · exact (Fin.succ_le_succ_iff.1 hib).trans (Finset.mem_singleton.1 hb').le
  · have hupper : upperLevels (G.1 1) ⊆ T := fun i hi ↦ mem_of_upper_le hG hi
    refine ⟨⟨fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun _ ↦ Or.inl hupper⟩, fun _ h0 i hi ↦ ?_⟩
    · exact absurd (hG.1 0 h) (by decide : (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
    · exact absurd (hG.1 0 h) (by decide : (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))
    · refine mem_pair_of_le hj' (hupper hi) (Fin.succ_le_succ_iff.1 ?_)
      exact hadj 1 _ h0 _ (mem_upperLevels.1 hi) j.succ
        (Finset.mem_insert_of_mem (succ_mem_levelsOver.2 hjT)) (Fin.succ_pos j)

/-- The row is generated. -/
theorem isLocal_stepRowCore :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono
      (le_sup_left : stepCore T j ≤ stepRowCore T j))) := by
  have hj' : ∀ i ∈ insert 0 T, i = 0 ∨ j ≤ i := fun i hi ↦
    (Finset.mem_insert.1 hi).imp id (hj i)
  have hnonempty : (levelsOver (insert 0 T)).Nonempty := (Finset.insert_nonempty 0 T).map
  refine isLocal_part_attach_of_short le_sup_left (stepRow T) (fun i ↦ match i with
      | 0 => ⟨(0 : Fin 4), (by decide : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))⟩
      | 1 => hnonempty) (Or.inr (le_refl (stepRow T))) (fun G hG ↦ hG)
    (fun G hG G' hG' hl' hhull ↦ ?_) fun G hG _ hadj ↦ ?_
  · refine ⟨⟨(mem_outerFaces_of_le_stepRow hG').1, fun hl ↦ ?_⟩,
      fun _ h0 ↦ absurd (hG'.1 1 h0) zero_notMem_levelsOver⟩
    have hlong : IsLong G := isLong_of_hull hl' hhull hl
    have hT' : ∀ i ∈ upperLevels (G'.1 1), i ∈ insert 0 T := fun i hi ↦
      succ_mem_levelsOver.1 (hG'.1 1 (mem_upperLevels.1 hi))
    by_cases hp : upperLevels (G.1 1) ⊆ {0, j}
    · refine Or.inr fun i hi ↦ mem_pair_of_le hj' (hT' i hi) ?_
      obtain ⟨-, -, b, hb, -, hib⟩ := hhull 1 _ (mem_upperLevels.1 hi)
      exact le_of_succ_le hp hb hib
    · refine Or.inl fun i hi ↦ (Finset.mem_insert.1 (hT' i hi)).resolve_left fun hi0 ↦ ?_
      obtain ⟨a, ha, -, -, hia, -⟩ := hhull 1 _ (mem_upperLevels.1 hi)
      obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a
      · exact hp (hG.2 hlong ha)
      · rw [hi0] at hia
        exact hT (Fin.le_zero_iff.1 (Fin.succ_le_succ_iff.1 hia) ▸
          (hG.1.2 hlong).resolve_right hp (mem_upperLevels.2 ha))
  · have hT' : ∀ i ∈ upperLevels (G.1 1), i ∈ insert 0 T := fun i hi ↦
      succ_mem_levelsOver.1 (hG.1 1 (mem_upperLevels.1 hi))
    refine ⟨⟨(mem_outerFaces_of_le_stepRow hG).1, fun _ ↦ ?_⟩,
      fun _ h0 ↦ absurd (hG.1 1 h0) zero_notMem_levelsOver⟩
    by_cases h0 : (0 : Fin (c + 1)) ∈ upperLevels (G.1 1)
    · refine Or.inr fun i hi ↦ mem_pair_of_le hj' (hT' i hi) (Fin.succ_le_succ_iff.1 ?_)
      exact hadj 1 _ (mem_upperLevels.1 h0) _ (mem_upperLevels.1 hi) j.succ
        (succ_mem_levelsOver.2 (Finset.mem_insert_of_mem hjT))
        (Fin.succ_lt_succ_iff.2 (Fin.pos_of_ne_zero fun e ↦ hT (e ▸ hjT)))
    · exact Or.inl fun i hi ↦
        (Finset.mem_insert.1 (hT' i hi)).resolve_left fun e ↦ h0 (e ▸ hi)

omit hT in
/-- The rest is generated by the triangle over the outer cuts. -/
theorem isLocal_stepTriangle :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono (stepRowCore_le (T := T) hjT))) := by
  have hj' : ∀ i ∈ insert 0 T, i = 0 ∨ j ≤ i := fun i hi ↦
    (Finset.mem_insert.1 hi).imp id (hj i)
  let tri := outerFace (c := c) {0, 3} (insert 0 (levelsOver (insert 0 T)))
  have htri : ∀ G ≤ tri, G ∈ outerRegion c ∧ upperLevels (G.1 1) ⊆ insert 0 T := fun G hG ↦
    ⟨fun _ ↦ ⟨fun h ↦ absurd (hG.1 0 h) (by decide : (2 : Fin 4) ∉ ({0, 3} : Finset (Fin 4))),
      fun h ↦ absurd (hG.1 0 h) (by decide : (1 : Fin 4) ∉ ({0, 3} : Finset (Fin 4)))⟩,
      fun i hi ↦ mem_of_upper_le hG hi⟩
  refine isLocal_part_attach_of_short (stepRowCore_le hjT) tri (fun i ↦ match i with
      | 0 => ⟨(0 : Fin 4), (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))⟩
      | 1 => ⟨(0 : Fin (c + 2)), Finset.mem_insert_self _ _⟩)
    ⟨(htri tri le_rfl).1, fun _ ↦ (htri tri le_rfl).2⟩ (fun G hG ↦ ?_)
    (fun G hG G' hG' hl' hhull ↦ ?_) fun G hG _ hadj ↦ ?_
  · by_cases hl : IsLong G
    swap
    · exact Or.inl (Or.inl ⟨⟨hG.1, fun h ↦ absurd h hl⟩, fun h ↦ absurd h hl⟩)
    have hu : upperLevels (G.1 1) ⊆ insert 0 T := hG.2 hl
    by_cases hp : upperLevels (G.1 1) ⊆ {0, j}
    · exact Or.inl (Or.inl ⟨⟨hG.1, fun _ ↦ Or.inr hp⟩, fun _ _ ↦ hp⟩)
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hp
    have hx : i.succ ∈ G.1 1 := mem_upperLevels.1 hi
    have hx2 : 2 ≤ i.succ.val := by
      have : i ≠ 0 := fun e ↦ hi' (e ▸ Finset.mem_insert_self _ _)
      have := Fin.pos_of_ne_zero this
      simp only [Fin.val_succ]
      omega
    by_cases h0 : (0 : Fin (c + 2)) ∈ G.1 1
    · have h2 := two_notMem_of_bottom hG.1 hl.1 h0 hx (Fin.succ_ne_zero i)
      have h1 := one_notMem_of_two_levels hG.1 hl.1 hx h0 (Fin.succ_ne_zero i) hx2
      exact Or.inr (le_outerFace (subset_outer_cuts h1 h2)
        fun x hx ↦ mem_insert_zero_levelsOver hu hx)
    · refine Or.inl ?_
      by_cases hone : ∀ y ∈ (G.1 1 : Finset (Fin (c + 2))), y = i.succ
      · refine Or.inl ⟨⟨hG.1, fun _ ↦ Or.inl fun i' hi' ↦ ?_⟩, fun _ h ↦ absurd h h0⟩
        obtain rfl : i' = i := Fin.succ_inj.1 (hone _ (mem_upperLevels.1 hi'))
        exact (Finset.mem_insert.1 (hu hi)).resolve_left fun e ↦ absurd hx2 (by simp [e])
      · obtain ⟨y, hy, hne⟩ := not_forall₂.1 hone
        have h1 := one_notMem_of_two_levels hG.1 hl.1 hx hy (Ne.symm hne) hx2
        refine Or.inr (le_outerFace (subset_row_cuts h1) fun x hx ↦ ?_)
        exact (Finset.mem_insert.1 (mem_insert_zero_levelsOver hu hx)).resolve_left
            fun e ↦ h0 (e ▸ hx)
  · obtain ⟨hreg, hu⟩ := htri G' hG'
    by_cases h0 : (0 : Fin (c + 2)) ∈ G'.1 1
    swap
    · exact Or.inr (le_outerFace
        (fun x hx ↦ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) (hG'.1 0 hx))
        fun x hx ↦ (Finset.mem_insert.1 (hG'.1 1 hx)).resolve_left fun e ↦ h0 (e ▸ hx))
    obtain ⟨a, ha, -, -, hle, -⟩ := hhull 1 _ h0
    have h0' : (0 : Fin (c + 2)) ∈ G.1 1 := Fin.le_zero_iff.1 hle ▸ ha
    have hG₀ : G ∈ stepCore T j := hG.resolve_right fun hr ↦
      absurd (hr.1 1 h0') zero_notMem_levelsOver
    have hpair : IsLong G' → upperLevels (G'.1 1) ⊆ {0, j} := fun hl i hi ↦ by
      have hlong : IsLong G := isLong_of_hull hl' hhull hl
      refine mem_pair_of_le hj' (hu hi) ?_
      obtain ⟨-, -, b, hb, -, hib⟩ := hhull 1 _ (mem_upperLevels.1 hi)
      exact le_of_succ_le (hG₀.2 hlong h0') hb hib
    exact Or.inl ⟨⟨hreg, fun hl ↦ Or.inr (hpair hl)⟩, fun hl _ ↦ hpair hl⟩
  · obtain ⟨hreg, hu⟩ := htri G hG
    by_cases h0 : (0 : Fin (c + 2)) ∈ G.1 1
    swap
    · exact Or.inr (le_outerFace
        (fun x hx ↦ (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) (hG.1 0 hx))
        fun x hx ↦ (Finset.mem_insert.1 (hG.1 1 hx)).resolve_left fun e ↦ h0 (e ▸ hx))
    have hpair : upperLevels (G.1 1) ⊆ {0, j} := fun i hi ↦
      mem_pair_of_le hj' (hu hi) (Fin.succ_le_succ_iff.1 (hadj 1 _ h0 _ (mem_upperLevels.1 hi)
        j.succ (Finset.mem_insert_of_mem
          (succ_mem_levelsOver.2 (Finset.mem_insert_of_mem hjT))) (Fin.succ_pos j)))
    exact Or.inl ⟨⟨hreg, fun _ ↦ Or.inr hpair⟩, fun _ _ ↦ hpair⟩

/-- **The Segal step.** The faces over `T` and over `{0, j}` generate those over `T` and `0`. -/
theorem isLocal_outerFaces_insert (h : stepBase T j ≤ LowerSet.Iic (insert 0 T)) :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono (outerFaces_mono h))) := by
  refine (isLocal_stepCore hT hjT hj).of_comp_left ?_
  have h' := (isLocal_stepRowCore hT hjT hj).comp (isLocal_stepTriangle hjT hj)
  erw [Local.Sub.homOfLE_comp] at h' ⊢
  exact h'

end Step

end CobordismProgram.Walls

end
