import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.OuterShape
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# The inner steps of an outer cell

In an outer cell the cone on a set of vertices `T` is spanned, locally, by the face `T` and the
edge from its greatest vertex to the last one.  The simplices of two labels away from the apex
are attached first, along a convex set of faces containing the spine, and then those of one
label through the apex, in two steps of the same kind.

## Main definitions

* `CobordismLow.DimensionOne.lastFaces`: the faces killing a label, missing the last vertex, or
  among the last few vertices.
* `CobordismLow.DimensionOne.midFaces`: the faces of the step through the apex.

## Main results

* `CobordismLow.DimensionOne.isLocal_outerPart_inner`: the inner steps are local.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

section LastFaces

variable {r k : ℕ}

/-- The faces which kill the label `β`, miss the last vertex, or lie among the last `j + 1`
vertices. -/
def lastFaces (β : Fin r) (k j : ℕ) : LowerSet (Face r k) :=
  ⟨{G | β ∉ G.2 ∨ Fin.last k ∉ G.1 ∨ ∀ i ∈ G.1, k ≤ i.val + j}, fun _ _ h hG ↦
    hG.imp (fun hβ h' ↦ hβ (h.2 h')) (Or.imp (fun hl h' ↦ hl (h.1 h')) fun ha i hi ↦
      ha i (h.1 hi))⟩

/-- Membership in the last faces. -/
theorem mem_lastFaces {β : Fin r} {j : ℕ} {G : Face r k} :
    G ∈ lastFaces β k j ↔ β ∉ G.2 ∨ Fin.last k ∉ G.1 ∨ ∀ i ∈ G.1, k ≤ i.val + j :=
  Iff.rfl

/-- The last faces are convex. -/
theorem isConvex_lastFaces (β : Fin r) (j : ℕ) : IsConvex (lastFaces β k j) := by
  intro G hG a ha b hb
  rcases hG with hG | hG | hG
  · exact Or.inl hG
  · refine Or.inr (Or.inl fun hm ↦ hG ?_)
    have hm' : Fin.last k ∈ Finset.Icc a b := hm
    exact le_antisymm (Fin.le_last b) (Finset.mem_Icc.1 hm').2 ▸ hb
  · refine Or.inr (Or.inr fun i hi ↦ ?_)
    have hi' : i ∈ Finset.Icc a b := hi
    exact (hG a ha).trans (Nat.add_le_add_right (Fin.le_def.1 (Finset.mem_Icc.1 hi').1) j)

/-- The last faces are local when they contain the last edge. -/
theorem isLocal_lastFaces (β : Fin r) {j : ℕ} (hj : 1 ≤ j) :
    IsLocal (part (lastFaces β k j)).ι :=
  isLocal_part_of_short (isConvex_lastFaces β j) fun G hG ↦ by
    by_cases hl : Fin.last k ∈ G.1
    · refine Or.inr (Or.inr fun i hi ↦ ?_)
      have := hG.2 i hi _ hl
      simp only [Fin.val_last] at this
      omega
    · exact Or.inr (Or.inl hl)

end LastFaces

variable {n q : ℕ} {d : Index} {l : SimplexCategoryᵒᵖ}

/-- The vertices other than the apex, in terms of the face. -/
theorem mem_elementSpan {z : ((outerAmbient n).obj d).obj l} {i : Fin (n + 1)} :
    i ∈ elementSpan z ↔ i.castSucc ∈ (face (elementHom z)).1 := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx⟩

/-- Killing the child is missing its label. -/
theorem killsChild_iff {z : ((outerAmbient n).obj d).obj l} :
    KillsChild z ↔ (1 : Fin 2) ∉ (face (elementHom z)).2 :=
  ((not_iff_not.2 (mem_labels (f := elementHom z) (β := 1))).trans not_not).symm

section Maps

variable (v₀ : Fin (q + 1) ↪o Fin (n + 1))

/-- A set of vertices before the apex, as vertices of the cell. -/
def beforeApex : Fin (q + 1) ↪o Fin (n + 1 + 1) :=
  v₀.trans Fin.castSuccOrderEmb

/-- A set of vertices before the apex, with the apex. -/
def withApex : Fin (q + 1 + 1) →o Fin (n + 1 + 1) :=
  ⟨Fin.lastCases (Fin.last (n + 1)) fun i ↦ (v₀ i).castSucc, fun i i' h ↦ by
    induction i' using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
    | cast i' =>
      induction i using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last i'))
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact Fin.castSucc_le_castSucc_iff.2 (v₀.monotone (Fin.castSucc_le_castSucc_iff.1 h))⟩

/-- The apex goes to the apex. -/
theorem withApex_last : withApex v₀ (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n + 1 + 1))

/-- The other vertices go to their images. -/
theorem withApex_castSucc (i : Fin (q + 1)) : withApex v₀ i.castSucc = (v₀ i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + 1 + 1)) i

/-- The map of vertices with the apex is injective. -/
theorem injective_withApex : Function.Injective (withApex v₀) := fun i i' h ↦ by
  induction i using Fin.lastCases with
  | last =>
    induction i' using Fin.lastCases with
    | last => rfl
    | cast i' =>
      rw [withApex_last, withApex_castSucc] at h
      exact absurd h.symm (Fin.castSucc_ne_last _)
  | cast i =>
    induction i' using Fin.lastCases with
    | last =>
      rw [withApex_last, withApex_castSucc] at h
      exact absurd h (Fin.castSucc_ne_last _)
    | cast i' =>
      rw [withApex_castSucc, withApex_castSucc] at h
      rw [v₀.injective (Fin.castSucc_injective _ h)]

/-- The simplices of one label through the apex, in the ambient diagram. -/
def foldPull : corep (Index.mk 1 (q + 1)) ⟶ outerAmbient n :=
  corepMap ((SegalGamma.ofFun ![1, 1], Quiver.Hom.op fun _ ↦
    SimplexCategory.Hom.mk (withApex v₀)) : Index.mk 2 (n + 1) ⟶ Index.mk 1 (q + 1))

/-- The vertices of a folded simplex. -/
theorem elementVertices_foldPull (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l)
    (x : Fin ((d.2.unop 0).len + 1)) :
    elementVertices (((foldPull v₀).app d).app l y) x = withApex v₀ (vertexMap (d := d) y x) :=
  rfl

/-- The two labels of a folded simplex. -/
theorem elementLabel_foldPull (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l) (β : Fin 2) :
    elementLabel (((foldPull v₀).app d).app l y) β.succ =
      labelMap (m := d.1) (a := d.2) (y : Index.mk 1 (q + 1) ⟶ d) (Fin.succ 0) := by
  fin_cases β <;> rfl

/-- Folded simplices are determined by their images. -/
theorem injective_foldPull (d : Index) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((foldPull v₀).app d).app l) := fun (y : Index.mk 1 (q + 1) ⟶ d) y' h ↦ by
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_)))
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ ?_))))
  · obtain rfl | ⟨β, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (1 + 1))
    · exact y.1.hom.map_point.trans y'.1.hom.map_point.symm
    · obtain rfl := Subsingleton.elim β 0
      exact congrArg (fun w ↦ elementLabel (n := n) (d := d) (l := l) w 1) h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact injective_withApex v₀
      (congrArg (fun w ↦ elementVertices (n := n) (d := d) (l := l) w x) h)

/-- An element with one value at the two labels and vertices in the image comes from a folded
simplex. -/
theorem exists_foldPull_eq {z : ((outerAmbient n).obj d).obj l}
    (hlab : elementLabel z 1 = elementLabel z 2) (h : ∀ x,
        ∃ j, withApex v₀ j = elementVertices z x) :
    ∃ y, ((foldPull v₀).app d).app l y = z := by
  choose j hj using h
  have hmono : Monotone j := fun x x' hx ↦
    ((withApex v₀).monotone.strictMono_of_injective (injective_withApex v₀)).le_iff_le.1
      (hj x ▸ hj x' ▸ (elementVertices z).monotone hx)
  refine ⟨(SegalGamma.ofFun ![1] ≫ (elementHom z).1, Quiver.Hom.op fun i ↦ (show _ ⟶ _ from by
    obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.mk ⟨j, hmono⟩)), ?_⟩
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun b ↦ ?_)))
    (Quiver.Hom.unop_inj ?_)
  · revert b
    intro (b : Fin 3)
    fin_cases b
    · rfl
    · rfl
    · exact hlab
  · funext i
    obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hj))

/-- The vertices away from the apex of a simplex mapped before the apex. -/
theorem mem_elementSpan_beforeApex (y : ((corep (Index.mk 2 q)).obj d).obj l) (i : Fin (n + 1)) :
    i ∈ elementSpan (((faceMap (beforeApex v₀) (Function.Embedding.refl (Fin 2))).app d).app l y) ↔
      ∃ t ∈ (face (d := d) y).1, v₀ t = i := by
  have hy : face (elementHom (((faceMap (beforeApex v₀) (Function.Embedding.refl (Fin 2))).app
      d).app l y)) = ((face (d := d) y).1.map (beforeApex v₀).toEmbedding, (face (d := d) y).2) :=
    (face_faceHom_comp (d := d) (beforeApex v₀) _ y).trans (Prod.ext rfl Finset.map_refl)
  rw [mem_elementSpan, hy, Finset.mem_map]
  exact ⟨fun ⟨t, ht, e⟩ ↦ ⟨t, ht, Fin.castSucc_injective _ e⟩,
    fun ⟨t, ht, e⟩ ↦ ⟨t, ht, congrArg Fin.castSucc e⟩⟩

/-- The vertices away from the apex of a folded simplex. -/
theorem mem_elementSpan_foldPull (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l)
    (i : Fin (n + 1)) :
    i ∈ elementSpan (((foldPull v₀).app d).app l y) ↔
      ∃ t : Fin (q + 1), t.castSucc ∈ (face (d := d) y).1 ∧ v₀ t = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨t, ht, e⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hi).2
    rw [elementVertices_foldPull] at hx
    generalize ht : vertexMap (d := d) y x = t at hx
    induction t using Fin.lastCases with
    | last => exact absurd ((withApex_last v₀).symm.trans hx).symm (Fin.castSucc_ne_last _)
    | cast t =>
      exact ⟨t, Finset.mem_image.2 ⟨x, Finset.mem_univ _, ht⟩,
        Fin.castSucc_injective _ ((withApex_castSucc v₀ t).symm.trans hx)⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 ht
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, x, ?_⟩
    rw [elementVertices_foldPull, hx, withApex_castSucc, e]

/-- A folded simplex kills the child when it misses its label. -/
theorem killsChild_foldPull_iff (y : ((corep (Index.mk 1 (q + 1))).obj d).obj l) :
    KillsChild (((foldPull v₀).app d).app l y) ↔ (0 : Fin 1) ∉ (face (d := d) y).2 :=
  (Eq.congr_left (elementLabel_foldPull v₀ y 1)).trans
    ((not_iff_not.2 (mem_labels (f := (y : Index.mk 1 (q + 1) ⟶ d)) (β := 0))).trans
      not_not).symm

end Maps

section MidFaces

/-- The faces which kill the label, miss the apex or the greatest vertex before it, or lie among
the last three vertices. -/
def midFaces (q : ℕ) : LowerSet (Face 1 (q + 1 + 1)) :=
  ⟨{G | (0 : Fin 1) ∉ G.2 ∨ Fin.last _ ∉ G.1 ∨ (Fin.last (q + 1)).castSucc ∉ G.1 ∨
    ∀ i ∈ G.1, q + 1 + 1 ≤ i.val + 2}, fun _ _ hle hG ↦
    hG.imp (fun h₀ h' ↦ h₀ (hle.2 h')) (Or.imp (fun h₀ h' ↦ h₀ (hle.1 h'))
      (Or.imp (fun h₀ h' ↦ h₀ (hle.1 h')) fun h₀ i hi ↦ h₀ i (hle.1 hi)))⟩

/-- These faces are local. -/
theorem isLocal_midFaces (q : ℕ) : IsLocal (part (midFaces q)).ι := by
  let s := lastFaces (0 : Fin 1) (q + 1 + 1) 2
  have hle : s ≤ midFaces q := fun G hG ↦ hG.imp id (Or.imp id Or.inr)
  let σ : Fin (q + 1 + 1) ↪o Fin (q + 1 + 1 + 1) :=
    Fin.succAboveOrderEmb (Fin.last (q + 1)).castSucc
  have hσ : ∀ t, (σ t).val = if t.val < q + 1 then t.val else t.val + 1 := fun t ↦ by
    rcases lt_or_ge t.val (q + 1) with ht | ht
    · rw [if_pos ht]
      exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt _ _
        (by simp [Fin.lt_def, ht]))
    · rw [if_neg ht.not_gt]
      exact congrArg Fin.val (Fin.succAbove_of_le_castSucc _ _
        (by simp [Fin.le_def, ht]))
  have hadd : IsLocal (Sub.homOfLE (part_mono hle)) := by
    refine isLocal_part_attach σ (Function.Embedding.refl (Fin 1)) hle
      (Or.inr (Or.inr (Or.inl fun hm ↦ ?_))) (fun G hG ↦ ?_) ?_
    · obtain ⟨t, -, ht⟩ := Finset.mem_map.1 hm
      exact Fin.succAbove_ne _ t ht
    · rcases hG with hG | hG | hG | hG
      · exact Or.inl (Or.inl hG)
      · exact Or.inl (Or.inr (Or.inl hG))
      · refine Or.inr ⟨fun i hi ↦ ?_, fun β _ ↦ ?_⟩
        · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hi hG)
          exact Finset.mem_map.2 ⟨t, Finset.mem_univ _, ht⟩
        · exact Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩
      · exact Or.inl (Or.inr (Or.inr hG))
    · rw [show part (pullFaces σ (Function.Embedding.refl (Fin 1)) s) =
        part (lastFaces (0 : Fin 1) (q + 1) 1) from part_congr fun G _ ↦ ?_]
      · exact isLocal_lastFaces _ le_rfl
      simp only [mem_pullFaces, s, mem_lastFaces, embFace, Finset.map_refl, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine or_congr_right (or_congr ⟨fun h hl ↦ h ⟨_, hl, ?_⟩, fun h ⟨t, ht, e⟩ ↦ h ?_⟩
        ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩)
      · exact Fin.ext (by rw [hσ]; simp)
      · rw [show t = Fin.last (q + 1) from ?_] at ht
        · exact ht
        have := congrArg Fin.val e
        rw [hσ] at this
        have := t.isLt
        apply Fin.ext
        simp only [Fin.val_last] at *
        split_ifs at * <;> omega
      · have := h t ht
        rw [hσ] at this
        have := t.isLt
        split_ifs at * <;> omega
      · have := h t ht
        rw [hσ]
        have := t.isLt
        split_ifs <;> omega
  exact hadd.of_comp_left ((Sub.homOfLE_ι (part_mono hle)).symm ▸
    isLocal_lastFaces _ one_le_two)

end MidFaces

/-- The cone on a set of vertices with the last one, numbered in order: the last vertex comes
last, the set before it, and the edge from its greatest vertex to the last is the last two. -/
theorem exists_coneEmb {T : Finset (Fin (n + 1))} {a : Fin (n + 1)} (haT : a ∈ T)
    (hT : Fin.last n ∉ T) (hmax : ∀ x ∈ T, x ≤ a) :
    ∃ (q : ℕ) (v₀ : Fin (q + 1 + 1) ↪o Fin (n + 1)),
      (∀ i, v₀ i ∈ insert (Fin.last n) T) ∧ (∀ x ∈ insert (Fin.last n) T, ∃ i, v₀ i = x) ∧
        (∀ i, v₀ i = Fin.last n ↔ i = Fin.last (q + 1)) ∧
        (∀ i, v₀ i ∈ T ↔ i ≠ Fin.last (q + 1)) ∧
        ∀ i, v₀ i ∈ ({a, Fin.last n} : Finset _) ↔ q ≤ i.val := by
  obtain ⟨q, hq⟩ : ∃ q, T.card = q + 1 := ⟨T.card - 1, by
    have := Finset.card_pos.2 ⟨a, haT⟩
    omega⟩
  have hS : (insert (Fin.last n) T).card = q + 1 + 1 := by
    rw [Finset.card_insert_of_notMem hT, hq]
  let v₀ := (insert (Fin.last n) T).orderEmbOfFin hS
  have hvmem : ∀ i, v₀ i = Fin.last n ∨ v₀ i ∈ T := fun i ↦
    Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ hS i)
  have hsurj : ∀ x ∈ insert (Fin.last n) T, ∃ i, v₀ i = x := fun x hx ↦ by
    rw [← Finset.map_orderEmbOfFin_univ _ hS, Finset.mem_map] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact ⟨i, hi⟩
  have hv₀ : ∀ i, v₀ i = Fin.last n ↔ i = Fin.last (q + 1) := fun i ↦ by
    obtain ⟨il, hil⟩ := hsurj _ (Finset.mem_insert_self _ T)
    have hl : il = Fin.last (q + 1) := le_antisymm (Fin.le_last _)
      (v₀.le_iff_le.1 (hil ▸ Fin.le_last _))
    exact ⟨fun e ↦ v₀.injective (e.trans hil.symm) |>.trans hl, fun e ↦ e ▸ hl ▸ hil⟩
  have hT' : ∀ i, v₀ i ∈ T ↔ i ≠ Fin.last (q + 1) := fun i ↦
    ⟨fun hi e ↦ hT ((hv₀ i).2 e ▸ hi), fun e ↦ (hvmem i).resolve_left fun e' ↦ e ((hv₀ i).1 e')⟩
  have hedge : ∀ i, v₀ i ∈ ({a, Fin.last n} : Finset _) ↔ q ≤ i.val := fun i ↦ by
    obtain ⟨ia, hia⟩ := hsurj a (Finset.mem_insert_of_mem haT)
    have hiaq : ia.val = q := by
      have h₁ : ia ≠ Fin.last (q + 1) := (hT' ia).1 (hia ▸ haT)
      have h₂ : (Fin.last q).castSucc ≤ ia := v₀.le_iff_le.1
        (hia ▸ hmax _ ((hT' _).2 (Fin.castSucc_ne_last _)))
      simp only [ne_eq, Fin.ext_iff, Fin.le_def, Fin.val_last, Fin.val_castSucc] at h₁ h₂
      have := ia.isLt
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, hv₀, ← hia, v₀.injective.eq_iff, Fin.ext_iff,
      Fin.ext_iff, hiaq, Fin.val_last]
    have := i.isLt
    omega
  exact ⟨q, v₀, Finset.orderEmbOfFin_mem _ hS, hsurj, hv₀, hT', hedge⟩

/-- In an outer cell the cone on a set of vertices is spanned locally by the set and the edge
from its greatest vertex to the last vertex. -/
theorem isLocal_outerPart_inner (T : Finset (Fin (n + 1))) (a : Fin (n + 1)) (haT : a ∈ T)
    (hT : Fin.last n ∉ T) (hmax : ∀ x ∈ T, x ≤ a)
    (h : LowerSet.Iic T ⊔ LowerSet.Iic {a, Fin.last n} ≤ LowerSet.Iic (insert (Fin.last n) T)) :
    IsLocal (Sub.homOfLE ((isShape_outerPart n).mono h)) := by
  classical
  obtain ⟨q, v₀, hmem, hsurj, hv₀, hT', hedge⟩ := exists_coneEmb haT hT hmax
  let V := outerPart n (LowerSet.Iic T ⊔ LowerSet.Iic {a, Fin.last n})
  let W := outerPart n (LowerSet.Iic (insert (Fin.last n) T))
  let φ₁ := faceMap (beforeApex v₀) (Function.Embedding.refl (Fin 2))
  let V₁ := Sub.union V (Sub.range φ₁)
  have hVV₁ : V ≤ V₁ := fun _ _ _ hz ↦ Or.inl hz
  -- simplices of two labels away from the apex
  have hφ₁ : ∀ {d : Index} {l : SimplexCategoryᵒᵖ}
      (y : ((corep (Index.mk 2 (q + 1))).obj d).obj l),
      face (elementHom ((φ₁.app d).app l y)) = ((face (d := d) y).1.map (beforeApex v₀).toEmbedding,
        (face (d := d) y).2) := fun {d l} y ↦
    (face_faceHom_comp (d := d) (beforeApex v₀) _ y).trans (Prod.ext rfl Finset.map_refl)
  have hapex : ∀ {d : Index} {l : SimplexCategoryᵒᵖ}
      (y : ((corep (Index.mk 2 (q + 1))).obj d).obj l)
      (x), elementVertices ((φ₁.app d).app l y) x ≠ Fin.last (n + 1) :=
    fun _ _ ↦ Fin.castSucc_ne_last _
  have h₁ : IsLocal (Sub.homOfLE hVV₁) := by
    refine Sub.isLocal_of_attach φ₁ _ (fun y ↦ Or.inr ⟨y, rfl⟩) (fun _ hz ↦ hz) ?_ ?_
    · intro d l y y' _ _ e
      exact faceHom_comp_injective (d := d) (beforeApex v₀) _ e
    · rw [show Sub.preimage φ₁ V = part (lastFaces (1 : Fin 2) (q + 1) 1) from
        Sub.ext fun {d l} y ↦ ?_]
      · exact isLocal_lastFaces _ le_rfl
      refine Iff.trans ((and_iff_right fun x hx ↦ absurd hx (hapex y x)).trans
        (or_congr_left (killsChild_iff.trans
          (iff_of_eq (congrArg (fun G : Face 2 (n + 1) ↦ (1 : Fin 2) ∉ G.2) (hφ₁ y)))))) ?_
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (he | he)
        · obtain ⟨t, ht⟩ := face_nonempty (d := d) y
          exact absurd ((mem_elementSpan_beforeApex v₀ y _).2 ⟨t, ht, rfl⟩)
            (he ▸ Finset.notMem_empty _)
        · rcases LowerSet.mem_sup_iff.1 he with he | he
          · exact Or.inl fun hl ↦ hT ((hv₀ _).2 rfl ▸
              he ((mem_elementSpan_beforeApex v₀ y _).2 ⟨_, hl, rfl⟩))
          · refine Or.inr fun t ht ↦ ?_
            have := (hedge t).1 (he ((mem_elementSpan_beforeApex v₀ y _).2 ⟨t, ht, rfl⟩))
            omega
      · rintro (hl | hl) <;> refine Or.inr (LowerSet.mem_sup_iff.2 ?_)
        · refine Or.inl fun i hi ↦ ?_
          obtain ⟨t, ht, rfl⟩ := (mem_elementSpan_beforeApex v₀ y i).1 hi
          exact (hT' t).2 fun e ↦ hl (e ▸ ht)
        · refine Or.inr fun i hi ↦ ?_
          obtain ⟨t, ht, rfl⟩ := (mem_elementSpan_beforeApex v₀ y i).1 hi
          exact (hedge t).2 (by have := hl t ht; omega)
  -- simplices of one label through the apex
  have hV₁W : V₁ ≤ W := fun d l z hz ↦ by
    rcases hz with hz | ⟨y, rfl⟩
    · exact (isShape_outerPart n).mono h z hz
    · refine ⟨fun x hx ↦ absurd hx (hapex y x), Or.inr (Or.inr fun i hi ↦ ?_)⟩
      obtain ⟨t, -, rfl⟩ := (mem_elementSpan_beforeApex v₀ y i).1 hi
      exact hmem t
  have h₂ : IsLocal (Sub.homOfLE hV₁W) := by
    refine Sub.isLocal_of_attach (foldPull v₀) _ (fun {d l} y ↦ ?_) (fun {d l} z hz ↦ ?_)
      (fun _ _ _ _ e ↦ injective_foldPull v₀ _ _ e) ?_
    · refine ⟨fun x _ ↦ (elementLabel_foldPull v₀ y 0).trans (elementLabel_foldPull v₀ y 1).symm,
        Or.inr (Or.inr fun i hi ↦ ?_)⟩
      obtain ⟨t, -, rfl⟩ := (mem_elementSpan_foldPull v₀ y i).1 hi
      exact hmem t
    · obtain ⟨houter, hrest⟩ := mem_outerPart.1 hz
      by_cases hk : KillsChild z
      · exact Or.inl (Or.inl ⟨houter, Or.inl hk⟩)
      by_cases he : elementSpan z = ∅
      · exact Or.inl (Or.inl ⟨houter, Or.inr (Or.inl he)⟩)
      have hpre : ∀ x, elementVertices z x ≠ Fin.last (n + 1) →
          ∃ t : Fin (q + 1 + 1), (v₀ t).castSucc = elementVertices z x := fun x hx ↦ by
        obtain ⟨t, ht⟩ := hsurj _ ((hrest.resolve_left hk).resolve_left he (Finset.mem_filter.2
          ⟨Finset.mem_univ ((elementVertices z x).castPred hx), x,
            (Fin.castSucc_castPred _ hx).symm⟩))
        exact ⟨t, (congrArg Fin.castSucc ht).trans (Fin.castSucc_castPred _ hx)⟩
      by_cases hap : ∃ x, elementVertices z x = Fin.last (n + 1)
      · obtain ⟨x₀, hx₀⟩ := hap
        refine Or.inr (exists_foldPull_eq v₀ (houter x₀ hx₀) fun x ↦ ?_)
        by_cases hx : elementVertices z x = Fin.last (n + 1)
        · exact ⟨Fin.last _, (withApex_last v₀).trans hx.symm⟩
        · obtain ⟨t, ht⟩ := hpre x hx
          exact ⟨t.castSucc, (withApex_castSucc v₀ t).trans ht⟩
      · push Not at hap
        refine Or.inl (Or.inr (exists_faceHom_comp (d := d) (beforeApex v₀) _ ⟨fun i hi ↦ ?_,
          fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩))
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨t, ht⟩ := hpre x (hap x)
        exact Finset.mem_map.2 ⟨t, Finset.mem_univ _, ht⟩
    · rw [show Sub.preimage (foldPull v₀) V₁ = part (midFaces q) from Sub.ext fun {d l} y ↦ ?_]
      · exact isLocal_midFaces q
      refine Iff.trans (or_congr_left ((and_iff_right fun x _ ↦
        (elementLabel_foldPull v₀ y 0).trans (elementLabel_foldPull v₀ y 1).symm).trans
          (or_congr_left (killsChild_foldPull_iff v₀ y)))) ?_
      constructor
      · rintro ((h₀ | h₀ | h₀) | ⟨w, hw⟩)
        · exact Or.inl h₀
        · refine Or.inr (Or.inr (Or.inl fun hl ↦ ?_))
          exact absurd ((mem_elementSpan_foldPull v₀ y _).2 ⟨_, hl, rfl⟩)
            (h₀ ▸ Finset.notMem_empty _)
        · rcases LowerSet.mem_sup_iff.1 h₀ with h₀ | h₀
          · exact Or.inr (Or.inr (Or.inl fun hl ↦ hT ((hv₀ _).2 rfl ▸
              h₀ ((mem_elementSpan_foldPull v₀ y _).2 ⟨_, hl, rfl⟩))))
          · refine Or.inr (Or.inr (Or.inr fun i hi ↦ ?_))
            induction i using Fin.lastCases with
            | last => simp
            | cast t =>
              have := (hedge t).1 (h₀ ((mem_elementSpan_foldPull v₀ y _).2 ⟨t, hi, rfl⟩))
              simp only [Fin.val_castSucc]
              omega
        · refine Or.inr (Or.inl fun hl ↦ ?_)
          obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hl
          refine hapex w x ?_
          rw [hw, elementVertices_foldPull, show vertexMap y x = _ from hx, withApex_last]
      · rintro (h₀ | h₀ | h₀ | h₀)
        · exact Or.inl (Or.inl h₀)
        · refine Or.inr (exists_faceHom_comp (d := d) (beforeApex v₀) _ ⟨fun i hi ↦ ?_,
            fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
          change elementVertices (((foldPull v₀).app d).app l y) x ∈ _
          rw [elementVertices_foldPull]
          generalize ht : vertexMap (d := d) y x = t
          induction t using Fin.lastCases with
          | last => exact absurd (Finset.mem_image.2 ⟨x, Finset.mem_univ _, ht⟩) h₀
          | cast t => exact Finset.mem_map.2 ⟨t, Finset.mem_univ _, (withApex_castSucc v₀ t).symm⟩
        · refine Or.inl (Or.inr (Or.inr (LowerSet.mem_sup_iff.2 (Or.inl fun i hi ↦ ?_))))
          obtain ⟨t, ht, rfl⟩ := (mem_elementSpan_foldPull v₀ y i).1 hi
          exact (hT' t).2 fun e ↦ h₀ (e ▸ ht)
        · refine Or.inl (Or.inr (Or.inr (LowerSet.mem_sup_iff.2 (Or.inr fun i hi ↦ ?_))))
          obtain ⟨t, ht, rfl⟩ := (mem_elementSpan_foldPull v₀ y i).1 hi
          refine (hedge t).2 ?_
          have := h₀ _ ht
          simp only [Fin.val_castSucc] at this
          omega
  exact Sub.homOfLE_comp hVV₁ hV₁W ▸ h₁.comp h₂

end CobordismLow.DimensionOne
