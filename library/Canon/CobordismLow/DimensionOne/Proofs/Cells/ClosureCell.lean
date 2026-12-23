import Canon.CobordismLow.DimensionOne.Proofs.Cells.Components
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Shapes
import Mathlib.Data.Finset.Sort

/-!
# Stages of the closure of a class of families

A class `W` which contains a class `V` is reached from it by adding the families with a given
number `K` of used slabs and a given number `R` of components, in lexicographic order.  When
uniting labels does not lead into either class, the families added at a stage are those of the
cell, and the families of the cell which were there already are those of the maps out of
`(⟨R⟩, [K])` with face in the boundary.

## Main definitions

* `CobordismLow.DimensionOne.Cells.below`: the stages.

## Main results

* `CobordismLow.DimensionOne.Cells.mem_below_cellFamily_iff`: the old part of the cell.
* `CobordismLow.DimensionOne.Cells.exists_cellFamily_hom`,
  `CobordismLow.DimensionOne.Cells.bijective_cellHom`: the cell is an equivalence onto the families
  added.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Lists

variable {k K : ℕ}

/-- Maps of levels which keep the inner slabs apart and carry them onto the same slabs are
equal. -/
theorem eq_of_image_slabMap {θ η : Fin (k + 1) →o Fin (K + 1)}
    (hθ : Set.InjOn (slabMap θ) (Finset.Icc 1 K)) (hη : Set.InjOn (slabMap η) (Finset.Icc 1 K))
    (h : (Finset.Icc 1 K).image (slabMap θ) = (Finset.Icc 1 K).image (slabMap η)) : θ = η := by
  have hmem : ∀ i : Fin K, (i : ℕ) + 1 ∈ Finset.Icc 1 K := fun i ↦
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard : ((Finset.Icc 1 K).image (slabMap θ)).card = K := by
    rw [Finset.card_image_of_injOn hθ, Nat.card_Icc, Nat.add_sub_cancel]
  have hmono : ∀ {ζ : Fin (k + 1) →o Fin (K + 1)}, Set.InjOn (slabMap ζ) (Finset.Icc 1 K) →
      StrictMono fun i : Fin K ↦ slabMap ζ ((i : ℕ) + 1) := fun {ζ} hζ i j hij ↦
    lt_of_le_of_ne (slabMap_mono ζ (by omega : (i : ℕ) + 1 ≤ (j : ℕ) + 1)) fun e ↦ by
      have := hζ (hmem i) (hmem j) e
      omega
  have e₁ := Finset.orderEmbOfFin_unique hcard (fun i ↦ Finset.mem_image_of_mem _ (hmem i))
    (hmono hθ)
  have e₂ := Finset.orderEmbOfFin_unique hcard
    (fun i ↦ h ▸ Finset.mem_image_of_mem _ (hmem i)) (hmono hη)
  refine orderHom_ext_slabMap fun s hs hsK ↦ ?_
  have := congrFun (e₁.trans e₂.symm) ⟨s - 1, by omega⟩
  simpa [Nat.sub_add_cancel hs] using this

end CobordismLow.DimensionOne.Lists

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {K R : ℕ} {d : Index} {V W : FamilyClass}

/-! ### The stages -/

/-- The families in `V` and those in `W` with fewer than `K` used slabs, or `K` of them and fewer
than `R` components. -/
def below (V W : FamilyClass) (K R : ℕ) : FamilyClass where
  Mem F := V.Mem F ∨ (W.Mem F ∧ (F.usedSlabs.card < K ∨ F.usedSlabs.card = K ∧ F.size < R))
  of_hom {_ _ _ _} f h := h.imp (V.of_hom f) fun ⟨hW, hl⟩ ↦
    ⟨W.of_hom f hW, by rwa [← Family.usedSlabs_eq_of_hom f, ← Family.size_eq_of_hom f]⟩
  mem_pull {_ _ _ _} φ θ {F} h := h.imp (V.mem_pull φ θ) fun ⟨hW, hl⟩ ↦ by
    refine ⟨W.mem_pull φ θ hW, ?_⟩
    have hc : (F.pull φ θ).usedSlabs.card ≤ F.usedSlabs.card := Family.card_usedSlabs_pull_le
    rcases lt_or_ge (F.pull φ θ).usedSlabs.card F.usedSlabs.card with hlt | hge
    · exact Or.inl (hlt.trans_le (hl.elim le_of_lt fun h ↦ h.1.le))
    · have hs : (F.pull φ θ).size ≤ F.size :=
        (Family.size_pull_le hge).trans (Finset.sum_le_sum fun β _ ↦ by split_ifs <;> simp)
      exact hl.imp (fun h ↦ hc.trans_lt h)
        fun h ↦ ⟨(le_antisymm hc hge).trans h.1, hs.trans_lt h.2⟩

/-- Membership in a stage. -/
theorem mem_below {m k : ℕ} {F : Family m k} : (below V W K R).Mem F ↔
    V.Mem F ∨ (W.Mem F ∧ (F.usedSlabs.card < K ∨ F.usedSlabs.card = K ∧ F.size < R)) :=
  Iff.rfl

/-- The stages grow with the number of components. -/
theorem below_le_succ : below V W K R ≤ below V W K (R + 1) := fun _ _ _ h ↦
  h.imp id fun h ↦ ⟨h.1, h.2.imp id fun h ↦ ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩

/-! ### Faces of maps out of the index of a stage -/

/-- A map has face in the boundary when it misses a level or kills a label. -/
theorem face_mem_boundary_iff {u : Index.mk R K ⟶ d} : face u ∈ boundary R K ↔
    ¬ (Function.Surjective (homLevels u) ∧ ∀ a, homLabels u a ≠ none) := by
  refine mem_boundary.trans (not_congr ?_)
  simp only [face, Prod.ext_iff, Finset.eq_univ_iff_forall, Finset.mem_image, Finset.mem_univ,
    true_and, mem_labels_iff]
  rfl

/-! ### The families of the cell -/

variable {z z' : CostructuredArrow (newShapesIndex V W K R) d}

/-- The components of a family of the cell are the pieces of those of the labels. -/
theorem mem_lists_cellFamily {β : Fin d.1} {c : List (Pt (d.2.unop 0).len)} :
    c ∈ (cellFamily z).lists β ↔ ∃ a, homLabels (cellIndex z) a = some β ∧
      c ∈ pieces (homLevels (cellIndex z)) (shapeList z.left.shapes a) := by
  simp only [cellFamily, Family.mem_lists_pull, NewShapes.family, mem_lists_shapeFamily,
    exists_eq_left]

/-- The families of the cell are in the next stage. -/
theorem mem_below_cellFamily : (below V W K (R + 1)).Mem (cellFamily z) := by
  refine Or.inr ⟨W.mem_pull _ _ z.left.mem, ?_⟩
  have hc : (cellFamily z).usedSlabs.card ≤ z.left.family.usedSlabs.card :=
    Family.card_usedSlabs_pull_le
  have hK : z.left.family.usedSlabs.card = K := by rw [NewShapes.usedSlabs_family]; simp
  rcases lt_or_eq_of_le (hK ▸ hc) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, Nat.lt_succ_of_le ?_⟩
    refine (Family.size_pull_le (hK.trans h.symm).le).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (size_shapeFamily (hL := z.left.isList)).le
    split_ifs <;> simp [NewShapes.family]

/-- A family of the cell was there already exactly when the face of its map is in the
boundary. -/
theorem mem_below_cellFamily_iff (hR : 2 ≤ R)
    (hmergeV : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F) :
    (below V W K R).Mem (cellFamily z) ↔ face (cellIndex z) ∈ boundary R K := by
  rw [face_mem_boundary_iff]
  have hK : z.left.family.usedSlabs.card = K := by rw [NewShapes.usedSlabs_family]; simp
  constructor
  · rintro h ⟨hθ, hφ⟩
    obtain ⟨s, hs⟩ := exists_section_orderHom hθ
    have h' := (below V W K R).mem_pull some s h
    rw [cellFamily, Family.pull_pull, hs,
      funext fun a ↦ Option.bind_fun_some (homLabels (cellIndex z) a)] at h'
    rcases h' with h' | ⟨-, h' | ⟨-, h'⟩⟩
    · exact z.left.not_mem (hmergeV _ _ (hR.trans size_shapeFamily.ge) hφ h')
    · rw [Family.usedSlabs_pull_labels hφ, hK] at h'
      exact lt_irrefl _ h'
    · rw [Family.size_pull_labels hφ, NewShapes.family, size_shapeFamily] at h'
      exact lt_irrefl _ h'
  · intro h
    refine Or.inr ⟨W.mem_pull _ _ z.left.mem, ?_⟩
    have hc : (cellFamily z).usedSlabs.card ≤ z.left.family.usedSlabs.card :=
      Family.card_usedSlabs_pull_le
    rcases lt_or_eq_of_le (hK ▸ hc) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      obtain ⟨hinj, hinner⟩ := Family.injOn_of_card_usedSlabs_le (hK.trans heq.symm).le
      rw [NewShapes.usedSlabs_family] at hinj hinner
      have hkill := not_forall_not.1 fun hn ↦ h ⟨surjective_of_injOn_slabMap _ hinj hinner, hn⟩
      refine (Family.size_pull_le (hK.trans heq.symm).le).trans_lt ?_
      refine (Finset.sum_lt_sum (g := fun _ ↦ 1) (fun a _ ↦ ?_) ?_).trans_eq (by simp)
      · split_ifs <;> simp [NewShapes.family, card_lists_shapeFamily]
      · obtain ⟨a, ha⟩ := hkill
        exact ⟨a, Finset.mem_univ _, by simp [ha]⟩

/-- The levels of a family outside the earlier stage keep the slabs apart. -/
theorem injOn_slabMap_cellFamily (h : ¬ (below V W K R).Mem (cellFamily z)) :
    Set.InjOn (slabMap (homLevels (cellIndex z))) (Finset.Icc 1 K) ∧
      (∀ x ∈ Finset.Icc 1 K, 1 ≤ slabMap (homLevels (cellIndex z)) x ∧
        slabMap (homLevels (cellIndex z)) x ≤ (d.2.unop 0).len) ∧
      (cellFamily z).usedSlabs =
        (Finset.Icc 1 K).image (slabMap (homLevels (cellIndex z))) := by
  have hK : z.left.family.usedSlabs.card = K := by rw [NewShapes.usedSlabs_family]; simp
  have hle : z.left.family.usedSlabs.card ≤ (cellFamily z).usedSlabs.card := by
    by_contra hlt
    exact h (Or.inr ⟨W.mem_pull _ _ z.left.mem, Or.inl ((not_le.1 hlt).trans_eq hK)⟩)
  obtain ⟨hinj, hinner⟩ := Family.injOn_of_card_usedSlabs_le hle
  rw [NewShapes.usedSlabs_family] at hinj hinner
  refine ⟨hinj, hinner, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
  · rw [← NewShapes.usedSlabs_family z.left]
    exact (Family.mem_usedSlabs_pull hx).1
  · refine Finset.card_image_le.trans ?_
    rwa [← NewShapes.usedSlabs_family z.left]

/-- In a family outside the earlier stage each label has one piece. -/
theorem exists_piece_cellFamily (h : ¬ (below V W K R).Mem (cellFamily z)) (a : Fin R) :
    ∃ c, pieces (homLevels (cellIndex z)) (shapeList z.left.shapes a) = [c] ∧
      startsUp c = startsUp (z.left.shapes a) ∧
      turns c = (turns (z.left.shapes a)).map (slabMap (homLevels (cellIndex z))) := by
  obtain ⟨hinj, hinner, -⟩ := injOn_slabMap_cellFamily h
  have ht : turns (shapeList z.left.shapes a) = turns (z.left.shapes a) := by
    rw [← turns_shape, shape_shapeList]
  have hs : startsUp (shapeList z.left.shapes a) = startsUp (z.left.shapes a) := by
    rw [← startsUp_shape, shape_shapeList]
  obtain ⟨c, hc, hup, hturns⟩ := exists_piece_of_injOn (homLevels (cellIndex z))
    (isList_shapeList z.left.isList a) (T := Finset.Icc 1 K)
    (fun x hx ↦ Finset.mem_Icc.2
      ((shape_eq_word (isList_shapeList z.left.isList a)).1.mem_bounds hx)) hinj hinner
  exact ⟨c, hc, hup.trans hs, hturns.trans (by rw [ht])⟩

/-- The cell is bijective on morphisms between families outside the earlier stage. -/
theorem bijective_cellHom (hR : 2 ≤ R)
    (hmergeV : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F)
    (hz : ¬ (below V W K R).Mem (cellFamily z)) (hz' : ¬ (below V W K R).Mem (cellFamily z')) :
    Function.Bijective (fun f : z ⟶ z' ↦ cellHom f) := by
  choose c hc hup hturns using exists_piece_cellFamily hz
  choose c' hc' hup' hturns' using exists_piece_cellFamily hz'
  have hφ := (not_not.1 (face_mem_boundary_iff.not.1
    ((mem_below_cellFamily_iff hR hmergeV).not.1 hz))).2
  have hne : ∀ a, ∃ q, q ∈ c a := fun a ↦ List.exists_mem_of_ne_nil _
    (isList_of_mem_pieces (isList_shapeList z.left.isList a)
      (hc a ▸ List.mem_singleton_self _)).ne_nil
  have hplace : ∀ {a q}, q ∈ c a → ∃ p, q.2 = place (a, p) := fun {a q} hq ↦
    exists_place_of_mem_pieces (hc a ▸ List.mem_singleton_self _) hq
  have hmem : ∀ {a β}, homLabels (cellIndex z) a = some β →
      c a ∈ (cellFamily z).lists β := fun {a β} ha ↦
    mem_lists_cellFamily.2 ⟨a, ha, by rw [hc]; exact List.mem_singleton_self _⟩
  have hpoint : ∀ {a q}, q ∈ c a → q ∈ (cellFamily z).points := fun {a q} hq ↦ by
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 (hφ a)
    exact Family.mem_points (hmem hβ) hq
  constructor
  · intro f g e
    refine CostructuredArrow.ext _ _ (NewShapes.hom_ext (Equiv.ext fun a ↦ ?_))
    obtain ⟨q, hq⟩ := hne a
    obtain ⟨p, hp⟩ := hplace hq
    have e' := (toFun_cellHom f (hpoint hq)).symm.trans
      ((congrArg (fun t ↦ Family.Hom.toFun t q) e).trans (toFun_cellHom g (hpoint hq)))
    have e'' := congrArg Prod.snd e'
    simp only [hp, nameMap_place] at e''
    exact congrArg Prod.fst (place_injective e'')
  · intro f
    have hθ : homLevels (cellIndex z) = homLevels (cellIndex z') :=
      eq_of_image_slabMap (injOn_slabMap_cellFamily hz).1 (injOn_slabMap_cellFamily hz').1 (by
        rw [← (injOn_slabMap_cellFamily hz).2.2, ← (injOn_slabMap_cellFamily hz').2.2,
          Family.usedSlabs_eq_of_hom f])
    have hσ : ∀ a, ∃ b, homLabels (cellIndex z') b = homLabels (cellIndex z) a ∧
        (c a).map (Family.Hom.toFun f) = c' b := fun a ↦ by
      obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 (hφ a)
      obtain ⟨b, hb, hfb⟩ := mem_lists_cellFamily.1 (Family.Hom.map_mem f (hmem hβ))
      exact ⟨b, hb.trans hβ.symm, List.mem_singleton.1 (hc' b ▸ hfb)⟩
    choose σ hlabel hmap using hσ
    have hinj : Function.Injective σ := fun a a' e ↦ by
      obtain ⟨q, hq⟩ := hne a
      have := List.mem_map_of_mem (f := Family.Hom.toFun f) hq
      rw [hmap a, e, ← hmap a'] at this
      obtain ⟨q', hq', e'⟩ := List.mem_map.1 this
      obtain rfl := f.injOn (hpoint hq') (hpoint hq) e'
      obtain ⟨p, hp⟩ := hplace hq
      obtain ⟨p', hp'⟩ := hplace hq'
      exact congrArg Prod.fst (place_injective (hp.symm.trans hp'))
    have hshape : ∀ a, z'.left.shapes (σ a) = z.left.shapes a := fun a ↦ by
      rw [← shape_unit (z'.left.shapes _), ← shape_unit (z.left.shapes a)]
      have hs : shape (c' (σ a)) = shape (c a) := hmap a ▸ Family.Hom.shape_map f _
      refine shape_eq_of_turns (z'.left.isList _) (z.left.isList a) ?_ ?_
      · rw [← hup', ← hup, ← startsUp_shape, hs, startsUp_shape]
      · have e := hturns' (σ a)
        rw [← turns_shape, hs, turns_shape, hturns, ← hθ] at e
        have hinv : ∀ b : NewShapes V W K R, ∀ i, (turns (b.shapes i)).map
            (Function.invFunOn (slabMap (homLevels (cellIndex z))) (Finset.Icc 1 K : Set ℕ) ∘
              slabMap (homLevels (cellIndex z))) = turns (b.shapes i) := fun b i ↦
          (List.map_congr_left fun x hx ↦ (injOn_slabMap_cellFamily hz).1.leftInvOn_invFunOn
            (Finset.mem_Icc.2 ((shape_eq_word (b.isList i)).1.mem_bounds hx))).trans
            (List.map_id _)
        rw [← hinv z'.left, ← hinv z.left, ← List.map_map, ← List.map_map, e]
    let g : z.left ⟶ z'.left :=
      ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), hshape⟩
    have w : permIndex g.1 ≫ cellIndex z' = cellIndex z := by
      refine index_hom_ext ?_ ?_
      · rw [homLabels_comp, permIndex, homLabels_indexHom]
        exact funext hlabel
      · rw [homLevels_comp, permIndex, homLevels_indexHom, hθ]
        exact OrderHom.id_comp _
    refine ⟨CostructuredArrow.homMk g w, Family.hom_ext fun q hq ↦ ?_⟩
    obtain ⟨β, l, hl, hql⟩ := id hq
    obtain ⟨a, -, hla⟩ := mem_lists_cellFamily.1 hl
    rw [hc a, List.mem_singleton] at hla
    subst hla
    refine (toFun_cellHom _ hq).trans ?_
    have e : (c a).map (Prod.map id (nameMap g.1)) = (c a).map (Family.Hom.toFun f) := by
      have h₁ := congrArg (List.map (List.map (Prod.map id (nameMap g.1)))) (hc a)
      have h₂ := Family.pieces_map_renaming (homLevels (cellIndex z))
        (f := Prod.map id (nameMap g.1)) (fun _ ↦ rfl) (shapeList z.left.shapes a)
      rw [map_shapeList, hθ, show g.1 a = σ a from rfl, hc' (σ a)] at h₂
      rw [hθ] at h₁
      have h₃ := h₂.trans h₁
      rw [hmap a]
      exact (List.singleton_inj.1 h₃).symm
    exact List.map_inj_left.1 e q hql

/-- Every family added at a stage is a family of the cell up to renaming. -/
theorem exists_cellFamily_hom (hR₂ : 2 ≤ R)
    (hmergeW : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → W.Mem (F.pull φ OrderHom.id) → W.Mem F)
    {F : Family d.1 (d.2.unop 0).len} (hF : (below V W K (R + 1)).Mem F)
    (hF' : ¬ (below V W K R).Mem F) :
    ∃ z : CostructuredArrow (newShapesIndex V W K R) d, Nonempty (cellFamily z ⟶ F) := by
  classical
  rw [mem_below, not_or] at hF'
  obtain ⟨hV, hlvl⟩ := hF'
  obtain ⟨hW, hl⟩ := (mem_below.1 hF).resolve_left hV
  obtain ⟨hK, hR⟩ : F.usedSlabs.card = K ∧ F.size = R := by
    push Not at hlvl
    rcases hl with hl | ⟨hK, hR⟩
    · exact absurd hl (hlvl hW).1.not_gt
    · exact ⟨hK, le_antisymm (Nat.le_of_lt_succ hR) ((hlvl hW).2 hK)⟩
  subst hK
  set θ := usedMap (d.2.unop 0).len F.usedSlabs
  obtain ⟨s, hs⟩ := exists_section_orderHom (usedMap_surjective F.usedSlabs_subset)
  let G := F.pull some s
  have hfix : Nonempty (G.pull some θ ⟶ F) := by
    rw [Family.pull_pull]
    exact Family.nonempty_hom_pull_of_fixed fun x hx ↦
      slabMap_comp_section F.usedSlabs_subset
        (fun i ↦ congrArg (fun t : _ →o _ ↦ t i) hs) hx
  obtain ⟨back⟩ := hfix
  have hGV : ¬ V.Mem G := fun h ↦ hV (V.of_hom back (V.mem_pull some θ h))
  have hGW : W.Mem G := W.mem_pull some s hW
  have hFG : F.usedSlabs.card ≤ G.usedSlabs.card :=
    (Family.usedSlabs_eq_of_hom back ▸ Family.card_usedSlabs_pull_le :)
  have hGK : G.usedSlabs = Finset.Icc 1 F.usedSlabs.card :=
    Finset.eq_of_subset_of_card_le G.usedSlabs_subset (by simpa using hFG)
  have hGR : G.size = R := by
    refine le_antisymm ((Family.size_pull_le (φ := some) (θ := s) hFG).trans
      (by simpa [Family.size] using hR.le)) (hR ▸ Family.size_eq_of_hom back ▸ ?_)
    refine (Family.size_pull_le (φ := some) (θ := θ) ?_).trans (by simp [Family.size])
    rw [Family.usedSlabs_eq_of_hom back]
    exact Family.card_usedSlabs_pull_le
  obtain ⟨e⟩ : Nonempty (Fin R ≃ Σ β, {l // l ∈ G.lists β}) :=
    ⟨(Fintype.equivFinOfCardEq (by simpa [Family.size] using hGR)).symm⟩
  let φ : Fin R → Option (Fin d.1) := fun a ↦ some (e a).1
  let L : Fin R → List (Crossing F.usedSlabs.card Unit) := fun a ↦ shape (e a).2.1
  have hL : ∀ a, IsList (L a) := fun a ↦
    isList_shape_iff.2 (G.isList _ _ (e a).2.2)
  -- the components of the family of these shapes, united by `φ`, are those of `G`
  have hiso : Nonempty ((shapeFamily L hL).pull φ OrderHom.id ⟶ G) := by
    have hmem : ∀ β c, c ∈ ((shapeFamily L hL).pull φ OrderHom.id).lists β ↔
        ∃ a, (e a).1 = β ∧ c = shapeList L a := fun β c ↦ by
      simp [φ, Family.mem_lists_pull, mem_lists_shapeFamily,
        pieces_id (isList_shapeList hL _)]
    have hlabel : ∀ {β} {l : {l // l ∈ G.lists β}}, (e (e.symm ⟨β, l⟩)).1 = β :=
      fun {β l} ↦ by rw [Equiv.apply_symm_apply]
    let E : ∀ β, {l // l ∈ G.lists β} ≃
        {l // l ∈ ((shapeFamily L hL).pull φ OrderHom.id).lists β} := fun β ↦
      Equiv.ofBijective (fun l ↦ ⟨shapeList L (e.symm ⟨β, l⟩),
        (hmem β _).2 ⟨_, hlabel, rfl⟩⟩) ⟨fun l l' h ↦ by
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
            (isList_shapeList hL (e.symm ⟨β, l⟩)).ne_nil
          have h' : shapeList L (e.symm ⟨β, l⟩) = shapeList L (e.symm ⟨β, l'⟩) :=
            congrArg Subtype.val h
          obtain ⟨p, hp⟩ := exists_place_of_mem hq
          obtain ⟨p', hp'⟩ := exists_place_of_mem (h' ▸ hq)
          simpa using e.symm.injective
            (congrArg Prod.fst (place_injective (hp.symm.trans hp'))), fun c ↦ by
          obtain ⟨a, rfl, ha⟩ := (hmem β _).1 c.2
          exact ⟨(e a).2, Subtype.ext (by simp [ha])⟩⟩
    obtain ⟨f, -⟩ := Family.exists_hom (F := G) E fun β l ↦ by
      change shape (shapeList L (e.symm ⟨β, l⟩)) = _
      rw [shape_shapeList]
      change shape (e (e.symm ⟨β, l⟩)).2.1 = _
      rw [Equiv.apply_symm_apply]
    exact ⟨Family.Hom.inv f⟩
  obtain ⟨iso⟩ := hiso
  have hφ : ∀ a, φ a ≠ none := fun a ↦ Option.some_ne_none _
  have hWL : W.Mem (shapeFamily L hL) :=
    hmergeW _ φ (hR₂.trans size_shapeFamily.ge) hφ (W.of_hom (Groupoid.inv iso) hGW)
  have hVL : ¬ V.Mem (shapeFamily L hL) := fun h ↦
    hGV (V.of_hom iso (V.mem_pull φ OrderHom.id h))
  have hturn : ∀ x, 1 ≤ x → x ≤ F.usedSlabs.card → ∃ a, x ∈ turns (L a) := fun x h₁ h₂ ↦ by
    refine mem_usedSlabs_shapeFamily (hL := hL).1 ?_
    rw [← Family.usedSlabs_pull_labels hφ, Family.usedSlabs_eq_of_hom iso, hGK]
    exact Finset.mem_Icc.2 ⟨h₁, h₂⟩
  let x : NewShapes V W F.usedSlabs.card R := ⟨L, hL, hturn, hWL, hVL⟩
  refine ⟨CostructuredArrow.mk (S := newShapesIndex V W F.usedSlabs.card R) (Y := x)
    (indexHom φ θ), ⟨?_⟩⟩
  refine eqToHom ?_ ≫ (pullFunctor some θ).map iso ≫ back
  change x.family.pull (homLabels (indexHom φ θ)) (homLevels (indexHom φ θ)) =
    ((shapeFamily L hL).pull φ OrderHom.id).pull some θ
  rw [Family.pull_pull, homLabels_indexHom, homLevels_indexHom]
  rfl

end CobordismLow.DimensionOne.Cells
