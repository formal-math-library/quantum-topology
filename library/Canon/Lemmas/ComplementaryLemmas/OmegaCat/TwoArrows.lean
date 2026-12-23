import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Triangle

/-!
# Two composable arrows

The strict ω-category of two composable arrows `0 → 1 → 2` consists of the cells of the oriented
triangle that are composed of its arrows `0 → 1` and `1 → 2`. It is free on its three vertices and
these two arrows.

## Main definitions

* `ComplementaryLemmas.OmegaCat.twoArrows`

## Main results

* `ComplementaryLemmas.OmegaCat.isFreeOn_twoArrows`
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The cells of the oriented triangle that are composed of the arrows `0 → 1` and `1 → 2`. -/
def twoArrowCells : Set triangle.{u}.carrier := {a : TriCell.{u} | a ≠ .long ∧ a ≠ .face}

/-- The cells composed of the two arrows are closed under sources, targets and composites. -/
theorem isClosedUnder_twoArrowCells : IsClosedUnder triangle.{u} twoArrowCells where
  src_mem j a h := (by decide : ∀ (j : Fin 3) (a : TriCell.{u}), a ≠ .long ∧ a ≠ .face →
    TriCell.src j a ≠ .long ∧ TriCell.src j a ≠ .face) _ a h
  tgt_mem j a h := (by decide : ∀ (j : Fin 3) (a : TriCell.{u}), a ≠ .long ∧ a ≠ .face →
    TriCell.tgt j a ≠ .long ∧ TriCell.tgt j a ≠ .face) _ a h
  comp_mem {j a b} h h' _ := (by decide : ∀ (j : Fin 3) (a b : TriCell.{u}),
    a ≠ .long ∧ a ≠ .face → b ≠ .long ∧ b ≠ .face →
      TriCell.comp j a b ≠ .long ∧ TriCell.comp j a b ≠ .face) _ a b h h'

/-- Two composable arrows `0 → 1 → 2`. -/
noncomputable def twoArrows : OmegaCat.{u} := sub isClosedUnder_twoArrowCells.{u}

/-- The inclusion of two composable arrows in the oriented triangle. -/
noncomputable def twoArrowsIncl : twoArrows.{u} ⟶ triangle := subIncl _

/-- The skeleta of two composable arrows, as parts of those of the triangle. -/
noncomputable def twoArrowsSkel (k : ℕ) : skel twoArrows.{u} k ⟶ skel triangle k :=
  subLift _ (skelVal twoArrows k ≫ twoArrowsIncl) fun a => by
    obtain ⟨i, hi, ha⟩ := a.2
    exact ⟨i, hi, congrArg Subtype.val ha⟩

/-- The dimension of a cell in a skeleton of two composable arrows. -/
theorem dim_lt_of_twoArrows {k : ℕ} (a : (skel twoArrows.{u} k).carrier) :
    ((twoArrowsIncl).toFun ((skelVal twoArrows k).toFun a)).dim < k :=
  (mem_below_triangle_iff _).1 ((twoArrowsSkel k).toFun a).2

variable {Y : OmegaCat.{u}} {k : ℕ}

/-- The strict ω-functor on a skeleton of two composable arrows with given values on the generating
cells. -/
theorem exists_twoArrows_hom (g : TriCell.{u} → Y.carrier)
    (h₀ : Y.str.src 0 (g .v0) = g .v0 ∧ Y.str.src 0 (g .v1) = g .v1 ∧ Y.str.src 0 (g .v2) = g .v2)
    (h₁ : 1 < k → (Y.str.src 1 (g .fst) = g .fst ∧ Y.str.src 0 (g .fst) = g .v0 ∧
        Y.str.tgt 0 (g .fst) = g .v1) ∧
      (Y.str.src 1 (g .snd) = g .snd ∧ Y.str.src 0 (g .snd) = g .v1 ∧
        Y.str.tgt 0 (g .snd) = g .v2) ∧ g .path = Y.str.comp 0 (g .fst) (g .snd)) :
    ∃ G : skel twoArrows k ⟶ Y, ∀ a,
      G.toFun a = g (twoArrowsIncl.toFun ((skelVal twoArrows k).toFun a)) := by
  have hp (hk : 1 < k) : Y.str.src 1 (g .path) = g .path ∧ Y.str.src 0 (g .path) = g .v0 ∧
      Y.str.tgt 0 (g .path) = g .v2 := by
    obtain ⟨⟨f₁, f₂, f₃⟩, ⟨s₁, s₂, s₃⟩, hp⟩ := h₁ hk
    have e : Y.str.tgt 0 (g .fst) = Y.str.src 0 (g .snd) := f₃.trans s₂.symm
    obtain ⟨e₁, e₂⟩ := Y.str.bdry_comp 0 _ _ e
    rw [hp, e₁, e₂, (Y.str.bdry_comp_high 1 0 _ _ Nat.one_pos e).1, f₁, s₁]
    exact ⟨rfl, f₂, s₃⟩
  obtain ⟨G, hG⟩ := exists_triangle_hom (k := k) (fun a => match a with
    | .long => g .path
    | .face => g .path
    | a => g a) h₀ (fun hk => ⟨(h₁ hk).1, (h₁ hk).2.1, hp hk, (h₁ hk).2.2⟩) fun hk =>
      have h := (hp (Nat.lt_trans Nat.one_lt_two hk)).1
      ⟨Y.str.src_eq_of_le one_le_two h, h, Y.str.tgt_eq_of_le le_rfl h⟩
  refine ⟨twoArrowsSkel k ≫ G, fun a => (hG _).trans ?_⟩
  obtain ⟨⟨a, ha⟩, ha'⟩ := a
  cases a <;> first | rfl | exact absurd rfl ha.1 | exact absurd rfl ha.2

/-- The generating cells of dimension `n` of two composable arrows: all cells but the composite. -/
abbrev TwoGen (n : ℕ) : Type u :=
  {a : TriCell.{u} // a ≠ .path ∧ a.dim = n ∧ a ≠ .long ∧ a ≠ .face}

/-- The generating cells of two composable arrows. -/
def twoArrowsCell (n : ℕ) (e : TwoGen.{u} n) : twoArrows.{u}.carrier := ⟨e.1, e.2.2.2⟩

/-- A cell of two composable arrows, as a cell of a skeleton. -/
def twoSkel (a : TriCell.{u}) (ha : a ≠ .long ∧ a ≠ .face) (h : a.dim < k) :
    (skel twoArrows.{u} k).carrier :=
  ⟨⟨a, ha⟩, by
    obtain ⟨i, hi, h⟩ := (mem_below_triangle_iff a).2 h
    exact ⟨i, hi, Subtype.ext h⟩⟩

/-- The composite in a skeleton of two composable arrows. -/
theorem twoSkel_path (h : 1 < k) : twoSkel.{u} (k := k) .path ⟨nofun, nofun⟩ h =
    (skel twoArrows k).str.comp 0 (twoSkel .fst ⟨nofun, nofun⟩ h)
      (twoSkel .snd ⟨nofun, nofun⟩ h) := by
  refine Subtype.ext (Eq.trans ?_ (subComp_val (isClosedUnder_below twoArrows k) (j := 0)
    (a := twoSkel .fst ⟨nofun, nofun⟩ h) (b := twoSkel .snd ⟨nofun, nofun⟩ h) rfl).symm)
  exact Subtype.ext (subComp_val isClosedUnder_twoArrowCells (j := 0) (a := ⟨.fst, nofun, nofun⟩)
    (b := ⟨.snd, nofun, nofun⟩) rfl).symm

/-- **Two composable arrows are free** on three vertices and two edges. -/
theorem isFreeOn_twoArrows : IsFreeOn twoArrows.{u} twoArrowsCell where
  src_cell n e := by
    obtain ⟨a, h, rfl, h'⟩ := e
    exact Subtype.ext
      ((by decide : ∀ a : TriCell.{u}, TriCell.src (TriCell.level a.dim) a = a) a)
  exists_extension n Y F y hy hb := by
    obtain _ | _ | n := n
    · let y' (a : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 0 ∧ a ≠ .long ∧ a ≠ .face) := y ⟨a, h⟩
      obtain ⟨G, hG⟩ := exists_twoArrows_hom (k := 1) (fun a => match a with
        | .v1 => y' .v1 ⟨nofun, rfl, nofun, nofun⟩
        | .v2 => y' .v2 ⟨nofun, rfl, nofun, nofun⟩
        | _ => y' .v0 ⟨nofun, rfl, nofun, nofun⟩) ⟨hy _, hy _, hy _⟩
          fun h => absurd h (Nat.lt_irrefl 1)
      refine ⟨G, hom_ext isEmptyElim, ?_⟩
      rintro ⟨e, he⟩ a ha
      rw [hG, ha]
      obtain ⟨-, h', -⟩ := he
      cases e <;> first | rfl | exact absurd h' (by decide)
    · let y' (a : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 1 ∧ a ≠ .long ∧ a ≠ .face) := y ⟨a, h⟩
      let x (a : TriCell.{u}) (ha : a ≠ .long ∧ a ≠ .face) (h : a.dim < 1) :=
        F.toFun (twoSkel a ha h)
      have hx (a : TriCell.{u}) (ha) (h : a.dim < 1) : Y.str.src 0 (x a ha h) = x a ha h := by
        refine (F.map_src 0 _).symm.trans (congrArg F.toFun (Subtype.ext (Subtype.ext ?_)))
        obtain ⟨i, hi, ha⟩ := (mem_below_triangle_iff a).2 h
        obtain rfl := Nat.lt_one_iff.1 hi
        exact ha
      have hs (a b c : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 1 ∧ a ≠ .long ∧ a ≠ .face) (hb₁) (hb₂)
          (hc₁) (hc₂) (e : triangle.str.src 0 a = b) (e' : triangle.str.tgt 0 a = c) :
          Y.str.src 1 (y' a h) = y' a h ∧ Y.str.src 0 (y' a h) = x b hb₁ hb₂ ∧
            Y.str.tgt 0 (y' a h) = x c hc₁ hc₂ :=
        ⟨hy _, ((hb 0 ⟨a, h⟩ (twoSkel b hb₁ hb₂) rfl).1 (Subtype.ext e.symm)).symm,
          ((hb 0 ⟨a, h⟩ (twoSkel c hc₁ hc₂) rfl).2 (Subtype.ext e'.symm)).symm⟩
      obtain ⟨G, hG⟩ := exists_twoArrows_hom (k := 2) (fun a => match a with
        | .v0 => x .v0 ⟨nofun, nofun⟩ Nat.one_pos
        | .v1 => x .v1 ⟨nofun, nofun⟩ Nat.one_pos
        | .v2 => x .v2 ⟨nofun, nofun⟩ Nat.one_pos
        | .snd => y' .snd ⟨nofun, rfl, nofun, nofun⟩
        | .path => Y.str.comp 0 (y' .fst ⟨nofun, rfl, nofun, nofun⟩)
            (y' .snd ⟨nofun, rfl, nofun, nofun⟩)
        | _ => y' .fst ⟨nofun, rfl, nofun, nofun⟩) ⟨hx _ _ _, hx _ _ _, hx _ _ _⟩ (fun _ =>
          ⟨hs _ _ _ _ _ _ _ _ rfl rfl, hs _ _ _ _ _ _ _ _ rfl rfl, rfl⟩)
      refine ⟨G, hom_ext fun a => ?_, ?_⟩
      · refine (hG _).trans ?_
        have hd := dim_lt_of_twoArrows a
        obtain ⟨⟨a, ha⟩, ha'⟩ := a
        change a.dim < 1 at hd
        cases a <;> first | rfl | exact absurd hd (by decide)
      · rintro ⟨e, he⟩ a ha
        rw [hG, ha]
        obtain ⟨h, h', h₁, h₂⟩ := he
        cases e <;>
          first | rfl | exact absurd rfl h | exact absurd rfl h₁ | exact absurd h' (by decide)
    · have hd (a : (skel twoArrows.{u} (n + 3)).carrier) :
          (twoArrowsIncl.toFun ((skelVal twoArrows (n + 3)).toFun a)).dim < n + 2 := by
        obtain ⟨⟨a, ha⟩, -⟩ := a
        exact ((by decide : ∀ a : TriCell.{u}, a ≠ .long ∧ a ≠ .face → a.dim ≤ 1) a ha).trans_lt
          (by omega)
      refine ⟨subLift _ (skelVal twoArrows (n + 3)) (fun a => (twoSkel _ a.1.2 (hd a)).2) ≫ F,
        hom_ext fun _ => rfl, ?_⟩
      rintro ⟨e, he⟩ a ha
      exact absurd ((by decide : ∀ a : TriCell.{u}, a ≠ .long ∧ a ≠ .face → a.dim ≤ 1) e he.2.2)
        (by rw [he.2.1]; omega)
  eq_of_eq n Y G G' h h' := by
    refine hom_ext fun a => ?_
    obtain ⟨⟨a, ha⟩, ha'⟩ := a
    obtain hd | hd := Nat.lt_succ_iff_lt_or_eq.1 (dim_lt_of_twoArrows ⟨⟨a, ha⟩, ha'⟩)
    · exact congrArg (fun F : skel twoArrows n ⟶ Y => F.toFun (twoSkel a ha hd)) h
    · by_cases hp : a = .path
      · subst hp
        obtain rfl : n = 1 := hd.symm
        have e := twoSkel_path.{u} Nat.one_lt_two
        refine (congrArg G.toFun e).trans (Eq.trans ?_ (congrArg G'.toFun e).symm)
        rw [G.map_comp 0 _ _ rfl, G'.map_comp 0 _ _ rfl]
        exact congrArg₂ _ (h' ⟨.fst, nofun, rfl, nofun, nofun⟩ _ rfl)
          (h' ⟨.snd, nofun, rfl, nofun, nofun⟩ _ rfl)
      · exact h' ⟨a, hp, hd, ha⟩ _ rfl

end ComplementaryLemmas.OmegaCat
