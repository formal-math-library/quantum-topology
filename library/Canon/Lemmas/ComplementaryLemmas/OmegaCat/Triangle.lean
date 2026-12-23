import Canon.Lemmas.ComplementaryLemmas.OmegaCat.FreeCells
import Mathlib.Data.Fintype.Basic

/-!
# The oriented triangle

The oriented triangle is the strict ω-category with three objects `0`, `1`, `2`, arrows `0 → 1`,
`1 → 2` and `0 → 2`, and a `2`-cell from the arrow `0 → 2` to the composite of the other two. It is
free on these seven cells; its only other cell is the composite.

## Main definitions

* `ComplementaryLemmas.OmegaCat.triangle`: the oriented triangle.
* `ComplementaryLemmas.OmegaCat.triangleCell`: the seven cells on which it is free.

## Main results

* `ComplementaryLemmas.OmegaCat.isFreeOn_triangle`
-/

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.OmegaCat

/-- The cells of the oriented triangle: its vertices, the arrows `0 → 1`, `1 → 2` and `0 → 2`, the
composite `0 → 1 → 2` and the `2`-cell. -/
inductive TriCell : Type u
  /-- The vertex `0`. -/
  | v0
  /-- The vertex `1`. -/
  | v1
  /-- The vertex `2`. -/
  | v2
  /-- The arrow `0 → 1`. -/
  | fst
  /-- The arrow `1 → 2`. -/
  | snd
  /-- The arrow `0 → 2`. -/
  | long
  /-- The composite `0 → 1 → 2`. -/
  | path
  /-- The `2`-cell. -/
  | face
  deriving DecidableEq

namespace TriCell

/-- A property of all cells of the triangle is a property of eight cells. -/
theorem forall_iff {p : TriCell.{u} → Prop} : (∀ a, p a) ↔
    p .v0 ∧ p .v1 ∧ p .v2 ∧ p .fst ∧ p .snd ∧ p .long ∧ p .path ∧ p .face :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩, fun ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ a => by
    cases a <;> assumption⟩

instance {p : TriCell.{u} → Prop} [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff _ forall_iff.symm

/-- The cells of the triangle are finite in number. -/
instance : Finite TriCell.{u} :=
  Finite.of_surjective ![v0, v1, v2, fst, snd, long, path, face] fun a => by
    cases a
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

/-- Sources in the triangle, in dimensions `0`, `1` and more. -/
def src : Fin 3 → TriCell.{u} → TriCell.{u}
  | 0, .v0 => .v0
  | 0, .v1 => .v1
  | 0, .v2 => .v2
  | 0, .snd => .v1
  | 0, _ => .v0
  | 1, .face => .long
  | _, a => a

/-- Targets in the triangle, in dimensions `0`, `1` and more. -/
def tgt : Fin 3 → TriCell.{u} → TriCell.{u}
  | 0, .v0 => .v0
  | 0, .v1 => .v1
  | 0, .v2 => .v2
  | 0, .fst => .v1
  | 0, _ => .v2
  | 1, .face => .path
  | _, a => a

/-- Composites in the triangle: the only one that is not forced is `0 → 1 → 2`. -/
def comp (j : Fin 3) (a b : TriCell.{u}) : TriCell.{u} :=
  if src j a = a then b else if src j b = b then a else .path

/-- The dimension `j`, where all dimensions above `1` are identified. -/
def level : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- The order of the dimensions. -/
theorem level_lt {i j : ℕ} (h : i < j) : level i < level j ∨ level j = 2 := by
  obtain _ | _ | i := i <;> obtain _ | _ | j := j <;> first | omega | simp [level]

/-- The order of the dimensions. -/
theorem level_le {i j : ℕ} (h : i ≤ j) : level i ≤ level j := by
  obtain _ | _ | i := i <;> obtain _ | _ | j := j <;> first | omega | simp [level]

end TriCell

open TriCell in
/-- The oriented triangle. -/
def triangle : OmegaCat.{u} :=
  ⟨TriCell, .of
      (src := fun j => src (level j))
      (tgt := fun j => tgt (level j))
      (comp := fun j => comp (level j))
      (exists_dim := fun _ => ⟨2, rfl⟩)
      (bdry_low := fun i j a h => (by decide +kernel : ∀ (i j : Fin 3) (_ : i < j ∨ j = 2)
        (a : TriCell.{u}), src i (src j a) = src i a ∧ src i (tgt j a) = src i a ∧
          tgt i (src j a) = tgt i a ∧ tgt i (tgt j a) = tgt i a) _ _ (level_lt h) a)
      (bdry_high := fun i j a h => (by decide +kernel : ∀ (i j : Fin 3) (_ : i ≤ j)
        (a : TriCell.{u}), src j (src i a) = src i a ∧ tgt j (src i a) = src i a ∧
          src j (tgt i a) = tgt i a ∧ tgt j (tgt i a) = tgt i a) _ _ (level_le h) a)
      (bdry_comp := fun j a b => (by decide +kernel : ∀ (j : Fin 3) (a b : TriCell.{u}),
        tgt j a = src j b → src j (comp j a b) = src j a ∧ tgt j (comp j a b) = tgt j b) _ a b)
      (bdry_comp_high := fun i j a b h => (by decide +kernel : ∀ (i j : Fin 3) (_ : j < i ∨ i = 2)
        (a b : TriCell.{u}), tgt j a = src j b → src i (comp j a b) = comp j (src i a) (src i b) ∧
          tgt i (comp j a b) = comp j (tgt i a) (tgt i b)) _ _ (level_lt h) a b)
      (id_comp := fun j a => (by decide +kernel : ∀ (j : Fin 3) (a : TriCell.{u}),
        comp j (src j a) a = a) _ a)
      (comp_id := fun j a => (by decide +kernel : ∀ (j : Fin 3) (a : TriCell.{u}),
        comp j a (tgt j a) = a) _ a)
      (assoc := fun j a b c => (by decide +kernel : ∀ (j : Fin 3) (a b c : TriCell.{u}),
        tgt j a = src j b → tgt j b = src j c → comp j (comp j a b) c = comp j a (comp j b c))
          _ a b c)
      (interchange := fun i j a b c d h => (by decide +kernel : ∀ (i j : Fin 3) (_ : i < j ∨ j = 2)
        (a b c d : TriCell.{u}), tgt j a = src j b → tgt j c = src j d → tgt i a = src i c →
          comp i (comp j a b) (comp j c d) = comp j (comp i a c) (comp i b d))
            _ _ (level_lt h) a b c d)⟩

/-- The dimension of a cell of the triangle. -/
def TriCell.dim : TriCell.{u} → ℕ
  | .v0 | .v1 | .v2 => 0
  | .fst | .snd | .long | .path => 1
  | .face => 2

/-- The skeleta of the triangle. -/
theorem mem_below_triangle_iff {k : ℕ} (a : TriCell.{u}) : a ∈ below triangle k ↔ a.dim < k := by
  constructor
  · rintro ⟨i, hi, ha⟩
    refine lt_of_le_of_lt ?_ hi
    change TriCell.src (TriCell.level i) a = a at ha
    revert ha
    obtain _ | _ | i := i
    · exact (by decide : ∀ a : TriCell.{u}, TriCell.src 0 a = a → a.dim ≤ 0) a
    · exact (by decide : ∀ a : TriCell.{u}, TriCell.src 1 a = a → a.dim ≤ 1) a
    · exact fun _ => ((by decide : ∀ a : TriCell.{u}, a.dim ≤ 2) a).trans (Nat.le_add_left 2 i)
  · intro h
    refine ⟨a.dim, h, ?_⟩
    exact (by decide : ∀ a : TriCell.{u}, TriCell.src (TriCell.level a.dim) a = a) a

section Hom

variable {Y : OmegaCat.{u}} {k : ℕ} (g : TriCell.{u} → Y.carrier)

/-- A map of the cells of the triangle preserves sources and targets if it does so for the seven
generating cells. -/
theorem triangle_map_src_tgt
    (h₀ : Y.str.src 0 (g .v0) = g .v0 ∧ Y.str.src 0 (g .v1) = g .v1 ∧ Y.str.src 0 (g .v2) = g .v2)
    (h₁ : 1 < k → (Y.str.src 1 (g .fst) = g .fst ∧ Y.str.src 0 (g .fst) = g .v0 ∧
        Y.str.tgt 0 (g .fst) = g .v1) ∧
      (Y.str.src 1 (g .snd) = g .snd ∧ Y.str.src 0 (g .snd) = g .v1 ∧
        Y.str.tgt 0 (g .snd) = g .v2) ∧
      (Y.str.src 1 (g .long) = g .long ∧ Y.str.src 0 (g .long) = g .v0 ∧
        Y.str.tgt 0 (g .long) = g .v2) ∧ g .path = Y.str.comp 0 (g .fst) (g .snd))
    (h₂ : 2 < k → Y.str.src 2 (g .face) = g .face ∧ Y.str.src 1 (g .face) = g .long ∧
      Y.str.tgt 1 (g .face) = g .path) (a : TriCell.{u}) (ha : a.dim < k) (j : ℕ) :
    g (TriCell.src (TriCell.level j) a) = Y.str.src j (g a) ∧
      g (TriCell.tgt (TriCell.level j) a) = Y.str.tgt j (g a) := by
  have high {i : ℕ} {x : Y.carrier} (hx : Y.str.src i x = x) {j : ℕ} (hj : i ≤ j) :
      x = Y.str.src j x ∧ x = Y.str.tgt j x :=
    ⟨(Y.str.src_eq_of_le hj hx).symm, (Y.str.tgt_eq_of_le hj hx).symm⟩
  have arrow {x f y : Y.carrier}
      (hf : Y.str.src 1 f = f ∧ Y.str.src 0 f = x ∧ Y.str.tgt 0 f = y) :
      (x = Y.str.src 0 f ∧ y = Y.str.tgt 0 f) ∧
        ∀ j, f = Y.str.src (j + 1) f ∧ f = Y.str.tgt (j + 1) f :=
    ⟨⟨hf.2.1.symm, hf.2.2.symm⟩, fun j => high hf.1 (Nat.le_add_left 1 j)⟩
  cases a with
  | v0 => obtain _ | _ | j := j <;> exact high h₀.1 (Nat.zero_le _)
  | v1 => obtain _ | _ | j := j <;> exact high h₀.2.1 (Nat.zero_le _)
  | v2 => obtain _ | _ | j := j <;> exact high h₀.2.2 (Nat.zero_le _)
  | fst =>
    have h := arrow (h₁ ha).1
    obtain _ | _ | j := j
    exacts [h.1, h.2 0, h.2 (j + 1)]
  | snd =>
    have h := arrow (h₁ ha).2.1
    obtain _ | _ | j := j
    exacts [h.1, h.2 0, h.2 (j + 1)]
  | long =>
    have h := arrow (h₁ ha).2.2.1
    obtain _ | _ | j := j
    exacts [h.1, h.2 0, h.2 (j + 1)]
  | path =>
    obtain ⟨⟨f₁, f₂, f₃⟩, ⟨s₁, s₂, s₃⟩, -, hp⟩ := h₁ ha
    have e : Y.str.tgt 0 (g .fst) = Y.str.src 0 (g .snd) := f₃.trans s₂.symm
    obtain ⟨e₁, e₂⟩ := Y.str.bdry_comp 0 _ _ e
    have hp' : Y.str.src 1 (g .path) = g .path ∧ Y.str.src 0 (g .path) = g .v0 ∧
        Y.str.tgt 0 (g .path) = g .v2 := by
      rw [hp, e₁, e₂, (Y.str.bdry_comp_high 1 0 _ _ Nat.one_pos e).1, f₁, s₁]
      exact ⟨rfl, f₂, s₃⟩
    have h := arrow hp'
    obtain _ | _ | j := j
    exacts [h.1, h.2 0, h.2 (j + 1)]
  | face =>
    obtain ⟨c₁, c₂, c₃⟩ := h₂ ha
    obtain ⟨-, -, ⟨-, l₂, l₃⟩, -⟩ := h₁ (Nat.lt_trans Nat.one_lt_two ha)
    obtain _ | _ | j := j
    · refine ⟨?_, ?_⟩
      · rw [← Y.str.src_src_of_lt Nat.one_pos, c₂, l₂]; rfl
      · rw [← Y.str.tgt_src_of_lt Nat.one_pos, c₂, l₃]; rfl
    · exact ⟨c₂.symm, c₃.symm⟩
    · exact high c₁ (Nat.le_add_left 2 j)

/-- Two cells of the triangle that meet have a trivial composite, or they are the arrows `0 → 1` and
`1 → 2`. -/
theorem TriCell.meet : ∀ (j : Fin 3) (a b : TriCell.{u}), TriCell.tgt j a = TriCell.src j b →
    (a = TriCell.src j b ∧ TriCell.comp j a b = b) ∨
      (b = TriCell.tgt j a ∧ TriCell.comp j a b = a) ∨ (j = 0 ∧ a = .fst ∧ b = .snd) := by
  decide +kernel

/-- The strict ω-functor on a skeleton of the triangle with given values on the generating cells. -/
theorem exists_triangle_hom
    (h₀ : Y.str.src 0 (g .v0) = g .v0 ∧ Y.str.src 0 (g .v1) = g .v1 ∧ Y.str.src 0 (g .v2) = g .v2)
    (h₁ : 1 < k → (Y.str.src 1 (g .fst) = g .fst ∧ Y.str.src 0 (g .fst) = g .v0 ∧
        Y.str.tgt 0 (g .fst) = g .v1) ∧
      (Y.str.src 1 (g .snd) = g .snd ∧ Y.str.src 0 (g .snd) = g .v1 ∧
        Y.str.tgt 0 (g .snd) = g .v2) ∧
      (Y.str.src 1 (g .long) = g .long ∧ Y.str.src 0 (g .long) = g .v0 ∧
        Y.str.tgt 0 (g .long) = g .v2) ∧ g .path = Y.str.comp 0 (g .fst) (g .snd))
    (h₂ : 2 < k → Y.str.src 2 (g .face) = g .face ∧ Y.str.src 1 (g .face) = g .long ∧
      Y.str.tgt 1 (g .face) = g .path) :
    ∃ G : skel triangle k ⟶ Y, ∀ a, G.toFun a = g ((skelVal triangle k).toFun a) := by
  have hd (a : (skel triangle.{u} k).carrier) : ((skelVal triangle k).toFun a).dim < k :=
    (mem_below_triangle_iff _).1 a.2
  refine ⟨⟨fun a => g ((skelVal triangle k).toFun a),
    fun j a => (triangle_map_src_tgt g h₀ h₁ h₂ _ (hd a) j).1,
    fun j a => (triangle_map_src_tgt g h₀ h₁ h₂ _ (hd a) j).2, fun j a b h => ?_⟩, fun _ => rfl⟩
  have h' : triangle.str.tgt j ((skelVal triangle k).toFun a) =
      triangle.str.src j ((skelVal triangle k).toFun b) := by
    rw [← Hom.map_tgt, h, Hom.map_src]
  refine (congrArg g ((skelVal triangle k).map_comp j a b h)).trans ?_
  beta_reduce
  obtain ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, ea, eb⟩ := TriCell.meet _ _ _ h'
  · refine (congrArg g e').trans ((Y.str.comp_eq_right ?_).symm)
    exact (congrArg g e).trans (triangle_map_src_tgt g h₀ h₁ h₂ _ (hd b) j).1
  · refine (congrArg g e').trans ((Y.str.comp_eq_left ?_).symm)
    exact ((congrArg g e).trans (triangle_map_src_tgt g h₀ h₁ h₂ _ (hd a) j).2).symm
  · obtain rfl : j = 0 := by
      obtain _ | _ | j := j
      · rfl
      · exact absurd e (by decide : (1 : Fin 3) ≠ 0)
      · exact absurd e (by decide : (2 : Fin 3) ≠ 0)
    have hk := hd a
    rw [ea] at hk
    rw [ea, eb]
    exact (h₁ hk).2.2.2

end Hom

/-- The generating cells of dimension `n` of the triangle: all cells but the composite. -/
abbrev TriGen (n : ℕ) : Type u := {a : TriCell.{u} // a ≠ .path ∧ a.dim = n}

/-- The generating cells of the triangle. -/
def triangleCell (n : ℕ) (e : TriGen.{u} n) : triangle.{u}.carrier := e.1

/-- A cell of the triangle, as a cell of a skeleton. -/
def triSkel {k : ℕ} (a : TriCell.{u}) (h : a.dim < k) : (skel triangle.{u} k).carrier :=
  ⟨a, (mem_below_triangle_iff a).2 h⟩

/-- The composite in a skeleton of the triangle. -/
theorem triSkel_path {k : ℕ} (h : 1 < k) : triSkel.{u} (k := k) .path h =
    (skel triangle k).str.comp 0 (triSkel .fst h) (triSkel .snd h) :=
  Subtype.ext (subComp_val (isClosedUnder_below triangle k) (j := 0) (a := triSkel .fst h)
    (b := triSkel .snd h) rfl).symm

/-- **The oriented triangle is free** on its vertices, its three edges and its `2`-cell. -/
theorem isFreeOn_triangle : IsFreeOn triangle.{u} triangleCell where
  src_cell n e := by
    obtain ⟨a, h, rfl⟩ := e
    exact (by decide : ∀ a : TriCell.{u}, TriCell.src (TriCell.level a.dim) a = a) a
  exists_extension n Y F y hy hb := by
    obtain _ | _ | _ | n := n
    · let y' (a : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 0) := y ⟨a, h⟩
      obtain ⟨G, hG⟩ := exists_triangle_hom (k := 1) (fun a => match a with
        | .v1 => y' .v1 ⟨nofun, rfl⟩
        | .v2 => y' .v2 ⟨nofun, rfl⟩
        | _ => y' .v0 ⟨nofun, rfl⟩) ⟨hy _, hy _, hy _⟩ (fun h => absurd h (Nat.lt_irrefl 1))
          fun h => absurd h (by decide)
      refine ⟨G, hom_ext isEmptyElim, ?_⟩
      rintro ⟨e, he⟩ a ha
      rw [hG, ha]
      obtain ⟨h, h'⟩ := he
      cases e <;> first | rfl | exact absurd h' (by decide)
    · let y' (a : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 1) := y ⟨a, h⟩
      let x (a : TriCell.{u}) (h : a.dim < 1) := F.toFun (triSkel a h)
      have hx (a : TriCell.{u}) (h : a.dim < 1) : Y.str.src 0 (x a h) = x a h := by
        refine (F.map_src 0 _).symm.trans (congrArg F.toFun (Subtype.ext ?_))
        obtain ⟨i, hi, ha⟩ := (mem_below_triangle_iff a).2 h
        obtain rfl := Nat.lt_one_iff.1 hi
        exact ha
      have hs (a b c : TriCell.{u}) (h : a ≠ .path ∧ a.dim = 1) (hb' : b.dim < 1) (hc : c.dim < 1)
          (e : triangle.str.src 0 a = b) (e' : triangle.str.tgt 0 a = c) :
          Y.str.src 1 (y' a h) = y' a h ∧ Y.str.src 0 (y' a h) = x b hb' ∧
            Y.str.tgt 0 (y' a h) = x c hc :=
        ⟨hy _, ((hb 0 ⟨a, h⟩ (triSkel b hb') rfl).1 e.symm).symm,
          ((hb 0 ⟨a, h⟩ (triSkel c hc) rfl).2 e'.symm).symm⟩
      obtain ⟨G, hG⟩ := exists_triangle_hom (k := 2) (fun a => match a with
        | .v0 => x .v0 Nat.one_pos
        | .v1 => x .v1 Nat.one_pos
        | .v2 => x .v2 Nat.one_pos
        | .snd => y' .snd ⟨nofun, rfl⟩
        | .long => y' .long ⟨nofun, rfl⟩
        | .path => Y.str.comp 0 (y' .fst ⟨nofun, rfl⟩) (y' .snd ⟨nofun, rfl⟩)
        | _ => y' .fst ⟨nofun, rfl⟩) ⟨hx _ _, hx _ _, hx _ _⟩ (fun _ =>
          ⟨hs _ _ _ _ _ _ rfl rfl, hs _ _ _ _ _ _ rfl rfl, hs _ _ _ _ _ _ rfl rfl, rfl⟩)
          fun h => absurd h (Nat.lt_irrefl 2)
      refine ⟨G, hom_ext fun a => ?_, ?_⟩
      · refine (hG _).trans ?_
        obtain ⟨a, ha'⟩ := a
        have ha := (mem_below_triangle_iff a).1 ha'
        cases a <;> first | rfl | exact absurd ha (by decide)
      · rintro ⟨e, he⟩ a ha
        rw [hG, ha]
        obtain ⟨h, h'⟩ := he
        cases e <;> first | rfl | exact absurd rfl h | exact absurd h' (by decide)
    · let x (a : TriCell.{u}) (h : a.dim < 2) := F.toFun (triSkel a h)
      have hx (a : TriCell.{u}) (h : a.dim < 2) (j : ℕ) :
          Y.str.src j (x a h) = F.toFun ((skel triangle 2).str.src j (triSkel a h)) ∧
            Y.str.tgt j (x a h) = F.toFun ((skel triangle 2).str.tgt j (triSkel a h)) :=
        ⟨(F.map_src j _).symm, (F.map_tgt j _).symm⟩
      have hs (a b c : TriCell.{u}) (h : a.dim < 2) (hb' : b.dim < 2) (hc : c.dim < 2)
          (e : triangle.str.src 1 a = a ∧ triangle.str.src 0 a = b ∧ triangle.str.tgt 0 a = c) :
          Y.str.src 1 (x a h) = x a h ∧ Y.str.src 0 (x a h) = x b hb' ∧
            Y.str.tgt 0 (x a h) = x c hc :=
        ⟨(hx a h 1).1.trans (congrArg F.toFun (Subtype.ext e.1)),
          (hx a h 0).1.trans (congrArg F.toFun (Subtype.ext e.2.1)),
          (hx a h 0).2.trans (congrArg F.toFun (Subtype.ext e.2.2))⟩
      have h1 := Nat.one_lt_two
      obtain ⟨G, hG⟩ := exists_triangle_hom (k := 3) (fun a => match a with
        | .v0 => x .v0 Nat.two_pos
        | .v1 => x .v1 Nat.two_pos
        | .v2 => x .v2 Nat.two_pos
        | .fst => x .fst h1
        | .snd => x .snd h1
        | .long => x .long h1
        | .path => x .path h1
        | .face => y ⟨.face, nofun, rfl⟩)
        ⟨(hs .v0 .v0 .v0 _ _ Nat.two_pos ⟨rfl, rfl, rfl⟩).2.1,
          (hs .v1 .v1 .v1 _ _ Nat.two_pos ⟨rfl, rfl, rfl⟩).2.1,
          (hs .v2 .v2 .v2 _ _ Nat.two_pos ⟨rfl, rfl, rfl⟩).2.1⟩
        (fun _ => ⟨hs _ _ _ _ _ _ ⟨rfl, rfl, rfl⟩, hs _ _ _ _ _ _ ⟨rfl, rfl, rfl⟩,
          hs _ _ _ _ _ _ ⟨rfl, rfl, rfl⟩, (congrArg F.toFun (triSkel_path h1)).trans
            (F.map_comp 0 _ _ rfl)⟩)
        fun _ => ⟨hy _, ((hb 1 ⟨.face, nofun, rfl⟩ (triSkel .long h1) rfl).1 rfl).symm,
          ((hb 1 ⟨.face, nofun, rfl⟩ (triSkel .path h1) rfl).2 rfl).symm⟩
      refine ⟨G, hom_ext fun a => ?_, ?_⟩
      · refine (hG _).trans ?_
        obtain ⟨a, ha'⟩ := a
        have ha := (mem_below_triangle_iff a).1 ha'
        cases a <;> first | rfl | exact absurd ha (by decide)
      · rintro ⟨e, he⟩ a ha
        rw [hG, ha]
        obtain ⟨h, h'⟩ := he
        cases e <;> first | rfl | exact absurd h' (by decide)
    · have hd (a : TriCell.{u}) : a.dim < n + 3 :=
        ((by decide : ∀ a : TriCell.{u}, a.dim ≤ 2) a).trans_lt (by omega)
      refine ⟨subLift _ (skelVal triangle (n + 4))
        (fun _ => (mem_below_triangle_iff _).2 (hd _)) ≫ F, hom_ext fun _ => rfl, ?_⟩
      rintro ⟨e, he⟩ a ha
      exact absurd (hd e) (by rw [he.2]; exact Nat.lt_irrefl _)
  eq_of_eq n Y G G' h h' := by
    refine hom_ext fun a => ?_
    have ha : ((skelVal triangle (n + 1)).toFun a).dim < n + 1 := (mem_below_triangle_iff _).1 a.2
    obtain ha' | ha' := Nat.lt_succ_iff_lt_or_eq.1 ha
    · exact congrArg (fun F : skel triangle n ⟶ Y => F.toFun (triSkel _ ha')) h
    · by_cases hp : (skelVal triangle (n + 1)).toFun a = .path
      · obtain rfl : n = 1 := by rw [← ha', hp]; rfl
        have e : a = triSkel .path Nat.one_lt_two := Subtype.ext hp
        rw [e, triSkel_path, G.map_comp 0 _ _ rfl, G'.map_comp 0 _ _ rfl]
        exact congrArg₂ _ (h' ⟨.fst, nofun, rfl⟩ _ rfl) (h' ⟨.snd, nofun, rfl⟩ _ rfl)
      · exact h' ⟨_, hp, ha'⟩ a rfl

end ComplementaryLemmas.OmegaCat
