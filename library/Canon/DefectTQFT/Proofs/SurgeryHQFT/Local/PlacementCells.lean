/-
Copies of a model ball given by their tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Paste
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Placement

/-!
# Copies of a model ball given by their tetrahedra

Systems in one space whose tetrahedra are those of the systems of a model ball, carried by one
map, and tetrahedra that they share are copies of the ball: the points of the open faces show
which faces are glued.

## Main definitions

* `DefectTQFT.ModelBall.Placement.ofCells`: the copies.

## Main results

* `DefectTQFT.TetraSystem.mate_eq_some_of_cell_eq`: faces that share a point of the open face
  are glued.
-/

open Set Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- A point of an open face lies on no other face of its tetrahedron. -/
theorem eq_of_open_face_eq_zero {j l : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map j.succAbove q i = 0).card ≤ 1)
    (hl : stdSimplex.map j.succAbove q l = 0) : l = j :=
  Finset.card_le_one.1 hq _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩) _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩)

/-- A face is free when a point of the open face lies where the free faces lie. -/
theorem mate_eq_none_iff_cell_mem (a : Fin T.card × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1) :
    T.mate a = none ↔ T.cell a.1 (stdSimplex.map a.2.succAbove q) ∈ B := by
  rw [T.mem_boundary _ _ hq]
  constructor
  · exact fun h => ⟨a.2, stdSimplex.map_succAbove_apply_self _ _, h⟩
  · rintro ⟨j, hj, hm⟩
    rwa [eq_of_open_face_eq_zero hq hj] at hm

/-- **Faces that share a point of the open face are glued.** -/
theorem mate_eq_some_of_cell_eq {a b : Fin T.card × Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1)
    (hne : a ≠ b)
    (e : T.cell a.1 (stdSimplex.map a.2.succAbove q) =
      T.cell b.1 (stdSimplex.map b.2.succAbove q)) : T.mate a = some b := by
  rcases T.cell_injective _ _ _ _ hq e with ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, hj', -⟩
  · exact absurd (Prod.ext e₁ (eq_of_open_face_eq_zero hq
      (e₂ ▸ stdSimplex.map_succAbove_apply_self _ _)).symm) hne
  · obtain rfl := eq_of_open_face_eq_zero hq hj
    obtain rfl := eq_of_open_face_eq_zero (card_zero_le_one_face hq) hj'
    exact hm

end TetraSystem

namespace ModelBall

open TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} (M : ModelBall C ι n) {W : Type} [TopologicalSpace W] {B : Set W} {m : ℕ}
  (system : ι → TetraSystem W B) (embed : C(M.space, W))
  (inner : ∀ i, Fin (M.system i).card ↪ Fin (system i).card)
  (outside : ∀ i, Fin m ↪ Fin (system i).card)
  (range_outside : ∀ i, range (outside i) = (range (inner i))ᶜ)
  (cell_inner : ∀ i t y, (system i).cell (inner i t) y = embed ((M.system i).cell t y))
  (cell_outside : ∀ i i' x, (system i).cell (outside i x) = (system i').cell (outside i' x))

include range_outside in
theorem placeFace_injective (i : ι) :
    Function.Injective (M.placeFace i (inner i) (outside i)) := by
  have hne : ∀ s x, inner i s ≠ outside i x := fun s x h =>
    (range_outside i).subset ⟨x, rfl⟩ ⟨s, h⟩
  rintro (k | x) (k' | x') h <;> simp only [placeFace, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
    at h
  · exact congrArg Sum.inl (M.outer_injective i
      (Prod.ext ((inner i).injective h.1) h.2))
  · exact absurd h.1 (hne _ _)
  · exact absurd h.1.symm (hne _ _)
  · exact congrArg Sum.inr (Prod.ext ((outside i).injective h.1) h.2)

include range_outside in
theorem exists_placeFace_or_inner (i : ι) (a : Fin (system i).card × Fin 4) :
    (∃ x, a = M.placeFace i (inner i) (outside i) x) ∨
      ∃ b c, (M.system i).mate b = some c ∧ a = (inner i b.1, b.2) := by
  obtain ⟨t, j⟩ := a
  by_cases h : t ∈ range (inner i)
  · obtain ⟨s, rfl⟩ := h
    cases h : (M.system i).mate (s, j) with
    | none =>
      obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i (s, j)).1 h
      exact Or.inl ⟨Sum.inl k, by simp [placeFace, hk]⟩
    | some b => exact Or.inr ⟨(s, j), b, h, rfl⟩
  · rw [← mem_compl_iff, ← range_outside] at h
    obtain ⟨x, rfl⟩ := h
    exact Or.inl ⟨Sum.inr (x, j), rfl⟩

include cell_inner in
theorem mate_inner_of_cells (i : ι) (a b : Fin (M.system i).card × Fin 4)
    (h : (M.system i).mate a = some b) :
    (system i).mate (inner i a.1, a.2) = some (inner i b.1, b.2) := by
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  refine (system i).mate_eq_some_of_cell_eq hq (fun e => (M.system i).mate_ne a ?_) ?_
  · rwa [show a = b from Prod.ext ((inner i).injective (congrArg Prod.fst e))
      (congrArg Prod.snd e :)] at h ⊢
  · rw [cell_inner, cell_inner, (M.system i).cell_face a b h q]

include cell_inner cell_outside in
theorem cell_placeFace (i i' : ι) (x : Fin n ⊕ (Fin m × Fin 4)) (q : stdSimplex ℝ (Fin 3)) :
    (system i).cell (M.placeFace i (inner i) (outside i) x).1
        (stdSimplex.map (M.placeFace i (inner i) (outside i) x).2.succAbove q) =
      (system i').cell (M.placeFace i' (inner i') (outside i') x).1
        (stdSimplex.map (M.placeFace i' (inner i') (outside i') x).2.succAbove q) := by
  rcases x with k | x
  · simp only [placeFace, Sum.elim_inl, cell_inner]
    exact congrArg embed (M.cell_outer i i' k q)
  · exact congrArg (fun f : C(stdSimplex ℝ (Fin 4), W) => f (stdSimplex.map x.2.succAbove q))
      (cell_outside i i' x.1)

open Classical in
/-- The gluing of the placed faces, read in one of the systems. -/
def glueOf (i₀ : ι) (x : Fin n ⊕ (Fin m × Fin 4)) : Option (Fin n ⊕ (Fin m × Fin 4)) :=
  if h : ∃ y, (system i₀).mate (M.placeFace i₀ (inner i₀) (outside i₀) x) =
    some (M.placeFace i₀ (inner i₀) (outside i₀) y) then some h.choose else none

include range_outside cell_inner cell_outside in
theorem mate_placeFace (i₀ i : ι) (x : Fin n ⊕ (Fin m × Fin 4)) :
    (system i).mate (M.placeFace i (inner i) (outside i) x) =
      (M.glueOf system inner outside i₀ x).map (M.placeFace i (inner i) (outside i)) := by
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one (M.placeFace i₀ (inner i₀) (outside i₀) x).2
  have hcell := fun y => M.cell_placeFace system embed inner outside cell_inner cell_outside i i₀ y q
  rw [glueOf]
  split_ifs with h
  · refine (system i).mate_eq_some_of_cell_eq (card_zero_le_one_face hq) (fun e => ?_) ?_
    · have hy := h.choose_spec
      rw [← M.placeFace_injective system inner outside range_outside i e] at hy
      exact (system i₀).mate_ne _ hy
    · rw [hcell, hcell]
      exact (system i₀).cell_face _ _ h.choose_spec q
  · have hnone : (system i₀).mate (M.placeFace i₀ (inner i₀) (outside i₀) x) = none := by
      cases hm : (system i₀).mate (M.placeFace i₀ (inner i₀) (outside i₀) x) with
      | none => rfl
      | some b =>
        rcases M.exists_placeFace_or_inner system inner outside range_outside i₀ b with
          ⟨y, rfl⟩ | ⟨b', c, hb', rfl⟩
        · exact absurd ⟨y, hm⟩ h
        have h₁ := (system i₀).mate_symm _ _ hm
        rw [M.mate_inner_of_cells system embed inner cell_inner i₀ b' c hb'] at h₁
        rcases x with k | x
        · simp only [placeFace, Sum.elim_inl, Option.some.injEq, Prod.mk.injEq] at h₁
          have := (M.system i₀).mate_symm _ _ hb'
          rw [show c = M.outer i₀ k from Prod.ext ((inner i₀).injective h₁.1) h₁.2,
            (M.mate_eq_none_iff i₀ _).2 ⟨k, rfl⟩] at this
          simp at this
        · exact absurd (congrArg Prod.fst (Option.some.inj h₁))
            fun e => (range_outside i₀).subset ⟨x.1, rfl⟩ ⟨c.1, e⟩
    rw [Option.map_none, (system i).mate_eq_none_iff_cell_mem _ (card_zero_le_one_face hq), hcell]
    exact ((system i₀).mate_eq_none_iff_cell_mem _ hq).1 hnone

/-- **Copies of a model ball given by their tetrahedra.** -/
def Placement.ofCells (i₀ : ι)
    (injOn_embed : InjOn embed (Subtype.val ⁻¹' interior M.space))
    (embed_notMem : ∀ y : M.space, (y : ℝ × ℝ × ℝ) ∈ interior M.space → embed y ∉ B)
    (positive_inner : ∀ i t, (system i).positive (inner i t) = (M.system i).positive t)
    (positive_outside : ∀ i i' x,
      (system i).positive (outside i x) = (system i').positive (outside i' x))
    (data : ∀ i, (system i).DualData C)
    (obj_inner : ∀ i t j, (data i).obj (inner i t, j) = (M.data i).obj (t, j))
    (coupon_inner : ∀ i t, Arrow.mk ((data i).coupon (inner i t)) =
      Arrow.mk ((M.data i).coupon t))
    (obj_outside : ∀ i i' x j, (data i).obj (outside i x, j) = (data i').obj (outside i' x, j))
    (coupon_outside : ∀ i i' x, Arrow.mk ((data i).coupon (outside i x)) =
      Arrow.mk ((data i').coupon (outside i' x))) :
    M.Placement W B m where
  system := system
  embed := embed
  injOn_embed := injOn_embed
  embed_notMem := embed_notMem
  inner := inner
  outside := outside
  range_outside := range_outside
  cell_inner := cell_inner
  positive_inner := positive_inner
  cell_outside := cell_outside
  positive_outside := positive_outside
  mate_inner := M.mate_inner_of_cells system embed inner cell_inner
  glue := M.glueOf system inner outside i₀
  mate_place := M.mate_placeFace system embed inner outside range_outside cell_inner cell_outside i₀
  data := data
  obj_inner := obj_inner
  coupon_inner := coupon_inner
  obj_outside := obj_outside
  coupon_outside := coupon_outside

end ModelBall

end DefectTQFT

end
