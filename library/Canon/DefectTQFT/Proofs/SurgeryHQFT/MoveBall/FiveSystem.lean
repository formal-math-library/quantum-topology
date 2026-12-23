/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Pattern
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveBall

/-!
# The two systems of five cells

Five tetrahedra in a compact set of space, each named by the vertex of the simplex on five that it
misses, make the two sides of a move when on each side they are identified by their five
coordinates and cover the set, and the two sides agree on the frontier.  They are then two systems
with one numbering of the free faces, labelled by degrees on the pairs of the five vertices, and
what remains of the ball of the move is stated on the five cells.

## Main definitions

* `DefectTQFT.MoveBall.FiveCells`: the five cells.
* `DefectTQFT.MoveBall.FiveCells.system`, `DefectTQFT.MoveBall.FiveCells.outer`: the systems and
  the numbering of their free faces.
* `DefectTQFT.MoveBall.FiveCells.labelling`: the labelling by degrees on the five vertices.

## Main results

* `DefectTQFT.MoveBall.FiveCells.isInnerRegular`: regularity read on the cells.
* `DefectTQFT.MoveBall.FiveCells.hasMoveBall`: the ball of the move.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Filter
open RibbonGraphB DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open ModelBall (point point_apply point_apply_self point_injective point_face_comm)
open TetraSystem (inward succAbove_place succAbove_place_comm place_succAbove)

/-- The vertices missed on a side: those of `P` on the first side, the others on the second. -/
def sideSet (P : Finset (Fin 5)) (i : Bool) : Finset (Fin 5) :=
  bif i then Pᶜ else P

theorem mem_sideSet_not {P : Finset (Fin 5)} {i : Bool} {l : Fin 5} :
    l ∈ sideSet P (!i) ↔ l ∉ sideSet P i := by
  cases i <;> simp [sideSet]

/-- The sign of the cell that misses `l` on a side: the signs alternate with `l` and are opposite
on the two sides. -/
def cellSign (σ i : Bool) (l : Fin 5) : Bool :=
  xor σ (bif i then decide (Odd (l : ℕ)) else decide (Even (l : ℕ)))

/-- **Five cells of a move**: on each side they cover the set and are identified by their five
coordinates, the frontier is where a coordinate missed on the other side vanishes, and on the
frontier equal points of the two sides are those with equal coordinates. -/
structure FiveCells (K : Set (ℝ × ℝ × ℝ)) (P : Finset (Fin 5)) where
  /-- The cell that misses a vertex. -/
  cell : Fin 5 → C(stdSimplex ℝ (Fin 4), K)
  cell_eq_iff : ∀ i, ∀ l ∈ sideSet P i, ∀ l' ∈ sideSet P i, ∀ y y',
    cell l y = cell l' y' ↔ point l y = point l' y'
  exists_cell : ∀ i, ∀ x, ∃ l ∈ sideSet P i, ∃ y, cell l y = x
  mem_frontier_iff : ∀ i, ∀ l ∈ sideSet P i, ∀ y,
    (cell l y : ℝ × ℝ × ℝ) ∈ frontier K ↔ ∃ m ∉ sideSet P i, point l y m = 0
  cell_eq_of_point_eq : ∀ l ∈ P, ∀ l' ∉ P, ∀ y y', point l y = point l' y' → cell l y = cell l' y'
  point_eq_of_cell_eq : ∀ l ∈ P, ∀ l' ∉ P, ∀ y y', cell l y = cell l' y' →
    (cell l y : ℝ × ℝ × ℝ) ∈ frontier K → point l y = point l' y'

/-- The vertices missed on a side, in increasing order. -/
def missed (P : Finset (Fin 5)) (i : Bool) : Fin (sideSet P i).card ↪o Fin 5 :=
  (sideSet P i).orderEmbOfFin rfl

theorem missed_mem (P : Finset (Fin 5)) (i : Bool) (t : Fin (sideSet P i).card) :
    missed P i t ∈ sideSet P i :=
  Finset.orderEmbOfFin_mem _ _ _

theorem range_missed (P : Finset (Fin 5)) (i : Bool) : range (missed P i) = sideSet P i :=
  Finset.range_orderEmbOfFin _ _

/-- The number of a vertex among those missed on its side. -/
def slot {P : Finset (Fin 5)} {i : Bool} {l : Fin 5} (h : l ∈ sideSet P i) :
    Fin (sideSet P i).card :=
  ((sideSet P i).orderIsoOfFin rfl).symm ⟨l, h⟩

theorem missed_slot {P : Finset (Fin 5)} {i : Bool} {l : Fin 5} (h : l ∈ sideSet P i) :
    missed P i (slot h) = l := by
  rw [missed, slot, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem slot_missed {P : Finset (Fin 5)} {i : Bool} {t : Fin (sideSet P i).card}
    (h : missed P i t ∈ sideSet P i) : slot h = t :=
  (missed P i).injective (missed_slot h)

/-- The two ends of a free face: the vertices missed by its two cells. -/
def freeEnd (P : Finset (Fin 5)) (i : Bool) (k : Fin (P ×ˢ Pᶜ).card) : Fin 5 :=
  bif i then ((P ×ˢ Pᶜ).equivFin.symm k).1.2 else ((P ×ˢ Pᶜ).equivFin.symm k).1.1

theorem freeEnd_mem (P : Finset (Fin 5)) (i : Bool) (k : Fin (P ×ˢ Pᶜ).card) :
    freeEnd P i k ∈ sideSet P i := by
  have := Finset.mem_product.1 ((P ×ˢ Pᶜ).equivFin.symm k).2
  cases i
  · exact this.1
  · exact this.2

theorem freeEnd_not_mem (P : Finset (Fin 5)) (i : Bool) (k : Fin (P ×ˢ Pᶜ).card) :
    freeEnd P (!i) k ∉ sideSet P i :=
  mem_sideSet_not.1 (freeEnd_mem P (!i) k)

theorem freeEnd_ne (P : Finset (Fin 5)) (i : Bool) (k : Fin (P ×ˢ Pᶜ).card) :
    freeEnd P (!i) k ≠ freeEnd P i k :=
  fun e => freeEnd_not_mem P i k (e ▸ freeEnd_mem P i k)

theorem exists_freeEnd {P : Finset (Fin 5)} {i : Bool} {l m : Fin 5} (hl : l ∈ sideSet P i)
    (hm : m ∉ sideSet P i) : ∃ k, freeEnd P i k = l ∧ freeEnd P (!i) k = m := by
  cases i
  · refine ⟨(P ×ˢ Pᶜ).equivFin ⟨(l, m), Finset.mem_product.2 ⟨hl, Finset.mem_compl.2 hm⟩⟩, ?_, ?_⟩ <;>
      simp [freeEnd]
  · refine ⟨(P ×ˢ Pᶜ).equivFin ⟨(m, l), Finset.mem_product.2
      ⟨by simpa [sideSet] using hm, hl⟩⟩, ?_, ?_⟩ <;> simp [freeEnd]

open scoped Classical in
/-- A cell in the coordinates of the model. -/
def cellChart {K : Set (ℝ × ℝ × ℝ)} (f : C(stdSimplex ℝ (Fin 4), K)) (w : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  ((if h : DualModel.bary w ∈ stdSimplex ℝ (Fin 4) then f ⟨_, h⟩ else f TetraSystem.centre : K) :
    ℝ × ℝ × ℝ)

theorem cellChart_of_mem {K : Set (ℝ × ℝ × ℝ)} (f : C(stdSimplex ℝ (Fin 4), K)) {w : ℝ × ℝ × ℝ}
    (h : DualModel.bary w ∈ stdSimplex ℝ (Fin 4)) : cellChart f w = f ⟨_, h⟩ := by
  rw [cellChart, dif_pos h]

/-- Two cells read as one chart around the barycentre of their common face. -/
def cellSew {K : Set (ℝ × ℝ × ℝ)} (f f' : C(stdSimplex ℝ (Fin 4), K)) (j j' : Fin 4)
    (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if w.2.2 ≤ 0 then cellChart f (inward j w.1 w.2.1 (-w.2.2))
  else cellChart f' (inward j' w.1 w.2.1 w.2.2)

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ : Bool)

open scoped Classical in
/-- The glued face of a face inside a side. -/
def partner (i : Bool) (a : Fin (sideSet P i).card × Fin 4) :
    Option (Fin (sideSet P i).card × Fin 4) :=
  if h : (missed P i a.1).succAbove a.2 ∈ sideSet P i then
    some (slot h, TetraSystem.place ((missed P i a.1).succAbove a.2) (missed P i a.1))
  else none

theorem partner_eq_some_iff {i : Bool} {a b : Fin (sideSet P i).card × Fin 4} :
    partner i a = some b ↔ missed P i b.1 = (missed P i a.1).succAbove a.2 ∧
      b.2 = TetraSystem.place (missed P i b.1) (missed P i a.1) := by
  unfold partner
  split
  next h =>
    rw [Option.some_inj, Prod.ext_iff]
    dsimp only
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [← h₁, ← h₂, missed_slot]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨(missed P i).injective ((missed_slot h).trans h₁.symm), h₂ ▸ h₁ ▸ rfl⟩
  next h => simp only [reduceCtorEq, false_iff, not_and]; exact fun e => absurd (e ▸ missed_mem P i b.1) h

/-- The places of a glued pair of faces. -/
theorem partner_places {i : Bool} {a b : Fin (sideSet P i).card × Fin 4}
    (h : partner i a = some b) : missed P i b.1 ≠ missed P i a.1 ∧
      a.2 = TetraSystem.place (missed P i a.1) (missed P i b.1) ∧
      b.2 = TetraSystem.place (missed P i b.1) (missed P i a.1) := by
  obtain ⟨h₁, h₂⟩ := partner_eq_some_iff.1 h
  exact ⟨h₁ ▸ Fin.succAbove_ne _ _, by rw [h₁, place_succAbove], h₂⟩

/-- **The system of a side.** -/
def system (i : Bool) : TetraSystem K (Subtype.val ⁻¹' frontier K) where
  card := (sideSet P i).card
  cell t := F.cell (missed P i t)
  positive t := cellSign σ i (missed P i t)
  mate := partner i
  mate_symm a b h := by
    obtain ⟨hne, ha, hb⟩ := partner_places h
    rw [partner_eq_some_iff, hb, succAbove_place hne.symm]
    exact ⟨rfl, ha⟩
  mate_ne a h := (partner_places h).1 rfl
  cell_face a b h q := by
    obtain ⟨hne, ha, hb⟩ := partner_places h
    rw [F.cell_eq_iff i _ (missed_mem P i _) _ (missed_mem P i _), ha, hb]
    exact point_face_comm hne q
  direction a b h := by
    obtain ⟨hne, ha, hb⟩ := partner_places h
    have key : ∀ (σ i : Bool) (p q : Fin 5), q ≠ p →
        (cellSign σ i p == DualModel.isUpper (TetraSystem.place p q)) =
          !(cellSign σ i q == DualModel.isUpper (TetraSystem.place q p)) := by
      unfold cellSign
      decide
    rw [ha, hb]
    exact key σ i _ _ hne
  cell_injective t t' y y' _ h := by
    have e := (F.cell_eq_iff i _ (missed_mem P i t) _ (missed_mem P i t') y y').1 h
    rcases eq_or_ne t t' with rfl | htt
    · exact Or.inl ⟨rfl, point_injective _ e⟩
    have hne : missed P i t' ≠ missed P i t := fun e' => htt ((missed P i).injective e').symm
    refine Or.inr ⟨TetraSystem.place (missed P i t) (missed P i t'),
      TetraSystem.place (missed P i t') (missed P i t), ?_, ?_, ?_, fun x => ?_⟩
    · exact partner_eq_some_iff.2 ⟨(succAbove_place hne).symm, rfl⟩
    · rw [← point_apply (missed P i t), succAbove_place hne, e, point_apply_self]
    · rw [← point_apply (missed P i t'), succAbove_place hne.symm, ← e, point_apply_self]
    · rw [← point_apply (missed P i t), ← point_apply (missed P i t'), succAbove_place_comm hne, e]
  cell_surjective x := by
    obtain ⟨l, hl, y, hy⟩ := F.exists_cell i x
    exact ⟨slot hl, y, by rw [missed_slot]; exact hy⟩
  mem_boundary t y _ := by
    refine (F.mem_frontier_iff i _ (missed_mem P i t) y).trans ⟨?_, ?_⟩
    · rintro ⟨m, hm, h0⟩
      have hne : m ≠ missed P i t := fun e => hm (e ▸ missed_mem P i t)
      refine ⟨TetraSystem.place (missed P i t) m, ?_, ?_⟩
      · rwa [← point_apply (missed P i t), succAbove_place hne]
      · rw [partner, dif_neg]
        rwa [succAbove_place hne]
    · rintro ⟨j, hj, h⟩
      refine ⟨(missed P i t).succAbove j, fun hm => ?_, by rwa [point_apply]⟩
      rw [partner, dif_pos hm] at h
      cases h

theorem system_card (i : Bool) : (F.system σ i).card = (sideSet P i).card :=
  rfl

theorem spaceChart_system (i : Bool) (t : Fin (F.system σ i).card) :
    (F.system σ i).spaceChart t = cellChart (F.cell (missed P i t)) :=
  rfl

/-- **Regularity inside, read on the cells.** -/
theorem isInnerRegular (i : Bool)
    (hsmooth : ∀ l ∈ sideSet P i, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
        ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (cellChart (F.cell l)) q)
    (hdet : ∀ l ∈ sideSet P i, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
        det3 (fderiv ℝ (cellChart (F.cell l)) p (1, 0, 0))
          (fderiv ℝ (cellChart (F.cell l)) p (0, 1, 0))
          (fderiv ℝ (cellChart (F.cell l)) p (0, 0, 1)))
    (hsew : ∀ l ∈ sideSet P i, ∀ m ∈ sideSet P i, l ≠ m →
      (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
          (TetraSystem.place m l)) q) ∧
        det3 (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (1, 0, 0))
          (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (0, 1, 0))
          (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l)) 0 (0, 0, 1)) ≠ 0) :
    (F.system σ i).IsInnerRegular := by
  have hs : ∀ a b, (F.system σ i).mate a = some b →
      (F.system σ i).spaceSew a b = cellSew (F.cell (missed P i a.1)) (F.cell (missed P i b.1))
        (TetraSystem.place (missed P i a.1) (missed P i b.1))
        (TetraSystem.place (missed P i b.1) (missed P i a.1)) ∧
      missed P i a.1 ≠ missed P i b.1 := by
    intro a b h
    obtain ⟨hne, ha, hb⟩ := partner_places h
    refine ⟨?_, hne.symm⟩
    rw [← ha, ← hb]
    funext w
    rw [TetraSystem.spaceSew, TetraSystem.sew, cellSew]
    split <;> rfl
  refine ⟨fun t p hp => hsmooth _ (missed_mem P i t) p hp,
    fun t p hp => hdet _ (missed_mem P i t) p hp, fun a b h => ?_, fun a b h => ?_⟩
  · rw [(hs a b h).1]
    exact (hsew _ (missed_mem P i a.1) _ (missed_mem P i b.1) (hs a b h).2).1
  · rw [(hs a b h).1]
    exact (hsew _ (missed_mem P i a.1) _ (missed_mem P i b.1) (hs a b h).2).2

/-- The numbering of the free faces of a side. -/
def outer (i : Bool) (k : Fin (P ×ˢ Pᶜ).card) : Fin (sideSet P i).card × Fin 4 :=
  (slot (freeEnd_mem P i k), TetraSystem.place (freeEnd P i k) (freeEnd P (!i) k))

theorem outer_injective (i : Bool) : Function.Injective (outer (P := P) i) := by
  intro k k' h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have e₁ : freeEnd P i k = freeEnd P i k' := by
    rw [← missed_slot (freeEnd_mem P i k), ← missed_slot (freeEnd_mem P i k')]
    exact congrArg _ h₁
  have e₂ : freeEnd P (!i) k = freeEnd P (!i) k' := by
    simp only [outer] at h₂
    rw [← succAbove_place (freeEnd_ne P i k), h₂, e₁, succAbove_place (freeEnd_ne P i k')]
  refine (P ×ˢ Pᶜ).equivFin.symm.injective (Subtype.ext (Prod.ext ?_ ?_))
  · cases i
    · exact e₁
    · exact e₂
  · cases i
    · exact e₂
    · exact e₁

theorem mate_eq_none_iff (i : Bool) (a : Fin (F.system σ i).card × Fin 4) :
    (F.system σ i).mate a = none ↔ ∃ k, outer i k = a := by
  show partner i a = none ↔ _
  constructor
  · intro h
    have hm : (missed P i a.1).succAbove a.2 ∉ sideSet P i := fun hm =>
      Option.some_ne_none _ ((dif_pos hm).symm.trans h)
    obtain ⟨k, hk, hk'⟩ := exists_freeEnd (missed_mem P i a.1) hm
    refine ⟨k, Prod.ext ((missed P i).injective ((missed_slot _).trans hk)) ?_⟩
    show TetraSystem.place _ _ = _
    rw [hk, hk', place_succAbove]
  · rintro ⟨k, rfl⟩
    refine dif_neg ?_
    simp only [outer, missed_slot, succAbove_place (freeEnd_ne P i k)]
    exact freeEnd_not_mem P i k

include F in
theorem cell_outer (i i' : Bool) (k : Fin (P ×ˢ Pᶜ).card) (q : stdSimplex ℝ (Fin 3)) :
    (F.system σ i).cell (outer i k).1 (stdSimplex.map (outer i k).2.succAbove q) =
      (F.system σ i').cell (outer i' k).1 (stdSimplex.map (outer i' k).2.succAbove q) := by
  have key : F.cell (missed P false (outer false k).1)
      (stdSimplex.map (outer false k).2.succAbove q) =
      F.cell (missed P true (outer true k).1) (stdSimplex.map (outer true k).2.succAbove q) := by
    simp only [outer, missed_slot, Bool.not_false, Bool.not_true]
    exact F.cell_eq_of_point_eq _ (freeEnd_mem P false k) _ (freeEnd_not_mem P false k) _ _
      (point_face_comm (freeEnd_ne P false k) q)
  cases i <;> cases i'
  exacts [rfl, key, key.symm, rfl]

theorem outgoing_outer (i i' : Bool) (k : Fin (P ×ˢ Pᶜ).card) :
    (F.system σ i).outgoing (outer i k) = (F.system σ i').outgoing (outer i' k) := by
  have hkey : ∀ (σ : Bool) (p q : Fin 5), q ≠ p →
      (cellSign σ false p == DualModel.isUpper (TetraSystem.place p q)) =
        (cellSign σ true q == DualModel.isUpper (TetraSystem.place q p)) := by
    unfold cellSign
    decide
  have key : (F.system σ false).outgoing (outer false k) =
      (F.system σ true).outgoing (outer true k) := by
    show (cellSign σ false (missed P false (outer false k).1) == _) =
      (cellSign σ true (missed P true (outer true k).1) == _)
    simp only [outer, missed_slot, Bool.not_false, Bool.not_true]
    exact hkey σ _ _ (freeEnd_ne P false k)
  cases i <;> cases i'
  exacts [rfl, key, key.symm, rfl]

section Labels

variable {G : Type w'} [Group G] (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

/-- **The labelling of a side by degrees on the five vertices.** -/
def labelling (i : Bool) : SurgeryHQFT.Labelling G (F.system σ i) where
  deg t a b := g ((missed P i t).succAbove a) ((missed P i t).succAbove b)
  trans _ _ _ _ hab hbd :=
    hg _ _ _ (Fin.strictMono_succAbove _ hab) (Fin.strictMono_succAbove _ hbd)
  agree a b h x y _ := by
    obtain ⟨hne, ha, hb⟩ := partner_places h
    rw [ha, hb, succAbove_place_comm hne, succAbove_place_comm hne]

variable {C : Type*} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

theorem obj_outer (i i' : Bool) (k : Fin (P ×ˢ Pᶜ).card) :
    ((F.labelling σ g hg i).data c N hN).obj (outer i k) =
      ((F.labelling σ g hg i').data c N hN).obj (outer i' k) := by
  have key : ∀ x : Fin 3, (missed P false (outer false k).1).succAbove
        ((outer false k).2.succAbove x) =
      (missed P true (outer true k).1).succAbove ((outer true k).2.succAbove x) := by
    intro x
    simp only [outer, missed_slot, Bool.not_false, Bool.not_true]
    exact succAbove_place_comm (freeEnd_ne P false k) x
  have h : ((F.labelling σ g hg false).data c N hN).obj (outer false k) =
      ((F.labelling σ g hg true).data c N hN).obj (outer true k) := by
    dsimp only [SurgeryHQFT.Labelling.data, SurgeryHQFT.faceColour, labelling]
    exact SurgeryHQFT.triangleColour_congr c (congrArg₂ g (key 0) (key 1))
      (congrArg₂ g (key 1) (key 2)) (congrArg₂ g (key 0) (key 2)) _ _
  cases i <;> cases i'
  exacts [rfl, h, h.symm, rfl]

end Labels

section Ball

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ}
  {g : Fin 5 → Fin 5 → G} {hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d}

open SurgeryHQFT in
omit [IsAlgClosed k] [MonoidalLinear k A] in
include F in
/-- **Five cells with one column make the ball of a move**: what remains to be given is the
regularity of the systems, the common germs at the six free faces, the column with its two
drawings, and the relation of their values. -/
theorem hasMoveBall (hK : IsCompact K) (hreg : ∀ i, (F.system σ i).IsInnerRegular)
    (hgerm : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      cellChart (F.cell a) (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
        cellChart (F.cell b) (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2))
    (bottom top : Boundary (γ.component 1).FullSubcategory) (hbottom : bottom.IsCentred)
    (htop : top.IsCentred) (drawing : Bool → Diagram bottom top)
    (hupright : ∀ i x, ∀ q ∈ unitSquare, ((drawing i).plaque x q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((drawing i).plaque x) q (0, 1) = (0, 0, s))
    (chart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (domain : Set (ℝ × ℝ × ℝ))
    (hchart : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      chart domain)
    (hcolumn : column ⊆ domain) (hinterior : MapsTo chart domain (interior K))
    (rest : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × (γ.component 1).FullSubcategory) ×
      Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (γ.component 1).FullSubcategory))
    (hstrands : ∀ z ∈ rest.1, z.1 ∉ chart '' columnSlab)
    (hcoupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ chart '' column)
    (hfigure : ∀ i, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        ((F.labelling σ g hg i).data c N hN).spaceFigure =
      rest ⊔ Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) chart
        (RT.drawingColumn bottom top (drawing i).figure))
    (hvalue : (∏ x ∈ edgesOn Pᶜ, colourDim (k := k) c (g x.1 x.2)) •
        (drawing true).presentedVal hθ.1.2 hbottom htop =
      (∏ x ∈ edgesOn P, colourDim (k := k) c (g x.1 x.2)) •
        (drawing false).presentedVal hθ.1.2 hbottom htop) :
    HasMoveBall k c N hN hθ σ P g hg := by
  let B : ModelBall (γ.component 1).FullSubcategory Bool (P ×ˢ Pᶜ).card :=
    { space := K
      isCompact_space := hK
      system := F.system σ
      outer := outer
      outer_injective := outer_injective
      mate_eq_none_iff := F.mate_eq_none_iff σ
      cell_outer := F.cell_outer σ
      germ_outer := fun i i' m => by
        have key : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
            cellChart (F.cell (missed P false (outer false m).1))
                (inward (outer false m).2 w.1 w.2.1 w.2.2) =
              cellChart (F.cell (missed P true (outer true m).1))
                (inward (outer true m).2 w.1 w.2.1 w.2.2) := by
          simp only [outer, missed_slot, Bool.not_false, Bool.not_true]
          exact hgerm _ (freeEnd_mem P false m) _ (freeEnd_not_mem P false m)
        cases i <;> cases i'
        exacts [Eventually.of_forall fun w _ => rfl, key,
          key.mono fun w h hw => (h hw).symm, Eventually.of_forall fun w _ => rfl]
      outgoing_outer := F.outgoing_outer σ
      isInnerRegular := hreg
      data := fun i => (F.labelling σ g hg i).data c N hN
      obj_outer := F.obj_outer σ g hg c N hN
      bottom := bottom
      top := top
      isCentred_bottom := hbottom
      isCentred_top := htop
      drawing := drawing
      drawing_upright := hupright
      chart := chart
      domain := domain
      isSpaceChart := hchart
      column_subset := hcolumn
      mapsTo_chart := hinterior
      rest := rest
      rest_strands := hstrands
      rest_coupons := hcoupons
      figure_eq := hfigure }
  refine ⟨_, B, fun i => (missed P i).toEmbedding, ⟨fun i t t' y y' => ?_, ?_, fun i t y => ?_⟩,
    range_missed P false, (range_missed P true).trans (Finset.coe_compl P),
    fun i t => rfl, fun i t j => rfl, fun i t => rfl, hvalue⟩
  · exact F.cell_eq_iff i _ (missed_mem P i t) _ (missed_mem P i t') y y'
  · intro i i' t t' y y' e hf
    cases i <;> cases i'
    · exact (F.cell_eq_iff false _ (missed_mem P false t) _ (missed_mem P false t') y y').1 e
    · exact F.point_eq_of_cell_eq _ (missed_mem P false t) _
        (Finset.mem_compl.1 (missed_mem P true t')) y y' e hf
    · refine (F.point_eq_of_cell_eq _ (missed_mem P false t') _
        (Finset.mem_compl.1 (missed_mem P true t)) y' y e.symm ?_).symm
      exact congrArg Subtype.val e ▸ hf
    · exact (F.cell_eq_iff true _ (missed_mem P true t) _ (missed_mem P true t') y y').1 e
  · refine (F.mem_frontier_iff i _ (missed_mem P i t) y).trans
      (exists_congr fun l => and_congr_left' (not_congr ?_))
    show l ∈ sideSet P i ↔ l ∈ range (missed P i)
    rw [range_missed]
    rfl

end Ball

end FiveCells

end DefectTQFT.MoveBall

end
