/-
The cells of a glued system, named by their centres.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Flags

/-!
# Cells of glued systems

A cell of a tetrahedron is a set of its vertices, and it is named by the image of its centre.  In
a glued system cells with one name are joined through glued faces, so they have as many vertices
and the same vertices.  The free faces of a system are recorded as a set of maps of the triangle.

## Main definitions

* `FieldTheoryResults.Orbifold.cellPoint T c K`: the name of a cell.
* `FieldTheoryResults.Orbifold.freeFaces T`: the maps of the free faces.
* `FieldTheoryResults.Orbifold.OnFreeFace T c K`: the cell is a cell of a free face.

## Main results

* `FieldTheoryResults.Orbifold.cellPoint_step`: induction along cells with one name.
* `FieldTheoryResults.Orbifold.image_vertexPoint_eq`: their vertices.
* `FieldTheoryResults.Orbifold.ncard_free_eq`: systems with one set of free faces have as many.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The centre of a set of vertices, and of all of them for the empty set. -/
def cellCentre {n : ℕ} (K : Finset (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 1)) :=
  if h : K.Nonempty then ⟨fun i => if i ∈ K then (K.card : ℝ)⁻¹ else 0,
    fun i => by dsimp only; split_ifs <;> positivity, by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀]
      exact_mod_cast h.card_pos.ne'⟩
  else stdSimplex.barycenter

theorem cellCentre_apply {n : ℕ} {K : Finset (Fin (n + 1))} (hK : K.Nonempty) (i : Fin (n + 1)) :
    cellCentre K i = if i ∈ K then (K.card : ℝ)⁻¹ else 0 := by
  rw [cellCentre, dif_pos hK]
  rfl

theorem cellCentre_pos {n : ℕ} {K : Finset (Fin (n + 1))} (hK : K.Nonempty) {i : Fin (n + 1)} :
    cellCentre K i ≠ 0 ↔ i ∈ K := by
  rw [cellCentre_apply hK]
  have : (K.card : ℝ) ≠ 0 := by exact_mod_cast hK.card_pos.ne'
  by_cases hi : i ∈ K <;> simp [hi, this]

theorem cellCentre_injective {n : ℕ} {K K' : Finset (Fin (n + 1))} (hK : K.Nonempty)
    (hK' : K'.Nonempty) (e : cellCentre K = cellCentre K') : K = K' :=
  Finset.ext fun i => by rw [← cellCentre_pos hK, ← cellCentre_pos hK', e]

theorem cellCentre_singleton {n : ℕ} (i : Fin (n + 1)) :
    cellCentre {i} = stdSimplex.vertex i := by
  refine stdSimplex.ext (funext fun j => ?_)
  show cellCentre {i} j = (stdSimplex.vertex (S := ℝ) i : Fin (n + 1) → ℝ) j
  rw [cellCentre_apply (Finset.singleton_nonempty i), stdSimplex.vertex_coe]
  rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem map_cellCentre {n m : ℕ} (f : Fin (n + 1) ↪ Fin (m + 1)) {S : Finset (Fin (n + 1))}
    (hS : S.Nonempty) : stdSimplex.map f (cellCentre S) = cellCentre (S.map f) := by
  refine stdSimplex.ext (funext fun i => ?_)
  show stdSimplex.map f (cellCentre S) i = cellCentre (S.map f) i
  rw [cellCentre_apply (hS.map), stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.card_map]
  by_cases hi : i ∈ range f
  · obtain ⟨a, rfl⟩ := hi
    rw [Finset.sum_eq_single a (fun b hb hne => absurd (f.injective (Finset.mem_filter.1 hb).2) hne)
      (by simp)]
    rw [cellCentre_apply hS]
    simp
  · rw [Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hi,
      if_neg fun h => hi ?_]
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h
    exact ⟨a, rfl⟩

/-- A cell in a face is a cell of the triangle. -/
theorem exists_map_succAboveEmb {j : Fin 4} {K : Finset (Fin 4)} (hj : j ∉ K) :
    ∃ S : Finset (Fin 3), S.map (Fin.succAboveEmb j) = K :=
  ⟨Finset.univ.filter fun i => j.succAbove i ∈ K, Finset.ext fun i => by
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
    · simp [hj, Fin.succAbove_ne]
    · simp⟩

theorem notMem_map_succAboveEmb (j : Fin 4) (S : Finset (Fin 3)) :
    j ∉ S.map (Fin.succAboveEmb j) := fun h => by
  obtain ⟨i, -, e⟩ := Finset.mem_map.1 h
  exact Fin.succAbove_ne j i e

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The name of a cell. -/
def cellPoint (c : Fin T.card) (K : Finset (Fin 4)) : W :=
  T.cell c (cellCentre K)

/-- The map of a face on the triangle. -/
def faceMapping (a : Fin T.card × Fin 4) (w : stdSimplex ℝ (Fin 3)) : W :=
  T.cell a.1 (stdSimplex.map a.2.succAbove w)

/-- The maps of the free faces. -/
def freeFaces : Set (stdSimplex ℝ (Fin 3) → W) :=
  faceMapping T '' {a | T.mate a = none}

/-- The cell is a cell of a free face. -/
def OnFreeFace (c : Fin T.card) (K : Finset (Fin 4)) : Prop :=
  ∃ a, T.mate a = none ∧ ∃ S : Finset (Fin 3), S.Nonempty ∧
    cellPoint T c K = cellPoint T a.1 (S.map (Fin.succAboveEmb a.2))

variable {T}

theorem cellPoint_face {a b : Fin T.card × Fin 4} (h : T.mate a = some b) {S : Finset (Fin 3)}
    (hS : S.Nonempty) :
    cellPoint T a.1 (S.map (Fin.succAboveEmb a.2)) =
      cellPoint T b.1 (S.map (Fin.succAboveEmb b.2)) := by
  rw [cellPoint, cellPoint, ← map_cellCentre _ hS, ← map_cellCentre _ hS]
  exact T.cell_face a b h _

theorem faceMapping_cellCentre (a : Fin T.card × Fin 4) {S : Finset (Fin 3)} (hS : S.Nonempty) :
    faceMapping T a (cellCentre S) = cellPoint T a.1 (S.map (Fin.succAboveEmb a.2)) := by
  rw [cellPoint, ← map_cellCentre _ hS]
  rfl

/-- **Induction along cells with one name**: a property kept across every glued face is kept. -/
theorem cellPoint_step (hT : T.IsGlued) {P : Fin T.card → Finset (Fin 4) → Prop}
    (step : ∀ a b, T.mate a = some b → ∀ S : Finset (Fin 3), S.Nonempty →
      P a.1 (S.map (Fin.succAboveEmb a.2)) → P b.1 (S.map (Fin.succAboveEmb b.2)))
    {c c' : Fin T.card} {K K' : Finset (Fin 4)} (hK : K.Nonempty) (hK' : K'.Nonempty)
    (e : cellPoint T c K = cellPoint T c' K') (h : P c K) : P c' K' := by
  have hg : Relation.ReflTransGen T.Glue (c, cellCentre K) (c', cellCentre K') := by
    have key : ∀ x y, Relation.EqvGen T.Glue x y → Relation.ReflTransGen T.Glue x y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy => exact .single hxy
      | refl x => exact .refl
      | symm x y _ ih =>
        have : Std.Symm T.Glue := ⟨fun _ _ => glue_symm⟩
        exact Std.Symm.symm _ _ ih
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact key _ _ (hT (c, cellCentre K) (c', cellCentre K') e)
  suffices key : ∀ x, Relation.ReflTransGen T.Glue (c, cellCentre K) x →
      ∃ L : Finset (Fin 4), L.Nonempty ∧ x.2 = cellCentre L ∧ P x.1 L by
    obtain ⟨L, hL, eL, hP⟩ := key _ hg
    rwa [cellCentre_injective hK' hL eL]
  intro x hx
  induction hx with
  | refl => exact ⟨K, hK, rfl, h⟩
  | tail _ hyz ih =>
    obtain ⟨L, hL, eL, hP⟩ := ih
    obtain ⟨j, j', w, hm, hy, hz⟩ := hyz
    have hj : j ∉ L := fun hj => by
      refine (cellCentre_pos hL).2 hj ?_
      rw [← eL, hy]
      exact stdSimplex.map_succAbove_apply_self _ _
    obtain ⟨S, rfl⟩ := exists_map_succAboveEmb hj
    have hS : S.Nonempty := Finset.map_nonempty.1 hL
    have hw : w = cellCentre S := by
      refine stdSimplex.ext (funext fun i => ?_)
      have := DFunLike.congr_fun (hy.symm.trans (eL.trans (map_cellCentre _ hS).symm))
        (j.succAbove i)
      simpa [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq'] using this
    exact ⟨S.map (Fin.succAboveEmb j'), hS.map, by rw [hz, hw, ← map_cellCentre _ hS]; rfl,
      step _ _ hm S hS hP⟩

/-- Cells with one name have as many vertices. -/
theorem card_eq_of_cellPoint_eq (hT : T.IsGlued) {c c' : Fin T.card} {K K' : Finset (Fin 4)}
    (hK : K.Nonempty) (hK' : K'.Nonempty) (e : cellPoint T c K = cellPoint T c' K') :
    K.card = K'.card :=
  (cellPoint_step hT (P := fun _ L => L.card = K.card)
    (fun a b _ S _ h => by rwa [Finset.card_map] at h ⊢) hK hK' e rfl).symm

/-- **Cells with one name have the same vertices.** -/
theorem image_vertexPoint_eq (hT : T.IsGlued) {c c' : Fin T.card} {K K' : Finset (Fin 4)}
    (hK : K.Nonempty) (hK' : K'.Nonempty) (e : cellPoint T c K = cellPoint T c' K') :
    (fun i => cellPoint T c {i}) '' ↑K = (fun i => cellPoint T c' {i}) '' ↑K' := by
  refine (cellPoint_step hT
    (P := fun d L => (fun i => cellPoint T d {i}) '' ↑L = (fun i => cellPoint T c {i}) '' ↑K)
    (fun a b hab S _ h => ?_) hK hK' e rfl).symm
  rw [Finset.coe_map, image_image] at h ⊢
  refine (image_congr fun i _ => ?_).trans h
  have := cellPoint_face hab (Finset.singleton_nonempty i)
  rw [Finset.map_singleton, Finset.map_singleton] at this
  exact this.symm

/-- In a glued system the tetrahedron is known by its centre. -/
theorem eq_of_cellPoint_univ (hT : T.IsGlued) {c c' : Fin T.card}
    (e : cellPoint T c Finset.univ = cellPoint T c' Finset.univ) : c = c' :=
  (cellPoint_step hT (P := fun d L => L = Finset.univ → d = c)
    (fun _ b _ S _ _ h => absurd h fun h =>
      notMem_map_succAboveEmb b.2 S (h ▸ Finset.mem_univ b.2))
    Finset.univ_nonempty Finset.univ_nonempty e (fun _ => rfl) rfl).symm

/-- A free face is known by the name of its triangle. -/
theorem eq_of_cellPoint_free (hT : T.IsGlued) {a : Fin T.card × Fin 4} (ha : T.mate a = none)
    {c : Fin T.card} {j : Fin 4}
    (e : cellPoint T a.1 {a.2}ᶜ = cellPoint T c {j}ᶜ) : a = (c, j) := by
  have hne : ∀ j : Fin 4, ({j}ᶜ : Finset (Fin 4)).Nonempty := by decide
  have h := cellPoint_step hT (P := fun d L => ∀ l, L = {l}ᶜ → (d, l) = a)
    (fun p q hpq S _ h l hl => ?_) (hne _) (hne _) e (fun l hl => ?_) j rfl
  · exact h.symm
  · exfalso
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by
      have := congrArg Finset.card hl
      rwa [Finset.card_map, Finset.card_compl, Finset.card_singleton] at this)
    subst hS
    have := h p.2 (Finset.ext fun i => by
      rcases Fin.eq_self_or_eq_succAbove p.2 i with rfl | ⟨m, rfl⟩
      · simp
      · simp [Fin.succAbove_ne])
    rw [← this] at ha
    simp [hpq] at ha
  · rw [compl_inj_iff, Finset.singleton_inj] at hl
    subst hl
    rfl

/-- Two free faces with one map are one. -/
theorem faceMapping_injOn : InjOn (faceMapping T) {x | T.mate x = none} := by
  intro a ha b _ e
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  by_contra hne
  exact absurd (T.mate_eq_some_of_cell_eq hq hne (congrFun e q)) (by simp [show T.mate a = none from ha])

/-- **Systems with one set of free faces have as many.** -/
theorem ncard_free_eq {T' : TetraSystem W B} (h : freeFaces T' = freeFaces T) :
    {a | T'.mate a = none}.ncard = {a | T.mate a = none}.ncard := by
  rw [← faceMapping_injOn.ncard_image, ← faceMapping_injOn.ncard_image]
  exact congrArg ncard h

end FieldTheoryResults.Orbifold

end
