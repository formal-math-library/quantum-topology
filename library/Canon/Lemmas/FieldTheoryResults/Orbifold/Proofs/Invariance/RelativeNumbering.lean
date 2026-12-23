/-
Numbers of the vertices after a relative round.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeRound

/-!
# Vertices of a relative round

The vertices of a round are numbered by the cells that they stand for, vertices before
tetrahedra before faces before edges, so the numbers increase along every tetrahedron and agree
across glued faces.  When each old tetrahedron has four vertices and the free faces make a
simplicial complex, points with equal coordinates on the numbers are glued.

## Main definitions

* `FieldTheoryResults.Orbifold.IsSimplicialRim F o`: the free faces are a complex ordered by `o`.
* `FieldTheoryResults.Orbifold.IsLabelling T v`: numbers that increase and agree.

## Main results

* `FieldTheoryResults.Orbifold.IsRelativeRound.exists_labelling`: the numbers of a round.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The maps of triangles are ordered by `o` and meet only in common faces. -/
structure IsSimplicialRim (F : Set (stdSimplex ℝ (Fin 3) → W)) (o : W → ℕ) : Prop where
  /-- The vertices increase. -/
  strictMono : ∀ f ∈ F, StrictMono fun i : Fin 3 => o (f (stdSimplex.vertex i))
  /-- A cell is known by its vertices. -/
  eq_of_vertices : ∀ f ∈ F, ∀ g ∈ F, ∀ S S' : Finset (Fin 3), S.Nonempty → S'.Nonempty →
    (fun i => f (stdSimplex.vertex i)) '' ↑S = (fun i => g (stdSimplex.vertex i)) '' ↑S' →
      f (cellCentre S) = g (cellCentre S')

/-- Numbers of the vertices that increase along every tetrahedron and agree across glued
faces. -/
structure IsLabelling (T : TetraSystem W B) {N : ℕ} (v : Fin T.card → Fin 4 → Fin N) : Prop where
  /-- The numbers increase along a tetrahedron. -/
  strictMono : ∀ t, StrictMono (v t)
  /-- Every number occurs. -/
  surjective : ∀ i, ∃ t p, v t p = i
  /-- Glued faces have equal numbers. -/
  agree : ∀ a b, T.mate a = some b → ∀ i, v a.1 (a.2.succAbove i) = v b.1 (b.2.succAbove i)

/-- Glued points have one image on the numbers. -/
theorem IsLabelling.map_eq {T : TetraSystem W B} {N : ℕ} {v : Fin T.card → Fin 4 → Fin N}
    (h : IsLabelling T v) {t t' : Fin T.card} {y y' : stdSimplex ℝ (Fin 4)}
    (e : EqvGen T.Glue (t, y) (t', y')) :
    stdSimplex.map (v t) y = stdSimplex.map (v t') y' := by
  suffices key : ∀ x x', EqvGen T.Glue x x' →
      stdSimplex.map (v x.1) x.2 = stdSimplex.map (v x'.1) x'.2 by
    have h' := key (t, y) (t', y') e
    dsimp only at h'
    exact h'
  intro x x' e
  induction e with
  | rel x x' hx =>
    obtain ⟨j, j', q, hm, hx₁, hx₂⟩ := hx
    rw [hx₁, hx₂, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun f => stdSimplex.map f q) (funext fun i => h.agree _ _ hm i)
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih ih' => exact ih.trans ih'

/-- Numbers that increase tell the vertices of a tetrahedron apart. -/
theorem IsLabelling.vertex_ne {T : TetraSystem W B} {N : ℕ} {v : Fin T.card → Fin 4 → Fin N}
    (h : IsLabelling T v) (hT : T.IsGlued) (c : Fin T.card) :
    Injective fun i => cellPoint T c {i} := by
  intro i j e
  have e' := h.map_eq (hT (c, cellCentre {i}) (c, cellCentre {j}) e)
  simp only [cellCentre_singleton, stdSimplex.map_vertex] at e'
  by_contra hne
  have h' := congrArg (fun z : stdSimplex ℝ (Fin N) => (z : Fin N → ℝ) (v c i)) e'
  simp [stdSimplex.vertex_coe, (h.strictMono c).injective.ne hne] at h'

/-- The rank of a cell in a round: vertices, tetrahedra, faces, edges. -/
def cellRank (K : Finset (Fin 4)) : ℕ :=
  if K.card = 1 then 0 else 5 - K.card

set_option synthInstance.maxSize 4000 in
/-- The ranks increase along a listing, equal only at two vertices of one cell. -/
theorem roundListing_rank : ∀ (x : Flag) (f b : Bool) (p q : Fin 4), p < q →
    cellRank (roundListing f b x p) < cellRank (roundListing f b x q) ∨
      ∃ i j, i < j ∧ roundListing f b x p = {i} ∧ roundListing f b x q = {j} ∧
        ((f = true ∧ i ≠ x.1 ∧ j ≠ x.1) ∨ (b = true ∧ i ∈ flagEdge x ∧ j ∈ flagEdge x)) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The cells of a listing are not empty. -/
theorem roundListing_nonempty : ∀ (x : Flag) (f b : Bool) (p : Fin 4),
    (roundListing f b x p).Nonempty := by
  decide +kernel

/-- Off the place across a face the cells are cells of the face. -/
theorem roundListing_across : ∀ (x : Flag) (b : Bool) (k : Fin 4) (i : Fin 3),
    ∃ S : Finset (Fin 3), S.Nonempty ∧
      roundListing false b x ((roundPlace false b x 1).succAbove i) =
        S.map (Fin.succAboveEmb x.1) ∧
      roundListing false b (k, x.2) ((roundPlace false b (k, x.2) 1).succAbove i) =
        S.map (Fin.succAboveEmb k) := by
  have h : ∀ (y : Fin 3 × Fin 2) (b : Bool) (i : Fin 3), ∃ S : Finset (Fin 3), S.Nonempty ∧
      roundParts false b y ((roundPlace false b (0, y) 1).succAbove i) = some S := by
    decide +kernel
  intro x b k i
  obtain ⟨S, hS, e⟩ := h x.2 b i
  simp only [roundListing_apply]
  exact ⟨S, hS, congrArg (ofPart x.1) e, congrArg (ofPart k) e⟩

set_option synthInstance.maxSize 4000 in
/-- A cell of two or more vertices holds those of no more vertices. -/
theorem roundListing_le : ∀ (x : Flag) (f b : Bool) (p q : Fin 4),
    2 ≤ (roundListing f b x q).card →
      (roundListing f b x p).card ≤ (roundListing f b x q).card →
        roundListing f b x p ⊆ roundListing f b x q := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The cells of a flag off another vertex of its face are cells of one flag at the edge opposite
this vertex. -/
theorem exists_roundParts_eq : ∀ (l₀ l : Fin 3) (m : Fin 2) (f b b₀ : Bool),
    (f = true → b₀ = true) → (l₀ = l → b = b₀) →
      ∃ m₀ : Fin 2, ∀ p, l ∉ (roundParts f b (l₀, m) p).getD ∅ →
        ∃ i, roundParts f b₀ (l, m₀) ((roundPlace f b₀ (0, l, m₀) 2).succAbove i) =
          roundParts f b (l₀, m) p := by
  decide +kernel

/-- One tetrahedron or a change at one place reaches every flag with the same cells. -/
def Reach {T T' : TetraSystem W B} (u : Fin T.card → Flag → Fin T'.card)
    (S : Finset (Finset (Fin 4))) (c : Fin T.card) (x x' : Flag) : Prop :=
  ∀ y, (∀ p, y p ≠ 0 → roundCells T c x p ∈ S) →
    ∃ y', EqvGen T'.Glue (u c x, y) (u c x', y') ∧ ∀ p, y' p ≠ 0 → roundCells T c x' p ∈ S

theorem Reach.trans {T T' : TetraSystem W B} {u : Fin T.card → Flag → Fin T'.card}
    {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x x' x'' : Flag} (h : Reach u S c x x')
    (h' : Reach u S c x' x'') : Reach u S c x x'' := fun y hy => by
  obtain ⟨y₁, e₁, hy₁⟩ := h y hy
  obtain ⟨y₂, e₂, hy₂⟩ := h' y₁ hy₁
  exact ⟨y₂, .trans _ _ _ e₁ e₂, hy₂⟩

/-- The cells of a flag of a system hold the cells. -/
def Fits (T : TetraSystem W B) (S : Finset (Finset (Fin 4))) (c : Fin T.card) (x : Flag) : Prop :=
  ∀ K ∈ S, ∃ p, roundCells T c x p = K

namespace IsRelativeRound

variable {T T' : TetraSystem W B} {u : Fin T.card → Flag → Fin T'.card}
  (hR : IsRelativeRound T T' u)

/-- A point off a place of a glued face passes to the other side. -/
theorem exists_glue {t t' : Fin T'.card} {p p' : Fin 4} (hm : T'.mate (t, p) = some (t', p'))
    {y : stdSimplex ℝ (Fin 4)} (hy : y p = 0) :
    ∃ y', EqvGen T'.Glue (t, y) (t', y') ∧ y' p' = 0 ∧
      ∀ i, y' (p'.succAbove i) = y (p.succAbove i) := by
  obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq p y hy
  refine ⟨stdSimplex.map p'.succAbove q, .rel _ _ ⟨p, p', q, hm, hq.symm, rfl⟩,
    stdSimplex.map_succAbove_apply_self _ _, fun i => ?_⟩
  rw [← hq]
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq']

/-- A change at one place moves points on the common cells. -/
theorem reach_of_mate {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x x' : Flag} {p p' : Fin 4}
    (hm : T'.mate (u c x, p) = some (u c x', p'))
    (heq : ∀ i, roundCells T c x (p.succAbove i) = roundCells T c x' (p'.succAbove i))
    (hne : ∀ q, roundCells T c x p ≠ roundCells T c x' q) (hx' : Fits T S c x') :
    Reach u S c x x' := fun y hy => by
  have hyp : y p = 0 := by
    by_contra h
    obtain ⟨q, hq⟩ := hx' _ (hy p h)
    exact hne q hq.symm
  obtain ⟨y', e, h0, hyy⟩ := exists_glue hm hyp
  refine ⟨y', e, fun q hq => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove p' q with rfl | ⟨i, rfl⟩
  · exact absurd h0 hq
  · rw [← heq]
    exact hy _ (hyy i ▸ hq)

include hR in
/-- Flags with equal cells reach each other. -/
theorem reach_of_eq {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x x' : Flag}
    (e : roundCells T c x = roundCells T c x') : Reach u S c x x' := fun y hy =>
  ⟨y, by rw [hR.eq_of_cells c x x' e]; exact .refl _, fun p hp => e ▸ hy p hp⟩

include hR in
/-- **Changes within one old tetrahedron**: flags on one face that hold the cells reach each
other. -/
theorem reach_of_fst_eq {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x x' : Flag}
    (hk : x.1 = x'.1) (hx : Fits T S c x) (hx' : Fits T S c x') : Reach u S c x x' := by
  obtain ⟨k, l, m⟩ := x
  obtain ⟨k', l', m'⟩ := x'
  obtain rfl : k = k' := hk
  have hf : ∀ (l : Fin 3) (m : Fin 2), isFreeFlag T c (k, l, m) = isFreeFlag T c (k, 0, 0) :=
    fun _ _ => rfl
  have hb : ∀ (l : Fin 3) (m m' : Fin 2), isRimFlag T c (k, l, m) = isRimFlag T c (k, l, m') :=
    fun _ _ _ => rfl
  cases h : isFreeFlag T c (k, 0, 0) with
  | true => exact reach_of_eq hR (by simp [roundCells, roundListing, hf, h])
  | false =>
    have hrev : ∀ m m' : Fin 2, m ≠ m' → m' = m.rev := by decide
    -- one flag changes at most at the vertex
    have vertex : ∀ (l : Fin 3) (m m' : Fin 2), Fits T S c (k, l, m') →
        Reach u S c (k, l, m) (k, l, m') := fun l m m' hfit => by
      rcases eq_or_ne m m' with rfl | hm
      · exact reach_of_eq hR rfl
      cases hr : isRimFlag T c (k, l, m) with
      | true => exact reach_of_eq hR (by simp [roundCells, roundListing, hf, h, hr, hb l m' m])
      | false =>
        obtain rfl : m' = m.rev := hrev m m' hm
        have hr' : isRimFlag T c (flagFlip (k, l, m) 0) = false := (hb l _ _).trans hr
        obtain ⟨h₁, h₂⟩ := roundListing_flip_zero (k, l, m)
        refine reach_of_mate (hR.mate_zero c _ hr) ?_ ?_ hfit <;>
          simp only [roundCells, cellsPlace, hr, hr', hf, h, flagFlip, Matrix.cons_val] at *
        exacts [h₁, h₂]
    rcases eq_or_ne l l' with rfl | hl
    · exact vertex l m m' hx'
    obtain ⟨m₀, rfl⟩ := Fin.exists_succAbove_eq hl.symm
    have key : ∀ (k : Fin 4) (l : Fin 3) (m m' m₀ : Fin 2) (b b' : Bool) (p q : Fin 4),
        roundListing false b (k, l, m) p = roundListing false b' (k, l.succAbove m₀, m') q →
        (∃ r, roundListing false b (k, l, m₀) r = roundListing false b (k, l, m) p) ∧
          ∃ r, roundListing false b' (k, l.succAbove m₀, m₀.predAbove l) r =
            roundListing false b (k, l, m) p := by
      intro k
      simp only [roundListing_apply, (ofPart_injective k).eq_iff]
      decide +kernel
    have hboth : Fits T S c (k, l, m₀) ∧ Fits T S c (flagFlip (k, l, m₀) 3) := by
      refine forall₂_and.1 fun K hK => ?_
      obtain ⟨p, hp⟩ := hx K hK
      obtain ⟨q, hq⟩ := hx' K hK
      simp only [roundCells, hf, h] at hp hq
      obtain ⟨⟨r, hr⟩, r', hr'⟩ := key k l m m' m₀ _ _ p q (hp.trans hq.symm)
      refine ⟨⟨r, ?_⟩, r', ?_⟩
      · simp only [roundCells, hf, h, hb l m₀ m]
        exact hr.trans hp
      · simp only [flagFlip, Matrix.cons_val, roundCells, hf, h,
          hb (l.succAbove m₀) (m₀.predAbove l) m']
        exact hr'.trans hp
    obtain ⟨h₁, h₂⟩ := roundListing_flip_three (k, l, m₀) (isRimFlag T c (k, l, m₀))
      (isRimFlag T c (flagFlip (k, l, m₀) 3))
    refine (vertex l m m₀ hboth.1).trans (((reach_of_mate (hR.mate_three c _ ((hf l m₀).trans h))
      ?_ ?_ hboth.2)).trans (vertex (l.succAbove m₀) _ m' hx'))
    · simp only [roundCells, cellsPlace, flagFlip, Matrix.cons_val, hf, h] at *
      exact h₁
    · simp only [roundCells, cellsPlace, flagFlip, Matrix.cons_val, hf, h] at *
      exact h₂

/-- Flags on two faces with the cells off the second meet across their edge. -/
theorem exists_fits_flip {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x : Flag}
    (hx : Fits T S c x) {j : Fin 4} (hj : j ≠ x.1) (hS : ∀ K ∈ S, j ∉ K ∨ K = Finset.univ) :
    ∃ z : Flag, z.1 = x.1 ∧ (flagFlip z 2).1 = j ∧ Fits T S c z ∧ Fits T S c (flagFlip z 2) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  -- one vertex can be chosen for all the cells
  have key : ∀ (k : Fin 4) (l₀ l : Fin 3) (m : Fin 2) (f f' b b₀ : Bool),
      (f = true → b₀ = true) → (f' = true → b₀ = true) → (l₀ = l → b = b₀) →
      ∃ m₀ : Fin 2, ∀ p, (k.succAbove l ∉ roundListing f b (k, l₀, m) p ∨
          roundListing f b (k, l₀, m) p = Finset.univ) →
        (∃ r, roundListing f b₀ (k, l, m₀) r = roundListing f b (k, l₀, m) p) ∧
          ∃ r, roundListing f' b₀ (k.succAbove l, l.predAbove k, m₀) r =
            roundListing f b (k, l₀, m) p := by
    intro k l₀ l m f f' b b₀ h h' hl
    obtain ⟨m₀, hm₀⟩ := exists_roundParts_eq l₀ l m f b b₀ h hl
    refine ⟨m₀, fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := hm₀ p (by
      rw [roundListing_apply] at hp
      cases hS : roundParts f b (l₀, m) p with
      | none => simp
      | some S =>
        rw [hS] at hp
        refine hp.elim (fun h => by simpa [ofPart] using h) fun h => ?_
        exact absurd (h ▸ Finset.mem_univ k) (by simp [ofPart]))
    have e : roundListing f b₀ (k, l, m₀) ((roundPlace f b₀ (k, l, m₀) 2).succAbove i) =
        roundListing f b (k, l₀, m) p := by
      simp only [roundListing_apply]
      exact congrArg (ofPart k) hi
    exact ⟨⟨_, e⟩, _, ((roundListing_flip_two (k, l, m₀) f b₀ f' h h').1 i).symm.trans e⟩
  obtain ⟨k, l₀, m⟩ := x
  have hb₀ : ∀ m₀, isRimFlag T c (k, l, m₀) = isRimFlag T c (k, l, 0) := fun _ => rfl
  have hb₁ : ∀ m₀, isRimFlag T c (flagFlip (k, l, m₀) 2) = isRimFlag T c (k, l, 0) := fun m₀ =>
    (isRimFlag_flip_two T c (k, l, m₀)).trans (hb₀ m₀)
  have hf₀ : ∀ m₀, isFreeFlag T c (k, l, m₀) = isFreeFlag T c (k, l₀, m) := fun _ => rfl
  have hf₁ : ∀ m₀, isFreeFlag T c (flagFlip (k, l, m₀) 2) =
      isFreeFlag T c (flagFlip (k, l, 0) 2) := fun _ => rfl
  obtain ⟨m₀, hm₀⟩ := key k l₀ l m (isFreeFlag T c (k, l₀, m))
    (isFreeFlag T c (flagFlip (k, l, 0) 2)) (isRimFlag T c (k, l₀, m))
    (isRimFlag T c (k, l, 0))
    (fun h => isRimFlag_of_isFreeFlag (show isFreeFlag T c (k, l, 0) = true from h))
    (fun h => (hb₁ 0).symm.trans (isRimFlag_of_isFreeFlag h)) (by rintro rfl; rfl)
  refine ⟨(k, l, m₀), rfl, rfl, forall₂_and.1 fun K hK => ?_⟩
  obtain ⟨p, rfl⟩ := hx K hK
  obtain ⟨⟨r, hr⟩, r', hr'⟩ := hm₀ p (hS _ hK)
  refine ⟨⟨r, ?_⟩, r', ?_⟩
  · simpa only [roundCells, hf₀, hb₀] using hr
  · simp only [roundCells, hf₁, hb₁]
    exact hr'

include hR in
/-- A change of the face moves points on the common cells. -/
theorem reach_flip_two {S : Finset (Finset (Fin 4))} {c : Fin T.card} {z : Flag}
    (hz : Fits T S c (flagFlip z 2)) : Reach u S c z (flagFlip z 2) := by
  have e := isRimFlag_flip_two T c z
  obtain ⟨h₁, h₂⟩ := roundListing_flip_two z (isFreeFlag T c z) (isRimFlag T c z)
    (isFreeFlag T c (flagFlip z 2)) isRimFlag_of_isFreeFlag
    fun h => e ▸ isRimFlag_of_isFreeFlag h
  refine reach_of_mate (hR.mate_two c z) (fun i => ?_) (fun q => ?_) hz
  · simp only [roundCells, cellsPlace, e]
    exact h₁ i
  · simp only [roundCells, cellsPlace, e]
    exact h₂ q

include hR in
/-- **Flags that hold the cells reach each other.** -/
theorem reach {S : Finset (Finset (Fin 4))} {c : Fin T.card} {x x' : Flag} (hx : Fits T S c x)
    (hx' : Fits T S c x') : Reach u S c x x' := by
  rcases eq_or_ne x'.1 x.1 with hk | hk
  · exact reach_of_fst_eq hR hk.symm hx hx'
  by_cases hS : ∀ K ∈ S, x'.1 ∉ K ∨ K = Finset.univ
  · obtain ⟨z, hz₁, hz₂, hz, hz'⟩ := exists_fits_flip hx hk hS
    exact (reach_of_fst_eq hR hz₁.symm hx hz).trans
      ((reach_flip_two hR hz').trans (reach_of_fst_eq hR hz₂ hz' hx'))
  · push Not at hS
    obtain ⟨K, hK, hj, hne⟩ := hS
    obtain ⟨p, rfl⟩ := hx' K hK
    have key : ∀ (x : Flag) (f b : Bool) (p : Fin 4), x.1 ∈ roundListing f b x p →
        roundListing f b x p = Finset.univ := by decide +kernel
    exact absurd (key _ _ _ p hj) hne

end IsRelativeRound

/-- On a cell of a free face the order of the vertices is that of `o`. -/
theorem lt_of_onFreeFace {T : TetraSystem W B} (hT : T.IsGlued) {o : W → ℕ}
    (ho : ∀ a, T.mate a = none →
      StrictMono fun i : Fin 3 => o (faceMapping T a (stdSimplex.vertex i)))
    {c : Fin T.card} {K : Finset (Fin 4)} (hK : OnFreeFace T c K) (hne : K.Nonempty) {i j : Fin 4}
    (hi : i ∈ K) (hj : j ∈ K) (hij : i < j) :
    o (cellPoint T c {i}) < o (cellPoint T c {j}) := by
  obtain ⟨a, ha, S, hS, e⟩ := hK
  have point : ∀ (b : Fin T.card × Fin 4) (l : Fin 3),
      cellPoint T b.1 {b.2.succAbove l} = faceMapping T b (stdSimplex.vertex l) := fun b l => by
    rw [← cellCentre_singleton, faceMapping_cellCentre b (Finset.singleton_nonempty l),
      Finset.map_singleton]
    rfl
  refine cellPoint_step hT (P := fun d L => ∀ p ∈ L, ∀ q ∈ L, p < q →
    o (cellPoint T d {p}) < o (cellPoint T d {q})) ?_ (hS.map) hne e.symm ?_ i hi j hj hij
  · intro b b' hb R _ h p hp q hq hpq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨l', hl', rfl⟩ := Finset.mem_map.1 hq
    have h' := h _ (Finset.mem_map_of_mem _ hl) _ (Finset.mem_map_of_mem _ hl')
      (Fin.succAbove_lt_succAbove_iff.2 (Fin.succAbove_lt_succAbove_iff.1 hpq))
    have e₁ := cellPoint_face hb (Finset.singleton_nonempty l)
    have e₂ := cellPoint_face hb (Finset.singleton_nonempty l')
    simp only [Finset.map_singleton] at e₁ e₂
    rwa [e₁, e₂] at h'
  · intro p hp q hq hpq
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨l', -, rfl⟩ := Finset.mem_map.1 hq
    show o (cellPoint T a.1 {a.2.succAbove l}) < o (cellPoint T a.1 {a.2.succAbove l'})
    rw [point, point]
    exact ho a ha (Fin.succAbove_lt_succAbove_iff.1 hpq)

namespace IsRelativeRound

variable {T T' : TetraSystem W B} {u : Fin T.card → Flag → Fin T'.card}
  (hR : IsRelativeRound T T' u)

include hR in
/-- A face of a round is free, or it is glued to one with cells of the same points. -/
theorem mate_cases (c : Fin T.card) (x : Flag) (p : Fin 4) :
    (isFreeFlag T c x = true ∧ p = 3 ∧ T'.mate (u c x, p) = none) ∨
      ∃ c' x' p', T'.mate (u c x, p) = some (u c' x', p') ∧
      ∀ i, cellPoint T c (roundCells T c x (p.succAbove i)) =
        cellPoint T c' (roundCells T c' x' (p'.succAbove i)) := by
  have key : ∀ (x : Flag) (f b : Bool) (p : Fin 4), (f = true → b = true) →
      (f = true ∧ p = 3) ∨ ∃ (x' : Flag) (d : Fin 4),
        roundListing f b x' = roundListing f b x ∧ roundPlace f b x' d = p ∧
          x'.1 = x.1 ∧ (f = true ∨ x'.2.1 = x.2.1) ∧ (d = 0 → b = false) ∧
          ((d = 1 ∨ d = 3) → f = false) := by
    rintro ⟨k, l, m⟩ (_ | _) (_ | _) p h
    · exact .inr ⟨(k, l, m), p, rfl, by fin_cases p <;> rfl, rfl, .inr rfl, fun _ => rfl,
        fun _ => rfl⟩
    · obtain rfl | rfl | ⟨m', rfl⟩ : p = 2 ∨ p = 3 ∨ ∃ m' : Fin 2, m'.castSucc.castSucc = p := by
        revert p; decide
      · exact .inr ⟨(k, l, m), 1, by simp [roundPlace]⟩
      · exact .inr ⟨(k, l, m), 2, by simp [roundPlace]⟩
      · exact .inr ⟨(k, l, m'), 3, by simp [roundPlace, roundListing]⟩
    · exact absurd (h rfl) (by decide)
    · obtain rfl | ⟨l', rfl⟩ : p = 3 ∨ ∃ l' : Fin 3, l'.castSucc = p := by revert p; decide
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨(k, l', m), 2, by simp [roundPlace, roundListing]⟩
  rcases key x (isFreeFlag T c x) (isRimFlag T c x) p isRimFlag_of_isFreeFlag with
    ⟨hf, rfl⟩ | ⟨⟨k, l, m⟩, d, hcells, hplace, hk, hl, hd₀, hd₁⟩
  · exact Or.inl ⟨hf, rfl, hR.mate_free c x hf⟩
  obtain rfl : k = x.1 := hk
  have hf : isFreeFlag T c (x.1, l, m) = isFreeFlag T c x := rfl
  have hb : isRimFlag T c (x.1, l, m) = isRimFlag T c x := by
    rcases hl with h | rfl
    · rw [isRimFlag_of_isFreeFlag h, isRimFlag_of_isFreeFlag (hf.trans h)]
    · rfl
  have hc : roundCells T c (x.1, l, m) = roundCells T c x := by
    simp only [roundCells, hf, hb]
    exact hcells
  have hu : u c (x.1, l, m) = u c x := hR.eq_of_cells c _ _ hc
  have hp : cellsPlace T c (x.1, l, m) d = p := by
    simp only [cellsPlace, hf, hb]
    exact hplace
  rw [← hu, ← hp, ← hc]
  refine Or.inr ?_
  rcases (by omega : (d : ℕ) = 0 ∨ (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 3) with h | h | h | h
  · obtain rfl : d = 0 := Fin.ext h
    have hr := hb.trans (hd₀ rfl)
    refine ⟨c, _, _, hR.mate_zero c _ hr, fun i => congrArg (cellPoint T c) ?_⟩
    have hr' : isRimFlag T c (flagFlip (x.1, l, m) 0) = false := hr
    have hf₀ : isFreeFlag T c (x.1, l, m) = false := by
      by_contra h'
      rw [isRimFlag_of_isFreeFlag ((Bool.not_eq_false _).mp h')] at hr
      exact Bool.noConfusion hr
    simp only [roundCells, cellsPlace, hr, hr', hf₀,
      show isFreeFlag T c (flagFlip (x.1, l, m) 0) = false from hf₀]
    exact (roundListing_flip_zero _).1 i
  · obtain rfl : d = 1 := Fin.ext h
    have hf₁ := hf.trans (hd₁ (Or.inl rfl))
    obtain ⟨⟨c', k'⟩, hm⟩ := Option.ne_none_iff_exists'.1 (isFreeFlag_eq_false.1 hf₁)
    refine ⟨c', _, _, hR.mate_one c _ c' k' hm, fun i => ?_⟩
    obtain ⟨S, hS, e₁, e₂⟩ := roundListing_across (x.1, l, m) (isRimFlag T c (x.1, l, m)) k' i
    have hf₂ : isFreeFlag T c' (k', l, m) = false :=
      isFreeFlag_eq_false.2 (by rw [T.mate_symm _ _ hm]; simp)
    simp only [roundCells, cellsPlace, hf₁, hf₂, isRimFlag_mate (x := (x.1, l, m)) hm]
    rw [e₁, e₂]
    exact cellPoint_face hm hS
  · obtain rfl : d = 2 := Fin.ext h
    refine ⟨c, _, _, hR.mate_two c _, fun i => congrArg (cellPoint T c) ?_⟩
    have e := isRimFlag_flip_two T c (x.1, l, m)
    simp only [roundCells, cellsPlace, e]
    exact (roundListing_flip_two _ _ _ _ isRimFlag_of_isFreeFlag
      fun h => e ▸ isRimFlag_of_isFreeFlag h).1 i
  · obtain rfl : d = 3 := Fin.ext h
    have hf₁ := hf.trans (hd₁ (Or.inr rfl))
    refine ⟨c, _, _, hR.mate_three c _ hf₁, fun i => congrArg (cellPoint T c) ?_⟩
    simp only [roundCells, cellsPlace, hf₁,
      show isFreeFlag T c (flagFlip (x.1, l, m) 3) = false from hf₁]
    exact (roundListing_flip_three _ _ _).1 i

include hR in
/-- **The numbers of a round**: one for each cell that a vertex stands for. -/
theorem exists_labelling (hT : T.IsGlued) (o : W → ℕ)
    (ho : ∀ a, T.mate a = none →
      StrictMono fun i : Fin 3 => o (faceMapping T a (stdSimplex.vertex i))) :
    ∃ (N : ℕ) (v : Fin T'.card → Fin 4 → Fin N), IsLabelling T' v ∧
      ∀ c x p c' x' p', v (u c x) p = v (u c' x') p' ↔
        cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' p') := by
  classical
  choose old flag hflag using hR.surjective
  let key : Fin T'.card × Fin 4 → W := fun z =>
    cellPoint T (old z.1) (roundCells T (old z.1) (flag z.1) z.2)
  have hkey : ∀ c x p, key (u c x, p) = cellPoint T c (roundCells T c x p) := fun c x p => by
    obtain ⟨e₁, e₂⟩ := hR.eq_cells _ _ _ _ (hflag (u c x))
    simp only [key]
    rw [e₁] at e₂ ⊢
    rw [e₂]
  let rank : Fin T'.card × Fin 4 → ℕ := fun z =>
    cellRank (roundCells T (old z.1) (flag z.1) z.2)
  have hrank : ∀ z z', key z = key z' → rank z = rank z' := fun z z' e => by
    exact congrArg (fun n => if n = 1 then 0 else 5 - n) (card_eq_of_cellPoint_eq hT
      (roundListing_nonempty _ _ _ _) (roundListing_nonempty _ _ _ _) e)
  -- a finite list of the points, and the order of the numbers
  let pts : Finset W := Finset.univ.image key
  let code : Fin T'.card × Fin 4 → ℕ ×ₗ ℕ ×ₗ Fin pts.card := fun z => toLex (rank z,
    toLex (o (key z), pts.equivFin ⟨key z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩))
  have hcode : ∀ z z', code z = code z' ↔ key z = key z' := fun z z' => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (Prod.ext_iff.1 (toLex.injective (Prod.ext_iff.1 (toLex.injective e)).2)).2
      exact congrArg Subtype.val (pts.equivFin.injective this)
    · simp only [code, hrank z z' e, e]
  let V : Finset (ℕ ×ₗ ℕ ×ₗ Fin pts.card) := Finset.univ.image code
  let num := (V.orderIsoOfFin rfl).symm
  let v : Fin T'.card → Fin 4 → Fin V.card := fun t p =>
    num ⟨code (t, p), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hv : ∀ c x p c' x' p', v (u c x) p = v (u c' x') p' ↔
      cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' p') :=
    fun c x p c' x' p' => by
    rw [← hkey, ← hkey, ← hcode]
    exact ⟨fun h => congrArg Subtype.val (num.injective h),
      fun h => congrArg num (Subtype.ext h)⟩
  refine ⟨V.card, v, ⟨fun t p q hpq => num.strictMono (show code (t, p) < code (t, q) from ?_),
    fun i => ?_, ?_⟩, hv⟩
  · simp only [code, Prod.Lex.toLex_lt_toLex, rank, key]
    rcases roundListing_rank (flag t) (isFreeFlag T (old t) (flag t))
      (isRimFlag T (old t) (flag t)) p q hpq with h | ⟨i, j, hij, hi, hj, h⟩
    · exact Or.inl h
    simp only [roundCells, hi, hj]
    refine Or.inr ⟨by simp [cellRank], Or.inl ?_⟩
    rcases h with ⟨hf, hi', hj'⟩ | ⟨hb, hi', hj'⟩
    · refine lt_of_onFreeFace hT ho (K := {(flag t).1}ᶜ) ⟨(old t, (flag t).1),
        isFreeFlag_eq_true.1 hf, Finset.univ, Finset.univ_nonempty, ?_⟩ ⟨i, by simp [hi']⟩
        (by simp [hi']) (by simp [hj']) hij
      refine congrArg (cellPoint T (old t)) (Finset.ext fun l => ?_)
      rcases Fin.eq_self_or_eq_succAbove (flag t).1 l with rfl | ⟨l', rfl⟩
      · simp [Fin.succAbove_ne]
      · simp [Fin.succAbove_ne]
    · exact lt_of_onFreeFace hT ho (by simpa [isRimFlag] using hb) (flagEdge_nonempty _) hi' hj' hij
  · obtain ⟨z, rfl⟩ := num.surjective i
    obtain ⟨⟨t, p⟩, -, hz⟩ := Finset.mem_image.1 z.2
    exact ⟨t, p, congrArg num (Subtype.ext hz)⟩
  · rintro ⟨t, p⟩ ⟨t', p'⟩ hm i
    obtain ⟨c, x, rfl⟩ := hR.surjective t
    rcases mate_cases hR c x p with ⟨-, -, h⟩ | ⟨c', x', q, h, hi⟩
    · simp [h] at hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ (h.symm.trans hm))
    exact (hv _ _ _ _ _ _).2 (hi i)

end IsRelativeRound


/-- A point of a tetrahedron is read off by numbers that do not repeat. -/
theorem map_apply_of_injective {m n : ℕ} {f : Fin m → Fin n} (hf : Injective f)
    (y : stdSimplex ℝ (Fin m)) (p : Fin m) : stdSimplex.map f y (f p) = y p := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single p]
  · exact fun q hq hne => absurd (hf (Finset.mem_filter.1 hq).2) hne
  · simp

/-- Where there is weight on a number, a vertex with weight has it. -/
theorem exists_weight_of_map_ne {m n : ℕ} {f : Fin m → Fin n} {y : stdSimplex ℝ (Fin m)}
    {i : Fin n} (h : stdSimplex.map f y i ≠ 0) : ∃ p, f p = i ∧ y p ≠ 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h
  obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, (Finset.mem_filter.1 hp).2, hp'⟩

/-- The vertices with weight. -/
def pointSupport {n : ℕ} (y : stdSimplex ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun p => y p ≠ 0

theorem mem_pointSupport {n : ℕ} {y : stdSimplex ℝ (Fin n)} {p : Fin n} :
    p ∈ pointSupport y ↔ y p ≠ 0 := by
  simp [pointSupport]

theorem pointSupport_nonempty {n : ℕ} (y : stdSimplex ℝ (Fin n)) : (pointSupport y).Nonempty := by
  by_contra hn
  have h1 : ∑ p, y p = 1 := y.2.2
  rw [Finset.sum_eq_zero fun p _ => by_contra fun h => hn ⟨p, mem_pointSupport.2 h⟩] at h1
  exact zero_ne_one h1

set_option synthInstance.maxSize 4000 in
/-- Several vertices of one listing lie on a free face or are the edge on one. -/
theorem roundListing_singletons : ∀ (x : Flag) (f b : Bool) (P : Finset (Fin 4)),
    2 ≤ P.card → (∀ p ∈ P, (roundListing f b x p).card = 1) →
      (f = true ∧ x.1 ∉ P.biUnion (roundListing f b x)) ∨
        (b = true ∧ P.biUnion (roundListing f b x) = flagEdge x) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The cell at the place across a face meets the place left out. -/
theorem mem_roundListing_one : ∀ (x : Flag) (b : Bool),
    x.1 ∈ roundListing false b x (roundPlace false b x 1) := by
  decide +kernel

/-- The cells of the vertices with weight. -/
def weightCells (T : TetraSystem W B) (c : Fin T.card) (x : Flag) (y : stdSimplex ℝ (Fin 4)) :
    Finset (Finset (Fin 4)) :=
  (pointSupport y).image (roundCells T c x)

/-- The vertices of the cells with weight. -/
def weightSpan (T : TetraSystem W B) (c : Fin T.card) (x : Flag) (y : stdSimplex ℝ (Fin 4)) :
    Finset (Fin 4) :=
  (pointSupport y).biUnion (roundCells T c x)

theorem roundCells_nonempty (T : TetraSystem W B) (c : Fin T.card) (x : Flag) (p : Fin 4) :
    (roundCells T c x p).Nonempty :=
  roundListing_nonempty _ _ _ _

theorem weightSpan_nonempty (T : TetraSystem W B) (c : Fin T.card) (x : Flag)
    (y : stdSimplex ℝ (Fin 4)) : (weightSpan T c x y).Nonempty :=
  Finset.biUnion_nonempty.2
    ((pointSupport_nonempty y).imp fun p hp => ⟨hp, roundCells_nonempty T c x p⟩)

theorem weightSpan_eq (T : TetraSystem W B) (c : Fin T.card) (x : Flag)
    (y : stdSimplex ℝ (Fin 4)) : weightSpan T c x y = (weightCells T c x y).biUnion id := by
  simp only [weightSpan, weightCells, Finset.image_biUnion, id_eq]

theorem mem_weightCells {T : TetraSystem W B} {c : Fin T.card} {x : Flag}
    {y : stdSimplex ℝ (Fin 4)} {p : Fin 4} (hp : y p ≠ 0) :
    roundCells T c x p ∈ weightCells T c x y :=
  Finset.mem_image_of_mem _ (mem_pointSupport.2 hp)

theorem fits_weightCells (T : TetraSystem W B) (c : Fin T.card) (x : Flag)
    (y : stdSimplex ℝ (Fin 4)) : Fits T (weightCells T c x y) c x := fun K hK => by
  obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hK
  exact ⟨p, hp⟩

/-- In a tetrahedron with four points as vertices a cell is known by its name. -/
theorem eq_of_cellPoint_eq {T : TetraSystem W B} (hT : T.IsGlued)
    {c : Fin T.card} (hinj : Injective fun i => cellPoint T c {i}) {K K' : Finset (Fin 4)}
    (hK : K.Nonempty) (hK' : K'.Nonempty) (h : cellPoint T c K = cellPoint T c K') : K = K' :=
  Finset.coe_injective (hinj.image_injective (image_vertexPoint_eq hT hK hK' h))

namespace IsRelativeRound

variable {T T' : TetraSystem W B} {u : Fin T.card → Flag → Fin T'.card}
  (hR : IsRelativeRound T T' u) (hT : T.IsGlued)
  (hinj : ∀ c, Injective fun i => cellPoint T c {i}) {N : ℕ}
  {v : Fin T'.card → Fin 4 → Fin N} (hlab : IsLabelling T' v)
  (hv : ∀ c x p c' x' p', v (u c x) p = v (u c' x') p' ↔
    cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' p'))

include hlab hv in
/-- Equal coordinates pair the cells with weight by their names. -/
theorem exists_partner {c c' : Fin T.card} {x x' : Flag} {y y' : stdSimplex ℝ (Fin 4)}
    (e : stdSimplex.map (v (u c x)) y = stdSimplex.map (v (u c' x')) y') {p : Fin 4}
    (hp : p ∈ pointSupport y) :
    ∃ q ∈ pointSupport y',
      cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' q) := by
  obtain ⟨q, hq, hq'⟩ := exists_weight_of_map_ne (f := v (u c' x')) (y := y')
    (i := v (u c x) p) (by
      rw [← e, map_apply_of_injective (hlab.strictMono _).injective]
      exact mem_pointSupport.1 hp)
  exact ⟨q, mem_pointSupport.2 hq', (hv _ _ _ _ _ _).1 hq.symm⟩

include hT hinj hlab hv in
/-- In one old tetrahedron equal coordinates have the same cells with weight. -/
theorem weightCells_eq {c : Fin T.card} {x x' : Flag} {y y' : stdSimplex ℝ (Fin 4)}
    (e : stdSimplex.map (v (u c x)) y = stdSimplex.map (v (u c x')) y') :
    weightCells T c x y = weightCells T c x' y' := by
  apply Finset.Subset.antisymm <;> intro K hK <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hK
  · obtain ⟨q, hq, h⟩ := exists_partner hlab hv e hp
    exact Finset.mem_image.2 ⟨q, hq, (eq_of_cellPoint_eq hT (hinj c)
      (roundCells_nonempty _ _ _ _) (roundCells_nonempty _ _ _ _) h).symm⟩
  · obtain ⟨q, hq, h⟩ := exists_partner hlab hv e.symm hp
    exact Finset.mem_image.2 ⟨q, hq, (eq_of_cellPoint_eq hT (hinj c)
      (roundCells_nonempty _ _ _ _) (roundCells_nonempty _ _ _ _) h).symm⟩

include hR hT hinj hlab hv in
/-- A point moves to any flag of its tetrahedron that holds its cells. -/
theorem exists_move {c : Fin T.card} {x z : Flag} {y : stdSimplex ℝ (Fin 4)}
    (hz : Fits T (weightCells T c x y) c z) :
    ∃ y₁, EqvGen T'.Glue (u c x, y) (u c z, y₁) ∧ weightCells T c z y₁ = weightCells T c x y := by
  have h : Reach u (weightCells T c x y) c x z :=
    hR.reach (S := weightCells T c x y) (fits_weightCells T c x y) hz
  have hy : ∀ p, y p ≠ 0 → roundCells T c x p ∈ weightCells T c x y := fun p => mem_weightCells
  obtain ⟨y₁, e₁, -⟩ := h y hy
  have e₂ : stdSimplex.map (v (u c x)) y = stdSimplex.map (v (u c z)) y₁ := hlab.map_eq e₁
  exact ⟨y₁, e₁, (weightCells_eq (u := u) hT hinj hlab hv e₂).symm⟩

include hT hlab hv in
/-- Vertices with weight have their points among those of the other. -/
theorem image_weightSpan_subset {c c' : Fin T.card} {x x' : Flag} {y y' : stdSimplex ℝ (Fin 4)}
    (e : stdSimplex.map (v (u c x)) y = stdSimplex.map (v (u c' x')) y')
    (hone : ∀ p ∈ pointSupport y, (roundCells T c x p).card = 1) :
    (fun i => cellPoint T c {i}) '' ↑(weightSpan T c x y) ⊆
      (fun i => cellPoint T c' {i}) '' ↑(weightSpan T c' x' y') := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 hi
  obtain ⟨q, hq, hpq⟩ := exists_partner hlab hv e hp
  obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 (hone p hp)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 ((card_eq_of_cellPoint_eq hT (roundCells_nonempty _ _ _ _)
    (roundCells_nonempty _ _ _ _) hpq).symm.trans (hone p hp))
  rw [hi', Finset.mem_singleton] at hip
  subst hip
  refine ⟨j, Finset.mem_biUnion.2 ⟨q, hq, hj.symm ▸ Finset.mem_singleton_self j⟩, ?_⟩
  rw [hi', hj] at hpq
  exact hpq.symm

include hT in
/-- Several vertices with weight alone span a cell of a free face. -/
theorem exists_free_weightSpan {c : Fin T.card} {x : Flag} {y : stdSimplex ℝ (Fin 4)}
    (hone : ∀ p ∈ pointSupport y, (roundCells T c x p).card = 1)
    (h2 : 2 ≤ (weightSpan T c x y).card) :
    ∃ a, T.mate a = none ∧ ∃ S : Finset (Fin 3), S.Nonempty ∧
      cellPoint T c (weightSpan T c x y) = faceMapping T a (cellCentre S) ∧
      (fun i => cellPoint T c {i}) '' ↑(weightSpan T c x y) =
        (fun i => faceMapping T a (stdSimplex.vertex i)) '' ↑S := by
  have hP : 2 ≤ (pointSupport y).card := by
    have := h2.trans Finset.card_biUnion_le
    rwa [Finset.sum_congr rfl hone, ← Finset.card_eq_sum_ones] at this
  have hne := weightSpan_nonempty T c x y
  have hface : OnFreeFace T c (weightSpan T c x y) := by
    rcases roundListing_singletons x _ _ (pointSupport y) hP hone with ⟨hf, hx⟩ | ⟨hb, hx⟩
    · obtain ⟨S, hS⟩ := exists_map_succAboveEmb (j := x.1) (K := weightSpan T c x y) hx
      exact ⟨(c, x.1), isFreeFlag_eq_true.1 hf, S, Finset.map_nonempty.1 (hS ▸ hne), by rw [hS]⟩
    · simp only [isRimFlag, decide_eq_true_eq] at hb
      exact (show weightSpan T c x y = flagEdge x from hx) ▸ hb
  obtain ⟨a, ha, S, hS, h⟩ := hface
  refine ⟨a, ha, S, hS, h.trans (faceMapping_cellCentre a hS).symm, ?_⟩
  rw [image_vertexPoint_eq hT hne (hS.map) h, Finset.coe_map, image_image]
  refine image_congr fun l _ => ?_
  rw [← cellCentre_singleton, faceMapping_cellCentre a (Finset.singleton_nonempty l),
    Finset.map_singleton]

include hT hinj hlab hv in
/-- **Equal coordinates span cells with one name.** -/
theorem cellPoint_weightSpan {o : W → ℕ} (hrim : IsSimplicialRim (freeFaces T) o)
    {c c' : Fin T.card} {x x' : Flag} {y y' : stdSimplex ℝ (Fin 4)}
    (e : stdSimplex.map (v (u c x)) y = stdSimplex.map (v (u c' x')) y') :
    cellPoint T c (weightSpan T c x y) = cellPoint T c' (weightSpan T c' x' y') := by
  have card_eq : ∀ {c c' x x' p q},
      cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' q) →
        (roundCells T c x p).card = (roundCells T c' x' q).card := fun h =>
    card_eq_of_cellPoint_eq hT (roundCells_nonempty _ _ _ _) (roundCells_nonempty _ _ _ _) h
  by_cases hbig : ∃ p ∈ pointSupport y, 2 ≤ (roundCells T c x p).card
  · obtain ⟨p₀, hp₀, hp₀'⟩ := hbig
    obtain ⟨p, hp, hmax⟩ := (pointSupport y).exists_max_image
      (fun p => (roundCells T c x p).card) ⟨p₀, hp₀⟩
    obtain ⟨q, hq, hpq⟩ := exists_partner hlab hv e hp
    have h2 : 2 ≤ (roundCells T c x p).card := hp₀'.trans (hmax p₀ hp₀)
    have span_eq : ∀ {c : Fin T.card} {x : Flag} {y : stdSimplex ℝ (Fin 4)} {p : Fin 4},
        p ∈ pointSupport y → 2 ≤ (roundCells T c x p).card →
        (∀ r ∈ pointSupport y, (roundCells T c x r).card ≤ (roundCells T c x p).card) →
          weightSpan T c x y = roundCells T c x p := fun {c x y p} hp h2 hmax =>
      (Finset.biUnion_subset.2 fun r hr => roundListing_le _ _ _ r p h2 (hmax r hr)).antisymm
        (Finset.subset_biUnion_of_mem _ hp)
    rw [span_eq hp h2 hmax, span_eq hq (card_eq hpq ▸ h2) fun r hr => ?_]
    · exact hpq
    obtain ⟨p', hp', hrp⟩ := exists_partner hlab hv e.symm hr
    rw [card_eq hrp, ← card_eq hpq]
    exact hmax p' hp'
  push Not at hbig
  have hone : ∀ p ∈ pointSupport y, (roundCells T c x p).card = 1 := fun p hp => by
    have := (roundCells_nonempty T c x p).card_pos
    have := hbig p hp
    omega
  have hone' : ∀ q ∈ pointSupport y', (roundCells T c' x' q).card = 1 := fun q hq => by
    obtain ⟨p, hp, hqp⟩ := exists_partner hlab hv e.symm hq
    rw [card_eq hqp]
    exact hone p hp
  have himg := (image_weightSpan_subset hT hlab hv e hone).antisymm
    (image_weightSpan_subset hT hlab hv e.symm hone')
  have hcard : (weightSpan T c x y).card = (weightSpan T c' x' y').card := by
    have := congrArg Set.ncard himg
    rwa [(hinj c).injOn.ncard_image, (hinj c').injOn.ncard_image, ncard_coe_finset,
      ncard_coe_finset] at this
  by_cases h2 : 2 ≤ (weightSpan T c x y).card
  · obtain ⟨a, ha, S, hS, e₁, i₁⟩ := exists_free_weightSpan hT hone h2
    obtain ⟨a', ha', S', hS', e₂, i₂⟩ := exists_free_weightSpan hT hone' (hcard ▸ h2)
    rw [e₁, e₂]
    exact hrim.eq_of_vertices _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ S S' hS hS'
      (i₁.symm.trans (himg.trans i₂))
  have h1 : (weightSpan T c x y).card = 1 := by
    have := (weightSpan_nonempty T c x y).card_pos
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (hcard.symm.trans h1)
  rw [hi, hj, Finset.coe_singleton, Finset.coe_singleton, image_singleton, image_singleton] at himg
  rw [hi, hj]
  exact singleton_injective himg

include hR hT hinj hlab hv in
/-- A point passes a glued face that holds the cell it spans. -/
theorem exists_cross {a b : Fin T.card × Fin 4} (hab : T.mate a = some b) {S : Finset (Fin 3)}
    {x₁ : Flag} {y₁ : stdSimplex ℝ (Fin 4)}
    (hL : weightSpan T a.1 x₁ y₁ = S.map (Fin.succAboveEmb a.2)) :
    ∃ x₂ y₂, EqvGen T'.Glue (u a.1 x₁, y₁) (u b.1 x₂, y₂) ∧
      weightSpan T b.1 x₂ y₂ = S.map (Fin.succAboveEmb b.2) := by
  obtain ⟨a, j⟩ := a
  obtain ⟨b, k⟩ := b
  have hoff : ∀ K ∈ weightCells T a x₁ y₁, j ∉ K := fun K hK hj => by
    refine notMem_map_succAboveEmb j S (hL ▸ ?_)
    rw [weightSpan_eq]
    exact Finset.mem_biUnion.2 ⟨K, hK, hj⟩
  obtain ⟨z, rfl, y₂, e₂, hc₂⟩ : ∃ z : Flag, z.1 = j ∧ ∃ y₂,
      EqvGen T'.Glue (u a x₁, y₁) (u a z, y₂) ∧
        weightCells T a z y₂ = weightCells T a x₁ y₁ := by
    rcases eq_or_ne j x₁.1 with rfl | hj
    · exact ⟨x₁, rfl, y₁, .refl _, rfl⟩
    · obtain ⟨w, -, hw, -, hw'⟩ :=
        exists_fits_flip (fits_weightCells T a x₁ y₁) hj fun K hK => Or.inl (hoff K hK)
      exact ⟨_, hw, exists_move hR hT hinj hlab hv hw'⟩
  have hf : isFreeFlag T a z = false := isFreeFlag_eq_false.2 (by rw [hab]; simp)
  have hf' : isFreeFlag T b (k, z.2) = false :=
    isFreeFlag_eq_false.2 (by rw [T.mate_symm _ _ hab]; simp)
  have hrimz := isRimFlag_mate (x := z) hab
  have hplace : y₂ (cellsPlace T a z 1) = 0 := by
    by_contra hne
    refine hoff (roundCells T a z (cellsPlace T a z 1)) ?_ ?_
    · rw [← hc₂]
      exact mem_weightCells hne
    simp only [roundCells, cellsPlace, hf]
    exact mem_roundListing_one z _
  obtain ⟨y₃, e₃, h0, hy₃⟩ := exists_glue (hR.mate_one a z b k hab) hplace
  refine ⟨_, y₃, e₂.trans _ _ _ e₃, ?_⟩
  choose Si hSi hSa hSb using roundListing_across z (isRimFlag T a z) k
  have hSa' : ∀ i, roundCells T a z ((cellsPlace T a z 1).succAbove i) =
      (Si i).map (Fin.succAboveEmb z.1) := fun i => by
    simp only [roundCells, cellsPlace, hf]
    exact hSa i
  have hSb' : ∀ i, roundCells T b (k, z.2) ((cellsPlace T b (k, z.2) 1).succAbove i) =
      (Si i).map (Fin.succAboveEmb k) := fun i => by
    simp only [roundCells, cellsPlace, hf', hrimz]
    exact hSb i
  have hS : ∀ l, l ∈ S ↔ ∃ i, y₂ ((cellsPlace T a z 1).succAbove i) ≠ 0 ∧ l ∈ Si i := by
    intro l
    rw [← Finset.mem_map' (Fin.succAboveEmb z.1), ← hL, weightSpan_eq, ← hc₂, ← weightSpan_eq]
    simp only [weightSpan, Finset.mem_biUnion, mem_pointSupport]
    constructor
    · rintro ⟨p, hp, hl⟩
      rcases Fin.eq_self_or_eq_succAbove (cellsPlace T a z 1) p with rfl | ⟨i, rfl⟩
      · exact absurd hplace hp
      rw [hSa', Finset.mem_map'] at hl
      exact ⟨i, hp, hl⟩
    · rintro ⟨i, hp, hl⟩
      exact ⟨_, hp, hSa' i ▸ Finset.mem_map_of_mem _ hl⟩
  ext l
  simp only [weightSpan, Finset.mem_biUnion, mem_pointSupport, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, hl⟩
    rcases Fin.eq_self_or_eq_succAbove (cellsPlace T b (k, z.2) 1) p with rfl | ⟨i, rfl⟩
    · exact absurd h0 hp
    rw [hSb', Finset.mem_map] at hl
    obtain ⟨l', hl', e'⟩ := hl
    exact ⟨l', (hS l').2 ⟨i, hy₃ i ▸ hp, hl'⟩, e'⟩
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨i, hp, hl⟩ := (hS l').1 hl'
    exact ⟨_, (hy₃ i).symm ▸ hp, hSb' i ▸ Finset.mem_map_of_mem _ hl⟩

include hR hT hinj hlab hv in
/-- **Points with equal coordinates on the numbers are glued.** -/
theorem eqvGen_of_map_eq {o : W → ℕ} (hrim : IsSimplicialRim (freeFaces T) o)
    (t t' : Fin T'.card) (y y' : stdSimplex ℝ (Fin 4))
    (e : stdSimplex.map (v t) y = stdSimplex.map (v t') y') : EqvGen T'.Glue (t, y) (t', y') := by
  obtain ⟨c, x, rfl⟩ := hR.surjective t
  obtain ⟨c', x', rfl⟩ := hR.surjective t'
  obtain ⟨x₁, y₁, e₁, -⟩ := cellPoint_step hT
    (P := fun d L => ∃ x₁ y₁, EqvGen T'.Glue (u c x, y) (u d x₁, y₁) ∧ weightSpan T d x₁ y₁ = L)
    (fun a b hab S _ h => by
      obtain ⟨x₁, y₁, e₁, hL⟩ := h
      obtain ⟨x₂, y₂, e₂, hS⟩ := exists_cross hR hT hinj hlab hv hab hL
      exact ⟨x₂, y₂, e₁.trans _ _ _ e₂, hS⟩)
    (weightSpan_nonempty T c x y) (weightSpan_nonempty T c' x' y')
    (cellPoint_weightSpan hT hinj hlab hv hrim e) ⟨x, y, .refl _, rfl⟩
  have h₁ : stdSimplex.map (v (u c' x₁)) y₁ = stdSimplex.map (v (u c' x')) y' :=
    (hlab.map_eq e₁).symm.trans e
  obtain ⟨y₂, e₂, -⟩ := exists_move hR hT hinj hlab hv (x := x₁) (z := x') (y := y₁)
    (weightCells_eq hT hinj hlab hv h₁ ▸ fits_weightCells T c' x' y')
  have h₂ := (hlab.map_eq e₂).symm.trans h₁
  obtain rfl : y₂ = y' := stdSimplex.ext (funext fun p => by
    have := congrArg (fun z : stdSimplex ℝ (Fin N) => z (v (u c' x') p)) h₂
    simpa only [map_apply_of_injective (hlab.strictMono _).injective] using this)
  exact e₁.trans _ _ _ e₂

end IsRelativeRound


/-- The number of a vertex of a free face. -/
def IsRimLabel (T : TetraSystem W B) {N : ℕ} (v : Fin T.card → Fin 4 → Fin N) (i : Fin N) : Prop :=
  ∃ a, T.mate a = none ∧ ∃ l, v a.1 (a.2.succAbove l) = i

set_option synthInstance.maxSize 4000 in
/-- On a free face the first three cells are its vertices. -/
theorem roundListing_free : ∀ (x : Flag) (b : Bool) (l : Fin 3),
    roundListing true b x ((3 : Fin 4).succAbove l) = {x.1.succAbove l} := by
  decide +kernel

namespace IsRelativeRound

variable {T T' : TetraSystem W B} {u : Fin T.card → Flag → Fin T'.card}
  (hR : IsRelativeRound T T' u) (hT : T.IsGlued) {N : ℕ} {v : Fin T'.card → Fin 4 → Fin N}
  (hv : ∀ c x p c' x' p', v (u c x) p = v (u c' x') p' ↔
    cellPoint T c (roundCells T c x p) = cellPoint T c' (roundCells T c' x' p'))

include hR hT hv in
/-- A number of a free face names a vertex. -/
theorem card_eq_one_of_isRimLabel {c : Fin T.card} {x : Flag} {p : Fin 4}
    (h : IsRimLabel T' v (v (u c x) p)) : (roundCells T c x p).card = 1 := by
  obtain ⟨⟨t, q⟩, ha, l, e⟩ := h
  obtain ⟨d, y, rfl⟩ := hR.surjective t
  rcases mate_cases hR d y q with ⟨hf, rfl, -⟩ | ⟨c', x', p', hm, -⟩
  · rw [← card_eq_of_cellPoint_eq hT (roundCells_nonempty _ _ _ _) (roundCells_nonempty _ _ _ _)
      ((hv _ _ _ _ _ _).1 e)]
    simp only [roundCells, hf, roundListing_free, Finset.card_singleton]
  · simp [hm] at ha

include hR hT hv in
/-- **Vertices of one tetrahedron lie on one free face** if they are several and vertices of the
system before. -/
theorem exists_free_of_card_one {c : Fin T.card} {x : Flag} {P : Finset (Fin 4)}
    (hP : 2 ≤ P.card) (hone : ∀ p ∈ P, (roundCells T c x p).card = 1) :
    ∃ a, T'.mate a = none ∧ ∀ p ∈ P, ∃ l, v (u c x) p = v a.1 (a.2.succAbove l) := by
  classical
  set K := P.biUnion (roundCells T c x) with hK
  have hne : K.Nonempty := Finset.biUnion_nonempty.2
    ((Finset.card_pos.1 (by omega : 0 < P.card)).imp fun p hp => ⟨hp, roundCells_nonempty T c x p⟩)
  have hface : OnFreeFace T c K := by
    rcases roundListing_singletons x _ _ P hP hone with ⟨hf, hx⟩ | ⟨hb, hx⟩
    · obtain ⟨S, hS⟩ := exists_map_succAboveEmb (j := x.1) (K := K) hx
      exact ⟨(c, x.1), isFreeFlag_eq_true.1 hf, S, Finset.map_nonempty.1 (hS ▸ hne), by rw [hS]⟩
    · simp only [isRimFlag, decide_eq_true_eq] at hb
      exact (show K = flagEdge x from hx) ▸ hb
  obtain ⟨⟨d, k⟩, ha, S, hS, e⟩ := hface
  have hf : isFreeFlag T d (k, 0, 0) = true := isFreeFlag_eq_true.2 ha
  refine ⟨(u d (k, 0, 0), 3), hR.mate_free d _ hf, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hone p hp)
  have hiK : i ∈ K := Finset.mem_biUnion.2 ⟨p, hp, hi.symm ▸ Finset.mem_singleton_self i⟩
  obtain ⟨j, hj, hij⟩ := (image_vertexPoint_eq hT hne hS.map e).subset ⟨i, hiK, rfl⟩
  obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hj
  refine ⟨l, (hv _ _ _ _ _ _).2 ?_⟩
  rw [hi]
  simp only [roundCells, hf, roundListing_free]
  exact hij.symm

include hR hT hv in
/-- **The numbers of the free faces come first in a tetrahedron.** -/
theorem isRimLabel_of_lt {c : Fin T.card} {x : Flag} {p q : Fin 4} (hpq : p < q)
    (h : IsRimLabel T' v (v (u c x) q)) : IsRimLabel T' v (v (u c x) p) := by
  have hq : (roundCells T c x q).card = 1 := card_eq_one_of_isRimLabel hR hT hv h
  rcases roundListing_rank x (isFreeFlag T c x) (isRimFlag T c x) p q hpq with hl |
    ⟨i, j, -, hi, -, -⟩
  · exfalso
    have : cellRank (roundCells T c x q) = 0 := by rw [cellRank, if_pos hq]
    exact absurd (this ▸ hl : cellRank (roundCells T c x p) < 0) (Nat.not_lt_zero _)
  · obtain ⟨a, ha, hl⟩ := exists_free_of_card_one hR hT hv (P := {p, q})
      (by rw [Finset.card_pair hpq.ne]) fun r hr => by
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact (congrArg Finset.card hi).trans (Finset.card_singleton i)
        · exact (Finset.mem_singleton.1 hr) ▸ hq
    obtain ⟨l, e⟩ := hl p (Finset.mem_insert_self p {q})
    exact ⟨a, ha, l, e.symm⟩

include hR hT hv in
/-- **Numbers of the free faces in one tetrahedron are the numbers of one of them.** -/
theorem exists_free_of_isRimLabel {c : Fin T.card} {x : Flag} {P : Finset (Fin 4)}
    (hP : P.Nonempty) (h : ∀ p ∈ P, IsRimLabel T' v (v (u c x) p)) :
    ∃ a, T'.mate a = none ∧ ∀ p ∈ P, ∃ l, v (u c x) p = v a.1 (a.2.succAbove l) := by
  rcases lt_or_ge 1 P.card with hP2 | hP2
  · exact exists_free_of_card_one hR hT hv hP2 fun p hp =>
      card_eq_one_of_isRimLabel hR hT hv (h p hp)
  · obtain ⟨p, hp⟩ := hP
    obtain ⟨a, ha, l, e⟩ := h p hp
    exact ⟨a, ha, fun r hr => ⟨l, (Finset.card_le_one.1 hP2 r hr p hp) ▸ e.symm⟩⟩

end IsRelativeRound

end FieldTheoryResults.Orbifold

end
