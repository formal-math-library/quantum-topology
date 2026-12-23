/-
A round of stages that keeps the free faces of a glued system.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.ActiveStage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# Relative rounds

Stages on all tetrahedra, on the cones over the glued faces and on those over the edges off the
free faces keep the free faces.  A tetrahedron of the result is named by an old one and four of
its cells: the vertices of a free face, or those of an edge on a free face followed by the old
tetrahedron and a glued face, or a vertex, the old tetrahedron, a glued face and an edge.  So it
comes from a flag, and flags that differ at one place give one tetrahedron or neighbours.

## Main definitions

* `FieldTheoryResults.Orbifold.roundListing`: the four cells of a flag.
* `FieldTheoryResults.Orbifold.IsRelativeRound T T' u`: `T'` is a relative round of `T`.

## Main results

* `FieldTheoryResults.Orbifold.exists_relativeRound`: the round.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The edge of the face opposite a vertex that leaves out one of its places. -/
def flagEdge (x : Flag) : Finset (Fin 4) :=
  {x.1, x.1.succAbove x.2.1}ᶜ

/-- The cells of a flag on a free face (`f`) or at an edge on one (`b`). -/
def roundListing (f b : Bool) (x : Flag) : Fin 4 → Finset (Fin 4) :=
  if f then ![{x.1.succAbove 0}, {x.1.succAbove 1}, {x.1.succAbove 2}, Finset.univ]
  else if b then
    ![{x.1.succAbove (x.2.1.succAbove 0)}, {x.1.succAbove (x.2.1.succAbove 1)}, Finset.univ,
      {x.1}ᶜ]
  else ![{x.1.succAbove (x.2.1.succAbove x.2.2.rev)}, Finset.univ, {x.1}ᶜ, flagEdge x]

/-- The cells of a flag as cells of its face, and `none` for the tetrahedron. -/
def roundParts (f b : Bool) (y : Fin 3 × Fin 2) : Fin 4 → Option (Finset (Fin 3)) :=
  if f then ![some {0}, some {1}, some {2}, none]
  else if b then ![some {y.1.succAbove 0}, some {y.1.succAbove 1}, none, some Finset.univ]
  else ![some {y.1.succAbove y.2.rev}, none, some Finset.univ, some {y.1}ᶜ]

/-- A cell of the face opposite `k`, or the tetrahedron, as a cell of the tetrahedron. -/
def ofPart (k : Fin 4) (S : Option (Finset (Fin 3))) : Finset (Fin 4) :=
  S.elim Finset.univ (Finset.map k.succAboveEmb)

theorem ofPart_injective (k : Fin 4) : Injective (ofPart k) := by
  revert k
  decide +kernel

set_option synthInstance.maxSize 4000 in
theorem roundListing_apply : ∀ (x : Flag) (f b : Bool) (p : Fin 4),
    roundListing f b x p = ofPart x.1 (roundParts f b x.2 p) := by
  decide +kernel

/-- The place at which a flag changes the tetrahedron when it changes at `d`. -/
def roundPlace (f b : Bool) (x : Flag) : Fin 4 → Fin 4 :=
  ![0, if b then 2 else 1, if f then x.2.1.castSucc else if b then 3 else 2,
    if b then x.2.2.castSucc.castSucc else 3]

set_option synthInstance.maxSize 4000 in
/-- A change of the face keeps the other three cells. -/
theorem roundListing_flip_two : ∀ (x : Flag) (f b f' : Bool), (f = true → b = true) →
    (f' = true → b = true) →
    (∀ i, roundListing f b x ((roundPlace f b x 2).succAbove i) =
        roundListing f' b (flagFlip x 2) ((roundPlace f' b (flagFlip x 2) 2).succAbove i)) ∧
      ∀ q, roundListing f b x (roundPlace f b x 2) ≠ roundListing f' b (flagFlip x 2) q := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A change of the edge keeps the other three cells. -/
theorem roundListing_flip_three : ∀ (x : Flag) (b b' : Bool),
    (∀ i, roundListing false b x ((roundPlace false b x 3).succAbove i) =
        roundListing false b' (flagFlip x 3)
          ((roundPlace false b' (flagFlip x 3) 3).succAbove i)) ∧
      ∀ q, roundListing false b x (roundPlace false b x 3) ≠
        roundListing false b' (flagFlip x 3) q := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A change of the vertex keeps the other three cells. -/
theorem roundListing_flip_zero : ∀ x : Flag,
    (∀ i, roundListing false false x ((roundPlace false false x 0).succAbove i) =
        roundListing false false (flagFlip x 0)
          ((roundPlace false false (flagFlip x 0) 0).succAbove i)) ∧
      ∀ q, roundListing false false x (roundPlace false false x 0) ≠
        roundListing false false (flagFlip x 0) q := by
  decide +kernel

variable {W : Type} [TopologicalSpace W] {B : Set W}

open scoped Classical in
/-- Whether the face of a flag is free. -/
def isFreeFlag (T : TetraSystem W B) (c : Fin T.card) (x : Flag) : Bool :=
  decide (T.mate (c, x.1) = none)

open scoped Classical in
/-- Whether the edge of a flag is on a free face. -/
def isRimFlag (T : TetraSystem W B) (c : Fin T.card) (x : Flag) : Bool :=
  decide (OnFreeFace T c (flagEdge x))

/-- The cells of a flag of a system. -/
def roundCells (T : TetraSystem W B) (c : Fin T.card) (x : Flag) : Fin 4 → Finset (Fin 4) :=
  roundListing (isFreeFlag T c x) (isRimFlag T c x) x

/-- The place at which a flag of a system changes the tetrahedron. -/
def cellsPlace (T : TetraSystem W B) (c : Fin T.card) (x : Flag) : Fin 4 → Fin 4 :=
  roundPlace (isFreeFlag T c x) (isRimFlag T c x) x

theorem isFreeFlag_eq_true {T : TetraSystem W B} {c : Fin T.card} {x : Flag} :
    isFreeFlag T c x = true ↔ T.mate (c, x.1) = none := by simp [isFreeFlag]

theorem isFreeFlag_eq_false {T : TetraSystem W B} {c : Fin T.card} {x : Flag} :
    isFreeFlag T c x = false ↔ T.mate (c, x.1) ≠ none := by simp [isFreeFlag]

/-- The edge of a flag in the triangle of its face. -/
theorem flagEdge_eq_map : ∀ x : Flag,
    flagEdge x = ({x.2.1}ᶜ : Finset (Fin 3)).map (Fin.succAboveEmb x.1) := by
  decide +kernel

theorem flagEdge_nonempty : ∀ x : Flag, (flagEdge x).Nonempty := by
  decide +kernel

/-- The edges of a free face are on free faces. -/
theorem isRimFlag_of_isFreeFlag {T : TetraSystem W B} {c : Fin T.card} {x : Flag}
    (h : isFreeFlag T c x = true) : isRimFlag T c x = true := by
  have hne : ∀ l : Fin 3, ({l}ᶜ : Finset (Fin 3)).Nonempty := by decide
  simp only [isRimFlag, decide_eq_true_eq]
  exact ⟨(c, x.1), isFreeFlag_eq_true.1 h, _, hne x.2.1, by rw [flagEdge_eq_map]⟩

theorem flagEdge_flip_two : ∀ x : Flag, flagEdge (flagFlip x 2) = flagEdge x := by
  decide +kernel

theorem isRimFlag_flip_two (T : TetraSystem W B) (c : Fin T.card) (x : Flag) :
    isRimFlag T c (flagFlip x 2) = isRimFlag T c x := by
  simp only [isRimFlag]
  rw [flagEdge_flip_two]

/-- An edge is on a free face in both tetrahedra at a glued face. -/
theorem isRimFlag_mate {T : TetraSystem W B} {c c' : Fin T.card} {x : Flag} {k : Fin 4}
    (h : T.mate (c, x.1) = some (c', k)) :
    isRimFlag T c' (k, x.2) = isRimFlag T c x := by
  have hne : ∀ l : Fin 3, ({l}ᶜ : Finset (Fin 3)).Nonempty := by decide
  have e := cellPoint_face h (hne x.2.1)
  rw [← flagEdge_eq_map, ← flagEdge_eq_map (k, x.2)] at e
  have e' : cellPoint T c' (flagEdge (k, x.2)) = cellPoint T c (flagEdge x) := e.symm
  simp only [isRimFlag, decide_eq_decide]
  unfold OnFreeFace
  rw [e']

/-- **A relative round**: the tetrahedra come from flags of the old ones, one for each list of
cells, and flags that differ at one place give one tetrahedron or tetrahedra glued at their
places.  The free faces stay where they are. -/
structure IsRelativeRound (T T' : TetraSystem W B) (u : Fin T.card → Flag → Fin T'.card) :
    Prop where
  /-- Every tetrahedron comes from a flag. -/
  surjective : ∀ t, ∃ c x, u c x = t
  /-- A tetrahedron determines the old one and the cells. -/
  eq_cells : ∀ c c' x x', u c x = u c' x' → c = c' ∧ roundCells T c x = roundCells T c' x'
  /-- The cells determine the tetrahedron. -/
  eq_of_cells : ∀ c x x', roundCells T c x = roundCells T c x' → u c x = u c x'
  /-- A change of the vertex. -/
  mate_zero : ∀ c x, isRimFlag T c x = false →
    T'.mate (u c x, cellsPlace T c x 0) =
      some (u c (flagFlip x 0), cellsPlace T c (flagFlip x 0) 0)
  /-- Across a glued face. -/
  mate_one : ∀ c x c' k, T.mate (c, x.1) = some (c', k) →
    T'.mate (u c x, cellsPlace T c x 1) = some (u c' (k, x.2), cellsPlace T c' (k, x.2) 1)
  /-- A change of the face. -/
  mate_two : ∀ c x, T'.mate (u c x, cellsPlace T c x 2) =
    some (u c (flagFlip x 2), cellsPlace T c (flagFlip x 2) 2)
  /-- A change of the edge. -/
  mate_three : ∀ c x, isFreeFlag T c x = false →
    T'.mate (u c x, cellsPlace T c x 3) =
      some (u c (flagFlip x 3), cellsPlace T c (flagFlip x 3) 3)
  /-- The free faces stay. -/
  mate_free : ∀ c x, isFreeFlag T c x = true → T'.mate (u c x, 3) = none

variable {Φ : TetraSystem W B → Prop} {T : TetraSystem W B}

/-- **A round exists** for moves that keep the set of free faces. -/
theorem exists_relativeRound
    (hfree : ∀ T₁, Φ T₁ → freeFaces T₁ = freeFaces T)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ T' u, IsRelativeRound T T' u ∧ Φ T' := by
  classical
  -- cones on all faces
  obtain ⟨T₁, ι₁, h₁, hΦ₁⟩ := exists_stage_on (d := 3) (nb := fun _ c => c) Finset.univ
    (fun j hj => absurd (Fin.le_last j) hj.not_ge) (fun _ _ c _ => Finset.mem_univ c) (by decide)
    hmove hΦ
  let e₁ : Fin T.card × Fin 4 → Fin T₁.card := fun a => ι₁ a.1 a.2.castSucc
  have hf₁ : ∀ a : Fin T.card × Fin 4,
      (a.1, a.2.castSucc) ∈ facets 3 (fun _ c => c) (Finset.univ : Finset (Fin T.card)) := fun a =>
    castSucc_mem_facets.2 ⟨Finset.mem_univ _, Or.inl (Fin.le_last _)⟩
  have he₁ : Injective e₁ := fun a b e => by
    have := h₁.bijOn.injOn (hf₁ a) (hf₁ b) e
    exact Prod.ext (Prod.ext_iff.1 this).1 (Fin.castSucc_injective _ (Prod.ext_iff.1 this).2)
  have hs₁ : ∀ t, ∃ a, e₁ a = t := fun t => by
    obtain ⟨⟨c, p⟩, hp, rfl⟩ := h₁.bijOn.surjOn (mem_univ t)
    induction p using Fin.lastCases with
    | last => exact absurd (Finset.mem_univ c) (last_mem_facets.1 hp)
    | cast q => exact ⟨(c, q), rfl⟩
  have top₁ : ∀ a b, T.mate a = some b → T₁.mate (e₁ a, 3) = some (e₁ b, 3) := fun a b h => by
    simpa [-Fin.reduceLast, outerFace, e₁] using
      h₁.mate_outer a b h fun H => H.2.2.not_ge (Fin.le_last _)
  have low₁ : ∀ c k (l : Fin 3), T₁.mate (e₁ (c, k), l.castSucc) =
      some (e₁ (c, k.succAbove l), (l.predAbove k).castSucc) := fun c k l => by
    have := h₁.mate_inner c k (k.succAbove l) (Fin.succAbove_ne k l).symm (hf₁ (c, k))
      (hf₁ (c, k.succAbove l))
    rwa [place_succAbove_snd, place_succAbove_fst] at this
  -- cones on the edges of the glued faces
  let A₁ : Finset (Fin T₁.card) :=
    (Finset.univ.filter fun a => T.mate a ≠ none).image e₁
  have memA₁ : ∀ {a}, e₁ a ∈ A₁ ↔ T.mate a ≠ none := fun {a} => by
    simp only [A₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb, e⟩ => he₁ e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  choose inv₁ hinv₁ using hs₁
  have inv₁e : ∀ a, inv₁ (e₁ a) = a := fun a => he₁ (hinv₁ _)
  let nb₁ : Fin 4 → Fin T₁.card → Fin T₁.card := fun _ t =>
    e₁ ((T.mate (inv₁ t)).getD (inv₁ t))
  have hnb₁ : ∀ {a b}, T.mate a = some b → ∀ j, nb₁ j (e₁ a) = e₁ b := fun {a b} h j => by
    simp [nb₁, inv₁e, h]
  have j3 : ∀ j : Fin 4, (2 : Fin 4) < j → j = 3 := by decide
  obtain ⟨T₂, ι₂, h₂, hΦ₂⟩ := exists_stage_on (d := 2) (nb := nb₁) A₁ (fun j hj t ht => by
      obtain ⟨a, rfl⟩ : ∃ a, e₁ a = t := ⟨_, hinv₁ t⟩
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (memA₁.1 ht)
      rw [j3 j hj, hnb₁ hb 3, top₁ a b hb]) (fun j _ t ht => by
      obtain ⟨a, rfl⟩ : ∃ a, e₁ a = t := ⟨_, hinv₁ t⟩
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (memA₁.1 ht)
      rw [hnb₁ hb j, memA₁, T.mate_symm _ _ hb]
      simp) (by decide) hmove hΦ₁
  have l2 : ∀ l : Fin 3, l.castSucc ≤ (2 : Fin 4) := by decide
  -- a face of `T₁` after the stage
  let F₂ : Fin T.card → Flag → Fin T₂.card × Fin 4 := fun c x =>
    outerFace A₁ ι₂ (e₁ (c, x.1), x.2.1.castSucc)
  let whole : Fin T.card → Fin 4 → Fin T₂.card := fun c k => ι₂ (e₁ (c, k)) (Fin.last 4)
  let edgeCone : Fin T.card → Fin 4 → Fin 3 → Fin T₂.card := fun c k l =>
    ι₂ (e₁ (c, k)) l.castSucc.castSucc
  have hF₂ : ∀ c x, F₂ c x = if isFreeFlag T c x then (whole c x.1, x.2.1.castSucc)
      else (edgeCone c x.1 x.2.1, 3) := fun c x => by
    by_cases hx : isFreeFlag T c x = true
    · simp [F₂, outerFace, memA₁, isFreeFlag_eq_true.1 hx, hx, whole]
    · rw [Bool.not_eq_true] at hx
      simp [F₂, outerFace, memA₁, isFreeFlag_eq_false.1 hx, hx, edgeCone]
  have top₂ : ∀ c x, T₂.mate (F₂ c x) = some (F₂ c (flagFlip x 2)) := fun c x =>
    h₂.mate_outer _ _ (low₁ c x.1 x.2.1) fun H => H.2.2.not_ge (l2 _)
  have mid₂ : ∀ c k c' k', T.mate (c, k) = some (c', k') → ∀ l : Fin 3,
      T₂.mate (edgeCone c k l, 2) = some (edgeCone c' k' l, 2) := fun c k c' k' h l => by
    have key : ∀ l : Fin 3, place l.castSucc.castSucc (3 : Fin 4).castSucc = 2 := by decide
    have := h₂.mate_across _ (memA₁.2 (by rw [h]; simp)) 3 (by decide)
      (by rw [hnb₁ h 3, memA₁, T.mate_symm _ _ h]; simp) l.castSucc (l2 l)
    rwa [hnb₁ h 3, key] at this
  have hf₂ : ∀ c k (l : Fin 3), T.mate (c, k) ≠ none →
      (e₁ (c, k), l.castSucc.castSucc) ∈ facets 2 nb₁ A₁ := fun c k l h =>
    castSucc_mem_facets.2 ⟨memA₁.2 h, Or.inl (l2 l)⟩
  have hw₂ : ∀ c k, T.mate (c, k) = none → (e₁ (c, k), Fin.last 4) ∈ facets 2 nb₁ A₁ :=
    fun c k h => last_mem_facets.2 fun hm => memA₁.1 hm h
  have low₂ : ∀ c x, T.mate (c, x.1) ≠ none →
      T₂.mate (edgeCone c x.1 x.2.1, x.2.2.castSucc.castSucc) =
        some (edgeCone c x.1 (flagFlip x 3).2.1, (flagFlip x 3).2.2.castSucc.castSucc) :=
    fun c x h => by
    have key : ∀ (l : Fin 3) (m : Fin 2),
        place l.castSucc.castSucc (l.succAbove m).castSucc.castSucc = m.castSucc.castSucc ∧
          place (l.succAbove m).castSucc.castSucc l.castSucc.castSucc =
            (m.predAbove l).castSucc.castSucc := by decide
    obtain ⟨k, l, m⟩ := x
    have := h₂.mate_inner _ l.castSucc (l.succAbove m).castSucc
      (fun e => Fin.succAbove_ne l m (Fin.castSucc_injective _ e).symm) (hf₂ c k l h)
      (hf₂ c k _ h)
    rwa [(key l m).1, (key l m).2] at this
  -- cones on the ends of the edges off the free faces
  let A₂ : Finset (Fin T₂.card) := (Finset.univ.filter fun z : Fin T.card × Flag =>
    isRimFlag T z.1 z.2 = false).image fun z => edgeCone z.1 z.2.1 z.2.2.1
  have hinner : ∀ {c x}, isRimFlag T c x = false → T.mate (c, x.1) ≠ none := fun {c x} h h' => by
    rw [isRimFlag_of_isFreeFlag (isFreeFlag_eq_true.2 h')] at h
    exact Bool.noConfusion h
  have rim_m : ∀ c k l (m m' : Fin 2), isRimFlag T c (k, l, m) = isRimFlag T c (k, l, m') :=
    fun c k l m m' => rfl
  have hcone : ∀ {c k l c' k' l'}, T.mate (c, k) ≠ none → T.mate (c', k') ≠ none →
      edgeCone c k l = edgeCone c' k' l' → c = c' ∧ k = k' ∧ l = l' :=
    fun {c k l c' k' l'} h h' e => by
    obtain ⟨e₁', e₂'⟩ := Prod.ext_iff.1 (h₂.bijOn.injOn (hf₂ c k l h) (hf₂ c' k' l' h') e)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (he₁ e₁')
    exact ⟨rfl, rfl, Fin.castSucc_injective _ (Fin.castSucc_injective _ e₂')⟩
  have memA₂ : ∀ {c x}, T.mate (c, x.1) ≠ none →
      (edgeCone c x.1 x.2.1 ∈ A₂ ↔ isRimFlag T c x = false) := fun {c x} h => by
    simp only [A₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hr => ⟨(c, x), hr, rfl⟩⟩
    rintro ⟨⟨c', k', l', m'⟩, hr, e⟩
    obtain ⟨rfl, rfl, rfl⟩ := hcone (hinner hr) h e
    exact (rim_m _ _ _ _ _).trans hr
  have hwholeA₂ : ∀ c k, T.mate (c, k) = none → whole c k ∉ A₂ := fun c k h hm => by
    simp only [A₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨⟨c', x'⟩, hr, e⟩ := hm
    exact Fin.castSucc_ne_last _ (Prod.ext_iff.1 (h₂.bijOn.injOn
      (hf₂ c' x'.1 x'.2.1 (hinner hr)) (hw₂ c k h) e)).2
  let nb₂ : Fin 4 → Fin T₂.card → Fin T₂.card := fun j t => ((T₂.mate (t, j)).getD (t, j)).1
  have hA₂ : ∀ j : Fin 4, (1 : Fin 4) < j → ∀ t ∈ A₂, ∃ c x, isRimFlag T c x = false ∧
      t = edgeCone c x.1 x.2.1 ∧ ∃ c' x', isRimFlag T c' x' = false ∧ x'.2.2 = x.2.2 ∧
        T₂.mate (t, j) = some (edgeCone c' x'.1 x'.2.1, j) ∧
        (j = 2 → T.mate (c, x.1) = some (c', x'.1) ∧ x'.2 = x.2) ∧
        (j = 3 → c' = c ∧ x' = flagFlip x 2) := by
    intro j hj t ht
    simp only [A₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨⟨c, x⟩, hr, rfl⟩ := ht
    refine ⟨c, x, hr, rfl, ?_⟩
    rcases (show j = 2 ∨ j = 3 by revert hj; revert j; decide) with rfl | rfl
    · obtain ⟨⟨c', k'⟩, hb⟩ := Option.ne_none_iff_exists'.1 (hinner hr)
      exact ⟨c', (k', x.2), (isRimFlag_mate hb).trans hr, rfl, mid₂ _ _ _ _ hb _,
        fun _ => ⟨hb, rfl⟩, fun e => absurd e (by decide)⟩
    · have hr' : isRimFlag T c (flagFlip x 2) = false := (isRimFlag_flip_two T c x).trans hr
      have := top₂ c x
      rw [hF₂, hF₂, isFreeFlag_eq_false.2 (hinner hr), isFreeFlag_eq_false.2 (hinner hr')] at this
      exact ⟨c, flagFlip x 2, hr', rfl, this, fun e => absurd e (by decide), fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨T₃, ι₃, h₃, hΦ₃⟩ := exists_stage_on (d := 1) (nb := nb₂) A₂ (fun j hj t ht => by
      obtain ⟨c, x, hr, rfl, c', x', hr', -, hm, -⟩ := hA₂ j hj t ht
      simp [nb₂, hm]) (fun j hj t ht => by
      obtain ⟨c, x, hr, rfl, c', x', hr', -, hm, -⟩ := hA₂ j hj t ht
      simpa [nb₂, hm] using (memA₂ (hinner hr')).2 hr') (by decide) hmove hΦ₂
  -- the tetrahedra of the round
  let u : Fin T.card → Flag → Fin T₃.card := fun c x =>
    if isFreeFlag T c x then ι₃ (whole c x.1) (Fin.last 4)
    else if isRimFlag T c x then ι₃ (edgeCone c x.1 x.2.1) (Fin.last 4)
    else ι₃ (edgeCone c x.1 x.2.1) x.2.2.castSucc.castSucc.castSucc
  have m1 : ∀ m : Fin 2, m.castSucc.castSucc ≤ (1 : Fin 4) := by decide
  have hfree₃ : ∀ {c x}, isFreeFlag T c x = true →
      (whole c x.1, Fin.last 4) ∈ facets 1 nb₂ A₂ := fun h =>
    last_mem_facets.2 (hwholeA₂ _ _ (isFreeFlag_eq_true.1 h))
  have hrim₃ : ∀ {c x}, isFreeFlag T c x = false → isRimFlag T c x = true →
      (edgeCone c x.1 x.2.1, Fin.last 4) ∈ facets 1 nb₂ A₂ := fun h hr =>
    last_mem_facets.2 fun hm => by
      rw [(memA₂ (isFreeFlag_eq_false.1 h)).1 hm] at hr
      exact Bool.noConfusion hr
  have hin₃ : ∀ {c x}, isRimFlag T c x = false →
      (edgeCone c x.1 x.2.1, x.2.2.castSucc.castSucc.castSucc) ∈ facets 1 nb₂ A₂ := fun hr =>
    castSucc_mem_facets.2 ⟨(memA₂ (hinner hr)).2 hr, Or.inl (m1 _)⟩
  have hnotfree : ∀ {c x}, isRimFlag T c x = false → isFreeFlag T c x = false := fun hr =>
    isFreeFlag_eq_false.2 (hinner hr)
  have hwc : ∀ {c x c' x'}, isFreeFlag T c x = true → isFreeFlag T c' x' = false →
      whole c x.1 ≠ edgeCone c' x'.1 x'.2.1 := fun {c x c' x'} h h' e =>
    Fin.castSucc_ne_last _ (Prod.ext_iff.1 (h₂.bijOn.injOn (hw₂ c x.1 (isFreeFlag_eq_true.1 h))
      (hf₂ c' x'.1 x'.2.1 (isFreeFlag_eq_false.1 h')) e)).2.symm
  -- a face of `T₂` after the stage
  have hG : ∀ c x, outerFace A₂ ι₃ (F₂ c x) = (if isRimFlag T c x then
      (u c x, cellsPlace T c x 2) else (ι₃ (edgeCone c x.1 x.2.1) (3 : Fin 4).castSucc, 3)) :=
    fun c x => by
    rw [hF₂]
    by_cases hf : isFreeFlag T c x = true
    · simp [outerFace, hf, hwholeA₂ _ _ (isFreeFlag_eq_true.1 hf), isRimFlag_of_isFreeFlag hf, u,
        cellsPlace, roundPlace]
    rw [Bool.not_eq_true] at hf
    have := memA₂ (c := c) (x := x) (isFreeFlag_eq_false.1 hf)
    by_cases hr : isRimFlag T c x = true
    · simp [outerFace, hf, hr, this, u, cellsPlace, roundPlace]
    · rw [Bool.not_eq_true] at hr
      simp [outerFace, hf, hr, this]
  refine ⟨T₃, u, ?_, hΦ₃⟩
  have mate_two : ∀ c x, T₃.mate (u c x, cellsPlace T c x 2) =
      some (u c (flagFlip x 2), cellsPlace T c (flagFlip x 2) 2) := by
    intro c x
    have e₂ := isRimFlag_flip_two T c x
    cases hr : isRimFlag T c x with
    | true =>
      have := h₃.mate_outer _ _ (top₂ c x) fun H => by
        have h1 := H.1
        rw [hF₂] at h1
        cases hf : isFreeFlag T c x with
        | true => exact hwholeA₂ _ _ (isFreeFlag_eq_true.1 hf) (by simpa [hf] using h1)
        | false =>
          rw [(memA₂ (isFreeFlag_eq_false.1 hf)).1 (by simpa [hf] using h1)] at hr
          exact Bool.noConfusion hr
      rw [hG, hG, e₂, hr] at this
      simpa using this
    | false =>
      obtain ⟨h, h'⟩ : isRimFlag T c (flagFlip x 2) = false ∧ isFreeFlag T c x = false :=
        ⟨e₂.trans hr, hnotfree hr⟩
      have hm := top₂ c x
      rw [hF₂, hF₂, h', hnotfree h] at hm
      simp only [Bool.false_eq_true, if_false] at hm
      have hnb : nb₂ 3 (edgeCone c x.1 x.2.1) =
          edgeCone c (flagFlip x 2).1 (flagFlip x 2).2.1 := by
        simp [nb₂, hm]
      have := h₃.mate_across _ ((memA₂ (hinner hr)).2 hr) 3 (by decide)
        (hnb ▸ (memA₂ (hinner h)).2 h) x.2.2.castSucc.castSucc (m1 _)
      have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc (3 : Fin 4).castSucc = 2 := by
        decide
      rw [hnb, key] at this
      simp only [u, h, h', hr, hnotfree h, cellsPlace, roundPlace, Bool.false_eq_true, if_false]
      exact this
  have hlt : ∀ p : Fin 4, p < 2 → p ≤ 1 := by decide
  have htop : ∀ p : Fin 4, 2 ≤ p → p = 2 ∨ p = 3 := by decide
  have hlow : ∀ j : Fin 4, j ≤ 1 → ∃ m : Fin 2, m.castSucc.castSucc = j := by decide
  have hrev : ∀ m : Fin 2, m.castSucc.castSucc ≠ (m.rev.castSucc.castSucc : Fin 4) := by decide
  have hsurj : ∀ t, ∃ c x, u c x = t := by
    intro t
    obtain ⟨⟨s, p⟩, hp, rfl⟩ := h₃.bijOn.surjOn (mem_univ t)
    obtain ⟨⟨r, q⟩, hq, rfl⟩ := h₂.bijOn.surjOn (mem_univ s)
    obtain ⟨⟨c, k⟩, rfl⟩ : ∃ a, e₁ a = r := ⟨_, hinv₁ r⟩
    induction q using Fin.lastCases with
    | last =>
      have hf : isFreeFlag T c (k, 0, 0) = true :=
        isFreeFlag_eq_true.2 (not_not.1 fun h => last_mem_facets.1 hq (memA₁.2 h))
      induction p using Fin.lastCases with
      | last => exact ⟨c, (k, 0, 0), by simp [u, hf, whole]⟩
      | cast j =>
        exact absurd (castSucc_mem_facets.1 hp).1 (hwholeA₂ c k (isFreeFlag_eq_true.1 hf))
    | cast l' =>
      obtain ⟨hA, hl⟩ := castSucc_mem_facets.1 hq
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (memA₁.1 hA)
      obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.castSucc = l' := by
        refine ⟨l'.castPred fun e => ?_, Fin.castSucc_castPred l' _⟩
        subst e
        rcases hl with hl | hl
        · exact absurd hl (by decide)
        · exact hl (by
            show nb₁ 3 (e₁ (c, k)) ∈ A₁
            rw [hnb₁ hb 3, memA₁, T.mate_symm _ _ hb]
            simp)
      induction p using Fin.lastCases with
      | last =>
        refine ⟨c, (k, l, 0), ?_⟩
        have hf : isFreeFlag T c (k, l, 0) = false := isFreeFlag_eq_false.2 (memA₁.1 hA)
        cases hr : isRimFlag T c (k, l, 0) with
        | true => simp [u, hf, hr, edgeCone]
        | false =>
          exact absurd ((memA₂ (x := (k, l, 0)) (memA₁.1 hA)).2 hr) (last_mem_facets.1 hp)
      | cast j =>
        obtain ⟨hA', hj⟩ := castSucc_mem_facets.1 hp
        have hj1 : j ≤ 1 := by
          by_contra hj1
          obtain ⟨c₁, x, -, e, c', x', hr', -, hm, -⟩ := hA₂ j (not_le.1 hj1) _ hA'
          refine hj.resolve_left hj1 ?_
          rw [e] at hm
          simpa [nb₂, e, hm] using (memA₂ (hinner hr')).2 hr'
        obtain ⟨m, rfl⟩ : ∃ m : Fin 2, m.castSucc.castSucc = j := hlow j hj1
        have hr := (memA₂ (x := (k, l, m)) (memA₁.1 hA)).1 hA'
        exact ⟨c, (k, l, m), by simp [u, hr, hnotfree hr, edgeCone]⟩
  have mate_zero : ∀ c x, isRimFlag T c x = false → T₃.mate (u c x, cellsPlace T c x 0) =
      some (u c (flagFlip x 0), cellsPlace T c (flagFlip x 0) 0) := by
    rintro c ⟨k, l, m⟩ hr
    have hr' : isRimFlag T c (k, l, m.rev) = false := (rim_m _ _ _ _ _).trans hr
    have := h₃.mate_inner _ m.castSucc.castSucc m.rev.castSucc.castSucc
      (hrev m) (hin₃ hr) (hin₃ hr')
    have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc
        m.rev.castSucc.castSucc.castSucc = 0 ∧ place m.rev.castSucc.castSucc.castSucc
          m.castSucc.castSucc.castSucc = 0 := by decide
    rw [(key m).1, (key m).2] at this
    simpa [u, flagFlip, hr, hr', hnotfree hr, hnotfree hr', cellsPlace, roundPlace] using this
  have mate_one : ∀ c x c' k, T.mate (c, x.1) = some (c', k) →
      T₃.mate (u c x, cellsPlace T c x 1) = some (u c' (k, x.2), cellsPlace T c' (k, x.2) 1) := by
    intro c x c' k hm
    have hf : isFreeFlag T c x = false := isFreeFlag_eq_false.2 (by rw [hm]; simp)
    have hf' : isFreeFlag T c' (k, x.2) = false :=
      isFreeFlag_eq_false.2 (by rw [T.mate_symm _ _ hm]; simp)
    have e := isRimFlag_mate (x := x) hm
    have hm₂ := mid₂ _ _ _ _ hm x.2.1
    cases hr : isRimFlag T c x with
    | true =>
      have hno : ∀ {c x}, isFreeFlag T c x = false → isRimFlag T c x = true →
          edgeCone c x.1 x.2.1 ∉ A₂ := fun hf hr => last_mem_facets.1 (hrim₃ hf hr)
      have := h₃.mate_outer _ _ hm₂ fun H => hno hf hr H.1
      simpa [u, outerFace, hno hf hr, hno hf' (e.trans hr), hf, hf', hr, e.trans hr, cellsPlace,
        roundPlace] using this
    | false =>
      have hnb : nb₂ 2 (edgeCone c x.1 x.2.1) = edgeCone c' k x.2.1 := by simp [nb₂, hm₂]
      have := h₃.mate_across _ ((memA₂ (hinner hr)).2 hr) 2 (by decide)
        (hnb ▸ (memA₂ (x := (k, x.2)) (hinner (e.trans hr))).2 (e.trans hr))
        x.2.2.castSucc.castSucc (m1 _)
      have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc (2 : Fin 4).castSucc = 1 := by
        decide
      rw [hnb, key] at this
      simpa [u, hf, hf', hr, e.trans hr, cellsPlace, roundPlace] using this
  have mate_three : ∀ c x, isFreeFlag T c x = false → T₃.mate (u c x, cellsPlace T c x 3) =
      some (u c (flagFlip x 3), cellsPlace T c (flagFlip x 3) 3) := by
    intro c x hf
    have := h₃.mate_outer _ _ (low₂ c x (isFreeFlag_eq_false.1 hf)) fun H => H.2.2.not_ge (m1 _)
    have hf' : isFreeFlag T c (flagFlip x 3) = false := hf
    have hout : ∀ x : Flag, isFreeFlag T c x = false →
        outerFace A₂ ι₃ (edgeCone c x.1 x.2.1, x.2.2.castSucc.castSucc) =
          (u c x, cellsPlace T c x 3) := fun x hf => by
      cases hr : isRimFlag T c x <;>
        simp [outerFace, u, hf, hr, memA₂ (isFreeFlag_eq_false.1 hf), cellsPlace, roundPlace]
    rwa [hout x hf, show edgeCone c x.1 (flagFlip x 3).2.1 =
      edgeCone c (flagFlip x 3).1 (flagFlip x 3).2.1 from rfl, hout _ hf'] at this
  -- every face off the old free faces is glued
  have hfree_iff : ∀ c x, isFreeFlag T c x = true → T₃.mate (u c x, 3) = none := by
    let Z : Set (Fin T₃.card × Fin 4) :=
      (fun a : Fin T.card × Fin 4 => (ι₃ (whole a.1 a.2) (Fin.last 4), (3 : Fin 4))) ''
        {a | T.mate a = none}
    have hsub : {a | T₃.mate a = none} ⊆ Z := by
      rintro ⟨t, p⟩ ht
      obtain ⟨d, ⟨k, l, m⟩, rfl⟩ := hsurj t
      by_contra hz
      suffices h : ∃ z, T₃.mate (u d (k, l, m), p) = some z by
        obtain ⟨z, hz'⟩ := h
        exact absurd (hz'.symm.trans ht) (by simp)
      cases hf : isFreeFlag T d (k, l, m) with
      | true =>
        induction p using Fin.lastCases with
        | last => exact absurd ⟨(d, k), isFreeFlag_eq_true.1 hf, by simp [u, hf]⟩ hz
        | cast l' =>
          have hf' : isFreeFlag T d (k, l', m) = true := hf
          have := mate_two d (k, l', m)
          rw [show u d (k, l', m) = u d (k, l, m) by simp [u, hf, hf'],
            show cellsPlace T d (k, l', m) 2 = l'.castSucc by
              simp [cellsPlace, roundPlace, hf']] at this
          exact ⟨_, this⟩
      | false =>
        obtain ⟨⟨d', k'⟩, hb⟩ := Option.ne_none_iff_exists'.1 (isFreeFlag_eq_false.1 hf)
        have h₁ := mate_one d (k, l, m) d' k' hb
        have h₂ := mate_two d (k, l, m)
        have h₃' := mate_three d (k, l, m) hf
        cases hr : isRimFlag T d (k, l, m) with
        | true =>
          simp only [cellsPlace, roundPlace, hf, hr, Bool.false_eq_true, if_false, if_true,
            Matrix.cons_val] at h₁ h₂
          rcases lt_or_ge p 2 with hp | hp
          · obtain ⟨m', rfl⟩ := hlow p (hlt p hp)
            have hr' : isRimFlag T d (k, l, m') = true := hr
            have := mate_three d (k, l, m') hf
            rw [show u d (k, l, m') = u d (k, l, m) by
                simp [u, hf, hr, show isFreeFlag T d (k, l, m') = false from hf, hr'],
              show cellsPlace T d (k, l, m') 3 = m'.castSucc.castSucc by
                simp [cellsPlace, roundPlace, hr']] at this
            exact ⟨_, this⟩
          · rcases (show p = 2 ∨ p = 3 from htop p hp) with rfl | rfl
            · exact ⟨_, h₁⟩
            · exact ⟨_, h₂⟩
        | false =>
          have h₀ := mate_zero d (k, l, m) hr
          simp only [cellsPlace, roundPlace, hf, hr, Bool.false_eq_true, if_false,
            Matrix.cons_val] at h₀ h₁ h₂ h₃'
          fin_cases p
          exacts [⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃'⟩]
    have heq : {a | T₃.mate a = none} = Z := Set.eq_of_subset_of_ncard_le hsub
      ((Set.ncard_image_le (toFinite _)).trans (ncard_free_eq (hfree _ hΦ₃)).ge) (toFinite _)
    intro c x hx
    exact heq.symm.subset ⟨(c, x.1), isFreeFlag_eq_true.1 hx, by simp [u, hx]⟩
  have hsame : ∀ (x x' : Flag) (f b f' b' : Bool), roundListing f b x = roundListing f' b' x' →
      f = f' ∧ x.1 = x'.1 ∧
        (f = true ∨ (b = b' ∧ x.2.1 = x'.2.1 ∧ (b = true ∨ x.2.2 = x'.2.2))) := by
    -- the vertex off the face is in no cell but the tetrahedron
    have hk : ∀ (x : Flag) (f b : Bool) (i : Fin 4),
        (∀ p, i ∈ roundListing f b x p → roundListing f b x p = Finset.univ) ↔ i = x.1 := by
      decide +kernel
    have hy : ∀ (y y' : Fin 3 × Fin 2) (f b f' b' : Bool),
        roundParts f b y = roundParts f' b' y' →
          f = f' ∧ (f = true ∨ (b = b' ∧ y.1 = y'.1 ∧ (b = true ∨ y.2 = y'.2))) := by
      decide +kernel
    rintro ⟨k, y⟩ ⟨k', y'⟩ f b f' b' e
    obtain rfl : k = k' := (hk (k', y') f' b' k).1 (e ▸ (hk (k, y) f b k).2 rfl)
    obtain ⟨h, h'⟩ := hy y y' f b f' b' (funext fun p => ofPart_injective k (by
      simpa only [roundListing_apply] using congrFun e p))
    exact ⟨h, rfl, h'⟩
  refine ⟨hsurj, ?_, ?_, mate_zero, mate_one, mate_two, mate_three, hfree_iff⟩
  · intro c c' x x' e
    have key : ∀ {c c'} {k k' : Fin 4} {l l' : Fin 3} {m m' : Fin 2} {f b f' b' : Bool},
        f = isFreeFlag T c (k, l, m) → b = isRimFlag T c (k, l, m) →
        f' = isFreeFlag T c' (k', l', m') → b' = isRimFlag T c' (k', l', m') →
        c = c' → k = k' → (f = true ∨ (l = l' ∧ (b = true ∨ m = m'))) →
        roundCells T c (k, l, m) = roundCells T c' (k', l', m') := by
      rintro c c' k k' l l' m m' f b f' b' rfl rfl rfl rfl rfl rfl h
      have hf : isFreeFlag T c (k, l, m) = isFreeFlag T c (k, l', m') := rfl
      rcases h with h | ⟨rfl, h⟩
      · simp [roundCells, roundListing, h, ← hf]
      · rw [roundCells, roundCells, ← hf, rim_m c k l m' m]
        rcases h with h | rfl
        · simp [roundListing, h]
        · rfl
    obtain ⟨k, l, m⟩ := x
    obtain ⟨k', l', m'⟩ := x'
    simp only [u] at e
    cases hf : isFreeFlag T c (k, l, m) <;> cases hf' : isFreeFlag T c' (k', l', m') <;>
      simp only [hf, hf', Bool.false_eq_true, if_false, if_true] at e
    · cases hr : isRimFlag T c (k, l, m) <;> cases hr' : isRimFlag T c' (k', l', m') <;>
        simp only [hr, hr', Bool.false_eq_true, if_false, if_true] at e
      · obtain ⟨e₁', e₂'⟩ := Prod.ext_iff.1 (h₃.bijOn.injOn (hin₃ hr) (hin₃ hr') e)
        obtain ⟨rfl, rfl, rfl⟩ := hcone (hinner hr) (hinner hr') e₁'
        obtain rfl : m = m' :=
          Fin.castSucc_injective _ (Fin.castSucc_injective _ (Fin.castSucc_injective _ e₂'))
        exact ⟨rfl, rfl⟩
      · exact absurd (Prod.ext_iff.1 (h₃.bijOn.injOn (hin₃ hr) (hrim₃ hf' hr') e)).2
          (Fin.castSucc_ne_last _)
      · exact absurd (Prod.ext_iff.1 (h₃.bijOn.injOn (hrim₃ hf hr) (hin₃ hr') e)).2.symm
          (Fin.castSucc_ne_last _)
      · obtain ⟨e₁', -⟩ := Prod.ext_iff.1 (h₃.bijOn.injOn (hrim₃ hf hr) (hrim₃ hf' hr') e)
        obtain ⟨rfl, rfl, rfl⟩ := hcone (isFreeFlag_eq_false.1 hf) (isFreeFlag_eq_false.1 hf') e₁'
        exact ⟨rfl, key rfl rfl rfl rfl rfl rfl (Or.inr ⟨rfl, Or.inl hr⟩)⟩
    · exfalso
      cases hr : isRimFlag T c (k, l, m) <;> simp only [hr, Bool.false_eq_true, if_false,
        if_true] at e
      · exact Fin.castSucc_ne_last _ (Prod.ext_iff.1 (h₃.bijOn.injOn (hin₃ hr) (hfree₃ hf') e)).2
      · exact hwc hf' hf (Prod.ext_iff.1 (h₃.bijOn.injOn (hrim₃ hf hr) (hfree₃ hf') e)).1.symm
    · exfalso
      cases hr : isRimFlag T c' (k', l', m') <;> simp only [hr, Bool.false_eq_true, if_false,
        if_true] at e
      · exact Fin.castSucc_ne_last _
          (Prod.ext_iff.1 (h₃.bijOn.injOn (hfree₃ hf) (hin₃ hr) e)).2.symm
      · exact hwc hf hf' (Prod.ext_iff.1 (h₃.bijOn.injOn (hfree₃ hf) (hrim₃ hf' hr) e)).1
    · obtain ⟨e₁', -⟩ := Prod.ext_iff.1 (h₃.bijOn.injOn (hfree₃ hf) (hfree₃ hf') e)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (he₁ (Prod.ext_iff.1 (h₂.bijOn.injOn
        (hw₂ c k (isFreeFlag_eq_true.1 hf)) (hw₂ c' k' (isFreeFlag_eq_true.1 hf')) e₁')).1)
      exact ⟨rfl, key rfl rfl rfl rfl rfl rfl (Or.inl hf)⟩
  · intro c x x' e
    obtain ⟨hf, hk, h⟩ := hsame x x' _ _ _ _ e
    simp only [u]
    rw [← hf, ← hk]
    rcases h with h | ⟨hb, hl, h⟩
    · simp [h]
    · rw [← hb, ← hl]
      rcases h with h | h
      · simp [h]
      · rw [h]

end FieldTheoryResults.Orbifold

end
