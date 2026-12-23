import Canon.CobordismLow.DimensionOne.Proofs.Open.CrossingsReindex
import Canon.CobordismLow.DimensionOne.Proofs.Open.SortedLists

/-!
# Crossings as named points

A crossing over a parameter is named by its level, its sign and its position in `ℝ^∞`; the time is
that of the centre.  The named crossings form a finite set of distinct sites, they are carried
along the sections from one parameter to another, and those of a reindexed family are the named
points over crossings of the family whose label is kept.

## Main definitions

* `CobordismLow.DimensionOne.crossingPos`: the point with a given level and position.
* `CobordismLow.DimensionOne.crossingPts`: the named crossings over a parameter.
* `CobordismLow.DimensionOne.crossingLab`: the label of a named crossing.
* `CobordismLow.DimensionOne.transportPt`: named crossings carried to another parameter.
-/

open CategoryTheory Set Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

section Points

variable (σ : BordismFamily 1 m k a.len) (φ : Framing σ.total)
  (s t : Canon.TopologicalSimplex a.len)

/-- The point over a parameter at the centre of the level, with the position of a named point. -/
noncomputable def crossingPos (p : Lists.Pt (k 0)) : Point 1 a.len :=
  ((p.2, fun _ => (σ.intervals 0).midTime p.1.1 s), s)

/-- The name of a crossing. -/
noncomputable def crossingPt {j : Fin (k 0 + 1)} (p : crossings σ j) : Lists.Pt (k 0) :=
  ((j, isPositive φ ⟨p.1, p.2.1⟩), p.1.1.1)

/-- The point with the name of a crossing is the crossing. -/
theorem crossingPos_crossingPt {j : Fin (k 0 + 1)} (p : crossings σ j) :
    crossingPos σ p.1.2 (crossingPt σ φ p) = p.1 :=
  Prod.ext (Prod.ext rfl (time_ext p.2.2.symm)) rfl

/-- A named point is a crossing over the parameter: it lies in the family and has the sign of
its point. -/
def IsCrossing (p : Lists.Pt (k 0)) : Prop :=
  ∃ h : crossingPos σ s p ∈ σ.total, p.1.2 = isPositive φ ⟨crossingPos σ s p, h⟩

variable {σ φ s t}

/-- The point of a named crossing is a crossing of its level. -/
theorem IsCrossing.mem {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    crossingPos σ s p ∈ crossings σ p.1.1 :=
  ⟨h.1, rfl⟩

/-- The name of the point of a named crossing is the name given. -/
theorem IsCrossing.crossingPt_eq {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    crossingPt σ φ ⟨crossingPos σ s p, h.mem⟩ = p :=
  Prod.ext (Prod.ext rfl h.2.symm) rfl

/-- Named crossings of the same site are equal. -/
theorem IsCrossing.eq_of_site {p q : Lists.Pt (k 0)} (hp : IsCrossing σ φ s p)
    (hq : IsCrossing σ φ s q) (h : Lists.site p = Lists.site q) : p = q := by
  obtain ⟨⟨i, x⟩, u⟩ := p
  obtain ⟨⟨j, y⟩, v⟩ := q
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Prod.ext rfl (hp.2.trans hq.2.symm)) rfl

/-- The name of a crossing is a named crossing. -/
theorem isCrossing_crossingPt {j : Fin (k 0 + 1)} (p : crossings σ j) :
    IsCrossing σ φ p.1.2 (crossingPt σ φ p) := by
  refine ⟨(crossingPos_crossingPt σ φ p).symm ▸ p.2.1, ?_⟩
  simp only [crossingPos_crossingPt]
  rfl

variable (σ φ s t)

/-- There are finitely many named crossings over a parameter. -/
theorem finite_isCrossing : {p | IsCrossing σ φ s p}.Finite := by
  refine (Set.finite_iUnion fun j => (finite_crossingsAt σ j s).image (crossingPt σ φ)).subset
    fun p hp => mem_iUnion.2 ⟨p.1.1, ⟨_, hp.mem⟩, rfl, hp.crossingPt_eq⟩

/-- The named crossings over a parameter. -/
noncomputable def crossingPts : Finset (Lists.Pt (k 0)) :=
  (finite_isCrossing σ φ s).toFinset

/-- The named crossings are the crossings. -/
@[simp] theorem mem_crossingPts {p : Lists.Pt (k 0)} :
    p ∈ crossingPts σ φ s ↔ IsCrossing σ φ s p := by
  simp [crossingPts]

open scoped Classical in
/-- The label of a named crossing. -/
noncomputable def crossingLab (p : Lists.Pt (k 0)) : Option (Fin m) :=
  if h : crossingPos σ s p ∈ crossings σ p.1.1 then some (crossingLabel σ ⟨_, h⟩) else none

variable {σ φ s t}

/-- The label of a named crossing is that of its point. -/
theorem IsCrossing.crossingLab_eq {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    crossingLab σ s p = some (crossingLabel σ ⟨_, h.mem⟩) :=
  dif_pos h.mem

variable (σ φ s t)

open scoped Classical in
/-- A named crossing carried along its section; other named points stay. -/
noncomputable def transportPt (p : Lists.Pt (k 0)) : Lists.Pt (k 0) :=
  if h : IsCrossing σ φ s p then
    crossingPt σ φ (crossingSection σ p.1.1 ⟨_, h.mem⟩ t)
  else p

variable {σ φ s t}

/-- A named crossing goes to the name of the point on its section. -/
theorem IsCrossing.transportPt_eq {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    transportPt σ φ s t p = crossingPt σ φ (crossingSection σ p.1.1 ⟨_, h.mem⟩ t) :=
  dif_pos h

/-- A named crossing goes to a named crossing. -/
theorem IsCrossing.transportPt {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    IsCrossing σ φ t (DimensionOne.transportPt σ φ s t p) := by
  rw [h.transportPt_eq]
  have := isCrossing_crossingPt (φ := φ) (crossingSection σ p.1.1 ⟨_, h.mem⟩ t)
  rwa [crossingSection_param] at this

/-- Transport keeps levels and signs. -/
theorem transportPt_mark (p : Lists.Pt (k 0)) : (transportPt σ φ s t p).1 = p.1 := by
  unfold DimensionOne.transportPt
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := h
    refine Prod.ext rfl ?_
    have e := isPositive_section σ p.1.1 φ (crossingSection σ p.1.1 ⟨_, ⟨h₁, rfl⟩⟩) t s
    have e' : (crossingSection σ p.1.1 ⟨crossingPos σ s p, ⟨h₁, rfl⟩⟩ s).1 = crossingPos σ s p :=
      congrArg Subtype.val (crossingSection_self σ p.1.1 ⟨crossingPos σ s p, ⟨h₁, rfl⟩⟩)
    refine e.trans (Eq.trans ?_ h₂.symm)
    simp only [e']
  · rfl

/-- Transport keeps labels. -/
theorem IsCrossing.crossingLab_transportPt {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p) :
    crossingLab σ t (DimensionOne.transportPt σ φ s t p) = crossingLab σ s p := by
  rw [h.crossingLab_eq, h.transportPt.crossingLab_eq]
  refine congrArg some ?_
  have hpos : crossingPos σ t (DimensionOne.transportPt σ φ s t p) =
      (crossingSection σ p.1.1 ⟨_, h.mem⟩ t).1 := by
    have := crossingPos_crossingPt σ φ (crossingSection σ p.1.1 ⟨_, h.mem⟩ t)
    rw [crossingSection_param] at this
    rw [h.transportPt_eq]
    exact this
  have e₁ : crossingLabel σ (⟨_, h.transportPt.mem⟩ :
      crossings σ (DimensionOne.transportPt σ φ s t p).1.1) =
      crossingLabel σ (crossingSection σ p.1.1 ⟨_, h.mem⟩ t) := by
    refine crossingLabel_eq σ ?_
    change crossingPos σ t (DimensionOne.transportPt σ φ s t p) ∈ σ.part _
    rw [hpos]
    exact mem_part_crossingLabel σ _
  rw [e₁, crossingLabel_section σ (crossingSection σ p.1.1 ⟨_, h.mem⟩) t s]
  exact congrArg (crossingLabel σ) (crossingSection_self σ p.1.1 ⟨crossingPos σ s p, h.mem⟩)

/-- Transports compose. -/
theorem IsCrossing.transportPt_trans {p : Lists.Pt (k 0)} (h : IsCrossing σ φ s p)
    (u : Canon.TopologicalSimplex a.len) :
    DimensionOne.transportPt σ φ t u (DimensionOne.transportPt σ φ s t p) =
      DimensionOne.transportPt σ φ s u p := by
  have key : ∀ {q : Lists.Pt (k 0)} (hq : IsCrossing σ φ t q) {j : Fin (k 0 + 1)}
      (r : crossings σ j), q = crossingPt σ φ r → r.1.2 = t →
        DimensionOne.transportPt σ φ t u q = crossingPt σ φ (crossingSection σ j r u) := by
    rintro q hq j r rfl rfl
    rw [hq.transportPt_eq]
    refine congrArg (fun x : crossings σ j => crossingPt σ φ (crossingSection σ j x u)) ?_
    exact Subtype.ext (crossingPos_crossingPt σ φ r)
  rw [key h.transportPt _ h.transportPt_eq (crossingSection_param σ _ _ t), h.transportPt_eq,
    crossingSection_eq σ p.1.1 _ (crossingSection_param σ p.1.1 _)]

/-- The transport over one parameter is the identity. -/
theorem transportPt_self (p : Lists.Pt (k 0)) : transportPt σ φ s s p = p := by
  unfold DimensionOne.transportPt
  split_ifs with h
  · have e : crossingSection σ p.1.1 ⟨crossingPos σ s p, h.mem⟩ s = ⟨crossingPos σ s p, h.mem⟩ :=
      crossingSection_self σ p.1.1 ⟨crossingPos σ s p, h.mem⟩
    rw [e]
    exact h.crossingPt_eq
  · rfl

end Points

section Reindex

variable (σ : BordismFamily 1 m k b.len) (ψ : Framing σ.total) (φ : Fin m → Option (Fin m'))
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)

/-- The named crossings of a reindexed family lie over named crossings of the family whose label
is kept. -/
theorem isCrossing_reindex_iff (s : Canon.TopologicalSimplex a.len) (p : Lists.Pt (k' 0)) :
    IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p ↔
      IsCrossing σ ψ (Canon.TopologicalSimplex.map f s) (Lists.oldCrossing (g 0) p) ∧
        ((crossingLab σ (Canon.TopologicalSimplex.map f s) (Lists.oldCrossing (g 0) p)).bind
          φ).isSome := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := (mem_crossings_reindex_iff σ φ g f).1 h.mem
    have hc : IsCrossing σ ψ (Canon.TopologicalSimplex.map f s) (Lists.oldCrossing (g 0) p) :=
      ⟨h₁.1, h.2.trans rfl⟩
    exact ⟨hc, by rw [hc.crossingLab_eq]; exact h₂⟩
  · rintro ⟨h, h'⟩
    rw [h.crossingLab_eq] at h'
    have hm : crossingPos (σ.reindex φ g f) s p ∈ crossings (σ.reindex φ g f) p.1.1 :=
      (mem_crossings_reindex_iff σ φ g f).2 ⟨h.mem, h'⟩
    exact ⟨hm.1, h.2.trans rfl⟩

/-- The label of a named crossing of a reindexed family is the image of the label below. -/
theorem crossingLab_reindex {s : Canon.TopologicalSimplex a.len} {p : Lists.Pt (k' 0)}
    (h : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p) :
    crossingLab (σ.reindex φ g f) s p =
      (crossingLab σ (Canon.TopologicalSimplex.map f s) (Lists.oldCrossing (g 0) p)).bind φ := by
  obtain ⟨hc, -⟩ := (isCrossing_reindex_iff σ ψ φ g f s p).1 h
  rw [h.crossingLab_eq, hc.crossingLab_eq, Option.bind_some]
  exact (crossingLabel_reindex σ φ g f ⟨_, h.mem⟩).symm

/-- Transport of a reindexed family lies over transport of the family. -/
theorem oldCrossing_transportPt (s t : Canon.TopologicalSimplex a.len) {p : Lists.Pt (k' 0)}
    (h : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p) :
    Lists.oldCrossing (g 0)
        (transportPt (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s t p) =
      transportPt σ ψ (Canon.TopologicalSimplex.map f s) (Canon.TopologicalSimplex.map f t)
        (Lists.oldCrossing (g 0) p) := by
  obtain ⟨hc, -⟩ := (isCrossing_reindex_iff σ ψ φ g f s p).1 h
  rw [h.transportPt_eq, hc.transportPt_eq]
  exact (congrArg (crossingPt σ ψ)
    (crossingSection_reindex σ φ g f ⟨crossingPos (σ.reindex φ g f) s p, h.mem⟩ t)).symm

end Reindex

end CobordismLow.DimensionOne
