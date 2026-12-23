/-
A disc with one slot glued to another disc.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.NormalForm

/-!
# Absorbing a unit

A disc with one slot, the edge at it and the disc at the other end of the edge are moved to the two
ends of a cell; there a local equation between two-phase maps changes the cell.

## Main results

* `CellList.IsNodal.value_unit_absorb`: an absorption of a unit keeps the value, given its local
  equation.
* `CellList.IsNodal.value_unit_zero`: the value vanishes if the local map does.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

namespace CellList

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim} {α β : OpenClosedBoundary L}
  {pre post : CellList α β} {a b : ℕ} {lb : Option L}
  {X : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}

/-- A cell with a unit at an edge, with the edge in front and the two discs behind. -/
theorem IsNodal.value_unit_front (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hl : IsNodal (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: X :: post)) :
    IsNodal (CellItem.edge a b :: (pre ++ post) ++ [CellItem.disc [(b, lb)], X]) ∧
    value (discValues Φ) (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b :: X :: post) =
      (((pre.degree dim + dim) * -dim + (dim + X.degree dim) * post.degree dim).negOnePow : ℤ) •
        value (discValues Φ)
          (CellItem.edge a b :: (pre ++ post) ++ [CellItem.disc [(b, lb)], X]) := by
  set D : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
    CellItem.disc [(b, lb)] with hD
  set E : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
    CellItem.edge a b with hE
  have h₂ : IsNodal ([E] ++ pre ++ ([D, X] ++ (post ++ []))) := by
    refine hl.of_perm ?_
    simpa using (List.perm_middle (l₁ := pre ++ [D]) (a := E) (l₂ := X :: post))
  refine ⟨h₂.of_perm ?_, ?_⟩
  · simpa using ((List.perm_append_comm (l₁ := [D, X]) (l₂ := post)).append_left pre).cons E
  · have s₁ := IsNodal.value_block_swap (Φ := Φ) hα hβ [] (pre ++ [D]) [E] (X :: post)
      (by simpa using hl)
    have s₂ := IsNodal.value_block_swap (Φ := Φ) hα hβ ([E] ++ pre) [D, X] post [] h₂
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at s₁ s₂
    rw [s₁, s₂, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    simp only [List.cons_append, List.append_assoc]
    congr 3
    simp [hD, hE, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- The phases of such a cell. -/
theorem IsNodal.phases_unit_front {R : CellList α β} {p : L}
    {f : CornerAbsorber Φ}
    (hl : IsNodal (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X]))
    (hα : α.numClosed = 0) (hX : CellItem.absorber (discValues Φ) X = some f)
    (hXe : ∀ T : ℕ → Option (L × L), CellItem.emitter Φ T X = none) :
    CellList.emitters Φ (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X]) =
      [copair Φ (Sum.inl b) (Sum.inl a) p p] ++ R.filterMap (CellItem.emitter Φ
        (intervalAt (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X] :
          CellList α β))) ∧
    CellList.absorbers (discValues Φ) (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X]) =
      R.filterMap (CellItem.absorber (discValues Φ)) ++ [(discValues Φ).disc [(b, p)], f] := by
  have hI : intervalAt (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X] :
      CellList α β) b = some (p, p) :=
    hl.intervalAt_of_mem hα (List.mem_flatMap.2 ⟨CellItem.disc [(b, some p)], by simp,
      by simp [CellItem.slotTags, CellItem.word, corners, cornerTags]⟩)
  constructor
  · rw [emitters]
    generalize intervalAt (CellItem.edge a b :: R ++ [CellItem.disc [(b, some p)], X] :
      CellList α β) = T at hI
    have hE : CellItem.emitter Φ T (CellItem.edge a b :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) =
          some (copair Φ (Sum.inl b) (Sum.inl a) p p) := by simp [CellItem.emitter, hI]
    have hD : CellItem.emitter Φ T (CellItem.disc [(b, some p)] :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) = none :=
      rfl
    simp [List.filterMap_append, hE, hD, hXe]
  · have hE : CellItem.absorber (discValues Φ) (CellItem.edge a b :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) = none :=
      rfl
    have hD : CellItem.absorber (discValues Φ) (CellItem.disc [(b, some p)] :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) =
          some ((discValues Φ).disc [(b, p)]) := rfl
    simp [absorbers, List.filterMap_append, hE, hD, hX]

/-- A unit is absorbed into the disc at the other end of its edge, given the local equation. -/
theorem IsNodal.value_unit_absorb {p : L}
    {Y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    {f f' : CornerAbsorber Φ}
    (hl : IsNodal (pre ++ CellItem.disc [(b, some p)] :: CellItem.edge a b :: X :: post))
    (hl' : IsNodal (pre ++ Y :: post)) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hX : CellItem.absorber (discValues Φ) X = some f)
    (hY : CellItem.absorber (discValues Φ) Y = some f') (hXd : X.degree dim = dim)
    (hYd : Y.degree dim = dim) (hXa : X.absorbDegree dim = dim) (hYa : Y.absorbDegree dim = dim)
    (hXe : ∀ T : ℕ → Option (L × L), CellItem.emitter Φ T X = none ∧ CellItem.emitter Φ T Y = none)
    (hXi : CellItem.openInIndex X = none ∧ CellItem.openInIndex Y = none)
    (hsub : Y.slotTags ⊆ X.slotTags)
    (hloc : ∀ U V,
      (U ++ emitted [copair Φ (Sum.inl b) (Sum.inl a) p p]).Perm
        (V ++ absorbed [(discValues Φ).disc [(b, p)], f]) →
      (U ++ emitted [copair Φ (Sum.inl b) (Sum.inl a) p p]).Nodup →
      phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p] [(discValues Φ).disc [(b, p)], f] U V =
        dim.negOnePow • phaseMap [] [f'] U V) :
    value (discValues Φ) (pre ++ CellItem.disc [(b, some p)] :: CellItem.edge a b :: X :: post) =
      value (discValues Φ) (pre ++ Y :: post) := by
  obtain ⟨hl₁, hv⟩ := hl.value_unit_front (Φ := Φ) hα hβ
  obtain ⟨he, ha⟩ := hl₁.phases_unit_front hα hX fun T => (hXe T).1
  have hp' : (pre ++ Y :: post).Perm ((pre ++ post) ++ [Y]) :=
    List.perm_middle.trans (List.perm_append_singleton Y _).symm
  have hl₂ : IsNodal ((pre ++ post) ++ [Y] : CellList α β) := hl'.of_perm hp'
  have hv' : value (discValues Φ) (pre ++ Y :: post) =
      ((dim * post.degree dim).negOnePow : ℤ) • value (discValues Φ) ((pre ++ post) ++ [Y]) := by
    have s := IsNodal.value_block_swap (Φ := Φ) hα hβ pre [Y] post [] (by simpa using hl')
    simp only [List.singleton_append, List.append_nil] at s
    rw [s]
    simp [CellList.degree, hYd]
  have hT : (pre ++ post).filterMap (CellItem.emitter Φ (intervalAt
        (CellItem.edge a b :: (pre ++ post) ++ [CellItem.disc [(b, some p)], X] : CellList α β))) =
      (pre ++ post).filterMap (CellItem.emitter Φ
        (intervalAt ((pre ++ post) ++ [Y] : CellList α β))) := by
    refine (hl₁.filterMap_emitter_eq hα hl₂ ?_ fun x hx => List.mem_append_left _ hx).symm
    intro t ht
    obtain ⟨x, hx, hxt⟩ := List.mem_flatMap.1 ht
    rcases List.mem_append.1 hx with hx | hx
    · refine List.mem_flatMap.2 ⟨x, ?_, hxt⟩
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · obtain rfl := List.mem_singleton.1 hx
      exact List.mem_flatMap.2 ⟨X, by simp, hsub hxt⟩
  have he' : CellList.emitters Φ ((pre ++ post) ++ [Y]) =
      [] ++ (pre ++ post).filterMap (CellItem.emitter Φ (intervalAt
        (CellItem.edge a b :: (pre ++ post) ++ [CellItem.disc [(b, some p)], X] :
          CellList α β))) := by
    rw [hT, emitters]
    generalize intervalAt ((pre ++ post) ++ [Y] : CellList α β) = T
    simp [List.filterMap_append, (hXe T).2]
  have ha' : CellList.absorbers (discValues Φ) ((pre ++ post) ++ [Y]) =
      (pre ++ post).filterMap (CellItem.absorber (discValues Φ)) ++ [f'] := by
    simp [absorbers, List.filterMap_append, hY]
  have hin : CellList.inTags ((pre ++ post) ++ [Y]) = CellList.inTags
      (CellItem.edge a b :: (pre ++ post) ++ [CellItem.disc [(b, some p)], X] : CellList α β) := by
    have hE : CellItem.openInIndex (CellItem.edge a b :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) = none :=
      rfl
    have hD : CellItem.openInIndex (CellItem.disc [(b, some p)] :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) = none :=
      rfl
    simp [inTags, List.filterMap_append, hE, hD, hXi.1, hXi.2]
  rw [hv, hv', value_eq_of_local hl₁ hl₂ hα hβ hin he he' ha ha' hloc, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self dim
  have hY0 : Y.emitDegree dim = 0 := by
    linarith [(IsNodal.degree_eq_emitDegree_add (d := dim) hα hβ Y).1]
  have hX0 : X.emitDegree dim = 0 := by
    linarith [(IsNodal.degree_eq_emitDegree_add (d := dim) hα hβ X).1]
  set s := ((pre ++ post).map (CellItem.emitDegree dim)).sum with hs
  refine ⟨phaseExp dim (pre ++ post) + s * dim - k + dim - dim * dim -
    dim * discDegree dim (pre ++ post) + post.degree dim * dim, ?_⟩
  have hR := degree_eq_add (d := dim) hα hβ (pre ++ post)
  rw [← hs, CellList.degree_append] at hR
  simp only [List.cons_append, phaseExp_cons, phaseExp_append (s := pre ++ post),
    discDegree_append (s := pre ++ post), ← hs]
  have hnil : ∀ {W CI OI OO : Type}, discDegree dim ([] : List (CellItem L W CI OI OO)) = 0 ∧
    phaseExp dim ([] : List (CellItem L W CI OI OO)) = 0 := ⟨rfl, rfl⟩
  simp only [discDegree_cons, hnil.1, hnil.2, hXa, hYa, hX0, hY0, hXd]
  simp only [CellItem.emitDegree,
    CellItem.absorbDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
    List.length_cons, List.length_nil]
  push_cast
  linear_combination (-dim) * hR - hk

/-- The value vanishes if the local map of the unit does. -/
theorem IsNodal.value_unit_zero {p : L} {f : CornerAbsorber Φ}
    (hl : IsNodal (pre ++ CellItem.disc [(b, some p)] :: CellItem.edge a b :: X :: post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hX : CellItem.absorber (discValues Φ) X = some f)
    (hXe : ∀ T : ℕ → Option (L × L), CellItem.emitter Φ T X = none)
    (hloc : ∀ U V,
      (U ++ emitted [copair Φ (Sum.inl b) (Sum.inl a) p p]).Perm
        (V ++ absorbed [(discValues Φ).disc [(b, p)], f]) →
      (U ++ emitted [copair Φ (Sum.inl b) (Sum.inl a) p p]).Nodup →
      phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p] [(discValues Φ).disc [(b, p)], f] U V = 0) :
    value (discValues Φ) (pre ++ CellItem.disc [(b, some p)] :: CellItem.edge a b :: X :: post) =
      0 := by
  obtain ⟨hl₁, hv⟩ := hl.value_unit_front (Φ := Φ) hα hβ
  obtain ⟨he, ha⟩ := hl₁.phases_unit_front hα hX hXe
  have h := hl₁.perm_phase (discValues Φ) hα hβ
  have hN := hl₁.nodup_phase (Φ := Φ) hα
  rw [he, ha] at h
  rw [he] at hN
  have hz : ∀ x, phaseMap _ _ _ _ x = _ := fun x => phaseMap_append h hN x
  rw [hv, value, he, ha]
  ext x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [hz, hloc _ _ (by simpa [emitted_append, absorbed_append] using h)
    (by simpa [emitted_append] using hN)]
  simp

end CellList

end ChainFactorization
