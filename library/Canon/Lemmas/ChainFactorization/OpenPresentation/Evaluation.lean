/-
The value of a surface without closed boundaries in an extended Calabi–Yau category.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.PhaseMap
import Canon.Lemmas.ChainFactorization.OpenPresentation.SurfaceTags

/-!
# Values of cells

Given the values of the discs, a surface list without closed boundaries acts from the intervals of
its incoming boundaries to those of its outgoing ones: all edges and outgoing boundaries emit
copairings, all discs absorb, and the Koszul rule gives the sign of moving the emissions of the
list to its right end.

## Main definitions

* `CellList.value`: the value of a list of items.

## Main results

* `CellList.value_eq_of_like`: two lists with alike phases have proportional values.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ} {W CI OI OO : Type}

/-- An emitter of named corners. -/
abbrev CornerEmitter (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim) :=
  Emitter Φ (Prod.snd : CornerTag L → L × L)

/-- An absorber of named corners. -/
abbrev CornerAbsorber (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim) :=
  Absorber Φ (Prod.snd : CornerTag L → L × L)

/-- Values of the discs: an absorber for each cyclic word and for a disc without slots. -/
structure DiscValues (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim) where
  /-- The value of a disc with the given cyclic word. -/
  disc : List (ℕ × L) → CornerAbsorber Φ
  /-- The value of a disc without slots. -/
  free : L → CornerAbsorber Φ
  tags_disc : ∀ w, (disc w).tags = cornerTags w
  tags_free : ∀ a, (free a).tags = []
  deg_disc : ∀ w, (disc w).deg = (w.length - 3 : ℕ) + dim
  deg_free : ∀ a, (free a).deg = dim

variable (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The copairing on two named intervals, the first from `p` to `q`. -/
noncomputable def copair (n m : ℕ ⊕ ℕ) (p q : L) : CornerEmitter Φ :=
  Emitter.ofDisc (.copairing p q) rfl [(n, (p, q)), (m, (q, p))] rfl

namespace CellItem

/-- The emission of an edge or an outgoing boundary. -/
noncomputable def emitter {m : ℕ} (T : ℕ → Option (L × L)) :
    CellItem L W CI OI (Fin m) → Option (CornerEmitter Φ)
  | edge a b => (T b).map fun i => copair Φ (Sum.inl b) (Sum.inl a) i.1 i.2
  | openOut o b => (T b).map fun i => copair Φ (Sum.inl b) (Sum.inr o.val) i.1 i.2
  | _ => none

variable {Φ}

/-- The absorption of a disc. -/
def absorber (D : DiscValues Φ) : CellItem L W CI OI OO → Option (CornerAbsorber Φ)
  | freeDisc a => some (D.free a)
  | disc w => some (D.disc (corners w))
  | _ => none

end CellItem

namespace CellList

variable {Φ} {α β : OpenClosedBoundary L} (D : DiscValues Φ) (l : CellList α β)

variable (Φ) in
/-- The emissions of a list, in its order. -/
noncomputable def emitters : List (CornerEmitter Φ) :=
  l.filterMap (CellItem.emitter Φ l.intervalAt)

/-- The absorptions of a list, in its order. -/
def absorbers : List (CornerAbsorber Φ) := l.filterMap (CellItem.absorber D)

/-- The total degree of the discs of a list. -/
def discDegree (d : ℤ) {W CI OI OO : Type} : List (CellItem L W CI OI OO) → ℤ
  | [] => 0
  | x :: t => (match x with
      | .disc _ => x.degree d
      | .freeDisc _ => x.degree d
      | _ => 0) + discDegree d t

/-- The exponent of the sign of moving the emissions behind the absorptions: the sum of the
products of degrees of an edge or outgoing boundary and a later disc. -/
def phaseExp (d : ℤ) {W CI OI OO : Type} : List (CellItem L W CI OI OO) → ℤ
  | [] => 0
  | x :: t => (match x with
      | .edge _ _ => x.degree d * discDegree d t
      | .openOut _ _ => x.degree d * discDegree d t
      | _ => 0) + phaseExp d t

/-- The value of a list of items. -/
noncomputable def value : Φ.obj (openIntervals α) →ₗ[K] Φ.obj (openIntervals β) :=
  ((phaseExp dim l).negOnePow : ℤ) •
    (Φ.perm (IntervalPerm.ofEq map_snd_outTags) ∘ₗ
      phaseMap (l.emitters Φ) (l.absorbers D) l.inTags (outTags β) ∘ₗ
      Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm))

/-- The emitted tags are those of the items. -/
theorem emitted_emitters : (emitted (l.emitters Φ)).Perm
    (l.flatMap (CellItem.emitTags l.intervalAt)) := by
  rw [emitters]
  generalize l.intervalAt = T
  induction l with
  | nil => exact List.Perm.refl _
  | cons x t ih =>
    rw [List.flatMap_cons, List.filterMap_cons]
    cases x with
    | edge a b =>
      rcases hT : T b with _ | ⟨p, q⟩
      · simpa [CellItem.emitter, CellItem.emitTags, hT] using ih
      · simp only [CellItem.emitter, CellItem.emitTags, hT, Option.map_some, emitted_cons]
        exact List.perm_append_comm.trans (ih.append_left _)
    | openOut o b =>
      rcases hT : T b with _ | ⟨p, q⟩
      · simpa [CellItem.emitter, CellItem.emitTags, hT] using ih
      · simp only [CellItem.emitter, CellItem.emitTags, hT, Option.map_some, emitted_cons]
        exact List.perm_append_comm.trans (ih.append_left _)
    | _ => simpa [CellItem.emitter, CellItem.emitTags] using ih

/-- The absorbed tags are those of the slots. -/
theorem absorbed_absorbers (hβ : β.numClosed = 0) : absorbed (l.absorbers D) = l.slotTags := by
  rw [absorbers, slotTags]
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ← ih]
    cases x with
    | annulus c w => exact (Fin.cast hβ c).elim0
    | disc w => simp [CellItem.absorber, CellItem.slotTags, CellItem.word, D.tags_disc]
    | freeDisc a =>
      simp [CellItem.absorber, CellItem.slotTags, CellItem.word, D.tags_free, corners, cornerTags]
    | _ => simp [CellItem.absorber, CellItem.slotTags, CellItem.word, corners, cornerTags]

namespace IsNodal

variable {l} (hl : l.IsNodal) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
include hl hα

/-- The tags before the reordering are distinct. -/
theorem nodup_phase : (l.inTags ++ emitted (l.emitters Φ)).Nodup :=
  ((l.emitted_emitters).append_left _).nodup_iff.2 (hl.nodup_tags hα)

include hβ in
/-- Both phases have the same tags. -/
theorem perm_phase :
    (l.inTags ++ emitted (l.emitters Φ)).Perm (outTags β ++ absorbed (l.absorbers D)) := by
  rw [l.absorbed_absorbers D hβ]
  exact ((l.emitted_emitters).append_left _).trans (hl.tags_perm hα)

end IsNodal

variable {D l}

/-- Lists whose phases are alike have proportional values. -/
theorem value_eq_of_like {l' : CellList α β} (hl : l.IsNodal) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) (hin : l'.inTags = l.inTags) {e e' : ℤ}
    (hc : EmitsLike (l.emitters Φ) e (l'.emitters Φ))
    (hf : AbsorbsLike (l.absorbers D) e' (l'.absorbers D)) :
    l.value D = ((phaseExp dim l + phaseExp dim l' + (e + e')).negOnePow : ℤ) • l'.value D := by
  have h := phaseMap_congr hc hf (hl.perm_phase D hα hβ) (hl.nodup_phase hα)
  have hcast : ∀ {A B : List (CornerTag L)} (eA : A = B)
      (fs : List (CornerAbsorber Φ)) (cs : List (CornerEmitter Φ)) (hA : A.map Prod.snd =
        openIntervals α) (hB : B.map Prod.snd = openIntervals α),
      phaseMap cs fs A (outTags β) ∘ₗ Φ.perm (IntervalPerm.ofEq hA.symm) =
        phaseMap cs fs B (outTags β) ∘ₗ Φ.perm (IntervalPerm.ofEq hB.symm) := by
    rintro A B rfl fs cs hA hB
    rfl
  rw [value, value, h]
  ext x
  have hx := LinearMap.congr_fun
    (hcast hin.symm (l'.absorbers D) (l'.emitters Φ) l.map_snd_inTags l'.map_snd_inTags) x
  simp only [LinearMap.comp_apply] at hx
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def,
    LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add, hx]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-phaseExp dim l', by ring⟩

end CellList

end ChainFactorization
