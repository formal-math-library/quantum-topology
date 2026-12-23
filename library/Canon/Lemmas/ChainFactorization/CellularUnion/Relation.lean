import Canon.Lemmas.ChainFactorization.CellularUnion.IsSurface
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Disjoint union respects the relations between cells

## Main statements

* `ChainFactorization.CellRelation.disjointUnion_left`: a relation persists next to further items.
* `ChainFactorization.cellClass_eq_of_relation`: a relation is an equation of classes.
-/

universe w u

namespace ChainFactorization

/-- A permutation of slots extended along an injection by the identity elsewhere. -/
theorem exists_perm_extending {f : ℕ → ℕ} (hf : Function.Injective f) (σ : Equiv.Perm ℕ) :
    ∃ τ : Equiv.Perm ℕ, (∀ a, τ (f a) = f (σ a)) ∧ ∀ x, (∀ a, f a ≠ x) → τ x = x :=
  ⟨σ.viaEmbedding ⟨f, hf⟩, fun a => Equiv.Perm.viaEmbedding_apply σ ⟨f, hf⟩ a, fun x hx =>
    Equiv.Perm.viaEmbedding_apply_of_notMem σ ⟨f, hf⟩ x fun ⟨a, ha⟩ => hx a ha⟩

namespace CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}
  (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO')
  (x : CellItem L W CI OI OO)

theorem transport_mapSlots {σ τ : ℕ → ℕ} (h : ∀ a, τ (f a) = f (σ a)) :
    (x.mapSlots σ).transport f fW fCI fOI fOO = (x.transport f fW fCI fOI fOO).mapSlots τ := by
  cases x <;> simp [transport, mapSlots, h]

theorem transport_mapEnds {σ τ : ℕ → ℕ} (h : ∀ a, τ (f a) = f (σ a)) :
    (x.mapEnds σ).transport f fW fCI fOI fOO = (x.transport f fW fCI fOI fOO).mapEnds τ := by
  cases x <;> simp [transport, mapEnds, h]

theorem mapSlots_transport_of_fixed {τ : ℕ → ℕ} (h : ∀ a, τ (f a) = f a) :
    (x.transport f fW fCI fOI fOO).mapSlots τ = x.transport f fW fCI fOI fOO := by
  cases x <;> simp [transport, mapSlots, h]

theorem mapEnds_transport_of_fixed {τ : ℕ → ℕ} (h : ∀ a, τ (f a) = f a) :
    (x.transport f fW fCI fOI fOO).mapEnds τ = x.transport f fW fCI fOI fOO := by
  cases x <;> simp [transport, mapEnds, h]

end CellItem

namespace CellRelation

variable {L : Type u} {d : ℤ} {α β α' β' : OpenClosedBoundary L}

open CellList CellItem in
/-- A relation between two lists holds between their unions with a further list. -/
theorem disjointUnion_left {l l' : CellList α β} {c : ℤ} (h : CellRelation d l c l')
    (r : CellList α' β') :
    CellRelation d (l.disjointUnion r) c (l'.disjointUnion r) := by
  rw [disjointUnion_eq, disjointUnion_eq]
  cases h with
  | rename l σ =>
    obtain ⟨τ, hτ, hfix⟩ := exists_perm_extending two_mul_injective σ
    convert CellRelation.rename _ τ using 1
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun x _ => transport_mapSlots _ _ _ _ _ x hτ
    · exact List.map_congr_left fun x _ => (mapSlots_transport_of_fixed _ _ _ _ _ x
        fun a => hfix _ fun b => by omega).symm
  | exchange pre post x y =>
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rw [← degree_leftItem (α' := α') (β' := β') d x, ← degree_leftItem (α' := α') (β' := β') d y]
    exact CellRelation.exchange _ _ _ _
  | rotate pre post q t =>
    have := CellRelation.rotate (d := d) (pre.map (leftItem α β α' β'))
      (post.map (leftItem α β α' β') ++ r.map (rightItem α β α' β'))
      (Prod.map (2 * ·) id q) (t.map (Prod.map (2 * ·) id))
    simpa [leftItem, transport, rotationSign] using this
  | reverse pre post a b =>
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact CellRelation.reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hne =>
    have := CellRelation.absorbBivalent (d := d) (pre.map (leftItem α β α' β'))
      (post.map (leftItem α β α' β') ++ r.map (rightItem α β α' β'))
      (2 * a) (2 * b) (2 * y) la lb (by omega)
    convert this using 1
    · simp [leftItem, transport]
    · simp only [List.map_append, List.map_map, List.append_assoc]
      refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
      · exact List.map_congr_left fun x _ =>
          transport_mapEnds _ _ _ _ _ x fun v => by split_ifs <;> omega
      · exact List.map_congr_left fun x _ =>
          transport_mapEnds _ _ _ _ _ x fun v => by split_ifs <;> omega
      · exact List.map_congr_left fun x _ => (mapEnds_transport_of_fixed _ _ _ _ _ x fun v => by
          split_ifs <;> omega).symm
  | absorbUnit pre post a b la lb q q' ha hq =>
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact CellRelation.absorbUnit _ _ _ _ _ _ _ _ ha hq
  | absorbUnitPair pre post a b x lb hb =>
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact CellRelation.absorbUnitPair _ _ _ _ _ _ hb
  | unitAtDisc pre post a b la lb w hw ha hlast =>
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact CellRelation.unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) ha (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v w hv ha hlast =>
    have := CellRelation.unitAtAnnulus (d := d) (pre.map (leftItem α β α' β'))
      (post.map (leftItem α β α' β') ++ r.map (rightItem α β α' β'))
      (2 * a) (2 * b) la lb (Fin.castAdd β'.numClosed c) (v.map (Prod.map (2 * ·) id))
      (w.map (Prod.map (2 * ·) id)) (by simpa using hv) ha (by simpa using hlast)
    simpa [leftItem, transport, rotationSign] using this

open CellList CellItem in
/-- A relation between two lists holds between their unions after a further list. -/
theorem disjointUnion_right {l l' : CellList α' β'} {c : ℤ} (h : CellRelation d l c l')
    (r : CellList α β) :
    CellRelation d (r.disjointUnion l) c (r.disjointUnion l') := by
  rw [disjointUnion_eq, disjointUnion_eq]
  cases h with
  | rename l σ =>
    obtain ⟨τ, hτ, hfix⟩ := exists_perm_extending two_mul_add_one_injective σ
    convert CellRelation.rename _ τ using 1
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun x _ => (mapSlots_transport_of_fixed _ _ _ _ _ x
        fun a => hfix _ fun b => by omega).symm
    · exact List.map_congr_left fun x _ => transport_mapSlots _ _ _ _ _ x hτ
  | exchange pre post x y =>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    rw [← degree_rightItem (α := α) (β := β) d x, ← degree_rightItem (α := α) (β := β) d y]
    exact CellRelation.exchange _ _ _ _
  | rotate pre post q t =>
    have := CellRelation.rotate (d := d) (r.map (leftItem α β α' β') ++
        pre.map (rightItem α β α' β')) (post.map (rightItem α β α' β'))
      (Prod.map (2 * · + 1) id q) (t.map (Prod.map (2 * · + 1) id))
    simpa [rightItem, transport, rotationSign] using this
  | reverse pre post a b =>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    exact CellRelation.reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hne =>
    have := CellRelation.absorbBivalent (d := d) (r.map (leftItem α β α' β') ++
        pre.map (rightItem α β α' β')) (post.map (rightItem α β α' β'))
      (2 * a + 1) (2 * b + 1) (2 * y + 1) la lb (by omega)
    convert this using 1
    · simp [rightItem, transport]
    · simp only [List.map_append, List.map_map, List.append_assoc]
      refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
      · exact List.map_congr_left fun x _ => (mapEnds_transport_of_fixed _ _ _ _ _ x fun v => by
          split_ifs <;> omega).symm
      · exact List.map_congr_left fun x _ =>
          transport_mapEnds _ _ _ _ _ x fun v => by split_ifs <;> omega
      · exact List.map_congr_left fun x _ =>
          transport_mapEnds _ _ _ _ _ x fun v => by split_ifs <;> omega
  | absorbUnit pre post a b la lb q q' ha hq =>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    exact CellRelation.absorbUnit _ _ _ _ _ _ _ _ ha hq
  | absorbUnitPair pre post a b x lb hb =>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    exact CellRelation.absorbUnitPair _ _ _ _ _ _ hb
  | unitAtDisc pre post a b la lb w hw ha hlast =>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
    exact CellRelation.unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) ha (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v w hv ha hlast =>
    have := CellRelation.unitAtAnnulus (d := d) (r.map (leftItem α β α' β') ++
        pre.map (rightItem α β α' β')) (post.map (rightItem α β α' β'))
      (2 * a + 1) (2 * b + 1) la lb (Fin.natAdd β.numClosed c)
      (v.map (Prod.map (2 * · + 1) id)) (w.map (Prod.map (2 * · + 1) id)) (by simpa using hv) ha
      (by simpa using hlast)
    simpa [rightItem, transport, rotationSign] using this

end CellRelation

section Classes

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β α' β' : OpenClosedBoundary L}
  {m : ℤ}

/-- A relation read from a cell is an equation between classes. -/
theorem cellClass_eq_of_relation {l l' : CellList α β} {c : ℤ}
    (hl : l.IsNodal ∧ l.degree d = m) (h : CellRelation d l c l') :
    cellClass K d m l = (c : K) • cellClass K d m l' := by
  rw [cellClass, cellClass, ← map_smul, nodalClass_eq_of_relation hl h]

/-- A list that is no cell of the degree has class zero. -/
theorem cellClass_eq_zero {l : CellList α β} (h : ¬ (l.IsNodal ∧ l.degree d = m)) :
    cellClass K d m l = 0 := by
  rw [cellClass, nodalClass_eq_zero h, map_zero]

end Classes

end ChainFactorization
