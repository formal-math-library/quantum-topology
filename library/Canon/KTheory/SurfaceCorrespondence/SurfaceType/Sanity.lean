/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.SurfaceType
import Canon.Lemmas.Bordism.CirclePermutation
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Bordism.TwoDim.ConnectedSurface
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# Tests for `Canon.KTheory.SurfaceCorrespondence.SurfaceType`

A surface has a type if and only if each of its components has an outgoing circle, and its types
differ by the numbering of the components and of their circles.
-/

noncomputable section

open BordismB Set
open scoped Manifold ContDiff

namespace KTheory.SurfaceTypeSanity

open ConjugationTwisting

variable {p q : ℕ}

/-! ### The circles -/

theorem circleIndex_circleIncl : ∀ {n : ℕ} (j : Fin n) (z : circle.carrier),
    circleIndex n (circleIncl n j z) = j
  | 0, j, _ => j.elim0
  | n + 1, j, z => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Fin.succ (circleIndex_circleIncl j z)

/-- The circles are the components of their union. -/
theorem circleIndex_eq_iff {n : ℕ} (x y : (BraidRep.tensorPow circle n).carrier) :
    circleIndex n x = circleIndex n y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  obtain ⟨i, z, rfl⟩ := exists_circleIncl_eq x
  obtain ⟨j, w, rfl⟩ := exists_circleIncl_eq y
  rw [circleIndex_circleIncl, circleIndex_circleIncl, ConnectedComponents.coe_eq_coe']
  constructor
  · rintro rfl
    have : ConnectedSpace circle.carrier := Circle.connectedSpace
    exact (isPreconnected_range (continuous_circleIncl n i)).subset_connectedComponent
      (mem_range_self w) (mem_range_self z)
  · intro h
    obtain ⟨v, hv⟩ := (isClopen_range_circleIncl n j).connectedComponent_subset (mem_range_self w) h
    exact (eq_of_circleIncl_eq hv).symm

/-- A point of the circle. -/
def circlePoint : circle.carrier :=
  (1 : Circle)

/-- The circles of a union are numbered by its components. -/
def circleComponent (n : ℕ) : Fin n ≃ ConnectedComponents (BraidRep.tensorPow circle n).carrier :=
  Equiv.ofBijective (fun j => ConnectedComponents.mk (circleIncl n j circlePoint)) ⟨fun i j h => by
    simpa only [circleIndex_circleIncl] using (circleIndex_eq_iff _ _).2 h, fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨circleIndex n x, (circleIndex_eq_iff _ _).1 (circleIndex_circleIncl _ _)⟩⟩

theorem circleComponent_circleIndex {n : ℕ} (x : (BraidRep.tensorPow circle n).carrier) :
    circleComponent n (circleIndex n x) = ConnectedComponents.mk x :=
  (circleIndex_eq_iff _ _).1 (circleIndex_circleIncl _ _)

/-! ### The surfaces that have a type -/

section

variable (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))

theorem halfLineMk_zero : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
  Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)

theorem mk_inCollar (x : (BraidRep.tensorPow circle p).carrier) :
    ConnectedComponents.mk (W.inCollar (0, x)) =
      W.compIn (circleComponent p (circleIndex p x)) := by
  rw [circleComponent_circleIndex, ← halfLineMk_zero]
  rfl

theorem mk_outCollar (x : (BraidRep.tensorPow circle q).carrier) :
    ConnectedComponents.mk (W.outCollar (0, x)) =
      W.compOut (circleComponent q (circleIndex q x)) := by
  rw [circleComponent_circleIndex, ← halfLineMk_zero]
  rfl

theorem endCount_eq (c : ConnectedComponents W.carrier) :
    endCount W c = Nat.card {j // W.compIn (circleComponent p j) = c} +
      Nat.card {k // W.compOut (circleComponent q k) = c} := by
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr
    ((circleComponent p).subtypeEquiv fun j => ?_).symm
    ((circleComponent q).subtypeEquiv fun j => ?_).symm))
  · rw [mk_endCircles_inl]
  · rw [mk_endCircles_inr]

theorem card_inCircle (T : SurfaceType p q) (i : Fin T.components) :
    Nat.card {j // (T.inCircle.symm j).1 = i} = T.incoming i :=
  (Nat.card_congr ((T.inCircle.symm.subtypeEquivOfSubtype (p := fun s => s.1 = i)).trans
    (Equiv.sigmaSubtype i))).trans (Nat.card_fin _)

theorem card_outCircle (T : SurfaceType p q) (i : Fin T.components) :
    Nat.card {k // (T.outCircle.symm k).1 = i} = T.outgoing i + 1 :=
  (Nat.card_congr ((T.outCircle.symm.subtypeEquivOfSubtype (p := fun s => s.1 = i)).trans
    (Equiv.sigmaSubtype i))).trans (Nat.card_fin _)

/-- **The components of a surface of a type** have the genera and the circles of the type. -/
theorem isTypeOf_iff (T : SurfaceType p q) :
    T.IsTypeOf W ↔ ∃ e : ConnectedComponents W.carrier ≃ Fin T.components,
      (∀ c, T.genus (e c) = genus W c) ∧
        (∀ j, e (W.compIn (circleComponent p j)) = (T.inCircle.symm j).1) ∧
          ∀ k, e (W.compOut (circleComponent q k)) = (T.outCircle.symm k).1 := by
  constructor
  · rintro ⟨c, hc, hin, hout⟩
    have hs : ∀ i, IsConnected (c ⁻¹' {i}) := fun i =>
      isConnected_iff_connectedSpace.2 (hc i).connectedSpace
    let e : ConnectedComponents W.carrier ≃ Fin T.components :=
      Equiv.ofBijective c.continuous.connectedComponentsLift ⟨fun a b h => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
        exact ConnectedComponents.coe_eq_coe'.2
          ((hs (c y)).isPreconnected.subset_connectedComponent rfl h), fun i =>
        (hs i).nonempty.elim fun x hx => ⟨ConnectedComponents.mk x, hx⟩⟩
    refine ⟨e, fun a => ?_, fun j => ?_, fun k => ?_⟩
    · have : c ⁻¹' {e a} = (ConnectedComponents.mk ⁻¹' {a} : Set W.carrier) := by
        ext x
        exact e.apply_eq_iff_eq (x := ConnectedComponents.mk x)
      exact (this ▸ hc (e a)).genus_unique (isTyped W a)
    · have h := hin (circleIncl p j circlePoint)
      rw [circleIndex_circleIncl] at h
      rw [← h, ← circleIndex_circleIncl j circlePoint, ← mk_inCollar, circleIndex_circleIncl]
      rfl
    · have h := hout (circleIncl q k circlePoint)
      rw [circleIndex_circleIncl] at h
      rw [← h, ← circleIndex_circleIncl k circlePoint, ← mk_outCollar, circleIndex_circleIncl]
      rfl
  · rintro ⟨e, hg, hi, ho⟩
    have hf : ∀ i, (fun x => e (ConnectedComponents.mk x)) ⁻¹' {i} =
        (ConnectedComponents.mk ⁻¹' {e.symm i} : Set W.carrier) := fun i => by
      ext x
      exact e.eq_symm_apply.symm
    refine ⟨⟨fun x => e (ConnectedComponents.mk x), (IsLocallyConstant.iff_isOpen_fiber.2
      fun i => (hf i).symm ▸ W.isOpen_fibre _).continuous⟩, fun i => ?_,
        fun x => (congrArg e (mk_inCollar W x)).trans (hi _),
          fun x => (congrArg e (mk_outCollar W x)).trans (ho _)⟩
    have h := isTyped W (e.symm i)
    rw [endCount_eq, ← hg, e.apply_symm_apply] at h
    have h1 := (Nat.card_congr (Equiv.subtypeEquivRight fun j =>
      e.eq_symm_apply.trans (congrArg (· = i) (hi j)).to_iff)).trans (card_inCircle T i)
    have h2 := (Nat.card_congr (Equiv.subtypeEquivRight fun k =>
      e.eq_symm_apply.trans (congrArg (· = i) (ho k)).to_iff)).trans (card_outCircle T i)
    rw [h1, h2] at h
    exact (hf i).symm ▸ h

/-- **A surface has a type if and only if each of its components has an outgoing circle.** -/
theorem exists_isTypeOf_iff :
    (∃ T : SurfaceType p q, T.IsTypeOf W) ↔
      ∀ x : W.carrier, ∃ y, W.outCollar (0, y) ∈ connectedComponent x := by
  classical
  constructor
  · rintro ⟨T, hT⟩ x
    obtain ⟨e, -, -, ho⟩ := (isTypeOf_iff W T).1 hT
    refine ⟨circleIncl q (T.outCircle ⟨e (ConnectedComponents.mk x), 0⟩) circlePoint,
      ConnectedComponents.coe_eq_coe'.1 (e.injective ?_)⟩
    rw [mk_outCollar, circleIndex_circleIncl, ho, T.outCircle.symm_apply_apply]
  · intro h
    let e := Fintype.equivFin (ConnectedComponents W.carrier)
    let a : Fin p → Fin _ := fun j => e (W.compIn (circleComponent p j))
    let b : Fin q → Fin _ := fun k => e (W.compOut (circleComponent q k))
    have hb : ∀ i, Fintype.card {k // b k = i} = Fintype.card {k // b k = i} - 1 + 1 := fun i => by
      obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
      obtain ⟨y, hy⟩ := h x
      exact (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨circleIndex q y,
        e.eq_symm_apply.1 (((mk_outCollar W y).symm.trans
          (ConnectedComponents.coe_eq_coe'.2 hy)).trans hx)⟩)).symm
    exact ⟨{ components := _
             genus i := genus W (e.symm i)
             incoming i := Fintype.card {j // a j = i}
             outgoing i := Fintype.card {k // b k = i} - 1
             inCircle := (Equiv.sigmaCongrRight fun i =>
               (Fintype.equivFin {j // a j = i}).symm).trans (Equiv.sigmaFiberEquiv a)
             outCircle := (Equiv.sigmaCongrRight fun i =>
               (Fintype.equivFinOfCardEq (hb i)).symm).trans (Equiv.sigmaFiberEquiv b) },
      (isTypeOf_iff W _).2 ⟨e, fun c => congrArg (genus W) (e.symm_apply_apply c), fun _ => rfl,
        fun _ => rfl⟩⟩

/-- **The types of a surface** differ by the numbering of its components and of their circles. -/
theorem isTypeOf_iff_exists_equiv {T T' : SurfaceType p q} (h : T.IsTypeOf W) :
    T'.IsTypeOf W ↔ ∃ e : Fin T.components ≃ Fin T'.components,
      (∀ i, T'.genus (e i) = T.genus i) ∧
        (∀ j, (T'.inCircle.symm j).1 = e (T.inCircle.symm j).1) ∧
          ∀ k, (T'.outCircle.symm k).1 = e (T.outCircle.symm k).1 := by
  obtain ⟨a, hg, hi, ho⟩ := (isTypeOf_iff W T).1 h
  rw [isTypeOf_iff]
  constructor
  · rintro ⟨b, hg', hi', ho'⟩
    refine ⟨a.symm.trans b, fun i => ?_, fun j => ?_, fun k => ?_⟩
    · rw [Equiv.trans_apply, hg', ← hg, a.apply_symm_apply]
    · rw [← hi', ← hi, Equiv.trans_apply, a.symm_apply_apply]
    · rw [← ho', ← ho, Equiv.trans_apply, a.symm_apply_apply]
  · rintro ⟨e, hg', hi', ho'⟩
    exact ⟨a.trans e, fun c => (hg' _).trans (hg c),
      fun j => (congrArg e (hi j)).trans (hi' j).symm,
      fun k => (congrArg e (ho k)).trans (ho' k).symm⟩

/-! ### Examples -/

/-- The type of a connected surface of genus `g` with `p` incoming and `m + 1` outgoing circles. -/
def connectedType (g p m : ℕ) : SurfaceType p (m + 1) where
  components := 1
  genus _ := g
  incoming _ := p
  outgoing _ := m
  inCircle := Equiv.uniqueSigma fun _ => Fin p
  outCircle := Equiv.uniqueSigma fun _ => Fin (m + 1)

/-- **A connected surface** is of the type that its genus and its circles give. -/
theorem isTypeOf_connectedType_iff {g p m : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1))) :
    (connectedType g p m).IsTypeOf W ↔ Surface.IsOfType W.carrier g (p + (m + 1)) 0 := by
  have hu : ∀ (c : C(W.carrier, Fin 1)) i, c ⁻¹' {i} = univ := fun c i =>
    eq_univ_of_forall fun x => Subsingleton.elim (c x) i
  constructor
  · rintro ⟨c, hc, -⟩
    exact (hc (0 : Fin 1)).of_homeomorph
      ((Homeomorph.setCongr (hu c 0)).trans (Homeomorph.Set.univ _))
  · intro h
    exact ⟨⟨fun _ => (0 : Fin 1), continuous_const⟩, fun i => h.of_homeomorph
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (hu _ i).symm)),
        fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- There are connected surfaces of each genus with any number of incoming and any positive number of
outgoing circles. -/
theorem exists_isTypeOf_connectedType (g p m : ℕ) : ∃ W, (connectedType g p m).IsTypeOf W :=
  (exists_isOfType_tensorPow g p m).imp fun W => (isTypeOf_connectedType_iff W).2

/-- The type of `n` cylinders, the `i`-th of which joins the `i`-th incoming circle to the `σ i`-th
outgoing one. -/
def cylinderType {n : ℕ} (σ : Equiv.Perm (Fin n)) : SurfaceType n n where
  components := n
  genus _ := 0
  incoming _ := 1
  outgoing _ := 0
  inCircle := Equiv.sigmaUnique (Fin n) fun _ => Fin 1
  outCircle := (Equiv.sigmaUnique (Fin n) fun _ => Fin 1).trans σ

/-- **The mapping cylinder** of a diffeomorphism that takes the `i`-th circle to the `σ i`-th one
consists of cylinders. -/
theorem isTypeOf_cylinderType {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f)
    (h : ∀ x, circleIndex n (f x) = σ (circleIndex n x)) :
    (cylinderType σ).IsTypeOf (ofDiffeo f hf) := by
  let e := (Equiv.ofBijective _ (bijective_compIn_ofDiffeo f hf)).symm.trans
    (circleComponent n).symm
  have he : ∀ x, e ((ofDiffeo f hf).compIn (ConnectedComponents.mk x)) = circleIndex n x := by
    intro x
    rw [← circleComponent_circleIndex]
    exact (congrArg _ (Equiv.ofBijective_symm_apply_apply _ _ _)).trans
      ((circleComponent n).symm_apply_apply _)
  refine (isTypeOf_iff _ _).2 ⟨e, fun c => (genus_ofDiffeo f hf c).symm, fun j => ?_, fun k => ?_⟩
  · exact (he _).trans (circleIndex_circleIncl j _)
  · have hx := compOut_ofDiffeo f hf (f.symm (circleIncl n k circlePoint))
    rw [f.apply_symm_apply] at hx
    refine (congrArg e hx).trans ((he _).trans (σ.eq_symm_apply.2 ?_))
    rw [← h, f.apply_symm_apply, circleIndex_circleIncl]

end

end KTheory.SurfaceTypeSanity

end
