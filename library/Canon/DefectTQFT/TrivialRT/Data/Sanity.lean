import Canon.DefectTQFT.TrivialRT.Data
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.DefectTQFT.TrivialRT.BareCircle
import Canon.Lemmas.DefectTQFT.TrivialRT.EndPoint
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the point labels of the trivial Reshetikhin–Turaev theory

* A point in a region: a sphere in that region alone, with any two scalars as its elements.
* A point at which a line ends: it leaves a positive point, with any two vectors of its space,
  here the ground field, as elements.
* A sphere with one element of its positive point is a label, the negative element being zero,
  and such labels are no more than that: this is the source's set of labels.
* A label never has an arc of surface without points, and its sphere has simplices.
* An element with different actions at the two ends of an arc is unbalanced.
* An element that tells apart two like points exchanged by a symmetry is not invariant.
* The germ of an edge under the identity is that edge alone.
-/

noncomputable section

namespace DefectTQFT.PointLabelSanity

open Finset StratifiedComplex RTDefect

variable (k : Type) [Field k]

/-- The data of regions, surfaces and lines alone. -/
def higherData : DefectData.{1} 3 where
  Label := trivialRTLabels k PEmpty.{2}
  adjacency := higherAdjacency k
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (reverse_reverse_eq _).symm
    | 2, x => rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, (isDefectSphere_lineSphere k (fun q : PEmpty.{2} => q.elim) x).reverse⟩
      · exact ⟨_, rfl, isDefectSphere_lineSphere k (fun q : PEmpty.{2} => q.elim) x⟩
    | 2, x =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_surfaceSphere k (fun q : PEmpty.{2} => q.elim) x⟩
      · exact ⟨_, rfl, (isDefectSphere_surfaceSphere k (fun q : PEmpty.{2} => q.elim) x).reverse⟩

variable {k}

/-- The label of a region with the insertion `φ`. -/
def plainRegion (φ : kˣ) : (higherData k).Label 3 :=
  ULift.up φ

/-- The sphere in one region is a decorated sphere. -/
theorem isDefectSphere_plainSphere (φ : kˣ) :
    IsDefectSphere (higherAdjacency k) (i := 0) (tetrahedronComplex (plainRegion φ)) :=
  EndPoint.isDefectSphere_tetrahedron (plainRegion φ)

theorem eq_plain_of_label {φ : kˣ} {s : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{2} i}
    (h : (tetrahedronComplex (plainRegion φ)).label s = some x) :
    x.1 = 3 := by
  rw [label_tetrahedron] at h
  split_ifs at h
  rw [← Option.some.inj h]

instance (φ : kˣ) : IsEmpty (LineCell (k := k) (tetrahedronComplex (plainRegion φ))) :=
  ⟨fun e => absurd (eq_plain_of_label e.label_eq) (show ¬ (1 : Fin 4) = 3 by decide)⟩

instance (φ : kˣ) : IsEmpty (SurfaceCell (k := k) (tetrahedronComplex (plainRegion φ))) :=
  ⟨fun e => absurd (eq_plain_of_label e.label_eq) (show ¬ (2 : Fin 4) = 3 by decide)⟩

/-- **An example.**  A point in the region `φ` with the elements `c 1` and `c (-1)`. -/
def plainPoint (φ : kˣ) (c : ℤˣ → k) : PointLabel k where
  sphere := tetrahedronComplex (plainRegion φ)
  isDefectSphere := isDefectSphere_plainSphere φ
  exists_joined_point t := isEmptyElim t
  marking p := isEmptyElim p
  element ε _ := c ε
  isBalanced _ p := isEmptyElim p
  isInvariant ε Φ π r _ _ _ x := by
    have : Unique (PointColouring (k := k) (tetrahedronComplex (plainRegion φ))) :=
      { default := fun p => isEmptyElim p, uniq := fun _ => funext fun p => isEmptyElim p }
    rw [finsum_unique, finprod_of_isEmpty, mul_one]

/-- Every scalar is the element of a point in a region. -/
theorem exists_pointLabel (φ : kˣ) (r : k) :
    ∃ x : PointLabel k, IsEmpty (LineCell x.sphere) ∧ ∀ ε y, x.element ε y = r :=
  ⟨plainPoint φ fun _ => r,
    inferInstanceAs (IsEmpty (LineCell (tetrahedronComplex (plainRegion φ)))),
    fun _ _ => rfl⟩

/-- The zero tensor is balanced and invariant. -/
theorem isBalanced_zero_and_isInvariant {S : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1}
    (μ : ∀ p : LineCell S, Marking p) (ε : ℤˣ) :
    IsBalanced μ ε (fun _ => (0 : k)) ∧ IsSphereInvariant μ ε (fun _ => (0 : k)) :=
  ⟨fun p q t t' _ _ b _ y => by simp [actAt], fun Φ π r _ _ _ x => by simp⟩

/-- **The source's labels.**  A decorated sphere without circles free of points and one element
of the positive point make a label, with zero as the element of the negative point. -/
def ofPositive (S : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1)
    (hS : IsDefectSphere (higherAdjacency k) (i := 0) S)
    (hj : ∀ t : SurfaceCell S, ∃ (p : LineCell S) (t' : SurfaceCell S),
      p.cell ⊆ t'.cell ∧ SurfaceJoined S ∅ t t')
    (μ : ∀ p : LineCell S, Marking p) (f : PointColouring S → k) (hb : IsBalanced μ 1 f)
    (hi : IsSphereInvariant μ 1 f) : PointLabel k where
  sphere := S
  isDefectSphere := hS
  exists_joined_point := hj
  marking := μ
  element ε := if ε = 1 then f else fun _ => 0
  isBalanced ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl]; exact hb
    · rw [if_neg (by decide)]; exact (isBalanced_zero_and_isInvariant μ _).1
  isInvariant ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl]; exact hi
    · rw [if_neg (by decide)]; exact (isBalanced_zero_and_isInvariant μ _).2

/-- Such a label is nothing more than its sphere, its numberings and that element. -/
theorem eq_ofPositive (x : PointLabel k) (h : ∀ y, x.element (-1) y = 0) :
    x = ofPositive x.sphere x.isDefectSphere x.exists_joined_point x.marking (x.element 1)
      (x.isBalanced 1) (x.isInvariant 1) := by
  obtain ⟨S, hS, hj, μ, e, hb, hi⟩ := x
  have he : e = fun ε => if ε = 1 then e 1 else fun _ => 0 := funext fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (if_pos rfl).symm
    · exact (funext h).trans (if_neg (by decide)).symm
  unfold ofPositive
  congr

/-- **A non-example.**  A sphere with a surface but no point is no sphere of a label. -/
theorem isEmpty_surfaceCell (x : PointLabel k) (h : IsEmpty (LineCell x.sphere)) :
    IsEmpty (SurfaceCell x.sphere) :=
  ⟨fun t => h.false (x.exists_joined_point t).choose⟩

/-- The region of the point is the one of its sphere. -/
theorem label_plainPoint (φ : kˣ) (c : ℤˣ → k) :
    (plainPoint φ c).sphere.label {0} = some (regionLabel φ) :=
  (label_tetrahedron (plainRegion φ) {0}).trans (if_pos (by decide))

/-- The sphere of a label is no empty complex: it has a simplex. -/
theorem sphere_faces_nonempty (x : PointLabel k) : x.sphere.faces.Nonempty := by
  obtain ⟨-, o, ⟨e⟩⟩ := x.isDefectSphere
  let b : Σ i, bulkLabels.{1} 3 i := ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩
  let J := joinSphere (0 + 1) b o (StratifiedComplex.empty (bulkLabels.{1} 3) 4)
  have h : ({0} : Finset ℕ) ∈ J.faces :=
    mem_faces.2 (by
      change (joinLabel 1 b (StratifiedComplex.empty (bulkLabels.{1} 3) 4) {0}).isSome
      simp only [joinLabel]
      rw [if_neg (by decide), if_pos (by decide)]
      rfl)
  let z : J.Space := ⟨Pi.single 0 1, mem_points_of_mem_faces h
    (fun q => by by_cases hq : q = 0 <;> simp [hq])
    (fun q hq => by simp [Finset.notMem_singleton.1 hq]) (by simp)⟩
  obtain ⟨w, hw⟩ := e.toHomeomorph.symm z
  have hs := mem_faces.1 hw.2.2.1
  exact ⟨_, mem_faces.2 (show (x.sphere.label _).isSome by
    simpa [StratifiedComplex.underlying] using hs)⟩

/-- The germ of an edge under the identity is that edge. -/
theorem germMapsTo_refl {P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1} {u v : ℕ}
    (huv : u ≠ v) (h : {u, v} ∈ P.faces) {t : Finset ℕ}
    (ht : (Iso.refl P).GermMapsTo u {u, v} t) : t = {u, v} := by
  obtain ⟨δ, hδ, hmap⟩ := ht
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) one_half_pos
  have hε' : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  let w : ℕ → ℝ := fun q => if q = u then 1 - ε else if q = v then ε else 0
  have hwu : w u = 1 - ε := if_pos rfl
  have hwv : w v = ε := (if_neg huv.symm).trans (if_pos rfl)
  let x : P.Space := ⟨w, mem_points_of_mem_faces h (fun q => by
      simp only [w]; split_ifs <;> linarith)
    (fun q hq => by
      simp only [mem_insert, mem_singleton, not_or] at hq
      simp [w, hq.1, hq.2])
    (by rw [sum_pair huv, hwu, hwv]; ring)⟩
  have hx : P.support x.1 = {u, v} := by
    ext q
    simp only [StratifiedComplex.support, mem_filter, mem_insert, mem_singleton]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · by_contra hc
      rw [not_or] at hc
      exact hq.2 (by simp [x, w, hc.1, hc.2])
    · refine ⟨subset_vertexFinset h (by simpa using hq), ?_⟩
      rcases hq with rfl | rfl
      · show w q ≠ 0; rw [hwu]; linarith
      · show w q ≠ 0; rw [hwv]; linarith
  exact (hmap x hx (show 1 - δ < w u by rw [hwu]; linarith)).symm.trans hx

section End

/-- A line without sheets in the region `φ`, with the ground field as its space. -/
def fieldLine (φ : kˣ) : LineMultimodule k where
  size := 0
  sheet i := i.elim0
  bulk := φ
  bulk_eq i := i.elim0
  after_eq i := i.elim0
  carrier := k
  act i := i.elim0
  act_one i := i.elim0
  act_mul i := i.elim0
  act_comm i := i.elim0
  rotate _ _ := LinearEquiv.refl k k
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ i := i.elim0

/-- The sphere around the end of this line. -/
def fieldEnd (φ : kˣ) : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1 :=
  EndPoint.endSphere (D := higherData k) (plainRegion φ) (fieldLine φ)

theorem isDefectSphere_fieldEnd (φ : kˣ) :
    IsDefectSphere (higherAdjacency k) (i := 0) (fieldEnd φ) :=
  EndPoint.isDefectSphere_endSphere (D := higherData k) (plainRegion φ) (fieldLine φ)
    (fun i => i.elim0) (by
      refine Eq.trans (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) ?_)
        (class_reverse_bareCircle _ _)
      unfold LineMultimodule.lineSphere
      congr 1)

theorem cell_fieldEnd {φ : kˣ} (p : LineCell (fieldEnd φ)) :
    p.cell = {0} ∧ p.label = fieldLine φ := by
  have h := p.label_eq
  by_cases hp : p.cell = {0}
  · refine ⟨hp, ?_⟩
    rw [hp] at h
    have h' := (EndPoint.label_zero (D := higherData k) _ _).symm.trans h
    exact (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h')).2).symm
  · exact absurd (congrArg Sigma.fst (EndPoint.eq_region (D := higherData k) _ _ hp h))
      (show ¬ (1 : Fin 4) = 3 by decide)

instance (φ : kˣ) : IsEmpty (SurfaceCell (fieldEnd φ)) :=
  ⟨fun t => by
    have h := t.label_eq
    by_cases ht : t.cell = {0}
    · rw [ht] at h
      exact absurd (congrArg Sigma.fst
          (Option.some.inj ((EndPoint.label_zero (D := higherData k) _ _).symm.trans h)))
        (show ¬ (1 : Fin 4) = 2 by decide)
    · exact absurd (congrArg Sigma.fst (EndPoint.eq_region (D := higherData k) _ _ ht h))
        (show ¬ (2 : Fin 4) = 3 by decide)⟩

instance (φ : kˣ) : Unique (LineCell (fieldEnd φ)) where
  default := LineCell.mk {0} (fieldLine φ) (EndPoint.label_zero (D := higherData k) _ _) rfl
  uniq p := LineCell.ext_cell (cell_fieldEnd p).1

/-- The numbering of no sheets. -/
def fieldMarking {φ : kˣ} (p : LineCell (fieldEnd φ)) : Marking p :=
  haveI : IsEmpty {t : SurfaceCell (fieldEnd φ) // p.cell ⊆ t.cell} := ⟨fun t => isEmptyElim t.1⟩
  haveI : IsEmpty (Fin p.label.size) := ⟨fun i => by
    exact Nat.not_lt_zero _
      (i.isLt.trans_eq (congrArg LineMultimodule.size (cell_fieldEnd p).2))⟩
  ⟨Equiv.equivOfIsEmpty _ _, fun t => isEmptyElim t, fun t => isEmptyElim t⟩

theorem rank_fieldEnd {φ : kˣ} (p : LineCell (fieldEnd φ)) : p.label.rank = 1 := by
  rw [(cell_fieldEnd p).2]
  exact Module.finrank_self k

/-- The rotations of such a line fix its vector. -/
theorem rotationEntry_fieldLine (φ : kˣ) (r : ℕ) : (fieldLine φ).rotationEntry r 0 0 = 1 := by
  have h : 0 < (fieldLine φ).rank := by
    rw [show (fieldLine φ).rank = 1 from Module.finrank_self k]
    exact Nat.one_pos
  refine (dif_pos (show (fieldLine φ).IsSymmetry r from fun s => s.elim0)).trans ?_
  show (fieldLine φ).coord 0 ((fieldLine φ).vec 0) = 1
  rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos h, dif_pos h, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-- **An example.**  A point at which this line ends, with the vectors `c 1` and `c (-1)`. -/
def endPoint (φ : kˣ) (c : ℤˣ → k) : PointLabel k where
  sphere := fieldEnd φ
  isDefectSphere := isDefectSphere_fieldEnd φ
  exists_joined_point t := isEmptyElim t
  marking := fieldMarking
  element ε _ := c ε
  isBalanced _ p q t := isEmptyElim t.1
  isInvariant ε Φ π r _ _ _ x := by
    let _ : Unique (PointColouring (fieldEnd φ)) :=
      { default := fun p => ⟨0, by rw [rank_fieldEnd]; exact Nat.one_pos⟩
        uniq := fun y => funext fun p => Fin.ext <| by
          have := (y p).isLt
          have := rank_fieldEnd p
          show (y p : ℕ) = 0
          omega }
    have h0 : ∀ (y : PointColouring (fieldEnd φ)) p, (y p : ℕ) = 0 := fun y p => by
      have := (y p).isLt
      have := rank_fieldEnd p
      omega
    rw [finsum_unique, finprod_unique]
    simp only [h0, (cell_fieldEnd _).2, rotationEntry_fieldLine, ite_self, mul_one]

/-- Its line leaves a positive point and arrives at a negative one. -/
theorem isEmitting_endPoint (φ : kˣ) (c : ℤˣ → k) (ε : ℤˣ)
    (p : LineCell (endPoint φ c).sphere) : IsEmitting ε p ↔ ε = 1 := by
  have hp : p.cell = {0} := (cell_fieldEnd (φ := φ) p).1
  rw [IsEmitting, hp]
  have ho : (fieldEnd φ).orient {0} = 1 := EndPoint.orient_zero (D := higherData k) _ _
  change ε * (fieldEnd φ).orient {0} = 1 ↔ _
  rw [ho, mul_one]

end End

section Arc

variable (k)

/-- Two copies of the ground field. -/
def pairAlgebra : SurfaceAlgebra k where
  carrier := k × k
  frobenius :=
    { counit := LinearMap.fst k k k + LinearMap.snd k k k
      copairing := (1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)
      isBimoduleCentral := fun w => by
        have e : ∀ (r : k) (z : k × k), (r • z) ⊗ₜ[k] z = z ⊗ₜ[k] (r • z) := fun r z =>
          TensorProduct.smul_tmul r z z
        have h₁ : w * (1, 0) = w.1 • ((1, 0) : k × k) := by ext <;> simp
        have h₂ : w * (0, 1) = w.2 • ((0, 1) : k × k) := by ext <;> simp
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [h₁, h₂, e, e, ← h₁, ← h₂, mul_comm w, mul_comm w]
      lid_rTensor_copairing := by simp
      rid_lTensor_copairing := by simp
      counit_mul_comm := fun x y => by simp [mul_comm] }
  mul_copairing := by simp

/-- A surface with this algebra in one region. -/
def pairSurface : SurfaceLabel k :=
  ⟨pairAlgebra k, 1, 1, 1⟩

/-- The line on which this algebra acts by a character. -/
def characterLine (ε : ℤˣ) (χ : k × k →ₐ[k] k) : LineMultimodule k where
  size := 1
  sheet _ := ⟨pairSurface k, ε⟩
  bulk := 1
  bulk_eq i _ := by simp [Sheet.before, pairSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, pairSurface]
  carrier := k
  act _ := (Algebra.lsmul k k k).toLinearMap ∘ₗ χ.toLinearMap
  act_one _ := LinearMap.ext fun r => by
    change χ (1 : k × k) * r = r
    rw [map_one, one_mul]
  act_mul _ a b := LinearMap.ext fun r => by
    have h : χ (a * b) = χ a * χ b := map_mul χ (show k × k from a) (show k × k from b)
    change χ (a * b) * r = _
    split_ifs
    · change _ = χ a * (χ b * r); rw [h, mul_assoc]
    · change _ = χ b * (χ a * r); rw [h, mul_comm (χ a), mul_assoc]
  act_comm i j h := absurd (Subsingleton.elim i j) h
  rotate _ _ := LinearEquiv.refl k k
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act r hr i a b h x := by
    obtain rfl := eq_of_heq h
    rfl

/-- The two points with their different lines, and the arc between them. -/
def arcLabel (s : Finset ℕ) : Option (Σ i, trivialRTLabels k PEmpty.{2} i) :=
  if s = {0} then some ⟨1, characterLine k (-1) (AlgHom.fst k k k)⟩
  else if s = {1} then some ⟨1, characterLine k 1 (AlgHom.snd k k k)⟩
  else if s = {0, 1} then some ⟨2, pairSurface k⟩
  else none

theorem arcLabel_cases {s : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{2} i}
    (h : arcLabel k s = some x) :
    (s = {0} ∧ x = ⟨1, characterLine k (-1) (AlgHom.fst k k k)⟩) ∨
    (s = {1} ∧ x = ⟨1, characterLine k 1 (AlgHom.snd k k k)⟩) ∨
      (s = {0, 1} ∧ x = ⟨2, pairSurface k⟩) := by
  unfold arcLabel at h
  split_ifs at h with h₀ h₁ h₂
  all_goals simp_all

/-- An arc of surface from a point of one line to a point of the other. -/
def arc : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1 where
  label := arcLabel k
  label_empty := by
    unfold arcLabel
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  finite_faces := ({0, 1} : Finset ℕ).powerset.finite_toSet.subset fun s hs => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rcases arcLabel_cases k hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  isSome_of_subset s t hs hts ht := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have h : t ⊆ {0, 1} := hts.trans (by
      rcases arcLabel_cases k hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
    have h' := mem_powerset.2 h
    revert ht
    rw [show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide] at h'
    simp only [mem_insert, mem_singleton] at h'
    rcases h' with rfl | rfl | rfl | rfl <;>
      simp [arcLabel, show ({0, 1} : Finset ℕ) ≠ {0} by decide]
  card_le s x hx := by
    rcases arcLabel_cases k hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  orient _ := 1
  orient_eq_one _ _ := rfl

/-- The arc. -/
def arcCell : SurfaceCell (arc k) :=
  SurfaceCell.mk {0, 1} (pairSurface k)
    (show arcLabel k _ = _ by rw [arcLabel, if_neg (by decide), if_neg (by decide), if_pos rfl])
    (by decide)

/-- The point at the beginning of the arc. -/
def firstPoint : LineCell (arc k) :=
  LineCell.mk {0} (characterLine k (-1) (AlgHom.fst k k k))
    (by
      delta arc
      change arcLabel k ({0} : Finset ℕ) = _
      rw [arcLabel, if_pos rfl]) rfl

/-- The point at the end of the arc. -/
def secondPoint : LineCell (arc k) :=
  LineCell.mk {1} (characterLine k 1 (AlgHom.snd k k k))
    (by
      delta arc
      change arcLabel k ({1} : Finset ℕ) = _
      rw [arcLabel, if_neg (by decide), if_pos rfl]) rfl

variable {k}

theorem eq_arcCell (t : SurfaceCell (arc k)) : t = arcCell k := by
  refine SurfaceCell.ext_cell ?_
  rcases arcLabel_cases k t.label_eq with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd (congrArg Sigma.fst h) (show ¬ (2 : Fin 4) = 1 by decide)
  · exact absurd (congrArg Sigma.fst h) (show ¬ (2 : Fin 4) = 1 by decide)
  · exact h

theorem point_cases (p : LineCell (arc k)) : p = firstPoint k ∨ p = secondPoint k := by
  rcases arcLabel_cases k p.label_eq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl (LineCell.ext_cell h)
  · exact Or.inr (LineCell.ext_cell h)
  · exact absurd (congrArg Sigma.fst h) (show ¬ (1 : Fin 4) = 2 by decide)

theorem marking_nonempty (p : LineCell (arc k)) : Nonempty (Marking p) := by
  rcases point_cases p with rfl | rfl
  all_goals
    refine ⟨⟨{ toFun := fun _ => ⟨0, Nat.one_pos⟩
               invFun := fun _ => ⟨arcCell k, by
                 first
                   | exact (show ({0} : Finset ℕ) ⊆ {0, 1} by decide)
                   | exact (show ({1} : Finset ℕ) ⊆ {0, 1} by decide)⟩
               left_inv := fun t => Subtype.ext (eq_arcCell t.1).symm
               right_inv := fun i => Subsingleton.elim (α := Fin 1) _ i },
      fun t => ?_, fun t t' _ => Fin.ext ?_⟩⟩
  · obtain ⟨t, ht⟩ := t
    obtain rfl := eq_arcCell t
    exact Prod.ext rfl (show (-1 : ℤˣ) = (-1) ^ 1 * 1 * 1 * shuffleSign {0} ({0, 1} \ {0}) by
      decide)
  · exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  · obtain ⟨t, ht⟩ := t
    obtain rfl := eq_arcCell t
    exact Prod.ext rfl (show (1 : ℤˣ) = (-1) ^ 1 * 1 * 1 * shuffleSign {1} ({0, 1} \ {1}) by
      decide)
  · exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- Some numbering of the sheet at each point. -/
def arcMarking (p : LineCell (arc k)) : Marking p :=
  (marking_nonempty p).some

theorem actAt_arc (p : LineCell (arc k)) (s : Fin p.label.size) (b : ℕ)
    (hp : p.label.rank = 1) (y : PointColouring (arc k)) :
    actAt 1 (fun _ => (1 : k)) p s b y = p.label.actEntry s b 0 0 := by
  have h0 : ∀ j : Fin p.label.rank, (j : ℕ) = 0 := fun j => by omega
  unfold actAt
  rw [Finset.sum_eq_single (y p) (fun j _ h => absurd (Fin.ext (by rw [h0, h0])) h) (by simp),
    one_mul]
  simp only [h0]
  exact ite_self _

theorem rank_characterLine (ε : ℤˣ) (χ : k × k →ₐ[k] k) : (characterLine k ε χ).rank = 1 :=
  Module.finrank_self k

theorem actEntry_characterLine (ε : ℤˣ) (χ : k × k →ₐ[k] k) (s : Fin 1) (b : ℕ) :
    (characterLine k ε χ).actEntry s b 0 0 = χ ((pairAlgebra k).vec b) := by
  let v : k := (characterLine k ε χ).vec 0
  let c : k →ₗ[k] k := (characterLine k ε χ).coord 0
  have hv : c v = 1 := by
    have h : 0 < (characterLine k ε χ).rank := by rw [rank_characterLine]; exact Nat.one_pos
    show (characterLine k ε χ).coord 0 ((characterLine k ε χ).vec 0) = 1
    rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos h, dif_pos h, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  change c (χ ((pairAlgebra k).vec b) • v) = _
  rw [map_smul, hv, smul_eq_mul, mul_one]

/-- **A non-example of balance.**  Where the two ends of an arc carry different characters the
constant element is unbalanced. -/
theorem not_isBalanced_arc :
    ¬ IsBalanced (arcMarking (k := k)) 1 (fun _ : PointColouring (arc k) => (1 : k)) := by
  intro h
  have hr₀ : (firstPoint k).label.rank = 1 := rank_characterLine _ _
  have hr₁ : (secondPoint k).label.rank = 1 := rank_characterLine _ _
  let y : PointColouring (arc k) := fun p => ⟨0, by
    rcases point_cases p with rfl | rfl
    · rw [hr₀]; exact Nat.one_pos
    · rw [hr₁]; exact Nat.one_pos⟩
  have hne : firstPoint k ≠ secondPoint k := fun e =>
    absurd (congrArg LineCell.cell e) (show ({0} : Finset ℕ) ≠ {1} by decide)
  have key : ∀ b < (pairAlgebra k).rank,
      AlgHom.fst k k k ((pairAlgebra k).vec b) = AlgHom.snd k k k ((pairAlgebra k).vec b) := by
    intro b hb
    have h' := h (firstPoint k) (secondPoint k)
      ⟨arcCell k, show ({0} : Finset ℕ) ⊆ {0, 1} by decide⟩
      ⟨arcCell k, show ({1} : Finset ℕ) ⊆ {0, 1} by decide⟩ Relation.ReflTransGen.refl
      (Or.inr hne) b hb y
    rw [actAt_arc _ _ _ hr₀, actAt_arc _ _ _ hr₁] at h'
    exact (actEntry_characterLine _ _ _ b).symm.trans (h'.trans (actEntry_characterLine _ _ _ b))
  have e : (AlgHom.fst k k k).toLinearMap = (AlgHom.snd k k k).toLinearMap :=
    (Module.finBasis k (k × k)).ext fun i => by
      have := key i i.isLt
      have hv : (pairAlgebra k).vec i = Module.finBasis k (k × k) i := dif_pos i.isLt
      rw [hv] at this
      exact this
  simpa using LinearMap.congr_fun e (1, 0)

end Arc

section Pair

/-- A line without sheets with a space of dimension two. -/
def doubleLine (k : Type) [Field k] : LineMultimodule k where
  size := 0
  sheet i := i.elim0
  bulk := 1
  bulk_eq i := i.elim0
  after_eq i := i.elim0
  carrier := Fin 2 → k
  act i := i.elim0
  act_one i := i.elim0
  act_mul i := i.elim0
  act_comm i := i.elim0
  rotate _ _ := LinearEquiv.refl k _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ i := i.elim0

variable (k : Type) [Field k]

/-- Two points alone, on lines of this kind. -/
def twinLabel (s : Finset ℕ) : Option (Σ i, trivialRTLabels k PEmpty.{2} i) :=
  if s = {0} ∨ s = {1} then some ⟨1, doubleLine k⟩ else none

theorem twinLabel_cases {s : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{2} i}
    (h : twinLabel k s = some x) : (s = {0} ∨ s = {1}) ∧ x = ⟨1, doubleLine k⟩ := by
  unfold twinLabel at h
  split_ifs at h with hs
  exact ⟨hs, (Option.some.inj h).symm⟩

/-- The two points. -/
def twins : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1 where
  label := twinLabel k
  label_empty := if_neg (by decide)
  finite_faces := ({0, 1} : Finset ℕ).powerset.finite_toSet.subset fun s hs => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rcases (twinLabel_cases k hx).1 with rfl | rfl <;> simp
  isSome_of_subset s t hs hts ht := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rcases (twinLabel_cases k hx).1 with rfl | rfl
    all_goals
      rw [show t = _ from (Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty]
      simp [twinLabel]
  card_le s x hx := by
    obtain ⟨h, rfl⟩ := twinLabel_cases k hx
    rcases h with rfl | rfl <;> simp
  orient _ := 1
  orient_eq_one _ _ := rfl

variable {k}

instance : IsEmpty (SurfaceCell (twins k)) :=
  ⟨fun t => absurd (congrArg Sigma.fst (twinLabel_cases k t.label_eq).2)
    (show ¬ (2 : Fin 4) = 1 by decide)⟩

/-- The point `i`. -/
def twin (i : Fin 2) : LineCell (twins k) :=
  LineCell.mk {(i : ℕ)} (doubleLine k)
    (show twinLabel k _ = _ by fin_cases i <;> simp [twinLabel]) rfl

theorem label_twins (p : LineCell (twins k)) : p.label = doubleLine k :=
  eq_of_heq (Sigma.mk.inj_iff.1 (twinLabel_cases k p.label_eq).2).2

/-- No sheets to number. -/
def twinMarking (p : LineCell (twins k)) : Marking p :=
  haveI : IsEmpty (Fin p.label.size) := by
    rw [label_twins p]
    exact inferInstanceAs (IsEmpty (Fin 0))
  ⟨Equiv.equivOfIsEmpty _ _, fun t => isEmptyElim t.1, fun t => isEmptyElim t.1⟩

/-- The two points in their order. -/
def twinEquiv : Fin 2 ≃ LineCell (twins k) :=
  Equiv.ofBijective twin ⟨fun i j h => by
      have e : ({(i : ℕ)} : Finset ℕ) = {(j : ℕ)} := congrArg LineCell.cell h
      exact Fin.ext (Finset.singleton_injective e),
    fun p => by
      rcases (twinLabel_cases k p.label_eq).1 with h | h
      · exact ⟨0, LineCell.ext_cell h.symm⟩
      · exact ⟨1, LineCell.ext_cell h.symm⟩⟩

/-- The exchange of `0` and `1`. -/
abbrev exchange : ℕ → ℕ := fun v => if v = 0 then 1 else if v = 1 then 0 else v

theorem exists_exchange :
    ∃ Φ : (twins k).Iso (twins k), ∀ i : Fin 2,
      Φ.MapsTo {(i : ℕ)} {((1 - i : Fin 2) : ℕ)} := by
  have hf : ∀ P : Set ℕ, Set.InjOn exchange P := fun P a _ b _ h => by
    simp only [exchange] at h
    split_ifs at h <;> omega
  have hmap : twins k = (twins k).map exchange := by
    refine eq_map (hf _) (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      change twinLabel k _ = twinLabel k s
      rcases (twinLabel_cases k hx).1 with rfl | rfl <;> simp [twinLabel, exchange]
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ht
      rcases (twinLabel_cases k hx).1 with rfl | rfl
      · exact ⟨{1}, (show (twinLabel k {1}).isSome by simp [twinLabel]), by simp [exchange]⟩
      · exact ⟨{0}, (show (twinLabel k {0}).isSome by simp [twinLabel]), by simp [exchange]⟩
    · obtain ⟨x, hx, -⟩ := hs
      rcases (twinLabel_cases k hx).1 with rfl | rfl <;>
        exact (show (1 : ℤˣ) = 1 * relabelSign exchange _ by decide)
  have cast : ∀ R, R = twins k → ∀ e : (twins k).Iso R,
      (∀ x, (e.toHomeomorph x).1 = markPoint exchange (twins k).vertexFinset x.1) →
      ∃ Φ : (twins k).Iso (twins k),
        ∀ x, (Φ.toHomeomorph x).1 = markPoint exchange (twins k).vertexFinset x.1 := by
    rintro _ rfl e he
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := exists_iso_map (twins k) (hf _) (f := exchange)
  obtain ⟨Φ, hΦ⟩ := cast _ hmap.symm e he
  refine ⟨Φ, fun i x hx => ?_⟩
  rw [hΦ]
  ext v
  have hv : ∀ v, v ∈ (twins k).vertexFinset ↔ v = 0 ∨ v = 1 := fun v => by
    refine ⟨fun h => ?_, fun h => subset_vertexFinset (s := {v}) ?_ (mem_singleton_self v)⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_vertexFinset.1 h : (twinLabel k {v}).isSome)
      simpa using (twinLabel_cases k hy).1
    · change (twinLabel k {v}).isSome
      simpa [twinLabel] using h
  have hV : (twins k).vertexFinset = {0, 1} := by ext v; simpa using hv v
  have hx' : ∀ v, v ∈ (twins k).support x.1 ↔ v = (i : ℕ) := fun v => by rw [hx]; simp
  simp only [StratifiedComplex.support, mem_filter, hv] at hx'
  rw [mem_singleton, StratifiedComplex.support, mem_filter, hv]
  rw [hV]
  have hm : ∀ w : ℕ, w = 0 ∨ w = 1 → markPoint exchange {0, 1} x.1 w = x.1 (1 - w) := by
    rintro w (rfl | rfl) <;>
      simp [markPoint, exchange, Finset.filter_insert, Finset.filter_singleton]
  have hi : ((1 - i : Fin 2) : ℕ) = 1 - (i : ℕ) := by fin_cases i <;> rfl
  have := i.isLt
  rw [hi]
  refine ⟨fun ⟨hw, hne⟩ => ?_, fun e => ?_⟩
  · rw [hm v hw] at hne
    have := (hx' (1 - v)).1 ⟨by omega, hne⟩
    omega
  · have hw : v = 0 ∨ v = 1 := by omega
    refine ⟨hw, ?_⟩
    rw [hm v hw]
    exact ((hx' (1 - v)).2 (by omega)).2

/-- One at the colouring in which the first point has the first index and the second the second,
and zero elsewhere. -/
def lopsided (y : PointColouring (twins k)) : k :=
  if ((y (twin 0) : ℕ) = 0 ∧ (y (twin 1) : ℕ) = 1) then 1 else 0

/-- **A non-example of invariance.**  Two like points that a symmetry exchanges cannot be told
apart by an invariant element. -/
theorem not_isSphereInvariant_twins :
    ¬ IsSphereInvariant (twinMarking (k := k)) 1 lopsided := by
  intro h
  obtain ⟨Φ, hΦ⟩ := exists_exchange (k := k)
  let π : LineCell (twins k) ≃ LineCell (twins k) :=
    twinEquiv.symm.trans ((Equiv.swap (0 : Fin 2) 1).trans twinEquiv)
  have hπ : ∀ i : Fin 2, π (twin i) = twin (1 - i) := fun i => by
    have : twinEquiv.symm (twin (k := k) i) = i := twinEquiv.symm_apply_apply i
    change twinEquiv (Equiv.swap (0 : Fin 2) 1 (twinEquiv.symm (twin i))) = twin (1 - i)
    rw [this]
    fin_cases i <;> rfl
  have hr : ∀ (p : LineCell (twins k)), p.label.rank = 2 := fun p => by
    rw [label_twins p]; exact Module.finrank_fin_fun k
  let x : PointColouring (twins k) := fun p => ⟨(twinEquiv.symm p : ℕ), by rw [hr p]; omega⟩
  have hx : ∀ i : Fin 2, (x (twin i) : ℕ) = i := fun i =>
    congrArg Fin.val (twinEquiv.symm_apply_apply i)
  have h0 := h Φ π (fun _ => 0) (fun p => ?_) (fun p s => by simp) (fun p t => isEmptyElim t.1) x
  swap
  · obtain ⟨i, rfl⟩ := twinEquiv.surjective p
    change Φ.MapsTo _ (π (twin i)).cell
    rw [hπ i]
    exact hΦ i
  have hlhs : lopsided x = 1 := if_pos ⟨hx 0, hx 1⟩
  refine one_ne_zero (α := k) (hlhs.symm.trans (h0.trans ?_))
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  by_cases hy : (y (twin 0) : ℕ) = 0 ∧ (y (twin 1) : ℕ) = 1
  · have hne : (x (π (twin 0)) : ℕ) ≠ (y (twin 0) : ℕ) := by
      rw [hπ, hy.1]; exact fun e => absurd ((hx 1).symm.trans e) (by decide)
    have : Fintype (LineCell (twins k)) := Fintype.ofEquiv _ twinEquiv
    rw [finprod_eq_prod_of_fintype, Finset.prod_eq_zero (Finset.mem_univ (twin 0)), mul_zero]
    have he : IsEmitting 1 (twin (k := k) 0) := one_mul _
    rw [if_pos he]
    refine (dif_pos (show (twin (k := k) 0).label.IsSymmetry 0 from fun s => by simp)).trans ?_
    have hi : (x (π (twin 0)) : ℕ) < (twin (k := k) 0).label.rank := by
      exact (x (π (twin 0))).isLt.trans_eq ((hr _).trans (hr _).symm)
    change (twin (k := k) 0).label.coord _ ((twin (k := k) 0).label.vec _) = 0
    rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos hi, dif_pos (y (twin 0)).isLt,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    exact fun e => hne (congrArg Fin.val e)
  · rw [lopsided, if_neg hy, zero_mul]

end Pair

end DefectTQFT.PointLabelSanity

end
