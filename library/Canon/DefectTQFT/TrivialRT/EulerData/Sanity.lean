import Canon.DefectTQFT.TrivialRT.EulerData
import Canon.DefectTQFT.TrivialRT.Labels.Sanity
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerDataMap

/-!
# Tests of the completed data without points

* Around a positive surface the negative point lies in the source region and the positive one in
  the target region; around a negative surface the other way round.
* The sign of a surface between different regions is seen by its sphere.
* The circle around a line crosses all its sheets with their signs, reversed around a negative
  line, and the sign of a line with one sheet is seen by its circle.
* Surfaces from a first to a second and from the second to a third region join along a line to one
  from the first to the third.
* The circle around a line knows the cyclic order of its sheets.
* For every choice of insertions the labels of the theory itself are the labels with them.
-/

noncomputable section

namespace DefectTQFT.EulerRTDataSanity

open StratifiedComplex
open FurtherTheory.TrivialRT (Insertions Multimodule defectData)
open scoped TensorProduct

variable {k : Type} [Field k]

/-- The region label `φ` in the data. -/
def region (φ : kˣ) : Σ i, (eulerRTData k).Label i :=
  ⟨3, ULift.up φ⟩

/-- The values of the chosen sphere around a surface. -/
theorem sphere_values (σ : SurfaceLabel k) :
    let P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 3 := surfaceSphere σ
    P.label {0} = some (region σ.source) ∧ P.label {1} = some (region σ.target) ∧
      P.orient {0} = -1 ∧ P.orient {1} = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [surfaceSphere, twoPointSphere, region] <;> rfl

/-- The points of the sphere around a surface. -/
theorem adjacency_surface_points (σ : SurfaceLabel k) (ε : ℤˣ)
    (S : StratifiedComplex (eulerRTData k).Label 3)
    (hS : (eulerRTData k).adjacency 2 σ ε = Class.mk S) :
    (∃ v, S.label {v} = some (region σ.source) ∧ S.orient {v} = -ε) ∧
      ∃ v, S.label {v} = some (region σ.target) ∧ S.orient {v} = ε := by
  let P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 3 := surfaceSphere σ
  obtain ⟨h0, h1, o0, o1⟩ := sphere_values σ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hP : Equivalent P S := class_mk_eq_mk_iff.1 hS
    obtain ⟨v, hv, hv'⟩ := Witness.exists_of_equivalent hP h0
    obtain ⟨w, hw, hw'⟩ := Witness.exists_of_equivalent hP h1
    exact ⟨⟨v, hv, hv'.trans o0⟩, ⟨w, hw, hw'.trans o1⟩⟩
  · have hP : Equivalent P.reverse S := class_mk_eq_mk_iff.1 hS
    obtain ⟨v, hv, hv'⟩ := Witness.exists_of_equivalent hP (v := 0) (x := region σ.source) h0
    obtain ⟨w, hw, hw'⟩ := Witness.exists_of_equivalent hP (v := 1) (x := region σ.target) h1
    refine ⟨⟨v, hv, hv'.trans ?_⟩, ⟨w, hw, hw'.trans ?_⟩⟩
    · rw [orient_reverse (Witness.index_eq_last h0).2, o0]
    · rw [orient_reverse (Witness.index_eq_last h1).2, o1]

/-- The two points and no others. -/
theorem eq_points (σ : SurfaceLabel k) {v : ℕ} {x : Σ i, trivialRTLabels k PEmpty.{2} i}
    (h : (surfaceSphere σ : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 3).label
      {v} = some x) : (v = 0 ∧ x = region σ.source) ∨ (v = 1 ∧ x = region σ.target) := by
  change (if ({v} : Finset ℕ) = {0} then _ else if ({v} : Finset ℕ) = {1} then _ else none) = _ at h
  split_ifs at h with h0 h1
  · exact Or.inl ⟨Finset.singleton_injective h0, (Option.some_inj.1 h).symm⟩
  · exact Or.inr ⟨Finset.singleton_injective h1, (Option.some_inj.1 h).symm⟩

/-- **A value.**  The signs of a surface between different regions give different spheres. -/
theorem adjacency_surface_ne (σ : SurfaceLabel k) (h : σ.source ≠ σ.target) :
    (eulerRTData k).adjacency 2 σ 1 ≠ (eulerRTData k).adjacency 2 σ (-1) := fun he => by
  let P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 3 := surfaceSphere σ
  obtain ⟨-, v, hv, hv'⟩ := adjacency_surface_points σ (-1) P he.symm
  rcases eq_points σ hv with ⟨rfl, hx⟩ | ⟨rfl, -⟩
  · exact h (ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 hx).2)).symm
  · exact absurd ((sphere_values σ).2.2.2.symm.trans hv') (by decide)

/-- **An example.**  Over the rationals a surface with the trivial algebra between the regions
`1` and `2`: its sign matters. -/
theorem exists_surface :
    ∃ σ : SurfaceLabel ℚ,
      (eulerRTData ℚ).adjacency 2 σ 1 ≠ (eulerRTData ℚ).adjacency 2 σ (-1) :=
  ⟨{ toSurfaceAlgebra := LabelsSanity.unitAlgebra ℚ, euler := 1, source := 1,
     target := Units.mk0 2 two_ne_zero },
    adjacency_surface_ne _ fun h => by simpa using congrArg Units.val h⟩

/-- The surface label `σ` in the data. -/
def surface (σ : SurfaceLabel k) : Σ i, (eulerRTData k).Label i :=
  ⟨2, σ⟩

/-- The circle around a line has a point for each sheet, with the sign of the sheet. -/
theorem lineSphere_wall (x : LineMultimodule k) (i : Fin x.size) :
    let P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 2 := x.lineSphere
    P.label {3 * (i : ℕ)} = some (surface (x.sheet i).surface) ∧
      P.orient {3 * (i : ℕ)} = (x.sheet i).sign := by
  have hi := i.isLt
  have hc := circleSize_eq i.pos
  have hv : 3 * (i : ℕ) < circleSize x.size := by omega
  refine ⟨?_, ?_⟩
  · refine (circleLabel_singleton _ _ hv).trans ?_
    simp [circleVertexLabel, surface]
    rfl
  · refine (isTop_circleSphere_wall _ _ hv ⟨by omega, by omega⟩).trans ?_
    simp

/-- **A value.**  The sphere of a line runs against the loop along which its sheets are listed, so
it has a point for each sheet with the opposite sign, and with its sign around a negative line. -/
theorem adjacency_line_points (x : LineMultimodule k) (ε : ℤˣ)
    (S : StratifiedComplex (eulerRTData k).Label 2)
    (hS : (eulerRTData k).adjacency 1 x ε = Class.mk S) (i : Fin x.size) :
    ∃ v, S.label {v} = some (surface (x.sheet i).surface) ∧
      S.orient {v} = -ε * (x.sheet i).sign := by
  let P : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 2 := x.lineSphere
  obtain ⟨hl, ho⟩ := lineSphere_wall x i
  let y : P.Space :=
    ⟨_, single_mem_points (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hl⟩))⟩
  have hy : P.labelAt y = some (surface (x.sheet i).surface) :=
    (labelAt_of_single (x := y) rfl).trans hl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨e⟩ : Equivalent P.reverse S := class_mk_eq_mk_iff.1 hS
    obtain ⟨a, b, hya, -, -, hb, hab⟩ := e.exists_top_vertex y hy rfl
    obtain rfl : a = 3 * (i : ℕ) := by
      by_contra h
      simpa [y, h] using congrFun hya a
    refine ⟨b, hb, ?_⟩
    rw [← hab, orient_reverse ⟨_, hl, rfl⟩, ho, neg_one_mul]
  · obtain ⟨e⟩ : Equivalent P S := class_mk_eq_mk_iff.1 hS
    obtain ⟨a, b, hya, -, -, hb, hab⟩ := e.exists_top_vertex y hy rfl
    obtain rfl : a = 3 * (i : ℕ) := by
      by_contra h
      simpa [y, h] using congrFun hya a
    exact ⟨b, hb, by rw [neg_neg, one_mul, ← hab, ho]⟩

/-- **An example.**  A surface from the region `φ 0` to `φ 1` and one from `φ 1` to `φ 2` join
along a line to one from `φ 0` to `φ 2`.  The sphere of the line has points for the first two with
the opposite sign of the line and one for the third with the sign of the line. -/
theorem exists_joining_line (φ : Fin 3 → EulerWeight k) :
    ∃ x : LineMultimodule k, x.size = 3 ∧
      ∀ (ε : ℤˣ) (S : StratifiedComplex (eulerRTData k).Label 2),
        (eulerRTData k).adjacency 1 x ε = Class.mk S → ∀ i : Fin 3,
          ∃ v, S.label {v} = some (surface (LabelsSanity.plainSurface (LabelsSanity.unitAlgebra k)
            (φ (![0, 1, 0] i)) (φ (![1, 2, 2] i)))) ∧ S.orient {v} = -ε * ![1, 1, -1] i := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  let L : Fin 3 → Sheet k := fun i => (LabelsSanity.plainSurface (LabelsSanity.unitAlgebra k)
    (φ (![0, 1, 0] i)) (φ (![1, 2, 2] i)), ![1, 1, -1] i)
  have h1 : ∀ i : Fin 3, (i : ℕ) = 0 → φ 0 = (L i).before := fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (if_pos rfl).symm
  have h2 : ∀ i, (L i).after = (L (finRotate 3 i)).before := fun i => by
    fin_cases i
    · exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_pos rfl).trans (if_neg hne).symm
    · exact (if_neg hne).trans (if_pos rfl).symm
  have h3 : ∀ i, (L i).uncompleted = (L 2).uncompleted → i = 2 := fun i hi => by
    have := congrArg Prod.snd hi
    fin_cases i
    · exact absurd this.symm hne
    · exact absurd this.symm hne
    · rfl
  refine ⟨LabelsSanity.rigidLine L (φ 0) h1 h2 (V := k) (fun _ => LinearMap.mul k k)
    (fun _ => LinearMap.ext one_mul) (fun i a b => ?_) (fun i j _ a b => ?_) 2 h3, rfl,
    fun ε S hS i => adjacency_line_points _ ε S hS i⟩
  · have h : LinearMap.mul k k (a * b) = LinearMap.mul k k a * LinearMap.mul k k b :=
      LinearMap.ext fun v => mul_assoc (G := k) a b v
    split_ifs
    · exact h
    · exact h.trans (LinearMap.ext fun v => mul_left_comm (G := k) a b v)
  · exact LinearMap.ext fun v => mul_left_comm (G := k) a b v

/-- **An example.**  The sign of a line with one sheet matters. -/
theorem adjacency_line_ne :
    ∃ x : LineMultimodule ℚ,
      (eulerRTData ℚ).adjacency 1 x 1 ≠ (eulerRTData ℚ).adjacency 1 x (-1) := by
  refine ⟨LabelsSanity.regularLine (LabelsSanity.unitAlgebra ℚ) 1, fun he => ?_⟩
  set x := LabelsSanity.regularLine (LabelsSanity.unitAlgebra ℚ) 1
  let P : StratifiedComplex (trivialRTLabels ℚ PEmpty.{2}) 2 := x.lineSphere
  obtain ⟨v, hv, hv'⟩ := adjacency_line_points x 1 P he ⟨0, Nat.one_pos⟩
  obtain rfl : v = 0 := by
    by_contra h0
    have hlt : v < 3 := by
      obtain ⟨j, hj, hs | hs⟩ := (isSome_circleLabel _ _ {v}).1 (Option.isSome_iff_exists.2 ⟨_, hv⟩)
      · rw [Finset.singleton_injective hs]; exact hj
      · have := congrArg Finset.card hs
        rw [Finset.card_singleton, Finset.card_pair] at this
        · omega
        · change j < 3 at hj
          change j ≠ (j + 1) % 3
          omega
    have h3 : v % 3 ≠ 0 := by omega
    have := (circleLabel_singleton _ _ (show v < circleSize x.size from hlt)).symm.trans hv
    unfold circleVertexLabel at this
    rw [dif_neg fun h => h3 h.2] at this
    exact absurd (congrArg (fun z => (z.1 : ℕ)) (Option.some.inj this)) (show (3 : ℕ) ≠ 2 by omega)
  exact absurd ((lineSphere_wall x ⟨0, Nat.one_pos⟩).2.symm.trans hv') (by decide)

/-- **A value.**  The circle around a line knows the cyclic list of its sheets: two lines with the
same circle have the same sheets in the same cyclic order. -/
theorem exists_equiv_sheet_of_adjacency_eq (x y : LineMultimodule k)
    (h : (eulerRTData k).adjacency 1 x 1 = (eulerRTData k).adjacency 1 y 1) :
    ∃ σ : Fin x.size ≃ Fin y.size, (∀ i, y.sheet (σ i) = x.sheet i) ∧
      ∀ i, σ (finRotate _ i) = finRotate _ (σ i) := by
  let A : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 2 := y.lineSphere
  have h' : (eulerRTData k).adjacency 1 y (-1) = (eulerRTData k).adjacency 1 x (-1) :=
    ((eulerRTData k).adjacency_neg 1 y).trans ((congrArg Class.reverse h.symm).trans
      ((eulerRTData k).adjacency_neg 1 x).symm)
  obtain ⟨e⟩ : Equivalent A (x.lineSphere (P := PEmpty.{2})) := class_mk_eq_mk_iff.1 h'
  obtain ⟨v, hv, hl, hall, hnext, hex⟩ := exists_circleOrder e
  obtain ⟨w, hw, hl', hall', hnext', -⟩ := exists_circleOrder (Iso.refl A)
  choose σ hσ using fun i => hall' (v i) ⟨_, (hl i).1, rfl⟩
  choose τ hτ using fun i => hall (w i) ⟨_, (hl' i).1, rfl⟩
  refine ⟨⟨σ, τ, fun i => hv (by rw [hτ, hσ]), fun i => hw (by rw [hσ, hτ])⟩, fun i => ?_,
    fun i => ?_⟩
  · have h1 := (hl i).1
    have h2 := (hl' (σ i)).1
    rw [hσ i] at h2
    refine Prod.ext ?_ ?_
    · exact eq_of_heq (Sigma.ext_iff.1 (Option.some_inj.1 (h2.symm.trans h1))).2
    · have h3 := (hl' (σ i)).2.1
      rw [hσ i] at h3
      exact h3.symm.trans (hl i).2.1
  · obtain ⟨r, q, hr, hq, hqw⟩ := hex i
    have h1 := hnext i r q hr hq hqw
    refine hw ?_
    have h2 := hnext' (σ i) r q (by rw [hσ]; exact hr) hq hqw
    exact (hσ _).trans (h1.symm.trans h2)

/-- The multimodule of a line, without the insertions. -/
def uncompletedLine (x : LineMultimodule k) : Multimodule k where
  size := x.size
  sheet i := (x.sheet i).uncompleted
  carrier := x.carrier
  act := x.act
  act_one := x.act_one
  act_mul := x.act_mul
  act_comm := x.act_comm
  rotation := x.rotate
  rotation_eq_refl := x.rotate_eq_refl
  rotation_add := x.rotate_add
  rotation_act := x.rotate_act

theorem line_injective (w : Insertions k) : Function.Injective w.line := fun _ _ h =>
  congrArg uncompletedLine h

theorem exists_line_eq (w : Insertions k) (x : LineMultimodule k) (hb : x.bulk = w.region)
    (h : ∀ i, ∃ A, (x.sheet i).surface = w.label A) : ∃ y, w.line y = x := by
  choose A hA using h
  have h' : ∀ i, (x.sheet i).surface = w.label (x.sheet i).surface.toSurfaceAlgebra := fun i => by
    rw [hA]; rfl
  refine ⟨uncompletedLine x, ?_⟩
  obtain ⟨n, L, φ, h0, hm, V, ρ, h1, hmul, hcomm, rot, hrefl, hadd, hact⟩ := x
  obtain ⟨A, ε, rfl⟩ : ∃ (A : Fin n → SurfaceAlgebra k) (ε : Fin n → ℤˣ),
      L = fun i => (w.label (A i), ε i) :=
    ⟨fun i => (L i).1.toSurfaceAlgebra, fun i => (L i).2, funext fun i => Prod.ext (h' i) rfl⟩
  obtain rfl : φ = w.region := hb
  rfl

/-- **The uncompleted data given back.**  For every choice of insertions the labels of the theory
itself, which has one region, the algebras and the multimodules over them, are exactly the
completed labels with these insertions, and they have the same spheres. -/
theorem exists_uncompleted (w : Insertions k) :
    ∃ F : ∀ i, (defectData k).Label i → (eulerRTData k).Label i,
      (∀ i, Function.Injective (F i)) ∧
      Set.range (F 3) = {ULift.up w.region} ∧
      Set.range (F 2) = {σ : SurfaceLabel k | σ.euler = w.surface σ.toSurfaceAlgebra ∧
        σ.source = w.region ∧ σ.target = w.region} ∧
      Set.range (F 1) = {x : LineMultimodule k | x.bulk = w.region ∧
        ∀ i, (x.sheet i).surface ∈ Set.range (F 2)} ∧
      ∀ (i : Fin 3) (x : (defectData k).Label i.castSucc) (ε : ℤˣ)
        (S : StratifiedComplex (defectData k).Label (i + 1)),
        (defectData k).adjacency i x ε = Class.mk S →
          (eulerRTData k).adjacency i (F _ x) ε = Class.mk (S.mapLabel F) := by
  refine ⟨w.eulerMap.label, fun i => ?_, ?_, ?_, ?_, fun i x ε S h =>
    (w.eulerMap.mk_mapLabel i x ε S h.symm).symm⟩
  · match i with
    | 0 => exact fun x => x.elim
    | 1 => exact line_injective w
    | 2 => exact fun _ _ => w.label_injective
    | 3 => exact fun _ _ _ => rfl
  · have : Nonempty ((defectData k).Label 3) := ⟨PUnit.unit⟩
    exact Set.range_const
  · refine Set.ext fun σ => ⟨?_, fun ⟨h₁, h₂, h₃⟩ => ⟨σ.toSurfaceAlgebra, ?_⟩⟩
    · rintro ⟨A, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨A, e, s, t⟩ := σ
      obtain rfl : e = w.surface A := h₁
      obtain rfl : s = w.region := h₂
      obtain rfl : t = w.region := h₃
      rfl
  · refine Set.ext fun x => ⟨?_, fun ⟨hb, h⟩ => exists_line_eq w x hb fun i => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨rfl, fun i => ⟨(y.sheet i).1, rfl⟩⟩
    · obtain ⟨A, hA⟩ := h i
      exact ⟨A, hA.symm⟩

end DefectTQFT.EulerRTDataSanity

end
