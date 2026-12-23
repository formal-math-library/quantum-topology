import Canon.DefectTQFT.TrivialRT.EulerData.Sanity
import Canon.DefectTQFT.TrivialRT.PointStates.Sanity
import Canon.DefectTQFT.TrivialRT.PointedData
import Canon.Lemmas.DefectTQFT.TrivialRT.BareCircle
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.DefectTQFT.TrivialRT.EndPoint
import Canon.Lemmas.FurtherTheory.DefectMap.Composite
import Canon.Lemmas.FurtherTheory.PointDefects.Extend
import Canon.Lemmas.FurtherTheory.TrivialRT.AddPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerDataMap

/-!
# Tests of the defect data of the trivial Reshetikhin–Turaev theory

* Around a positive surface the negative point lies in the source region and the positive one in
  the target region; around a negative surface the other way round.
* The circle around a line crosses all its sheets with their signs, reversed around a negative line.
* Every decorated sphere is the sphere of points of both signs.
* Around a positive point the lines leave and arrive as in the sphere of its state, around a
  negative one the other way round; where a line ends, this is seen by the sphere.
* The labels whose state at negative points is zero are the states on spheres, with these spheres:
  the completion by points of the data without points.
-/

noncomputable section

namespace DefectTQFT.PointedDataSanity

open StratifiedComplex
open FurtherTheory.TrivialRT (Insertions defectData)

universe u

section States

variable {k : Type u} [Field k]

theorem class_reverse_reverse {L : Fin 4 → Type (u + 1)} {c : ℕ} (K : Class L c) :
    K.reverse.reverse = K := by
  obtain ⟨S, rfl⟩ := K.exists_rep
  exact congrArg Class.mk (reverse_reverse_eq S)

/-- The point defect on the sphere `K` whose state is zero. -/
def zeroPoint (K : Class (eulerRTData k).Label 1)
    (hK : ∃ S, .mk S = K ∧ IsDefectSphere (eulerRTData k).adjacency (i := 0) S) :
    PointDefect k where
  sphere := K
  exists_isDefectSphere := hK
  state _ _ _ := 0
  value_state _ _ _ _ _ _ _ := map_zero _

/-- The label that has the state of `x` at points of sign `s`, and the state zero at the others. -/
def pointOf (s : ℤˣ) (x : PointDefect k) : SignedPointDefect k :=
  ⟨fun ε => if ε = s then x else zeroPoint x.sphere.reverse <|
      let ⟨S, hS, h⟩ := x.exists_isDefectSphere
      ⟨S.reverse, congrArg Class.reverse hS, h.reverse⟩, by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rfl
    · exact (class_reverse_reverse x.sphere).symm⟩

theorem pointOf_same (s : ℤˣ) (x : PointDefect k) : (pointOf s x).1 s = x := if_pos rfl

theorem state_pointOf_neg (s : ℤˣ) (x : PointDefect k) (S hS μ) :
    ((pointOf s x).1 (-s)).state S hS μ = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

end States

variable {k : Type} [Field k]

/-- The labels of the data without points, in the data. -/
def higherLabel (k : Type) [Field k] : ∀ i, (eulerRTData k).Label i → (trivialRTData k).Label i
  | 0, x => x.elim
  | 1, x => x
  | 2, x => x
  | 3, x => x

theorem higherLabel_eq : higherLabel k = pointedLabel :=
  funext fun i => match i with
    | 0 => funext fun x => x.elim
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

/-- The points of a relabelled sphere. -/
theorem exists_vertex {c : ℕ} {S₀ : StratifiedComplex (eulerRTData k).Label c}
    {S : StratifiedComplex (trivialRTData k).Label c}
    (h : Class.mk S = pointedClass (Class.mk S₀)) {v : ℕ} {j : Fin 4} {x : (eulerRTData k).Label j}
    (hv : S₀.label {v} = some ⟨j, x⟩) (hj : (j : ℕ) = c) :
    ∃ w, S.label {w} = some ⟨j, pointedLabel j x⟩ ∧ S.orient {w} = S₀.orient {v} := by
  obtain ⟨e⟩ : Equivalent (S₀.mapLabel pointedLabel) S := class_mk_eq_mk_iff.1 h.symm
  have hl : (S₀.mapLabel (pointedLabel (P := SignedPointDefect k))).label {v} =
      some ⟨j, pointedLabel j x⟩ :=
    (congrArg (Option.map _) hv).trans rfl
  let y : (S₀.mapLabel (pointedLabel (P := SignedPointDefect k))).Space :=
    ⟨_, single_mem_points (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hl⟩))⟩
  obtain ⟨a, b, ha, -, -, hb, hab⟩ :=
    e.exists_top_vertex y ((labelAt_of_single (x := y) rfl).trans hl) hj
  obtain rfl : a = v := by
    by_contra h
    simpa [y, h] using congrFun ha a
  exact ⟨b, hb, hab.symm⟩

/-- The spheres around surfaces and lines are those of the data without points. -/
theorem exists_sphere (i : Fin 3) (y : (eulerRTData k).Label i.castSucc) (ε : ℤˣ)
    {S : StratifiedComplex (trivialRTData k).Label (i + 1)}
    (hS : (trivialRTData k).adjacency i (pointedLabel _ y) ε = Class.mk S) :
    ∃ S₀, (eulerRTData k).adjacency i y ε = Class.mk S₀ ∧
      Class.mk S = pointedClass (Class.mk S₀) := by
  obtain ⟨S₀, hS₀, -⟩ := (eulerRTData k).exists_isDefectSphere i y ε
  exact ⟨S₀, hS₀.symm, hS.symm.trans ((pointedClass_adjacency k i y ε).symm.trans
    (congrArg pointedClass hS₀.symm))⟩

/-- **A value.**  The points of the sphere around a surface. -/
theorem adjacency_surface_points (σ : SurfaceLabel k) (ε : ℤˣ)
    (S : StratifiedComplex (trivialRTData k).Label 3)
    (hS : (trivialRTData k).adjacency 2 σ ε = Class.mk S) :
    (∃ v, S.label {v} = some ⟨3, ULift.up σ.source⟩ ∧ S.orient {v} = -ε) ∧
      ∃ v, S.label {v} = some ⟨3, ULift.up σ.target⟩ ∧ S.orient {v} = ε := by
  obtain ⟨S₀, hS₀, h⟩ := exists_sphere 2 σ ε hS
  obtain ⟨⟨v, hv, hv'⟩, w, hw, hw'⟩ := EulerRTDataSanity.adjacency_surface_points σ ε S₀ hS₀
  obtain ⟨a, ha, ha'⟩ := exists_vertex h hv rfl
  obtain ⟨b, hb, hb'⟩ := exists_vertex h hw rfl
  exact ⟨⟨a, ha, ha'.trans hv'⟩, b, hb, hb'.trans hw'⟩

/-- **A value.**  The sphere of a line has a point for each sheet with the opposite sign, and with
its sign around a negative line. -/
theorem adjacency_line_points (x : LineMultimodule k) (ε : ℤˣ)
    (S : StratifiedComplex (trivialRTData k).Label 2)
    (hS : (trivialRTData k).adjacency 1 x ε = Class.mk S) (i : Fin x.size) :
    ∃ v, S.label {v} = some ⟨2, (x.sheet i).surface⟩ ∧ S.orient {v} = -ε * (x.sheet i).sign := by
  obtain ⟨S₀, hS₀, h⟩ := exists_sphere 1 x ε hS
  obtain ⟨v, hv, hv'⟩ := EulerRTDataSanity.adjacency_line_points x ε S₀ hS₀ i
  obtain ⟨a, ha, ha'⟩ := exists_vertex h hv rfl
  exact ⟨a, ha, ha'.trans hv'⟩

/-- **A value.**  Every line at a positive point is there with its sign in the sphere of the state,
and every line at a negative point with the opposite sign. -/
theorem adjacency_point_lines (x : SignedPointDefect k) (ε : ℤˣ)
    {S₀ : StratifiedComplex (eulerRTData k).Label 1} (h₀ : Class.mk S₀ = (x.1 1).sphere) {v : ℕ}
    {l : LineMultimodule k} (hv : S₀.label {v} = some ⟨1, l⟩)
    (S : StratifiedComplex (trivialRTData k).Label 1)
    (hS : (trivialRTData k).adjacency 0 x ε = Class.mk S) :
    ∃ w, S.label {w} = some ⟨1, l⟩ ∧ S.orient {w} = ε * S₀.orient {v} := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨w, hw, hw'⟩ := exists_vertex (hS.symm.trans (congrArg pointedClass h₀.symm)) hv rfl
    exact ⟨w, hw, hw'.trans (one_mul _).symm⟩
  · have h : Class.mk S = pointedClass (Class.mk S₀.reverse) :=
      hS.symm.trans (congrArg pointedClass (x.2.trans (congrArg Class.reverse h₀.symm)))
    obtain ⟨w, hw, hw'⟩ := exists_vertex h (j := 1) hv rfl
    exact ⟨w, hw, hw'.trans ((orient_reverse ⟨_, hv, rfl⟩).trans (neg_one_mul _).symm)⟩

/-- The spheres around the points of both signs are opposite. -/
theorem adjacency_point_neg (x : SignedPointDefect k) (s : ℤˣ) :
    (trivialRTData k).adjacency 0 x (-s) = ((trivialRTData k).adjacency 0 x s).reverse := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact (trivialRTData k).adjacency_neg 0 x
  · exact (class_reverse_reverse _).symm.trans
      (congrArg Class.reverse ((trivialRTData k).adjacency_neg 0 x).symm)

/-- **All states.**  Every invariant state is that of a label at points of either sign, and its
sphere is the one around these points. -/
theorem exists_label (s : ℤˣ) (x : PointDefect k) :
    ∃ y : SignedPointDefect k, y.1 s = x ∧
      (trivialRTData k).adjacency 0 y s = pointedClass x.sphere :=
  ⟨pointOf s x, if_pos rfl, congrArg (fun y : PointDefect k => pointedClass y.sphere) (if_pos rfl)⟩

/-- **All points.**  Every decorated sphere is the sphere of points of either sign. -/
theorem exists_point_of_sphere (S : StratifiedComplex (eulerRTData k).Label 1)
    (hS : IsDefectSphere (eulerRTData k).adjacency (i := 0) S) (s : ℤˣ) :
    ∃ x : (trivialRTData k).Label 0,
      (trivialRTData k).adjacency 0 x s = Class.mk (S.mapLabel (higherLabel k)) := by
  obtain ⟨y, -, hy⟩ := exists_label s (zeroPoint (.mk S) ⟨S, rfl, hS⟩)
  exact ⟨y, by rw [higherLabel_eq]; exact hy⟩

/-- **The completion by points given back.**  The states on spheres, with these spheres, are the
points added to the data without points.  They are the labels whose state at negative points is
zero. -/
theorem exists_completion :
    ∃ (σ : PointDefect k → FurtherTheory.PointSphere (eulerRTData k))
      (h : FurtherTheory.DefectMap (FurtherTheory.withPoints σ) (trivialRTData k)),
      (∀ x : PointDefect k, .mk (σ x).1.complex = x.sphere ∧
        (h.label 0 x : SignedPointDefect k).1 1 = x) ∧
      Set.range (h.label 0) = {x : SignedPointDefect k | ∀ S hS μ, (x.1 (-1)).state S hS μ = 0} ∧
      ∀ i : Fin 3, Function.Bijective (h.label i.succ) := by
  choose S hS hd using fun x : PointDefect k => x.exists_isDefectSphere
  let σ (x : PointDefect k) : FurtherTheory.PointSphere (eulerRTData k) :=
    ⟨⟨S x, (hd x).1⟩, hd x⟩
  have hσ (x : PointDefect k) : Class.mk ((σ x).1.complex.mapLabel (addPoints k).label) =
      (trivialRTData k).adjacency 0 (pointOf 1 x) 1 := congrArg pointedClass (hS x)
  refine ⟨σ, FurtherTheory.extendPoints _ _ hσ, fun x => ⟨hS x, rfl⟩, ?_, fun i => ?_⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x _ _ _ => rfl) fun x hx =>
      ⟨x.1 1, Subtype.ext (funext fun ε => ?_)⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · obtain ⟨T, hT, hTd⟩ := (x.1 (-1)).exists_isDefectSphere
      obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming
        (⟨T, hTd.1⟩ : DefectObj (eulerRTData k))
      exact PointDefectSanity.eq_of_state_eq (S := ⟨T, hTd.1⟩) (hT.trans x.2) hT μ (hx _ _ μ).symm
  · match i with
    | 0 | 1 | 2 => exact Function.bijective_id

/-- **An example.**  In the region of weight one the numbers are states of different points. -/
theorem exists_numbers (s : ℤˣ) :
    ∃ f : k → (trivialRTData k).Label 0, Function.Injective f ∧ ∀ c,
      (trivialRTData k).adjacency 0 (f c) s =
        Class.mk ((FurtherTheory.EulerRT.plainSphere k).complex.mapLabel (higherLabel k)) := by
  rw [higherLabel_eq]
  obtain ⟨e, -⟩ := PointDefectSanity.exists_equiv_plainSphere (k := k)
  choose f hf hfs using exists_label (k := k) s
  exact ⟨fun c => f (e.symm c).1, fun c d h => e.symm.injective (Subtype.ext ((hf _).symm.trans
    ((congrArg (fun x : SignedPointDefect k => x.1 s) h).trans (hf _)))),
    fun c => (hfs _).trans (congrArg pointedClass (e.symm c).2)⟩

/-- The sphere around the end of a line without sheets. -/
def endSphere (φ : kˣ) : StratifiedComplex (eulerRTData k).Label 1 :=
  EndPoint.endSphere (D := eulerRTData k) (ULift.up φ) (LabelsSanity.spaceLine φ 1)

theorem isDefectSphere_endSphere (φ : kˣ) :
    IsDefectSphere (eulerRTData k).adjacency (i := 0) (endSphere φ) :=
  EndPoint.isDefectSphere_endSphere (D := eulerRTData k) _ _ (fun i => i.elim0) <| by
    refine Eq.trans (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) ?_)
      (class_reverse_bareCircle _ _)
    unfold LineMultimodule.lineSphere
    congr 1

/-- **An example.**  A line without sheets ends at points of the region around it, and the sign of
such a point matters. -/
theorem exists_end (φ : kˣ) (s : ℤˣ) :
    ∃ x : (trivialRTData k).Label 0,
      (trivialRTData k).adjacency 0 x s = Class.mk ((endSphere φ).mapLabel pointedLabel) ∧
      (trivialRTData k).adjacency 0 x s ≠ (trivialRTData k).adjacency 0 x (-s) := by
  obtain ⟨x, hx⟩ := exists_point_of_sphere _ (isDefectSphere_endSphere φ) s
  rw [higherLabel_eq] at hx
  refine ⟨x, hx, fun h => ?_⟩
  have hr : Class.mk ((endSphere φ).mapLabel pointedLabel) =
      pointedClass (P := SignedPointDefect k) (Class.mk (endSphere φ).reverse) :=
    hx.symm.trans (h.trans ((adjacency_point_neg x s).trans ((congrArg Class.reverse hx).trans
      (pointedClass_reverse (Class.mk (endSphere φ))).symm)))
  have hl : (endSphere φ).label {0} = some ⟨1, LabelsSanity.spaceLine φ 1⟩ :=
    EndPoint.label_zero (D := eulerRTData k) _ _
  have ho : (endSphere φ).orient {0} = 1 := EndPoint.orient_zero (D := eulerRTData k) _ _
  obtain ⟨w, hw, hw'⟩ := exists_vertex hr (v := 0) (j := 1) hl rfl
  obtain ⟨y, hy, hyl⟩ := Option.map_eq_some_iff.1 hw
  by_cases h0 : ({w} : Finset ℕ) = {0}
  · have hw' : (endSphere φ).orient {w} = -1 :=
      hw'.trans ((orient_reverse ⟨_, hl, rfl⟩).trans (congrArg _ ho))
    rw [h0, ho] at hw'
    exact absurd hw' (by decide)
  · rw [EndPoint.eq_region (D := eulerRTData k) _ _ h0 hy] at hyl
    exact absurd (congrArg (fun z => (z.1 : ℕ)) hyl) (show (3 : ℕ) ≠ 1 by decide)

/-- **Insertions on surfaces.**  The elements that can be inserted on a surface with the algebra `A`
are the invertible central ones. -/
theorem exists_insertion_iff (A : SurfaceAlgebra k) (z : A.carrier) :
    (∃ σ : (trivialRTData k).Label 2, SurfaceLabel.toSurfaceAlgebra σ = A ∧
      HEq ((SurfaceLabel.euler σ : Subalgebra.center k σ.carrier) : σ.carrier) z) ↔
      IsUnit z ∧ z ∈ Subalgebra.center k A.carrier := by
  constructor
  · rintro ⟨σ, rfl, h⟩
    obtain rfl := eq_of_heq h
    exact ⟨(σ.euler.map (Subalgebra.center k σ.carrier).val.toMonoidHom).isUnit,
      ((σ.euler : Subalgebra.center k σ.carrier)).2⟩
  · rintro ⟨⟨e, rfl⟩, h⟩
    have h' : ((e⁻¹ : A.carrierˣ) : A.carrier) ∈ Subalgebra.center k A.carrier :=
      Subalgebra.mem_center_iff.2 fun b =>
        (Commute.units_inv_right (Subalgebra.mem_center_iff.1 h b)).eq
    exact ⟨{ toSurfaceAlgebra := A
             euler := ⟨⟨e, h⟩, ⟨_, h'⟩, Subtype.ext e.mul_inv, Subtype.ext e.inv_mul⟩
             source := 1
             target := 1 }, rfl, HEq.rfl⟩

/-- **The uncompleted data given back.**  For every choice of insertions the labels of the theory
itself, which has one region, the algebras and the multimodules over them, are exactly the
completed labels with these insertions, and they have the same spheres. -/
theorem exists_uncompleted (w : Insertions k) :
    ∃ F : ∀ i, (defectData k).Label i → (trivialRTData k).Label i,
      (∀ i, Function.Injective (F i)) ∧
      Set.range (F 3) = {ULift.up w.region} ∧
      Set.range (F 2) = {σ : SurfaceLabel k | σ.euler = w.surface σ.toSurfaceAlgebra ∧
        σ.source = w.region ∧ σ.target = w.region} ∧
      Set.range (F 1) = {x : LineMultimodule k | x.bulk = w.region ∧
        ∀ i, (x.sheet i).surface ∈ Set.range (F 2)} ∧
      ∀ (i : Fin 3) (x : (defectData k).Label i.castSucc) (ε : ℤˣ)
        (S : StratifiedComplex (defectData k).Label (i + 1)),
        (defectData k).adjacency i x ε = Class.mk S →
          (trivialRTData k).adjacency i (F _ x) ε = Class.mk (S.mapLabel F) := by
  obtain ⟨F, hF, h₃, h₂, h₁, h⟩ := EulerRTDataSanity.exists_uncompleted w
  have hp : ∀ i, Function.Injective (pointedLabel (P := SignedPointDefect k) (k := k) i) :=
    fun i => match i with
    | 0 => fun x => x.elim
    | 1 => fun _ _ h => h
    | 2 => fun _ _ h => h
    | 3 => fun _ _ h => h
  refine ⟨fun i x => pointedLabel i (F i x), fun i => (hp i).comp (hF i), h₃, h₂, h₁,
    fun i x ε S hS => ?_⟩
  refine (pointedClass_adjacency k i _ ε).symm.trans ?_
  exact (congrArg pointedClass (h i x ε S hS)).trans
    (congrArg Class.mk (FurtherTheory.mapLabel_mapLabel _ _ _))

end DefectTQFT.PointedDataSanity

end
