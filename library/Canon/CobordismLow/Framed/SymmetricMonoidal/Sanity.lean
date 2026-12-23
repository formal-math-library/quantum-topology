import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CobordismLow.Framed.CellUnion
import Canon.CobordismLow.Framed.Examples.Sanity
import Canon.CobordismLow.Framed.SymmetricMonoidal
import Canon.CobordismLow.Framed.TwoCell.Sanity
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings
import Canon.Lemmas.CobordismLow.CurveOrientation
import Canon.Lemmas.CobordismLow.CurveRotation
import Canon.Lemmas.CobordismLow.FrameLines
import Canon.Lemmas.CobordismLow.PlaneLine
import Canon.Lemmas.CobordismLow.VerticalComp
import Canon.Lemmas.CobordismLow.Zigzag.Cusps
import Canon.Models.CobordismLow.FramedTorus

/-!
# Tests of the symmetric monoidal framed bordism bicategory

The objects, 1-morphisms and 2-morphisms are those of the framed bordism bicategory, the tensor
product is the disjoint union and the unit has no points. The structural 1-morphisms are made of
strands joining each point to the point with the same origin: the braiding of two positive points
joins each start to the end with the other tag, so it is isomorphic to no identity. The
2-morphisms are not determined by their ends and are not all invertible. The elbow and its
reflection satisfy the two cusp identities, so the positive point has the negative one as dual.
No 1-morphism runs from the positive point to the negative one.
-/

noncomputable section

namespace CobordismLow.FramedBordSanity

open Set Topology
open CategoryTheory Bicategory FramedPoints FramedSurface
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

/-! ### The data -/

/-- The objects are the framed 0-manifolds. -/
theorem carrier_eq : framedBord.carrier = FramedPoints :=
  rfl

/-- The bicategory is that of framed bordisms glued along their ends. -/
theorem bicategory_eq : framedBord.bicategory = FramedPoints.bicategory :=
  rfl

/-- The tensor product is disjoint union, as a pseudofunctor. -/
theorem tensor_eq : framedBord.monoidal.tensor = tensorFunctor :=
  rfl

/-- The tensor product of objects is their disjoint union. -/
theorem tensorObj_eq (X Y : FramedPoints) :
    framedBord.monoidal.tensorObj X Y = X.disjUnion Y :=
  rfl

/-- The unit has no points. -/
theorem unit_eq_empty : framedBord.monoidal.tensorUnit.unit = FramedPoints.empty :=
  rfl

/-- Tensor products keep the two bases apart: positive then negative. -/
theorem tensorObj_positive_negative {u : Ambient} :
    u ∈ (show FramedPoints from framedBord.monoidal.tensorObj positive negative).carrier ↔
      u = pointTag 0 0 ∨ u = pointTag 1 0 := by
  show u ∈ (positive.disjUnion negative).carrier ↔ _
  simp [mem_carrier_disjUnion, positive, negative, FramedPoints.singleton, eq_comm]

/-- In the tensor product of the positive and the negative point the first tag carries the
positive basis and the second the negative one. -/
theorem frame_tensorObj_positive_negative :
    (show FramedPoints from framedBord.monoidal.tensorObj positive negative).frame (pointTag 0 0) =
        ![(1, 0), (0, 1)] ∧
      (show FramedPoints from framedBord.monoidal.tensorObj positive negative).frame
          (pointTag 1 0) = ![(1, 0), (0, -1)] := by
  show (positive.disjUnion negative).frame _ = _ ∧ (positive.disjUnion negative).frame _ = _
  simp [frame_disjUnion_pointTag_zero, frame_disjUnion_pointTag_one, positive, negative,
    FramedPoints.singleton]

/-- The left unit has no points, so a tensor product with it on the left holds the other factor's
points under the second tag. -/
theorem mem_tensorObj_unit_positive :
    pointTag 1 0 ∈ (show FramedPoints from
      framedBord.monoidal.tensorObj framedBord.monoidal.tensorUnit.unit positive).carrier := by
  show pointTag 1 0 ∈ (FramedPoints.empty.disjUnion positive).carrier
  simp [positive, FramedPoints.singleton]

/-- The identity 1-morphism is the product of the points with an interval of length zero, its
frame constant. -/
theorem id_eq_sheet (X : framedBord.carrier) :
    (show FramedBordism X X from 𝟙 X).toSurface = FramedPoints.sheet X ∧
      (show FramedBordism X X from 𝟙 X).length = 0 :=
  ⟨rfl, rfl⟩

/-- Composition of 1-morphisms glues: up to the length of the first bordism it is the first. -/
theorem comp_glues {X Y Z : framedBord.carrier} (f : X ⟶ Y) (g : Y ⟶ Z) {q : SurfaceSpace}
    (hq : q.2.1 ≤ (show FramedBordism X Y from f).length) :
    q ∈ (show FramedBordism X Z from f ≫ g).toSurface.carrier ↔
      q ∈ (show FramedBordism X Y from f).toSurface.carrier :=
  (FramedBordism.agreeOn_comp_of_le (show FramedBordism X Y from f)
    (show FramedBordism Y Z from g) q hq).1

/-- After the length of the first factor a composite is the second factor, translated. -/
theorem comp_glues_after {X Y Z : framedBord.carrier} (f : X ⟶ Y) (g : Y ⟶ Z) {q : SurfaceSpace}
    (hq : (show FramedBordism X Y from f).length < q.2.1) :
    q ∈ (show FramedBordism X Z from f ≫ g).toSurface.carrier ↔
      q ∈ ((show FramedBordism Y Z from g).toSurface.translate 0
        (show FramedBordism X Y from f).length).carrier :=
  (FramedBordism.agreeOn_comp_of_gt (show FramedBordism X Y from f)
    (show FramedBordism Y Z from g) q hq).1

/-- Composition of 2-morphisms glues in height. -/
theorem vcomp_glues {X Y : framedBord.carrier} {f g h : X ⟶ Y} {S : FramedTwoBordism f g}
    {T : FramedTwoBordism g h} {U : FramedTwoBordism f h}
    (hU : FramedTwoBordism.IsVertComp S T U) :
    (show f ⟶ g from FramedTwoCell.mk S) ≫ (show g ⟶ h from FramedTwoCell.mk T) =
      (show f ⟶ h from FramedTwoCell.mk U) :=
  FramedTwoCell.vcomp_mk hU

/-- On 1-morphisms the tensor product puts the two bordisms side by side under the tags. -/
theorem mem_tensorHom {X X' Y Y' : FramedPoints} (f : X ⟶ Y) (g : X' ⟶ Y') (p : SurfaceSpace) :
    (surfaceTag 0 p ∈ (show FramedBordism (X.disjUnion X') (Y.disjUnion Y') from
        framedBord.monoidal.tensorHom f g).toSurface.carrier ↔
      p ∈ (f : FramedBordism X Y).toSurface.carrier) ∧
    (surfaceTag 1 p ∈ (show FramedBordism (X.disjUnion X') (Y.disjUnion Y') from
        framedBord.monoidal.tensorHom f g).toSurface.carrier ↔
      p ∈ (g : FramedBordism X' Y').toSurface.carrier) :=
  ⟨FramedSurface.surfaceTag_mem_disjUnion_left _ _,
    FramedSurface.surfaceTag_mem_disjUnion_right _ _⟩

/-- On 2-morphisms the tensor product is the union of classes. -/
theorem tensor_map₂_mk {X X' Y Y' : FramedPoints} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (S : FramedTwoBordism f g) (T : FramedTwoBordism f' g') :
    framedBord.monoidal.tensor.map₂
      (CategoryTheory.Prod.mkHom (FramedTwoCell.mk S) (FramedTwoCell.mk T) :
        ((f, f') : (X, X') ⟶ (Y, Y')) ⟶ (g, g')) =
      FramedTwoCell.mk (S.disjUnion T) :=
  rfl

/-- The braiding is the companion of the exchange of the summands, framing included. -/
theorem braiding_eq_arcs (X Y : FramedPoints) :
    framedBord.sylleptic.braiding.bApp X Y = FramedBordism.arcs (Bijection.braid X Y) :=
  rfl

/-- A basis of the orientation of the standard one is joined to it both ways: up to 1-morphisms a
point only remembers the orientation of its basis. -/
theorem nonempty_hom_of_det_pos {v : Fin 2 → ℝ × ℝ} (hv : LinearIndependent ℝ v)
    (hd : 0 < (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1) :
    Nonempty ((show framedBord.carrier from positive) ⟶
        (show framedBord.carrier from FramedPoints.singleton 0 v hv)) ∧
      Nonempty ((show framedBord.carrier from FramedPoints.singleton 0 v hv) ⟶
        (show framedBord.carrier from positive)) := by
  obtain ⟨M, N, -⟩ := FramedPoints.exists_inverse_lines (B := positive)
    (X := FramedPoints.singleton 0 v hv) rfl
    (C := fun _ ↦ ![![(v 0).1, (v 0).2], ![(v 1).1, (v 1).2]])
    (fun u _ ↦ by simpa [det2] using hd)
    (fun u hu ↦ by
      obtain rfl : u = 0 := Finset.mem_singleton.1 hu
      funext i
      fin_cases i <;> simp [recombine, positive, FramedPoints.singleton, Fin.sum_univ_two])
  exact ⟨⟨M⟩, ⟨N⟩⟩

/-- A basis of the negative orientation is joined both ways to the negative point. -/
theorem nonempty_hom_of_det_neg {v : Fin 2 → ℝ × ℝ} (hv : LinearIndependent ℝ v)
    (hd : (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 < 0) :
    Nonempty ((show framedBord.carrier from negative) ⟶
        (show framedBord.carrier from FramedPoints.singleton 0 v hv)) ∧
      Nonempty ((show framedBord.carrier from FramedPoints.singleton 0 v hv) ⟶
        (show framedBord.carrier from negative)) := by
  obtain ⟨M, N, -⟩ := FramedPoints.exists_inverse_lines (B := negative)
    (X := FramedPoints.singleton 0 v hv) rfl
    (C := fun _ ↦ ![![(v 0).1, -(v 0).2], ![(v 1).1, -(v 1).2]])
    (fun u _ ↦ by simp [det2]; linarith)
    (fun u hu ↦ by
      obtain rfl : u = 0 := Finset.mem_singleton.1 hu
      funext i
      fin_cases i <;> simp [recombine, negative, FramedPoints.singleton, Fin.sum_univ_two])
  exact ⟨⟨M⟩, ⟨N⟩⟩

/-- A turning angle from a cylinder of length two to a bordism makes that bordism isomorphic to
the identity. -/
theorem iso_id_of_turningAngle {X : FramedPoints} {P : FramedBordism X X} {ψ : ℝ × Ambient → ℝ}
    (h : FramedBordism.IsTurningAngle (FramedBordism.cylinder X 2 zero_le_two) P ψ) :
    Nonempty (FramedBordism.id X ≅ P) := by
  obtain ⟨S, T, ⟨U, hU, hU'⟩, ⟨V, hV, hV'⟩, -⟩ := h.exists_inverse
  let i : FramedBordism.cylinder X 2 zero_le_two ≅ P :=
    ⟨FramedTwoCell.mk S, FramedTwoCell.mk T,
      (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU'),
      (FramedTwoCell.vcomp_mk hV).trans (FramedTwoCell.mk_eq_mk_iff.2 hV')⟩
  let i₀ : FramedBordism.id X ≅ FramedBordism.cylinder X 2 zero_le_two :=
    FramedTwoCell.shapeIso _ _ rfl
  exact ⟨i₀ ≪≫ i⟩

/-- A point is equivalent to the standard point of its orientation, the negative one included: a
basis matters only up to homotopy of bases. -/
theorem equivalent_of_orientation {v : Fin 2 → ℝ × ℝ} (hv : LinearIndependent ℝ v) :
    (0 < (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 →
      Bicategory.Equivalent framedBord.carrier positive (FramedPoints.singleton 0 v hv)) ∧
    ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 < 0 →
      Bicategory.Equivalent framedBord.carrier negative (FramedPoints.singleton 0 v hv)) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨M, N, ⟨_, hM⟩, _, hN⟩ := FramedPoints.exists_inverse_lines (B := positive)
      (X := FramedPoints.singleton 0 v hv) rfl
      (C := fun _ ↦ ![![(v 0).1, (v 0).2], ![(v 1).1, (v 1).2]])
      (fun u _ ↦ by simpa [det2] using hd)
      (fun u hu ↦ by
        obtain rfl : u = 0 := Finset.mem_singleton.1 hu
        funext i
        fin_cases i <;> simp [recombine, positive, FramedPoints.singleton, Fin.sum_univ_two])
    obtain ⟨i⟩ := iso_id_of_turningAngle hM
    obtain ⟨j⟩ := iso_id_of_turningAngle hN
    exact ⟨M, N, ⟨i⟩, ⟨j.symm⟩⟩
  · obtain ⟨M, N, ⟨_, hM⟩, _, hN⟩ := FramedPoints.exists_inverse_lines (B := negative)
      (X := FramedPoints.singleton 0 v hv) rfl
      (C := fun _ ↦ ![![(v 0).1, -(v 0).2], ![(v 1).1, -(v 1).2]])
      (fun u _ ↦ by simp [det2]; linarith)
      (fun u hu ↦ by
        obtain rfl : u = 0 := Finset.mem_singleton.1 hu
        funext i
        fin_cases i <;> simp [recombine, negative, FramedPoints.singleton, Fin.sum_univ_two])
    obtain ⟨i⟩ := iso_id_of_turningAngle hM
    obtain ⟨j⟩ := iso_id_of_turningAngle hN
    exact ⟨M, N, ⟨i⟩, ⟨j.symm⟩⟩

/-- No 1-morphism runs from the positive point to the negative one: a compact curve would need an
arc joining them, and an arc joins two starts only with opposite signs, a start to an end only
with equal signs. -/
theorem isEmpty_hom_positive_negative :
    IsEmpty ((show framedBord.carrier from positive) ⟶ (show framedBord.carrier from negative)) :=
  FramedBordism.isEmpty_positive_negative

/-- So the negative point is not the positive one up to equivalence: the dual of an object need
not be that object. -/
theorem not_equivalent_positive_negative :
    ¬ Bicategory.Equivalent framedBord.carrier positive negative := fun ⟨f, _⟩ ↦
  isEmpty_hom_positive_negative.false f

/-- The elbow is an evaluation: a 1-morphism from the tensor product of the positive and the
negative point to the unit. -/
theorem nonempty_evaluation :
    Nonempty (framedBord.monoidal.tensorObj positive negative ⟶
      framedBord.monoidal.tensorUnit.unit) :=
  ExamplesSanity.exists_evaluation

/-- The elbow run backwards is a coevaluation. -/
theorem nonempty_coevaluation :
    Nonempty (framedBord.monoidal.tensorUnit.unit ⟶
      framedBord.monoidal.tensorObj negative positive) :=
  ExamplesSanity.exists_coevaluation

/-- The elbow and its reflection express the positive and the negative point as a dual pair: both
cusp composites are isomorphic to identities. -/
theorem positive_dualizable :
    ∃ D : framedBord.monoidal.DualPair, D.left = positive ∧ D.right = negative := by
  obtain ⟨e, c, ⟨α⟩, ⟨β⟩⟩ := exists_cusp_isos
  exact ⟨⟨positive, negative, e, c, α, β⟩, rfl, rfl⟩

/-! ### Strands -/

variable {X Y : FramedPoints}

/-- The start `u` and the end `v` of a bordism are joined by a path in its section at height
zero, from time `-1` to one unit of time after its length. -/
def Strand (M : FramedBordism X Y) (u v : Ambient) : Prop :=
  JoinedIn M.toSurface.carrier ((0, (-1, u)) : SurfaceSpace) (0, (M.length + 1, v))

/-- A 1-morphism may be tested at height zero. -/
theorem mem_iff_height_zero (M : FramedBordism X Y) (s : ℝ) (z : ℝ × Ambient) :
    ((s, z) : SurfaceSpace) ∈ M.toSurface.carrier ↔
      ((0, z) : SurfaceSpace) ∈ M.toSurface.carrier := by
  conv_lhs => rw [← M.isHeightInvariant s]
  rw [mem_translate]
  simp

/-- A segment of a surface over an interval of times gives a joined pair. -/
theorem joinedIn_segment {A : Set SurfaceSpace} {p q : SurfaceSpace}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • q ∈ A) : JoinedIn A p q :=
  JoinedIn.of_segment_subset fun x hx ↦ by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have := h b hb (by linarith)
    rwa [show 1 - b = a by linarith] at this

/-- Straight motion at one position. -/
theorem combine (t h h' r r' : ℝ) (u : Ambient) :
    (1 - t) • ((h, (r, u)) : SurfaceSpace) + t • (h', (r', u)) =
      ((1 - t) * h + t * h', ((1 - t) * r + t * r', u)) := by
  simp [← add_smul]

/-- Motion among times after the end stays on one point. -/
theorem joinedIn_after (M : FramedBordism X Y) {v : Ambient} (hv : v ∈ Y.carrier) (h : ℝ)
    {a b : ℝ} (ha : M.length ≤ a) (hb : M.length ≤ b) :
    JoinedIn M.toSurface.carrier ((h, (a, v)) : SurfaceSpace) (h, (b, v)) := by
  obtain ⟨δ, hδ, -, hafter⟩ := M.exists_collar
  refine joinedIn_segment fun t ht ht' ↦ ?_
  rw [combine]
  refine (hafter _ (show M.length - δ < (1 - t) * a + t * b from ?_)).1.2 hv
  nlinarith

/-- A 2-cell with an inverse preserves strands. -/
theorem strand_of_iso {f g : X ⟶ Y} (e : f ≅ g) {u v : Ambient} (hu : u ∈ X.carrier)
    (hv : v ∈ Y.carrier) (h : Strand g u v) : Strand f u v := by
  obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep e.hom
  obtain ⟨T, hT⟩ := FramedTwoCell.exists_rep e.inv
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  have heq : U.IsEquivalent (FramedTwoBordism.id f) := by
    refine FramedTwoCell.mk_eq_mk_iff.1 ((FramedTwoCell.vcomp_mk hU).symm.trans ?_)
    rw [hS, hT]
    exact e.hom_inv_id
  obtain ⟨c, k₁, k₂, hk, hSg, -, hUS, -⟩ := hU
  obtain ⟨K, hK, φ, ψ, ⟨hmaps, -, -⟩, ⟨hsmooth, -⟩, ⟨hfix, -⟩, -⟩ := heq
  obtain ⟨B, hB⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨δ, hδ, hleft⟩ := S.exists_left
  obtain ⟨R, hright⟩ := S.exists_right
  obtain ⟨δg, hδg, -, hgafter⟩ := FramedBordism.exists_collar g
  set k := (k₁ + k₂) / 2 with hkdef
  set L := FramedBordism.length g with hL
  set time := |R| + L + FramedBordism.length f + 1 with htime
  set low := min B k - 1 with hlow
  have hL0 := FramedBordism.length_nonneg g
  have hF0 := FramedBordism.length_nonneg f
  have hkk : k < k₂ := by rw [hkdef]; linarith
  have hkk' : k₁ < k := by rw [hkdef]; linarith
  have below : S.toSurface.carrier ∩ belowHeight k₂ ⊆ U.toSurface.carrier :=
    fun q hq ↦ (hUS q hq.2).1.2 hq.1
  have side₀ : JoinedIn (S.toSurface.carrier ∩ belowHeight k₂)
      ((low, (-1, u)) : SurfaceSpace) (k, (-1, u)) := by
    refine joinedIn_segment fun t ht ht' ↦ ?_
    rw [combine]
    refine ⟨(hleft _ (show (1 - t) * -1 + t * -1 < δ from ?_)).1.2 hu,
      show (1 - t) * low + t * k < k₂ from ?_⟩
    · linarith
    · nlinarith [min_le_right B k]
  have side₁ : JoinedIn (S.toSurface.carrier ∩ belowHeight k₂)
      ((k, (time, v)) : SurfaceSpace) (low, (time, v)) := by
    refine joinedIn_segment fun t ht ht' ↦ ?_
    rw [combine]
    refine ⟨(hright _ (show R < (1 - t) * time + t * time from ?_)).1.2 hv,
      show (1 - t) * k + t * low < k₂ from ?_⟩
    · nlinarith [le_abs_self R]
    · nlinarith [min_le_right B k]
  have top : JoinedIn (S.toSurface.carrier ∩ belowHeight k₂)
      ((k, (-1, u)) : SurfaceSpace) (k, (time, v)) := by
    have h₁ : JoinedIn (FramedBordism.toSurface g).carrier
        ((k, (L + 1, v)) : SurfaceSpace) (k, (time, v)) := by
      refine joinedIn_after g hv k ?_ ?_
      · linarith
      · linarith [abs_nonneg R]
    obtain ⟨γ, hγ⟩ := h
    let γ' : Path ((k, (-1, u)) : SurfaceSpace) (k, (L + 1, v)) :=
      γ.map (f := fun q : SurfaceSpace ↦ ((k, q.2) : SurfaceSpace)) (by fun_prop)
    have h₀ : JoinedIn ((FramedBordism.toSurface g).carrier ∩ {q | q.1 = k})
        ((k, (-1, u)) : SurfaceSpace) (k, (L + 1, v)) := by
      refine ⟨γ', fun s ↦ ⟨?_, rfl⟩⟩
      refine (mem_iff_height_zero g k (γ s).2).2 ?_
      exact (mem_iff_height_zero g (γ s).1 (γ s).2).1 (hγ s)
    have h₂ : JoinedIn ((FramedBordism.toSurface g).carrier ∩ {q | q.1 = k})
        ((k, (L + 1, v)) : SurfaceSpace) (k, (time, v)) := by
      refine joinedIn_segment fun t ht ht' ↦ ?_
      rw [combine]
      refine ⟨(hgafter _ (show L - δg < (1 - t) * (L + 1) + t * time from ?_)).1.2 hv,
        show (1 - t) * k + t * k = k by ring⟩
      nlinarith [abs_nonneg R]
    refine (h₀.trans h₂).mono fun q hq ↦ ?_
    have hq' : q.1 = k := hq.2
    exact ⟨(hSg q (show k₁ < q.1 by linarith)).1.2 hq.1, show q.1 < k₂ by linarith⟩
  obtain ⟨γ, hγ⟩ := ((side₀.trans top).trans side₁).mono below
  have out : ∀ z : ℝ × Ambient, heightTime ((low, z) : SurfaceSpace) ∉ K := fun z hz ↦ by
    have := hB ⟨_, hz, rfl⟩
    have : low ≤ B - 1 := by rw [hlow]; linarith [min_le_left B k]
    simp only [heightTime] at *
    linarith
  let F : SurfaceSpace → SurfaceSpace := fun q ↦ ((0 : ℝ), (φ q).2)
  have hFc : ContinuousOn F (range γ) :=
    ((continuous_const.prodMk continuous_snd).comp_continuousOn
      (hsmooth.continuousOn.mono (range_subset_iff.2 hγ)))
  have hlow₀ : ((low, (-1, u)) : SurfaceSpace) ∈ U.toSurface.carrier := γ.source ▸ hγ 0
  have hlow₁ : ((low, (time, v)) : SurfaceSpace) ∈ U.toSurface.carrier := γ.target ▸ hγ 1
  have hf : JoinedIn (FramedBordism.toSurface f).carrier
      ((0, (-1, u)) : SurfaceSpace) (0, (time, v)) := by
    refine ⟨(γ.map' hFc).cast ?_ ?_, fun s ↦ ?_⟩
    · simp only [F, hfix _ hlow₀ (out _)]
    · simp only [F, hfix _ hlow₁ (out _)]
    · exact (mem_iff_height_zero f (φ (γ s)).1 (φ (γ s)).2).1 (hmaps (hγ s))
  refine hf.trans (joinedIn_after f hv 0 ?_ ?_)
  · linarith [abs_nonneg R]
  · linarith

/-- The arcs over a bijection join each point to its image. -/
theorem strand_arcs (e : X.Bijection Y) {u : Ambient} (hu : u ∈ X.carrier) :
    Strand (FramedBordism.arcs e) u (e.toFun u) := by
  set r := FramedBordism.Relabelling.arcs e
  have hpos : r.pos = arcsPos e.toFun := FramedBordism.Relabelling.pos_arcs e
  have hsheet : JoinedIn X.sheet.carrier ((0, (-1, u)) : SurfaceSpace) (0, (2, u)) :=
    joinedIn_segment fun t _ _ ↦ by rw [combine]; exact hu
  obtain ⟨γ, hγ⟩ := hsheet
  refine ⟨(γ.map' (r.isFramedMap.contDiffOn.continuousOn.mono (range_subset_iff.2 hγ))).cast ?_ ?_,
    fun s ↦ r.isFramedMap.mapsTo (hγ s)⟩
  · simp [overPlane, hpos, arcsPos_of_le e.toFun (p := ((-1 : ℝ), u)) (by norm_num)]
  · norm_num [overPlane, hpos, arcsPos_of_ge]

/-- No strand of the arcs over a bijection joins a point to anything but its image. -/
theorem eq_of_strand_arcs (e : X.Bijection Y) {u v : Ambient} (hu : u ∈ X.carrier)
    (hv : v ∈ Y.carrier) (h : Strand (FramedBordism.arcs e) u v) : v = e.toFun u := by
  set r := FramedBordism.Relabelling.arcs e
  have hpos : r.pos = arcsPos e.toFun := FramedBordism.Relabelling.pos_arcs e
  obtain ⟨γ, hγ⟩ := h
  let back : unitInterval → Ambient := fun s ↦ (overPlane (fun q ↦ r.posInv q.2) (γ s)).2.2
  have hc : Continuous back :=
    (continuous_snd.comp continuous_snd).comp
      (r.isFramedMap_inv.contDiffOn.continuousOn.comp_continuous γ.continuous hγ)
  have hmem : ∀ s, back s ∈ X.carrier := fun s ↦ r.isFramedMap_inv.mapsTo (hγ s)
  have hconst : back 0 = back 1 :=
    congrArg Subtype.val (PreconnectedSpace.constant (f := fun s ↦ (⟨back s, hmem s⟩ : X.carrier))
      inferInstance (hc.subtype_mk hmem) (x := 0) (y := 1))
  have h0 : back 0 = u := by
    have h := r.left_inv (x := ((0, (-1, u)) : SurfaceSpace)) hu
    simp only [overPlane, hpos] at h
    rw [arcsPos_of_le _ (by norm_num : (((-1 : ℝ), u) : ℝ × Ambient).1 ≤ 1 / 8)] at h
    simp only [back, γ.source, overPlane]
    exact congrArg (·.2.2) h
  have h1 : back 1 = e.symm.toFun v := by
    have h := r.left_inv (x := ((0, (2, e.symm.toFun v)) : SurfaceSpace)) (e.symm.mapsTo_toFun hv)
    simp only [overPlane, hpos] at h
    rw [arcsPos_of_ge _ (by norm_num : (7 / 8 : ℝ) ≤ (((2 : ℝ), e.symm.toFun v) : ℝ × Ambient).1),
      e.toFun_symm_toFun hv] at h
    simp only [back, γ.target, overPlane, FramedBordism.length_arcs]
    norm_num
    exact congrArg (·.2.2) h
  rw [h0, h1] at hconst
  rw [hconst, e.toFun_symm_toFun hv]

/-- The identity joins each point to itself. -/
theorem strand_id {u : Ambient} (hu : u ∈ X.carrier) : Strand (𝟙 X : X ⟶ X) u u :=
  joinedIn_segment fun t _ _ ↦ by rw [combine]; exact hu

/-! ### The structural 1-morphisms -/

/-- The braiding exchanges the tags. -/
theorem strand_braiding {u : Ambient} :
    (u ∈ X.carrier → Strand (X := X.disjUnion Y) (Y := Y.disjUnion X)
      (framedBord.sylleptic.braiding.bApp X Y) (pointTag 0 u) (pointTag 1 u)) ∧
    (u ∈ Y.carrier → Strand (X := X.disjUnion Y) (Y := Y.disjUnion X)
      (framedBord.sylleptic.braiding.bApp X Y) (pointTag 1 u) (pointTag 0 u)) := by
  constructor <;> intro hu
  · have h : pointTag 0 u ∈ (X.disjUnion Y).carrier := by simp [hu]
    have := strand_arcs (Bijection.braid X Y) h
    rwa [Bijection.toFun_braid h, braidPoint, splitPoint_left] at this
  · have h : pointTag 1 u ∈ (X.disjUnion Y).carrier := by simp [hu]
    have := strand_arcs (Bijection.braid X Y) h
    rwa [Bijection.toFun_braid h, braidPoint, splitPoint_right] at this

/-- The braiding of two positive points is isomorphic to no identity. -/
theorem braiding_not_iso_id :
    IsEmpty (framedBord.sylleptic.braiding.bApp positive positive ≅
      𝟙 (framedBord.monoidal.tensorObj positive positive)) := by
  refine ⟨fun e ↦ ?_⟩
  have h : pointTag 0 0 ∈ (positive.disjUnion positive).carrier := by
    simp [positive, FramedPoints.singleton]
  have := eq_of_strand_arcs (Bijection.braid positive positive) h h
    (strand_of_iso (X := positive.disjUnion positive) (Y := positive.disjUnion positive)
      e h h (strand_id h))
  rw [Bijection.toFun_braid h, braidPoint, splitPoint_left] at this
  exact pointTag_ne zero_ne_one _ _ this

/-- The left unitor forgets the empty first summand. -/
theorem strand_leftUnitor {u : Ambient} (hu : u ∈ X.carrier) :
    Strand (X := FramedPoints.empty.disjUnion X) (Y := X)
      (framedBord.monoidal.tensorUnit.lApp X) (pointTag 1 u) u := by
  have h : pointTag 1 u ∈ (FramedPoints.empty.disjUnion X).carrier := by simp [hu]
  have := strand_arcs (Bijection.leftUnit X) h
  rwa [Bijection.toFun_leftUnit h, unshiftCoords_pointTag] at this

/-- The right unitor forgets the empty second summand. -/
theorem strand_rightUnitor {u : Ambient} (hu : u ∈ X.carrier) :
    Strand (X := X.disjUnion FramedPoints.empty) (Y := X)
      (framedBord.monoidal.tensorUnit.rApp X) (pointTag 0 u) u := by
  have h : pointTag 0 u ∈ (X.disjUnion FramedPoints.empty).carrier := by simp [hu]
  have := strand_arcs (Bijection.rightUnit X) h
  rwa [Bijection.toFun_rightUnit h, unshiftCoords_pointTag] at this

/-- The associator rebrackets the tags. -/
theorem strand_associator {Z : FramedPoints} {u : Ambient} :
    (u ∈ X.carrier →
      Strand (X := (X.disjUnion Y).disjUnion Z) (Y := X.disjUnion (Y.disjUnion Z))
        (framedBord.monoidal.assocApp X Y Z) (pointTag 0 (pointTag 0 u)) (pointTag 0 u)) ∧
    (u ∈ Y.carrier →
      Strand (X := (X.disjUnion Y).disjUnion Z) (Y := X.disjUnion (Y.disjUnion Z))
        (framedBord.monoidal.assocApp X Y Z) (pointTag 0 (pointTag 1 u))
        (pointTag 1 (pointTag 0 u))) ∧
    (u ∈ Z.carrier →
      Strand (X := (X.disjUnion Y).disjUnion Z) (Y := X.disjUnion (Y.disjUnion Z))
        (framedBord.monoidal.assocApp X Y Z) (pointTag 1 u) (pointTag 1 (pointTag 1 u))) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have h : pointTag 0 (pointTag 0 u) ∈ ((X.disjUnion Y).disjUnion Z).carrier := by simp [hu]
    have := strand_arcs (Bijection.assoc X Y Z) h
    rwa [Bijection.toFun_assoc h, assocPoint, splitPoint_left, splitPoint_left] at this
  · have h : pointTag 0 (pointTag 1 u) ∈ ((X.disjUnion Y).disjUnion Z).carrier := by simp [hu]
    have := strand_arcs (Bijection.assoc X Y Z) h
    rwa [Bijection.toFun_assoc h, assocPoint, splitPoint_left, splitPoint_right,
      Function.comp_apply] at this
  · have h : pointTag 1 u ∈ ((X.disjUnion Y).disjUnion Z).carrier := by simp [hu]
    have := strand_arcs (Bijection.assoc X Y Z) h
    rwa [Bijection.toFun_assoc h, assocPoint, splitPoint_right, Function.comp_apply] at this

/-! ### The structural 2-morphisms -/

section Structural

variable {X' Y' : FramedPoints}

open FramedBordism (Relabelling SquareCore)

/-- The exchange relabels 1-morphisms: the naturality of the braiding at two bordisms is the cell
of the square exchanging them. -/
theorem braiding_naturality_eq (f : X ⟶ X') (g : Y ⟶ Y') :
    framedBord.sylleptic.braiding.hom.naturality ((f, g) : (X, Y) ⟶ (X', Y')) =
      coreCell (Bijection.braid X Y) (Bijection.braid X' Y')
        (SquareCore.ofMap (Relabelling.braid f g).toFun)
        (SquareCore.isOver_ofMap (Relabelling.braid f g)) :=
  rfl

/-- The naturality of the associator at three bordisms is the cell of the square rebracketing
them. -/
theorem associator_naturality_eq {Z Z' : FramedPoints} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    framedBord.monoidal.associator.hom.naturality
        (((f, g), h) : ((X, Y), Z) ⟶ ((X', Y'), Z')) =
      coreCell (Bijection.assoc X Y Z) (Bijection.assoc X' Y' Z')
        (SquareCore.ofMap (Relabelling.assoc f g h).toFun)
        (SquareCore.isOver_ofMap (Relabelling.assoc f g h)) :=
  rfl

/-- The naturality of the left unitor at a bordism is the cell of the square forgetting the empty
summand. -/
theorem leftUnitor_naturality_eq (f : X ⟶ X') :
    framedBord.monoidal.tensorUnit.leftUnitor.hom.naturality f =
      coreCell (Bijection.leftUnit X) (Bijection.leftUnit X')
        (SquareCore.ofMap (Relabelling.leftUnit f).toFun)
        (SquareCore.isOver_ofMap (Relabelling.leftUnit f)) :=
  rfl

/-- The naturality of the right unitor at a bordism is the cell of the square forgetting the empty
summand. -/
theorem rightUnitor_naturality_eq (f : X ⟶ X') :
    framedBord.monoidal.tensorUnit.rightUnitor.hom.naturality f =
      coreCell (Bijection.rightUnit X) (Bijection.rightUnit X')
        (SquareCore.ofMap (Relabelling.rightUnit f).toFun)
        (SquareCore.isOver_ofMap (Relabelling.rightUnit f)) :=
  rfl

/-- The syllepsis is the comparison of the exchange with the inverse exchange. -/
theorem syllepsis_eq_arcsComparison (X Y : FramedPoints)
    (hA : FramedBordism.IsArcsOver (Bijection.braid X Y)
      (show X.disjUnion Y ⟶ Y.disjUnion X from framedBord.sylleptic.braiding.bApp X Y))
    (hB : FramedBordism.IsArcsOver (Bijection.braid X Y)
      (show X.disjUnion Y ⟶ Y.disjUnion X from framedBord.sylleptic.braiding.bInvApp Y X)) :
    framedBord.sylleptic.syllepsis.app X Y = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The pentagonator is the comparison of arcs over the composite of two rebracketings. -/
theorem pentagonator_eq_arcsComparison (A B C D : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := ((A.disjUnion B).disjUnion C).disjUnion D)
      (Y := A.disjUnion (B.disjUnion (C.disjUnion D)))
      ((Bijection.assoc (A.disjUnion B) C D).trans (Bijection.assoc A B (C.disjUnion D)))
      (framedBord.monoidal.tensorHom (framedBord.monoidal.assocApp A B C) (𝟙 D) ≫
        framedBord.monoidal.assocApp A (framedBord.monoidal.tensorObj B C) D ≫
          framedBord.monoidal.tensorHom (𝟙 A) (framedBord.monoidal.assocApp B C D)))
    (hB : FramedBordism.IsArcsOver (X := ((A.disjUnion B).disjUnion C).disjUnion D)
      (Y := A.disjUnion (B.disjUnion (C.disjUnion D)))
      ((Bijection.assoc (A.disjUnion B) C D).trans (Bijection.assoc A B (C.disjUnion D)))
      (framedBord.monoidal.assocApp (framedBord.monoidal.tensorObj A B) C D ≫
        framedBord.monoidal.assocApp A B (framedBord.monoidal.tensorObj C D))) :
    framedBord.monoidal.pentagonator.app A B C D = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The middle 2-unitor is the comparison of arcs over the right unit bijection beside the
identity. -/
theorem middleUnitor_eq_arcsComparison (A B : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := (A.disjUnion FramedPoints.empty).disjUnion B)
      (Y := A.disjUnion B) ((Bijection.rightUnit A).disjUnion (Bijection.refl B))
      (framedBord.monoidal.assocApp A framedBord.monoidal.tensorUnit.unit B ≫
        framedBord.monoidal.tensorHom (𝟙 A) (framedBord.monoidal.tensorUnit.lApp B)))
    (hB : FramedBordism.IsArcsOver (X := (A.disjUnion FramedPoints.empty).disjUnion B)
      (Y := A.disjUnion B) ((Bijection.rightUnit A).disjUnion (Bijection.refl B))
      (framedBord.monoidal.tensorHom (framedBord.monoidal.tensorUnit.rApp A) (𝟙 B))) :
    framedBord.monoidal.twoUnitors.middleApp A B = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The first hexagonator is the comparison of arcs over the composite of rebracketings and the
exchange past two summands. -/
theorem hexagonator_eq_arcsComparison (A B C : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := (A.disjUnion B).disjUnion C)
      (Y := B.disjUnion (C.disjUnion A))
      ((Bijection.assoc A B C).trans
        ((Bijection.braid A (B.disjUnion C)).trans (Bijection.assoc B C A)))
      (framedBord.monoidal.assocApp A B C ≫
        framedBord.sylleptic.braiding.bApp A (framedBord.monoidal.tensorObj B C) ≫
          framedBord.monoidal.assocApp B C A))
    (hB : FramedBordism.IsArcsOver (X := (A.disjUnion B).disjUnion C)
      (Y := B.disjUnion (C.disjUnion A))
      ((Bijection.assoc A B C).trans
        ((Bijection.braid A (B.disjUnion C)).trans (Bijection.assoc B C A)))
      (framedBord.monoidal.tensorHom (framedBord.sylleptic.braiding.bApp A B) (𝟙 C) ≫
        framedBord.monoidal.assocApp B A C ≫
          framedBord.monoidal.tensorHom (𝟙 B) (framedBord.sylleptic.braiding.bApp A C))) :
    framedBord.sylleptic.hexagonators.hexR A B C = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The left 2-unitor is the comparison of arcs over the left unit bijection beside the
identity. -/
theorem leftTwoUnitor_eq_arcsComparison (A B : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := (FramedPoints.empty.disjUnion A).disjUnion B)
      (Y := A.disjUnion B) ((Bijection.leftUnit A).disjUnion (Bijection.refl B))
      (framedBord.monoidal.assocApp framedBord.monoidal.tensorUnit.unit A B ≫
        framedBord.monoidal.tensorUnit.lApp (framedBord.monoidal.tensorObj A B)))
    (hB : FramedBordism.IsArcsOver (X := (FramedPoints.empty.disjUnion A).disjUnion B)
      (Y := A.disjUnion B) ((Bijection.leftUnit A).disjUnion (Bijection.refl B))
      (framedBord.monoidal.tensorHom (framedBord.monoidal.tensorUnit.lApp A) (𝟙 B))) :
    framedBord.monoidal.twoUnitors.leftApp A B = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The right 2-unitor is the comparison of arcs over the right unit bijection of a disjoint
union. -/
theorem rightTwoUnitor_eq_arcsComparison (A B : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := (A.disjUnion B).disjUnion FramedPoints.empty)
      (Y := A.disjUnion B) (Bijection.rightUnit (A.disjUnion B))
      (framedBord.monoidal.assocApp A B framedBord.monoidal.tensorUnit.unit ≫
        framedBord.monoidal.tensorHom (𝟙 A) (framedBord.monoidal.tensorUnit.rApp B)))
    (hB : FramedBordism.IsArcsOver (X := (A.disjUnion B).disjUnion FramedPoints.empty)
      (Y := A.disjUnion B) (Bijection.rightUnit (A.disjUnion B))
      (framedBord.monoidal.tensorUnit.rApp (framedBord.monoidal.tensorObj A B))) :
    framedBord.monoidal.twoUnitors.rightApp A B = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The second hexagonator is the comparison of arcs over the composite of inverse rebracketings
and the exchange of two summands past one. -/
theorem hexagonSymm_eq_arcsComparison (A B C : FramedPoints)
    (hA : FramedBordism.IsArcsOver (X := A.disjUnion (B.disjUnion C))
      (Y := (C.disjUnion A).disjUnion B)
      ((Bijection.assoc A B C).symm.trans
        ((Bijection.braid (A.disjUnion B) C).trans (Bijection.assoc C A B).symm))
      (framedBord.monoidal.assocInvApp A B C ≫
        framedBord.sylleptic.braiding.bApp (framedBord.monoidal.tensorObj A B) C ≫
          framedBord.monoidal.assocInvApp C A B))
    (hB : FramedBordism.IsArcsOver (X := A.disjUnion (B.disjUnion C))
      (Y := (C.disjUnion A).disjUnion B)
      ((Bijection.assoc A B C).symm.trans
        ((Bijection.braid (A.disjUnion B) C).trans (Bijection.assoc C A B).symm))
      (framedBord.monoidal.tensorHom (𝟙 A) (framedBord.sylleptic.braiding.bApp B C) ≫
        framedBord.monoidal.assocInvApp A C B ≫
          framedBord.monoidal.tensorHom (framedBord.sylleptic.braiding.bApp A C) (𝟙 B))) :
    framedBord.sylleptic.hexagonators.hexS A B C = FramedTwoCell.arcsComparison hA hB :=
  rfl

/-- The inverse of the braiding is the exchange the other way round: the arcs over the same
bijection as the braiding of the two arguments exchanged. -/
theorem braiding_inv_eq (X Y : FramedPoints) :
    framedBord.sylleptic.braiding.bInvApp Y X = framedBord.sylleptic.braiding.bApp X Y :=
  congrArg FramedBordism.arcs (Bijection.braid_symm Y X)

/-- The inverse of the associator consists of the arcs over the inverse rebracketing. -/
theorem associator_inv_eq (X Y Z : FramedPoints) :
    framedBord.monoidal.assocInvApp X Y Z =
      FramedBordism.arcs (Bijection.assoc X Y Z).symm :=
  rfl

end Structural

/-! ### The 2-morphisms -/

/-- The 2-morphisms are not determined by their ends: some 1-endomorphism of the unit has a
2-endomorphism other than its identity. -/
theorem unit_end_not_thin :
    ∃ (f : framedBord.monoidal.tensorUnit.unit ⟶ framedBord.monoidal.tensorUnit.unit)
      (a : f ⟶ f), a ≠ 𝟙 f :=
  ⟨TwistedCylinder.circle, FramedTwoCell.mk (TwistedCylinder.fullTwist 1), fun h ↦
    TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero (FramedTwoCell.mk_eq_mk_iff.1 h)⟩

/-- The 2-morphisms are not all invertible: the torus is a 2-endomorphism of the identity of the
unit without an inverse. -/
theorem unit_end_not_isIso :
    ∃ a : 𝟙 framedBord.monoidal.tensorUnit.unit ⟶ 𝟙 framedBord.monoidal.tensorUnit.unit,
      ¬ IsIso a := by
  refine ⟨FramedTwoCell.mk FramedTorus.cell, fun h ↦ ?_⟩
  obtain ⟨b, hb, -⟩ := h.out
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep b
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp FramedTorus.cell T
  obtain ⟨K, -, φ, ψ, ⟨hφ, -, -⟩, -⟩ :=
    FramedTwoCell.mk_eq_mk_iff.1 ((FramedTwoCell.vcomp_mk hU).symm.trans hb)
  obtain ⟨c, k₁, k₂, hk, hS, -, hUS, -⟩ := hU
  have hp := FramedTorus.mem_torusSet (x := 1) (y := 0) (z := 1) (w := 0) (by norm_num)
    (by norm_num)
  set p : SurfaceSpace := (0, (1, FramedTorus.pos 1 0 1 0))
  have hlt : p ∈ belowHeight k₂ := by
    show (0 : ℝ) < k₂
    by_contra hle
    exact Finset.notMem_empty _ ((hS p (show k₁ < (0 : ℝ) by linarith)).1.1 hp)
  exact Finset.notMem_empty _ (hφ ((hUS p hlt).1.2 hp))

/-- The framed circle has the whole numbers of turns as 2-endomorphisms: different numbers give
different ones, and vertical composition adds them. -/
theorem unit_end_turns :
    ∃ (f : framedBord.monoidal.tensorUnit.unit ⟶ framedBord.monoidal.tensorUnit.unit)
      (a : ℤ → (f ⟶ f)), Function.Injective a ∧ ∀ m n, a m ≫ a n = a (m + n) :=
  ⟨TwistedCylinder.circle, TwoCellSanity.twistCell, TwoCellSanity.twistCell_injective,
    TwoCellSanity.twistCell_comp⟩

/-- The framing is part of a 2-morphism: one turn of the frame of the framed circle gives a
2-morphism other than the identity, although its surface is the cylinder. -/
theorem fullTwist_ne_id :
    (show (show framedBord.monoidal.tensorUnit.unit ⟶ framedBord.monoidal.tensorUnit.unit
          from TwistedCylinder.circle) ⟶
        (show framedBord.monoidal.tensorUnit.unit ⟶ framedBord.monoidal.tensorUnit.unit
          from TwistedCylinder.circle)
      from FramedTwoCell.mk (TwistedCylinder.fullTwist 1)) ≠ 𝟙 _ :=
  fun h ↦ TwistedCylinder.not_isEquivalent_fullTwist one_ne_zero (FramedTwoCell.mk_eq_mk_iff.1 h)

/-- The syllepsis: exchanging the positive and the negative point twice is isomorphic to doing nothing. -/
theorem braiding_comp_braiding_iso_id :
    Nonempty (framedBord.sylleptic.braiding.bApp positive negative ≫
        framedBord.sylleptic.braiding.bApp negative positive ≅
      𝟙 (framedBord.monoidal.tensorObj positive negative)) :=
  ⟨framedBord.sylleptic.syllepsis.fullTwistIso positive negative⟩

/-! ### Turned strands -/

section Turns

open Models (twist twistAngle)

/-- The strand with turns is the sheet with its frame rotated by the angle. -/
theorem twist_surface (n : ℤ) :
    (twist n).toSurface.carrier = positive.sheet.carrier ∧
      ∀ q, (twist n).toSurface.frame q =
        recombine (rotation2 (twistAngle n q.2.1)) (positive.sheet.frame q) := by
  have hmem : ∀ q, q ∈ (Models.twistSurface n).carrier ↔ q ∈ positive.sheet.carrier := fun q ↦ by
    simp [Models.mem_twistSurface, FramedPoints.sheet, positive, FramedPoints.singleton]
  refine ⟨Set.ext hmem, fun q ↦ ?_⟩
  by_cases h0 : q.2.2 = 0
  · funext i
    show (Models.twistSurface n).frame q i = _
    rw [Models.twistSurface_frame h0]
    fin_cases i <;> simp [recombine, rotation2, Models.rotatedBasis, FramedPoints.sheet, positive,
      FramedPoints.singleton, h0, Fin.sum_univ_two]
  · rw [positive.sheet.frame_eq_zero q (mt (hmem q).2 (mt Models.mem_twistSurface.1 h0)),
      recombine_zero]
    exact (Models.twistSurface n).frame_eq_zero q (mt Models.mem_twistSurface.1 h0)

/-- The angle of the turns vanishes up to the time `1/3` and is whole from `2/3` on. -/
theorem twistAngle_ends (n : ℤ) (t : ℝ) :
    (t ≤ 1 / 3 → twistAngle n t = 0) ∧ (2 / 3 ≤ t → twistAngle n t = 2 * Real.pi * n) :=
  ⟨fun h ↦ by
      simp [twistAngle, Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)],
    fun h ↦ by
      simp [twistAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]⟩

/-- Turns one way followed by as many the other way are isomorphic to the identity. -/
theorem twist_comp_twist_neg (n : ℤ) :
    Nonempty (FramedBordism.id positive ≅ (twist n).comp (twist (-n))) := by
  let ψ : ℝ × Ambient → ℝ := fun x ↦ twistAngle n x.1 + twistAngle (-n) (x.1 - 1)
  obtain ⟨hc, hf⟩ := FramedPoints.comp_lines (B := positive) (M := twist n) (N := twist (-n))
    (P := fun t _ ↦ rotation2 (twistAngle n t)) (Q := fun t _ ↦ rotation2 (twistAngle (-n) t))
    rfl (twist_surface n).1 (twist_surface (-n)).1 (twist_surface n).2 (twist_surface (-n)).2
  have hψ : ∀ q : SurfaceSpace, (if q.2.1 ≤ 1 then rotation2 (twistAngle n q.2.1)
      else rotation2 (twistAngle (-n) (q.2.1 - 1))) = rotation2 (ψ q.2) := fun q ↦ by
    split_ifs with h
    · simp [ψ, (twistAngle_ends (-n) (q.2.1 - 1)).1 (by linarith)]
    · simp only [ψ, (twistAngle_ends n q.2.1).2 (by linarith)]
      funext i j
      have hs := Real.sin_add_int_mul_two_pi (twistAngle (-n) (q.2.1 - 1)) n
      have hk := Real.cos_add_int_mul_two_pi (twistAngle (-n) (q.2.1 - 1)) n
      rw [show twistAngle (-n) (q.2.1 - 1) + n * (2 * Real.pi) =
        2 * Real.pi * n + twistAngle (-n) (q.2.1 - 1) by ring] at hs hk
      fin_cases i <;> fin_cases j <;> simp [rotation2, hs, hk]
  have hch : ∀ q ∈ positive.sheet.carrier, FramedSurface.changeMatrix positive.sheet
      ((twist n).comp (twist (-n))).toSurface q = rotation2 (ψ q.2) := fun q hq ↦
    FramedSurface.changeMatrix_eq hq (by rw [hf q, hψ q])
  have h : FramedBordism.IsTurningAngle (FramedBordism.cylinder positive 2 zero_le_two)
      ((twist n).comp (twist (-n))) ψ :=
    { carrier_eq := hc.symm
      det_pos := fun q hq ↦ by
        show 0 < det2 (FramedSurface.changeMatrix positive.sheet _ q)
        rw [hch q hq, det2_rotation2]
        exact one_pos
      continuousOn := by
        refine Continuous.continuousOn ?_
        simp only [ψ, twistAngle]
        fun_prop
      isAngle := fun q hq ↦ by
        show IsAngle (FramedSurface.changeMatrix positive.sheet _ q) _
        rw [hch q hq]
        exact ⟨1, one_pos, by simp [rotation2], by simp [rotation2]⟩
      exists_zero := ⟨1 / 3, 5 / 3, by norm_num, fun x _ hx ↦ by
        rcases hx with hx | hx
        · simp [ψ, (twistAngle_ends n x.1).1 hx.le,
            (twistAngle_ends (-n) (x.1 - 1)).1 (by linarith)]
        · simp [ψ, (twistAngle_ends n x.1).2 (by linarith),
            (twistAngle_ends (-n) (x.1 - 1)).2 (by linarith)]⟩ }
  exact iso_id_of_turningAngle h

/-- The strands whose frames turn are autoequivalences of the positive point: turns one way are
undone by as many the other way. -/
theorem isEquivalence_twist (n : ℤ) :
    Bicategory.IsEquivalence (show (show framedBord.carrier from positive) ⟶
      (show framedBord.carrier from positive) from Models.twist n) := by
  obtain ⟨i⟩ := twist_comp_twist_neg n
  obtain ⟨j⟩ := twist_comp_twist_neg (-n)
  rw [neg_neg] at j
  exact ⟨Models.twist (-n), ⟨i⟩, ⟨j.symm⟩⟩

/-- A strand with turns is isomorphic to the identity only if it has none. -/
theorem isEmpty_twist_iso_id {n : ℤ} (hn : n ≠ 0) :
    IsEmpty ((show (show framedBord.carrier from positive) ⟶
      (show framedBord.carrier from positive) from Models.twist n) ≅ 𝟙 _) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep e.inv
  obtain ⟨T, hT⟩ := FramedTwoCell.exists_rep e.hom
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  refine FramedTwoBordism.not_isEquivalent_id_of_isVertComp hn
    (M := FramedBordism.id positive) rfl hU
    (FramedTwoCell.mk_eq_mk_iff.1 ((FramedTwoCell.vcomp_mk hU).symm.trans ?_))
  rw [hS, hT]
  exact e.inv_hom_id

/-- So the frame of a 1-morphism may turn, and this is seen up to isomorphism: some autoequivalence
of the positive point is not isomorphic to the identity. -/
theorem exists_turned_strand :
    ∃ f : (show framedBord.carrier from positive) ⟶ (show framedBord.carrier from positive),
      Bicategory.IsEquivalence f ∧ IsEmpty (f ≅ 𝟙 _) :=
  ⟨Models.twist 1, isEquivalence_twist 1, isEmpty_twist_iso_id one_ne_zero⟩

end Turns

end CobordismLow.FramedBordSanity

end
