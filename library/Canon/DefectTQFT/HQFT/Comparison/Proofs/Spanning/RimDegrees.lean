/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Natural
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimCurves

/-!
# The degrees of the sides on the rim of an exterior system

On the rim an exterior system has the holonomies of the filling with the paths at the corners of
the rim.  So the side under a slit has degree one, the side over it the inverse degree of the arc,
and the cuts below the slits the inverses of the elements at the ends of the coupon.

## Main results

* `FurtherProofs.HQFTComparison.exists_rimEdge`: the sides of the rim as edges of the system.
* `FurtherProofs.HQFTComparison.ExteriorSystem.colourDeg_slitSide`, `colourDeg_cutSide`: the
  degrees.
-/

open Set CategoryTheory CategoryTheory.Limits TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior DefectTQFT DefectTQFT.SurgeryHQFT
open DefectTQFT.TetraSystem
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open scoped unitInterval

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

section Filling

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ} (γ : ∀ z, Path x z)

/-- The class of the path to the base point at a corner. -/
theorem pathClass_rimPath (v : RimVertex P.graph) {y : ↥P.graph.supportᶜ}
    (hy : (y : P.bare.W) = rimVertex P.graph v) :
    pathClass φ γ (rimPath P y) =
      (mapDegree φ γ P.map).deg (rimCurve P.graph v) * pathClass φ γ (rimTrack P v) := by
  obtain rfl : y = ⟨rimVertex P.graph v, rimVertex_mem P.graph v⟩ := Subtype.ext hy
  rw [rimPath_vertex, cornerPath, pathClass_trans,
    pathClass_eq_mapDegree φ γ P.map ((rimCurve P.graph v).map P.map.continuous)
      (rimCurve P.graph v) fun _ => rfl]

omit [PathConnectedSpace X] in
/-- The degree of an arc is the class of its track and the meridian. -/
theorem exists_degree_eq (hγ : γ x = Path.refl x) (a : P.graph.Arc) :
    ∃ (m : ↥P.graph.supportᶜ) (p : Path (P.graph.arcBase a) m) (l : Path m m),
      (∀ s : I, (p s : P.bare.W) = P.graph.arc a (1 / 2, 1 - s / 2, 1)) ∧
      (∀ s : I, (l s : P.bare.W) = P.graph.arc a (meridianLoop s)) ∧
      P.colouring.degree a = pathClass φ γ (P.colouring.arcTrack a) *
        ((mapDegree φ γ P.map).deg p * (mapDegree φ γ P.map).deg l *
          ((mapDegree φ γ P.map).deg p)⁻¹) * (pathClass φ γ (P.colouring.arcTrack a))⁻¹ := by
  obtain ⟨y, p₀, l₀, hp₀, hl₀, hd⟩ := P.colouring.degree_eq a
  let A : C(box, P.bare.W) := ⟨fun q => P.graph.arc a q,
    (continuousOn_of_isBoxEmbedding (P.graph.isBoxEmbedding_arc a)).domRestrict⟩
  have hpb : ∀ s : I, ((1 / 2 : ℝ), 1 - (s : ℝ) / 2, (1 : ℝ)) ∈ box := fun s =>
    ⟨by norm_num, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩
  have hlb : ∀ s : I, meridianLoop s ∈ box := fun s => by
    have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * (s : ℝ)))
    have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * (s : ℝ)))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [meridianLoop] <;> linarith
  have hmid : ∀ s : ℝ, meridianLoop s = (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2,
    Real.cos (2 * Real.pi * s)) := fun _ => rfl
  let m : ↥P.graph.supportᶜ := ⟨P.graph.arc a (1 / 2, 1 / 2, 1),
    P.graph.arc_notMem a ⟨by norm_num, by norm_num, by norm_num⟩ one_ne_zero⟩
  let p : Path (P.graph.arcBase a) m :=
    { toFun := fun s => ⟨A ⟨_, hpb s⟩, (hp₀ s).choose⟩
      continuous_toFun := (A.continuous.comp
        (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _
      source' := Subtype.ext (show P.graph.arc a _ = P.graph.arc a _ by norm_num)
      target' := Subtype.ext (show P.graph.arc a _ = P.graph.arc a _ by norm_num) }
  let l : Path m m :=
    { toFun := fun s => ⟨A ⟨_, hlb s⟩, (hl₀ s).choose⟩
      continuous_toFun := (A.continuous.comp
        (Continuous.subtype_mk (by unfold meridianLoop; fun_prop) _)).subtype_mk _
      source' := Subtype.ext (show P.graph.arc a _ = P.graph.arc a _ by norm_num [hmid])
      target' := Subtype.ext (show P.graph.arc a _ = P.graph.arc a _ by norm_num [hmid]) }
  refine ⟨m, p, l, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [← hd, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_trans, pathClass_symm, pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp₀ p fun _ => rfl,
    pathClass_eq_deg_of_liesAlong φ γ hl₀ l fun _ => rfl]

omit [PathConnectedSpace X] in
/-- The element at an end of a coupon is the class of the tracks and of a curve off the graph
through the crossing of the port. -/
theorem exists_elem_eq (hγ : γ x = Path.refl x) (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) :
    ∃ (i : ↥P.graph.supportᶜ) (l : Path (P.graph.couponBase c) i)
      (m : Path i (P.graph.arcBase (sideArc P.graph c b j))),
      (i : P.bare.W) = P.graph.arc (sideArc P.graph c b j) (1 / 2, 1 / 2 + sheetSign b / 2, 1) ∧
      (∀ t, (l t : P.bare.W) ∈ P.graph.coupon c '' upperBox) ∧
      (∀ t, (m t : P.bare.W) ∈ P.graph.arc (sideArc P.graph c b j) '' upperBox) ∧
      (bif b then P.colouring.outElem c j else P.colouring.inElem c j) =
        pathClass φ γ (P.colouring.couponTrack c) *
          ((mapDegree φ γ P.map).deg l * (mapDegree φ γ P.map).deg m) *
          (pathClass φ γ (P.colouring.arcTrack (sideArc P.graph c b j)))⁻¹ := by
  have m₁ : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hport := HQFTExterior.portPlace_mem_Ioo j (s := (1 / 2 : ℝ)) (by norm_num)
  cases b
  · obtain ⟨p₀, hp₀, he⟩ := P.colouring.inElem_eq c j
    have m₂ : (portPlace (P.graph.size c) j (1 / 2), (0 : ℝ), (1 : ℝ)) ∈ box :=
      ⟨Ioo_subset_Icc_self hport, by norm_num, by norm_num⟩
    have hbase : P.graph.coupon c (portPlace (P.graph.size c) j (1 / 2), 0, 1) =
        P.graph.arc ⟨c, j⟩ (1 / 2, 1, 1) := by
      obtain ⟨ε, hε, h⟩ := P.graph.arc_start ⟨c, j⟩
      simpa using (h (1 / 2) ⟨by norm_num, by norm_num⟩ 1 (by norm_num) 0 (by simpa using hε)).symm
    let l : Path (P.graph.couponBase c) (P.graph.arcBase ⟨c, j⟩) :=
      (boxCurve P.graph (P.graph.isBoxEmbedding_coupon c) m₁ m₂
        (couponMix_notMem P.graph c m₁ m₂ rfl one_ne_zero)).cast (Subtype.ext rfl)
        (Subtype.ext hbase.symm)
    refine ⟨P.graph.arcBase ⟨c, j⟩, l, Path.refl _, ?_, fun t => ⟨_, ⟨boxMix_mem m₁ m₂ t,
      by simp [boxMix]⟩, rfl⟩, fun t => ⟨_, ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩,
      (show P.graph.arc _ (1 / 2, 1, 1) = _ from rfl)⟩, ?_⟩
    · show P.graph.arc ⟨c, j⟩ _ = P.graph.arc ⟨c, j⟩ _
      norm_num [sheetSign]
    · show P.colouring.inElem c j = pathClass φ γ (P.colouring.couponTrack c) *
        ((mapDegree φ γ P.map).deg l *
          (mapDegree φ γ P.map).deg (Path.refl (P.graph.arcBase ⟨c, j⟩))) *
        (pathClass φ γ (P.colouring.arcTrack ⟨c, j⟩))⁻¹
      rw [← he, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm,
        PathDegree.deg_refl, mul_one, pathClass_eq_deg_of_liesAlong φ γ hp₀ l fun s =>
          congrArg (P.graph.coupon c) (by
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [boxMix] <;> ring)]
  · obtain ⟨y, p₀, q₀, hp₀, hq₀, he⟩ := P.colouring.outElem_eq c j
    set a := P.graph.perm.symm ⟨c, j⟩
    have m₂ : (portPlace (P.graph.size c) j (1 / 2), (1 : ℝ), (1 : ℝ)) ∈ box :=
      ⟨Ioo_subset_Icc_self hport, by norm_num, by norm_num⟩
    have n₁ : ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    have n₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    have hbase : P.graph.coupon c (portPlace (P.graph.size c) j (1 / 2), 1, 1) =
        P.graph.arc a (1 / 2, 0, 1) := by
      obtain ⟨ε, hε, h⟩ := P.graph.arc_end a
      have e := (h (1 / 2) ⟨by norm_num, by norm_num⟩ 1 (by norm_num) 0 (by simpa using hε)).symm
      rw [Equiv.apply_symm_apply] at e
      simpa using e
    let i : ↥P.graph.supportᶜ := ⟨P.graph.arc a (1 / 2, 0, 1),
      P.graph.arc_notMem a n₁ one_ne_zero⟩
    let l : Path (P.graph.couponBase c) i :=
      (boxCurve P.graph (P.graph.isBoxEmbedding_coupon c) m₁ m₂
        (couponMix_notMem P.graph c m₁ m₂ rfl one_ne_zero)).cast (Subtype.ext rfl)
        (Subtype.ext hbase.symm)
    let m : Path i (P.graph.arcBase a) :=
      (boxCurve P.graph (P.graph.isBoxEmbedding_arc a) n₁ n₂
        (arcMix_notMem P.graph a n₁ n₂ (Or.inl ⟨one_pos, one_pos⟩))).cast (Subtype.ext rfl)
        (Subtype.ext rfl)
    refine ⟨i, l, m, ?_, fun t => ⟨_, ⟨boxMix_mem m₁ m₂ t, by simp [boxMix]⟩, rfl⟩,
      fun t => ⟨_, ⟨boxMix_mem n₁ n₂ t, by simp [boxMix]⟩, rfl⟩, ?_⟩
    · show P.graph.arc a _ = P.graph.arc a _
      norm_num [sheetSign]
    · show P.colouring.outElem c j = _ * (_ * _) * (pathClass φ γ (P.colouring.arcTrack a))⁻¹
      rw [← he, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
        pathClass_symm, pathClass_eq_deg_of_liesAlong φ γ hp₀ l fun s =>
          congrArg (P.graph.coupon c) (by
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [boxMix] <;> ring),
        pathClass_eq_deg_of_liesAlong φ γ hq₀ m fun s =>
          congrArg (P.graph.arc a) (by
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [boxMix]; ring)]
      rfl

end Filling

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}
  (E : ExteriorSystem (graphRim hγ R dec P))

/-- **The sides of the rim as edges of the system**: a side of a triangle of the rim between
earlier and later corners is an edge, whose degree read backwards is that of its middle. -/
theorem exists_rimEdge (i : RimIndex P.graph) {a b : Fin 3} (hab : a < b) :
    ∃ (u v : E.exterior.cob.W) (e : Path u v),
      (∀ s, E.exterior.place (e s) = rimFace P.graph i (edgeCurve a b s)) ∧
      ∀ p, E.exterior.place p = rimFace P.graph i (edgeMiddle a b) →
        p ∈ E.system.edgeCentres ∧
          colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system p =
            ((holonomyDegree φ E.exterior.cob.charMap E.path).deg e)⁻¹ := by
  obtain ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P i
  obtain ⟨f, hf⟩ : ∃ f, f ∈ FieldTheoryResults.Orbifold.freeFaces E.system ∧
      ∀ q, E.exterior.place (f q) = rimFace P.graph i q := by
    have hplace : ∀ q, rimFace P.graph i q ∈ range E.exterior.place := fun q => by
      rw [E.exterior.range_eq]
      exact (rimFace_mem_frontier P.graph i q).2
    choose f hf using hplace
    exact ⟨f, E.freeFaces_eq ▸ Or.inl ⟨i', fun q => by rw [hi', hf]⟩, hf⟩
  obtain ⟨⟨t, j⟩, -, rfl⟩ := hf.1
  replace hf : ∀ q, E.exterior.place (E.system.cell t (stdSimplex.map j.succAbove q)) =
      rimFace P.graph i q := hf.2
  refine ⟨_, _, E.system.edge t (j.succAbove a) (j.succAbove b), fun s => ?_, fun p hp => ?_⟩
  · rw [edge_apply, ← map_edgeCurve]
    exact hf _
  have hlt := Fin.strictMono_succAbove j hab
  have e : p = E.system.edgeCentre t (j.succAbove a) (j.succAbove b) := by
    refine E.exterior.isClosedEmbedding.injective ?_
    rw [hp, edgeCentre, ← map_edgeMiddle]
    exact (hf _).symm
  refine ⟨(mem_edgeCentres E.system).2 ⟨t, _, _, hlt, e.symm⟩, ?_⟩
  rw [e, colourDeg_edgeCentre _ E.system E.isGlued hlt]
  exact eq_inv_of_mul_eq_one_left (by rw [← PathDegree.deg_edge_trans, PathDegree.deg_edge_self])

omit [PathConnectedSpace X] [IsAdditiveSpherical k C] in
/-- The corners of the triangles of the rim are off the graph. -/
theorem rimFace_vertex_mem (i : RimIndex P.graph) (l : Fin 3) :
    rimFace P.graph i (stdSimplex.vertex l) ∈ P.graph.supportᶜ := by
  rw [rimFace_vertex]
  exact rimVertex_mem P.graph _

/-- **On the rim the holonomies are those of the filling** with the paths at the corners. -/
theorem deg_rimCurve (γ₀ : ∀ z, Path x z) (h₀ : γ₀ x = Path.refl x) {i : RimIndex P.graph}
    {a b : Fin 3} {u v : E.exterior.cob.W} (e : Path u v)
    (he : ∀ s, E.exterior.place (e s) = rimFace P.graph i (edgeCurve a b s))
    (hoff : ∀ s, rimFace P.graph i (edgeCurve a b s) ∈ P.graph.supportᶜ) :
    ∃ q : Path (⟨_, rimFace_vertex_mem (P := P) i a⟩ : ↥P.graph.supportᶜ)
        (⟨_, rimFace_vertex_mem (P := P) i b⟩ : ↥P.graph.supportᶜ),
      (∀ s, (q s : P.bare.W) = rimFace P.graph i (edgeCurve a b s)) ∧
      (holonomyDegree φ E.exterior.cob.charMap E.path).deg e =
        ((mapDegree φ γ₀ P.map).deg
            (rimCurve P.graph (cellVertex P.graph i.1 i.2.1 i.2.2.1 i.2.2.2 a)) *
          pathClass φ γ₀ (rimTrack P (cellVertex P.graph i.1 i.2.1 i.2.2.1 i.2.2.2 a)))⁻¹ *
        (mapDegree φ γ₀ P.map).deg q *
        ((mapDegree φ γ₀ P.map).deg
            (rimCurve P.graph (cellVertex P.graph i.1 i.2.1 i.2.2.1 i.2.2.2 b)) *
          pathClass φ γ₀ (rimTrack P (cellVertex P.graph i.1 i.2.1 i.2.2.1 i.2.2.2 b))) := by
  obtain ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P i
  have hu : E.exterior.place u = rimFace P.graph i (stdSimplex.vertex a) := by
    simpa using he 0
  have hv : E.exterior.place v = rimFace P.graph i (stdSimplex.vertex b) := by
    simpa using he 1
  let q : Path (⟨_, rimFace_vertex_mem (P := P) i a⟩ : ↥P.graph.supportᶜ)
      (⟨_, rimFace_vertex_mem (P := P) i b⟩ : ↥P.graph.supportᶜ) :=
    { toFun := fun s => ⟨rimFace P.graph i (edgeCurve a b s), hoff s⟩
      continuous_toFun := Continuous.subtype_mk
        ((rimFace P.graph i).continuous.comp (edgeCurve a b).continuous) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hmem : ∀ s, e s ∈ supportFree P E.exterior.place := fun s => by
    show E.exterior.place (e s) ∈ P.graph.supportᶜ
    rw [he]
    exact hoff s
  let u' : supportFree P E.exterior.place := ⟨u, by simpa using hmem 0⟩
  let v' : supportFree P E.exterior.place := ⟨v, by simpa using hmem 1⟩
  let e' : Path u' v' := ⟨⟨fun s => ⟨e s, hmem s⟩, e.continuous.subtype_mk _⟩,
    Subtype.ext e.source, Subtype.ext e.target⟩
  refine ⟨q, fun _ => rfl, ?_⟩
  have hcomp := holonomy_comp φ ⟨Subtype.val, continuous_subtype_val⟩ E.exterior.cob.charMap
    (a := u') (b := v') rfl rfl (E.path u) (E.path v) (E.path u) (E.path v)
    ⟨rfl, Path.Homotopic.refl _⟩ ⟨rfl, Path.Homotopic.refl _⟩ e' e fun _ => rfl
  have hhom := holonomy_eq_of_homotopy (φ := φ) (g' := pulledMap P E.exterior.place)
    E.homotopy.toHomotopy (γa := E.path u) (γb := E.path v)
    (γa' := rimPath P ⟨E.exterior.place u, u'.2⟩) (γb' := rimPath P ⟨E.exterior.place v, v'.2⟩)
    (E.path_rim i' a u' (by rw [hi']; exact hu)) (E.path_rim i' b v' (by rw [hi']; exact hv)) e'
  have hq : pathClass φ γ₀ (e'.map (pulledMap P E.exterior.place).continuous) =
      (mapDegree φ γ₀ P.map).deg q :=
    pathClass_eq_mapDegree φ γ₀ P.map _ q fun s => congrArg P.map (Subtype.ext (he s))
  have ha := pathClass_rimPath γ₀ _ (y := ⟨E.exterior.place u, u'.2⟩)
    (hu.trans (rimFace_vertex P.graph i a))
  have hb := pathClass_rimPath γ₀ _ (y := ⟨E.exterior.place v, v'.2⟩)
    (hv.trans (rimFace_vertex P.graph i b))
  refine (hcomp.trans hhom).trans ((pathClass_of_loop φ γ₀ h₀ _).trans ?_)
  exact (pathClass_trans φ γ₀ _ _).trans (congrArg₂ (· * ·) ((pathClass_trans φ γ₀ _ _).trans
    (congrArg₂ (· * ·) ((pathClass_symm φ γ₀ _).trans (congrArg (·⁻¹) ha)) hq)) hb)

omit [PathConnectedSpace X] in
/-- Paths from the base point, the constant one at it. -/
theorem exists_basedPaths [PathConnectedSpace X] :
    ∃ γ₀ : ∀ z, Path x z, γ₀ x = Path.refl x := by
  classical
  exact ⟨fun z => if h : z = x then (Path.refl x).cast rfl h
    else PathConnectedSpace.somePath x z, (dif_pos rfl).trans rfl⟩

omit [PathConnectedSpace X] [IsAdditiveSpherical k C] in
/-- The halves of a slit at the start of its arc are in the boxes of its two sides. -/
theorem rimFace_slit_mem (a : P.graph.Arc) (d : Bool) (s : I) :
    rimFace P.graph ⟨a.1, false, a.2, bif d then 1 else 2⟩
        (edgeCurve (bif d then 0 else 1) (bif d then 1 else 2) s) ∈
      P.graph.arc a '' sidedBox (Ioo 0 1) (!d) := by
  have hn := norm_slitOffset d (stdSimplexHomeomorphUnitInterval.symm s)
  have ht : (tubeBox false (slitOffset d (stdSimplexHomeomorphUnitInterval.symm s))).2.1 ∈
      Ioo (0 : ℝ) 1 := by
    simp [tubeBox, hn]
    norm_num
  show rimPoint P.graph a.1 false _ ∈ _
  rw [stdFace_edgeCurve_slit (P.graph.size_pos a.1) a.2 s d,
    rimPoint_of_tube P.graph a.1 false (j := a.2)
      (by rw [add_sub_cancel_left, hn]; norm_num [stripWidth]), add_sub_cancel_left]
  exact ⟨_, slit_mem_sidedBox false d _ ht (Ioo_subset_Icc_self ht), rfl⟩

/-- **The sides of a slit have the degree of the arc and one**, from the left end to the right. -/
theorem exists_slitEdge (a : P.graph.Arc) (d : Bool) :
    ∃ (u v : E.exterior.cob.W) (e : Path u v),
      (∀ s, E.exterior.place (e s) = rimFace P.graph ⟨a.1, false, a.2, bif d then 1 else 2⟩
        (edgeCurve (bif d then 0 else 1) (bif d then 1 else 2) s)) ∧
      (holonomyDegree φ E.exterior.cob.charMap E.path).deg e =
        (bif d then P.colouring.degree a else 1) ∧
      ∀ p, E.exterior.place p = slitSide P.graph a d →
        p ∈ E.system.edgeCentres ∧
          colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system p =
            ((holonomyDegree φ E.exterior.cob.charMap E.path).deg e)⁻¹ := by
  obtain ⟨γ₀, h₀⟩ := exists_basedPaths (X := X) (x := x)
  have off : ∀ {d : Bool} (s : I), rimFace P.graph ⟨a.1, false, a.2, bif d then 1 else 2⟩
      (edgeCurve (bif d then 0 else 1) (bif d then 1 else 2) s) ∈ P.graph.supportᶜ := @fun d s => by
    obtain ⟨y, hy, e⟩ := rimFace_slit_mem (P := P) a d s
    exact e ▸ arc_sidedBox_notMem P.graph a hy
  obtain ⟨u₀, v₀, e₀, he₀, hp₀⟩ := exists_rimEdge E ⟨a.1, false, a.2, 2⟩ (a := 1) (b := 2)
    (by decide)
  obtain ⟨q₀, hq₀, hd₀⟩ := deg_rimCurve E γ₀ h₀ e₀ he₀ (off (d := false))
  have hl : (mapDegree φ γ₀ P.map).deg q₀ *
      (mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, true))) =
      (mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, false))) :=
    deg_lowerHole P.graph _ a q₀ (rimFace_vertex P.graph ⟨a.1, false, a.2, 2⟩ 1)
      (rimFace_vertex P.graph ⟨a.1, false, a.2, 2⟩ 2) fun t => by
        rw [hq₀]
        exact rimFace_slit_mem (P := P) a false t
  cases d
  · refine ⟨u₀, v₀, e₀, he₀, ?_, hp₀⟩
    rw [hd₀]
    show ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, false))) *
      pathClass φ γ₀ (P.colouring.arcTrack a).symm)⁻¹ * _ *
      ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, true))) *
        pathClass φ γ₀ (P.colouring.arcTrack a).symm) = 1
    rw [← hl]
    group
  obtain ⟨u₁, v₁, e₁, he₁, hp₁⟩ := exists_rimEdge E ⟨a.1, false, a.2, 1⟩ (a := 0) (b := 1)
    (by decide)
  obtain ⟨q₁, hq₁, hd₁⟩ := deg_rimCurve E γ₀ h₀ e₁ he₁ (off (d := true))
  refine ⟨u₁, v₁, e₁, he₁, ?_, hp₁⟩
  obtain ⟨m, p, l, hp, hlp, hdeg⟩ := exists_degree_eq γ₀ h₀ a
  have hu := deg_upperHole P.graph (mapDegree φ γ₀ P.map) a q₁ q₀
    (rimFace_vertex P.graph ⟨a.1, false, a.2, 1⟩ 0)
    (Subtype.ext ((rimFace_vertex P.graph ⟨a.1, false, a.2, 2⟩ 1).trans
      (rimFace_vertex P.graph ⟨a.1, false, a.2, 1⟩ 0).symm))
    (rimFace_vertex P.graph ⟨a.1, false, a.2, 1⟩ 1)
    (Subtype.ext ((rimFace_vertex P.graph ⟨a.1, false, a.2, 2⟩ 2).trans
      (rimFace_vertex P.graph ⟨a.1, false, a.2, 1⟩ 1).symm))
    (fun t => by rw [hq₁]; exact rimFace_slit_mem (P := P) a true t)
    (fun t => by rw [hq₀]; exact rimFace_slit_mem (P := P) a false t) p hp l hlp
  rw [hd₁, hu]
  show ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, false))) *
      pathClass φ γ₀ (P.colouring.arcTrack a).symm)⁻¹ * _ *
      ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (a, true))) *
        pathClass φ γ₀ (P.colouring.arcTrack a).symm) = P.colouring.degree a
  rw [hdeg, pathClass_symm, ← hl]
  group

/-- **The halves of a slit have the inverse degree of the arc and degree one.** -/
theorem ExteriorSystem.colourDeg_slitSide (a : P.graph.Arc) (d : Bool) {p : E.exterior.cob.W}
    (hp : E.exterior.place p = slitSide P.graph a d) :
    p ∈ E.system.edgeCentres ∧
      colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system p =
        bif d then (P.colouring.degree a)⁻¹ else 1 := by
  obtain ⟨u, v, e, -, hd, h⟩ := exists_slitEdge E a d
  obtain ⟨h₁, h₂⟩ := h p hp
  refine ⟨h₁, h₂.trans ?_⟩
  rw [hd]
  cases d <;> simp

/-- **The sides below the slits have the inverses of the elements at the ends of the coupon.** -/
theorem ExteriorSystem.colourDeg_cutSide (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) {p : E.exterior.cob.W}
    (hp : E.exterior.place p = cellSide P.graph c b j 3 0 1) :
    p ∈ E.system.edgeCentres ∧
      colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system p =
        (bif b then P.colouring.outElem c j else P.colouring.inElem c j)⁻¹ := by
  obtain ⟨γ₀, h₀⟩ := exists_basedPaths (X := X) (x := x)
  rw [cellSide_gap] at hp
  obtain ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P ⟨c, b, j, 2⟩
  obtain ⟨u, v, e, he, hm⟩ := exists_rimEdge E ⟨c, b, j, 2⟩ (a := 0) (b := 2) (by decide)
  obtain ⟨h₁, h₂⟩ := hm p hp
  refine ⟨h₁, h₂.trans (congrArg _ ?_)⟩
  -- the side to the left end and the lower side of the slit
  obtain ⟨u₁, v₁, e₁, he₁, -⟩ := exists_rimEdge E ⟨c, b, j, 2⟩ (a := 0) (b := 1) (by decide)
  obtain ⟨u₂, v₂, e₂, he₂, -⟩ := exists_rimEdge E ⟨c, b, j, 2⟩ (a := 1) (b := 2) (by decide)
  obtain ⟨u₃, v₃, e₃, he₃, hd₃, -⟩ := exists_slitEdge E (sideArc P.graph c b j) false
  set ρ := holonomyDegree φ E.exterior.cob.charMap E.path
  have d₂ : ρ.deg e₂ = 1 := by
    refine (ρ.deg_eq_of_apply_eq e₂ e₃ fun s => E.exterior.isClosedEmbedding.injective ?_).trans hd₃
    rw [he₂, he₃]
    show rimPoint P.graph c b (stdFace _ (cellTriangle j 2) (edgeCurve 1 2 s) : ℂ) =
      rimPoint P.graph (sideArc P.graph c b j).1 false
        (stdFace _ (cellTriangle (sideArc P.graph c b j).2 2) (edgeCurve 1 2 s) : ℂ)
    refine (congrArg (rimPoint P.graph c b)
      (stdFace_edgeCurve_slit (P.graph.size_pos c) j s false)).trans ?_
    refine Eq.trans ?_ (congrArg (rimPoint P.graph (sideArc P.graph c b j).1 false)
      (stdFace_edgeCurve_slit (P.graph.size_pos _) (sideArc P.graph c b j).2 s false)).symm
    cases b
    · rfl
    · exact (rimPoint_eq_of_perm P.graph (P.graph.perm.apply_symm_apply ⟨c, j⟩)
        (norm_slitOffset false _)).symm
  -- the three sides of the triangle
  have htri : ρ.deg e = ρ.deg e₁ * ρ.deg e₂ := by
    have hplace : ∀ q, rimFace P.graph ⟨c, b, j, 2⟩ q ∈ range E.exterior.place := fun q => by
      rw [E.exterior.range_eq]
      exact (rimFace_mem_frontier P.graph _ q).2
    choose f hf using hplace
    obtain ⟨⟨t, l⟩, -, hf'⟩ : f ∈ FieldTheoryResults.Orbifold.freeFaces E.system :=
      E.freeFaces_eq ▸ Or.inl ⟨i', fun q => by rw [hi', hf]⟩
    have ed : ∀ {a a' : Fin 3} {z z' : E.exterior.cob.W} (r : Path z z'),
        (∀ s, E.exterior.place (r s) = rimFace P.graph ⟨c, b, j, 2⟩ (edgeCurve a a' s)) →
        ρ.deg r = ρ.deg (E.system.edge t (l.succAbove a) (l.succAbove a')) := fun r hr =>
      ρ.deg_eq_of_apply_eq r _ fun s => E.exterior.isClosedEmbedding.injective (by
        rw [hr, edge_apply, ← map_edgeCurve, ← hf]
        exact congrArg E.exterior.place (congrFun hf'.symm _))
    rw [ed e he, ed e₁ he₁, ed e₂ he₂, ← ρ.deg_edge_trans]
  rw [htri, d₂, mul_one]
  have hoff : ∀ s, rimFace P.graph ⟨c, b, j, 2⟩ (edgeCurve 0 1 s) ∈ P.graph.supportᶜ := fun s =>
    sheet_mem_supportCompl P.graph c b
      ⟨(stdFace _ (cellTriangle j 2) (edgeCurve 0 1 s)).2,
        im_stdFace_leg (P.graph.size_pos c) j s⟩
  obtain ⟨q, hq, hd⟩ := deg_rimCurve E γ₀ h₀ e₁ he₁ hoff
  obtain ⟨i, l, m, hi, hl, hm', helem⟩ := exists_elem_eq γ₀ h₀ c b j
  have key := deg_legSide P.graph (mapDegree φ γ₀ P.map) c b j q
    (Subtype.ext (rimFace_vertex P.graph ⟨c, b, j, 2⟩ 0))
    (rimFace_vertex P.graph ⟨c, b, j, 2⟩ 1) hq hi l hl m hm'
  rw [hd, helem, ← key]
  show ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inl (c, false))) *
      pathClass φ γ₀ (P.colouring.couponTrack c).symm)⁻¹ * _ *
      ((mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inr (sideArc P.graph c b j, false))) *
        pathClass φ γ₀ (P.colouring.arcTrack (sideArc P.graph c b j)).symm) = _
  have hc : (mapDegree φ γ₀ P.map).deg (rimCurve P.graph (.inl (c, false))) = 1 :=
    mapDegree_eq_one_of_const φ γ₀ P.map _ (z := P.map (P.graph.couponBase c)) fun _ => rfl
  rw [hc, pathClass_symm, pathClass_symm]
  group

end FurtherProofs.HQFTComparison

end
