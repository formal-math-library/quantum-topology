/-
The closed model: an induced free part closed up by fillings at the corners.
-/
import Canon.Lemmas.CassonGordon.Model.CornerEnd
import Canon.Lemmas.CassonGordon.Model.Filling
import Canon.Lemmas.CassonGordon.Model.StretchEnd
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient

/-!
# The closed model

Let `Γ` act on a closed manifold `P` freely off fixed corners and let `φ : Γ →* G`.  The space
induced from the complement of the corners and one copy of a filling for each corner, glued along
the ends, make a closed space with a free action of `G`.  It is covered by the free part, the
translates of the image of the core of `P`, by the copies of the filling and by a seam.

## Main definitions and results

* `CassonGordon.CornerData.Model`, `coreMap`, `fillingMap`, `modelSeam`.
* `CassonGordon.CornerData.isOrbitMap_coreMap`: the core over its image.
* `CassonGordon.CornerData.iUnion_coreMap_union_fillingMap_union_modelSeam`: the cover.
-/

open Set Function Topology Metric Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace CornerData

variable {Γ G P ι Z N : Type} [CommGroup Γ] [CommGroup G] [TopologicalSpace P] [T2Space P]
  [MulAction Γ P] [ContinuousConstSMul Γ P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [Finite ι] [Nonempty ι] [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N]
  (C : CornerData Γ P ι) (φ : Γ →* G) (F : Filling φ C.rot Z N)

/-- The gluing of the induced free part and the copies of the filling. -/
def modelGluing : OpenGluing (InducedQuotient φ C.Punctured) (Sheets ι Z) :=
  glueEnds (C.isOpenEmbedding_cornerEnd φ) F.isOpenEmbedding_sheetsEnd

/-- The closed model. -/
def Model : Type := (C.modelGluing φ F).Space

instance : TopologicalSpace (C.Model φ F) :=
  inferInstanceAs (TopologicalSpace (C.modelGluing φ F).Space)

/-- The induced free part in the model. -/
def modelInl : C(InducedQuotient φ C.Punctured, C.Model φ F) :=
  ⟨(C.modelGluing φ F).inl, (C.modelGluing φ F).continuous_inl⟩

/-- The copies of the filling in the model. -/
def modelInr : C(Sheets ι Z, C.Model φ F) :=
  ⟨(C.modelGluing φ F).inr, (C.modelGluing φ F).continuous_inr⟩

/-- The free part is openly embedded. -/
theorem isOpenEmbedding_modelInl : IsOpenEmbedding (C.modelInl φ F) :=
  (C.modelGluing φ F).isOpenEmbedding_inl

/-- The copies are openly embedded. -/
theorem isOpenEmbedding_modelInr : IsOpenEmbedding (C.modelInr φ F) :=
  (C.modelGluing φ F).isOpenEmbedding_inr

/-- The two parts fill the model. -/
theorem exists_modelInl_or_modelInr (x : C.Model φ F) :
    (∃ a, C.modelInl φ F a = x) ∨ ∃ b, C.modelInr φ F b = x := by
  obtain ⟨a | b, rfl⟩ := (C.modelGluing φ F).surjective_proj x
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

/-- The gluing commutes with the actions. -/
theorem isEquivariantGluing_modelGluing : IsEquivariantGluing G (C.modelGluing φ F) where
  smul_mem g x hx := by
    obtain ⟨⟨l, t⟩, rfl⟩ := hx
    exact ⟨(Sheets.mk (Sheets.index l) (g • Sheets.proj l), t), C.cornerEnd_smul φ g _ _ t⟩
  σ_smul g x hx := by
    obtain ⟨⟨l, t⟩, rfl⟩ := hx
    have e : g • C.cornerEnd φ (l, t) =
        C.cornerEnd φ (Sheets.mk (Sheets.index l) (g • Sheets.proj l), t) :=
      (C.cornerEnd_smul φ g _ _ t).symm
    rw [e, modelGluing, glueEnds_σ, glueEnds_σ]
    exact congrArg (Sheets.mk _) (F.cylinder_smul g _ _)

instance : MulAction G (C.Model φ F) := gluedAction (C.isEquivariantGluing_modelGluing φ F)

/-- The action on the free part. -/
theorem smul_modelInl (g : G) (a : InducedQuotient φ C.Punctured) :
    g • C.modelInl φ F a = C.modelInl φ F (g • a) :=
  gluedSMul_inl g a

/-- The action on the copies. -/
theorem smul_modelInr (g : G) (b : Sheets ι Z) :
    g • C.modelInr φ F b = C.modelInr φ F (g • b) :=
  gluedSMul_inr (C.isEquivariantGluing_modelGluing φ F) g b

instance [ContinuousConstSMul G Z] : ContinuousConstSMul G (C.Model φ F) :=
  ⟨fun g => continuous_gluedSMul (C.isEquivariantGluing_modelGluing φ F) g⟩

instance [Finite Γ] [T2Space Z] : T2Space (C.Model φ F) :=
  t2Space_glueEnds (C.isOpenEmbedding_cornerEnd φ) F.isOpenEmbedding_sheetsEnd
    (C.isClosed_tail_cornerEnd φ 0) (F.isCylinderEnd_sheetsEnd.isClosed_tail 0)

instance [CompactSpace P] [Finite G] : CompactSpace (C.Model φ F) :=
  compactSpace_glueEnds (C.isCylinderEnd_cornerEnd φ) F.isCylinderEnd_sheetsEnd

/-- **The action is free.** -/
theorem eq_one_of_smul_model (g : G) (x : C.Model φ F) (h : g • x = x) : g = 1 := by
  by_contra hg
  exact gluedSMul_ne (C.isEquivariantGluing_modelGluing φ F)
    (fun a ha => hg (eq_one_of_smul_inducedQuotient ha))
    (fun b hb => hg (F.free g (Sheets.proj b) (congrArg Sheets.proj hb :))) x h

/-! ### The pieces -/

/-- The core of `P` in the free part. -/
def coreMap : C(↥C.core, C.Model φ F) :=
  ((C.modelInl φ F).comp (inducedClass φ 1)).comp
    ⟨fun x => ⟨x.1, C.not_mem_range_centre x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The core map commutes with `φ`. -/
theorem coreMap_smul (h : Γ) (x : ↥C.core) (hx : h • (x : P) ∈ C.core) :
    C.coreMap φ F ⟨h • (x : P), hx⟩ = φ h • C.coreMap φ F x := by
  refine Eq.trans ?_ (C.smul_modelInl φ F (φ h) _).symm
  refine congrArg (C.modelInl φ F) ?_
  rw [smul_inducedClass, mul_one]
  exact inducedClass_eq_iff.2 ⟨h, mul_inv_cancel _, rfl⟩

/-- Where the core map identifies points. -/
theorem smul_coreMap_eq_iff (g g' : G) (x y : ↥C.core) :
    g • C.coreMap φ F x = g' • C.coreMap φ F y ↔
      ∃ h : Γ, g' * (φ h)⁻¹ = g ∧ h • (y : P) = x := by
  have e : ∀ (g : G) (z : ↥C.core), g • C.coreMap φ F z =
      C.modelInl φ F (inducedClass φ g ⟨z.1, C.not_mem_range_centre z.2⟩) := fun g z =>
    (C.smul_modelInl φ F g _).trans
      (congrArg _ (by rw [smul_inducedClass, mul_one]; rfl))
  rw [e, e, (C.isOpenEmbedding_modelInl φ F).injective.eq_iff, inducedClass_eq_iff]
  exact exists_congr fun h => and_congr_right fun _ =>
    ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

/-- The translates of the image of the core off the range of `φ` are disjoint from it. -/
theorem disjoint_range_coreMap {g : G} (hg : g ∉ φ.range) :
    Disjoint (range (C.coreMap φ F)) (g • range (C.coreMap φ F)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨_, ⟨y, rfl⟩, e⟩
  obtain ⟨h, h1, -⟩ := (C.smul_coreMap_eq_iff φ F g 1 y x).1
    ((show g • C.coreMap φ F y = C.coreMap φ F x from e).trans (one_smul G _).symm)
  exact hg ⟨h⁻¹, by rw [map_inv, ← h1, one_mul]⟩

/-- **The core over its image is an orbit map.** -/
theorem isOrbitMap_coreMap [Finite Γ] (H : Subgroup Γ) (hH : ∀ h, h ∈ H ↔ φ h = 1) :
    IsOrbitMap C.core (C.coreMap φ F) H where
  isOpen := C.isOpen_core
  mem h _ hx := C.smul_mem_core (h : Γ) hx
  free h x hx e := Subtype.ext (C.free h x (C.not_mem_range_centre hx) e)
  isLocalHomeomorph := by
    have hi : IsOpenEmbedding fun x : ↥C.core =>
        (⟨x.1, C.not_mem_range_centre x.2⟩ : C.Punctured) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _)
        (fun x y e => Subtype.ext (congrArg Subtype.val e :)) fun S hS => ?_
      refine isOpen_induced_iff.2 ⟨_, C.isOpen_core.isOpenMap_subtype_val S hS, ?_⟩
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩,
        fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩⟩
    exact ((C.isOpenEmbedding_modelInl φ F).isLocalHomeomorph.comp
      (isLocalHomeomorph_inducedClass 1)).comp hi.isLocalHomeomorph
  fibre x y := by
    rw [← one_smul G (C.coreMap φ F x), ← one_smul G (C.coreMap φ F y), smul_coreMap_eq_iff]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨h, (hH h).2 (inv_eq_one.1 ((one_mul _).symm.trans h1))⟩, h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨h, by rw [(hH h).1 h.2, inv_one, one_mul], h2⟩

/-- The free part is the piece of the induced space before the middle level. -/
theorem iUnion_smul_range_coreMap :
    ⋃ g : G, g • range (C.coreMap φ F) =
      firstCore (C.isOpenEmbedding_cornerEnd φ) F.isOpenEmbedding_sheetsEnd := by
  have hmem : ∀ (g : G) (x : C.Punctured), (x : P) ∈ C.core ↔
      inducedClass φ g x ∈ (C.cornerEnd φ '' (univ ×ˢ Ici 0))ᶜ := fun g x => by
    rw [mem_compl_iff, C.class_mem_cornerEnd_iff, C.mem_shell_Ici_iff 0 x.2, neg_zero]
    exact Iff.rfl
  refine subset_antisymm (iUnion_subset fun g => ?_) ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨inducedClass φ g ⟨x.1, C.not_mem_range_centre x.2⟩, (hmem g _).1 x.2, ?_⟩
    exact ((C.smul_modelInl φ F g _).trans
      (congrArg _ (by rw [smul_inducedClass, mul_one]; rfl))).symm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, x, rfl⟩ := exists_inducedClass_eq a
    have hx := (hmem g x).2 ha
    refine mem_iUnion.2 ⟨g, C.coreMap φ F ⟨x, hx⟩, mem_range_self _, ?_⟩
    exact (C.smul_modelInl φ F g _).trans (congrArg _ (by rw [smul_inducedClass, mul_one]; rfl))

/-- A stretch of the filling onto the part before the middle level. -/
def fillingStretch : C(Z, Z) := F.isCylinderEnd.exists_stretch.choose

/-- The copy `q` of the filling, before the seam. -/
def fillingMap (q : ι) : C(Z, C.Model φ F) :=
  (C.modelInr φ F).comp
    ((⟨Sheets.mk q, (Sheets.isOpenEmbedding_mk q).continuous⟩ : C(Z, Sheets ι Z)).comp
      (fillingStretch C φ F))

/-- The copies are openly embedded. -/
theorem isOpenEmbedding_fillingMap (q : ι) : IsOpenEmbedding (C.fillingMap φ F q) :=
  (C.isOpenEmbedding_modelInr φ F).comp ((Sheets.isOpenEmbedding_mk q).comp
    F.isCylinderEnd.exists_stretch.choose_spec.1)

/-- The copies are equivariant. -/
theorem fillingMap_smul (q : ι) (g : G) (z : Z) :
    C.fillingMap φ F q (g • z) = g • C.fillingMap φ F q z := by
  have h := F.isCylinderEnd.exists_stretch.choose_spec.2.2.1 (g • ·) (g • ·)
    (fun p => (F.cylinder_smul g p.1 p.2).symm) (fun x hx ⟨⟨l, t⟩, e⟩ => hx ⟨(g⁻¹ • l, t), by
      rw [F.cylinder_smul, e]; exact inv_smul_smul g x⟩) z
  refine Eq.trans ?_ (C.smul_modelInr φ F g _).symm
  exact congrArg (fun w => C.modelInr φ F (Sheets.mk q w)) h

/-- The range of a copy. -/
theorem range_fillingMap (q : ι) :
    range (C.fillingMap φ F q) = secondCore (C.isOpenEmbedding_cornerEnd φ)
      F.isOpenEmbedding_sheetsEnd {b | Sheets.index b = q} := by
  have hr := F.isCylinderEnd.exists_stretch.choose_spec.2.1
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Sheets.mk q (fillingStretch C φ F z), ⟨rfl, fun h => ?_⟩, rfl⟩
    exact hr.le (mem_range_self z) ((F.mk_mem_sheetsEnd_iff q _ _).1 h)
  · rintro ⟨b, ⟨rfl, hb⟩, rfl⟩
    have hp : Sheets.proj b ∈ (F.cylinder '' (univ ×ˢ Ici 0))ᶜ := fun h => hb
      ((F.mk_mem_sheetsEnd_iff (Sheets.index b) (Sheets.proj b) _).2 h)
    rw [← hr] at hp
    obtain ⟨z, hz⟩ := hp
    exact ⟨z, congrArg (fun w => C.modelInr φ F (Sheets.mk (Sheets.index b) w)) hz⟩

/-- The copies are disjoint. -/
theorem pairwise_disjoint_range_fillingMap :
    Pairwise (onFun Disjoint fun q => range (C.fillingMap φ F q)) := fun q q' hne => by
  simp only [onFun, range_fillingMap]
  exact disjoint_secondCore
    (disjoint_left.2 fun b (h : Sheets.index b = q) h' => hne (h.symm.trans h'))

/-- The free part misses the copies. -/
theorem disjoint_iUnion_coreMap_fillingMap (q : ι) :
    Disjoint (⋃ g : G, g • range (C.coreMap φ F)) (range (C.fillingMap φ F q)) := by
  rw [iUnion_smul_range_coreMap, range_fillingMap]
  exact disjoint_firstCore_secondCore _

/-- The seam. -/
def modelSeam : Set (C.Model φ F) :=
  seam (C.isOpenEmbedding_cornerEnd φ) F.isOpenEmbedding_sheetsEnd

/-- The seam is open. -/
theorem isOpen_modelSeam : IsOpen (C.modelSeam φ F) :=
  isOpen_seam

/-- **The cover of the model.** -/
theorem iUnion_coreMap_union_fillingMap_union_modelSeam :
    (⋃ g : G, g • range (C.coreMap φ F)) ∪ (⋃ q, range (C.fillingMap φ F q)) ∪ C.modelSeam φ F =
      univ := by
  rw [iUnion_smul_range_coreMap]
  simp only [range_fillingMap]
  exact firstCore_union_secondCore_union_seam
    (eq_univ_of_forall fun b => mem_iUnion.2 ⟨Sheets.index b, rfl⟩)

/-- **Exactness before the seam gives exactness on it.** -/
theorem coboundariesOn_modelSeam [Finite Γ] [Finite G] [T2Space Z] {k : ℕ}
    {b : singularCochain (C.Model φ F) ℚ k} (hb : b ∈ singularCocyclesB ℚ (C.Model φ F) ℚ k)
    (hU : b ∈ coboundariesOn (⋃ g : G, g • range (C.coreMap φ F)) k) :
    b ∈ coboundariesOn (C.modelSeam φ F) k :=
  coboundariesOn_seam hb (by rwa [iUnion_smul_range_coreMap] at hU)

end CornerData

end CassonGordon
