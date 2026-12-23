import Canon.AlgebraicTopology.Spectrum.LEC

/-!
# Spectra over the zero inner product space

The zero inner product space has one subspace, and one linear isometry from each of its powers. So
every prespectrum over it is a spectrum, and every based space gives one.
-/

universe v

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.ZeroUniverse

/-- The zero inner product space. -/
abbrev Zero : Type := EuclideanSpace ℝ (Fin 0)

theorem subsingleton_zero : Subsingleton Zero := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

attribute [local instance] subsingleton_zero

theorem subsingleton_univ : Subsingleton (IndexingSet.univ : IndexingSet Zero) :=
  ⟨fun V W => Subtype.ext ((Submodule.eq_bot_of_subsingleton : V.1 = ⊥).trans
    (Submodule.eq_bot_of_subsingleton : W.1 = ⊥).symm)⟩

theorem subsingleton_isometry (n : ℕ) :
    Subsingleton (LinearIsometrySpace (PiLp 2 fun _ : Fin n => Zero) Zero) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg LinearIsometrySpace.mk
    (LinearIsometry.ext fun _ => Subsingleton.elim _ _)⟩

/-- The linear isometry from a power of the zero space. -/
def zeroIsometry (n : ℕ) : LinearIsometrySpace (PiLp 2 fun _ : Fin n => Zero) Zero :=
  ⟨⟨0, fun x => by
    rw [show x = 0 from PiLp.ext fun _ => Subsingleton.elim _ _, LinearMap.zero_apply, norm_zero,
      norm_zero]⟩⟩

/-- The one-point compactification of a finite discrete space is discrete. -/
theorem discreteTopology_onePoint (S : Type*) [TopologicalSpace S] [T1Space S] [Finite S] :
    DiscreteTopology (OnePoint S) := by
  have : Finite (OnePoint S) := inferInstanceAs (Finite (Option S))
  infer_instance

theorem discreteTopology_complement (V W : (IndexingSet.univ : IndexingSet Zero)) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) :=
  discreteTopology_onePoint _

attribute [local instance] subsingleton_univ subsingleton_isometry discreteTopology_complement

/-- Over the zero space every prespectrum is a spectrum. -/
theorem isSpectrum (X : Prespectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)) :
    Prespectrum.IsSpectrum X := fun V W h => by
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ
      ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The spectrum of a based space: at the one subspace of the zero space it is this space. -/
def ofBased (Z : Type v) [TopologicalSpace Z] (z : Z) :
    Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero) :=
  ⟨{ space := fun _ => Z
     base := fun _ => z
     structureMap := fun _ _ _ => ⟨fun p => p.2.elim z fun _ => p.1,
      continuous_prod_of_discrete_right.2 fun o => by
        induction o using OnePoint.rec with
        | infty => exact continuous_const
        | coe a => exact continuous_id⟩
     structureMap_base := fun _ _ _ a => by induction a using OnePoint.rec <;> rfl
     structureMap_infty := fun _ _ _ _ => rfl
     structureMap_self := fun _ _ => rfl
     structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }, isSpectrum _⟩

/-- Maps of spectra over the zero space are equal if they have the same values. -/
theorem hom_ext {X Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))

/-- A function on the Thom space, over a compact space `P`, of a family of subspaces of the zero
space is continuous if it is given by a continuous function on `P`. -/
theorem continuous_thom {P Y : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Y]
    {W : (IndexingSet.univ : IndexingSet Zero)} {S : P → Submodule ℝ Zero}
    {f : OnePoint {p : P × W.1 // (p.2 : Zero) ∈ S p.1} → Y} {g : P → Y} (hg : Continuous g)
    (h : ∀ p, f (OnePoint.some p) = g p.1.1) : Continuous f := by
  have hS : IsCompact {p : P × W.1 | (p.2 : Zero) ∈ S p.1} := by
    have : CompactSpace W.1 := Finite.compactSpace
    convert isCompact_univ (X := P × W.1)
    refine Set.eq_univ_of_forall fun p => ?_
    rw [Set.mem_ofPred_eq, Subsingleton.elim (p.2 : Zero) 0]
    exact zero_mem _
  have : CompactSpace {p : P × W.1 // (p.2 : Zero) ∈ S p.1} := isCompact_iff_compactSpace.1 hS
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · have : Filter.coclosedCompact {p : P × W.1 // (p.2 : Zero) ∈ S p.1} = ⊥ :=
      Filter.empty_mem_iff_bot.1 (by
        rw [← Set.compl_univ]
        exact isCompact_univ.compl_mem_coclosedCompact_of_isClosed isClosed_univ)
    rw [this]
    exact Filter.tendsto_bot
  · exact (hg.comp (continuous_fst.comp continuous_subtype_val)).congr fun p => (h p).symm

/-- The subspace of the zero space. -/
abbrev point : (IndexingSet.univ : IndexingSet Zero) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ Zero))⟩

/-- The map of spectra of a map of based spaces. -/
def ofBasedMap {Z Z' : Type v} [TopologicalSpace Z] [TopologicalSpace Z'] {z : Z} {z' : Z'}
    (f : C(Z, Z')) (hf : f z = z') : ofBased Z z ⟶ ofBased Z' z' :=
  ObjectProperty.homMk
    { map := fun _ => f
      map_base := fun _ => hf
      map_structureMap := fun _ _ _ p => by
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty => exact hf
        | coe a => rfl }

/-- The identification of a spectrum over the zero space with that of its one space. -/
def toBased (X : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)) :
    X ⟶ ofBased (X.obj.space point) (X.obj.base point) :=
  ObjectProperty.homMk
    { map := fun V => ⟨fun x => X.obj.structureMap V point
        (congrArg Subtype.val (Subsingleton.elim V point)).le (x, OnePoint.some 0),
          (X.obj.structureMap V point _).continuous.comp (continuous_id.prodMk continuous_const)⟩
      map_base := fun V => X.obj.structureMap_base V point _ _
      map_structureMap := fun V W h p => by
        obtain rfl : V = W := Subsingleton.elim V W
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty =>
          change X.obj.structureMap V point _ (X.obj.structureMap V V h (x, ∞), OnePoint.some 0) = _
          rw [X.obj.structureMap_infty]
          exact X.obj.structureMap_base V point _ _
        | coe a =>
          obtain rfl : a = 0 := Subtype.ext (Subsingleton.elim _ _)
          change X.obj.structureMap V point _
            (X.obj.structureMap V V h (x, OnePoint.some 0), OnePoint.some 0) = _
          rw [X.obj.structureMap_self]
          rfl }

theorem toBased_apply (X : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero))
    (x : X.obj.space point) : (toBased X).hom.map point x = x :=
  X.obj.structureMap_self point x

/-- The identification of the one space of a spectrum over the zero space with the spectrum. -/
def fromBased (Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)) :
    ofBased (Y.obj.space point) (Y.obj.base point) ⟶ Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨fun x => Y.obj.structureMap point V
        (congrArg Subtype.val (Subsingleton.elim point V)).le (x, OnePoint.some 0),
          (Y.obj.structureMap point V _).continuous.comp (continuous_id.prodMk continuous_const)⟩
      map_base := fun V => Y.obj.structureMap_base point V _ _
      map_structureMap := fun V W h p => by
        obtain rfl : V = point := Subsingleton.elim _ _
        obtain rfl : W = point := Subsingleton.elim _ _
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty =>
          exact (Y.obj.structureMap_base point point _ _).trans
            (Y.obj.structureMap_infty point point h _).symm
        | coe a =>
          obtain rfl : a = 0 := Subtype.ext (Subsingleton.elim _ _)
          exact (congrArg (fun y => Y.obj.structureMap point point _ (y, OnePoint.some 0))
            (Y.obj.structureMap_self point x)).symm }

/-- The map of spectra over the zero space that is given on their one space. -/
def ofMap {X Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)}
    (f : C(X.obj.space point, Y.obj.space point)) (hf : f (X.obj.base point) = Y.obj.base point) :
    X ⟶ Y :=
  toBased X ≫ ofBasedMap f hf ≫ fromBased Y

theorem ofMap_apply {X Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)}
    (f : C(X.obj.space point, Y.obj.space point)) (hf : f (X.obj.base point) = Y.obj.base point)
    (x : X.obj.space point) : (ofMap f hf).hom.map point x = f x :=
  (Y.obj.structureMap_self point _).trans (congrArg f (toBased_apply X x))

/-- Maps of spectra over the zero space are equal if they agree on the one space. -/
theorem hom_ext_point {X Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.map point x = g.hom.map point x) : f = g :=
  hom_ext fun V x => by
    obtain rfl : V = point := Subsingleton.elim _ _
    exact h x

end ComplementaryLemmas.ZeroUniverse
