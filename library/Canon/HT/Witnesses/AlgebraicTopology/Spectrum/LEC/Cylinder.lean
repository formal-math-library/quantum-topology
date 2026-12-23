import Canon.AlgebraicTopology.Spectrum.LEC.Cylinder

universe w

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LEC.Cylinder

section OneMember

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Over a one-member indexing set, `W - V = V ∩ Vᗮ = 0`. -/
instance subsingleton_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  obtain rfl := Subsingleton.elim V W
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ x : ↥(V.1 ⊓ V.1ᗮ), (x : U) = 0 := fun x =>
    (Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V.1) ▸ x.2)
  rw [key a, key b]

instance discrete_sphere_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over a one-member indexing set every prespectrum is a spectrum: `S^{V-V} = S⁰`, and
`î_{V,V}` is inverted by evaluation at `0 ∈ S⁰`. -/
theorem isSpectrum_of_subsingleton {A : IndexingSet U} [Subsingleton A] (X : Prespectrum A) :
    Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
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

variable {A : IndexingSet U} [Subsingleton A]

theorem le_of_subsingleton (V W : A) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum A where
  space _ := Z
  base _ := z₀
  structureMap V W _ := ⟨fun p => p.2.elim z₀ fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum with every level the based space `(Z, z₀)`. -/
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

/-- The map of spectra with levels `(Z, z₀) → (Z', z₀')` induced by a based map `f`. -/
def pointedSpectrumMap (A : IndexingSet U) [Subsingleton A] {Z Z' : Type w} [TopologicalSpace Z]
    [TopologicalSpace Z'] {z₀ : Z} {z₀' : Z'} (f : C(Z, Z')) (hf : f z₀ = z₀') :
    pointedSpectrum A z₀ ⟶ pointedSpectrum A z₀' :=
  ObjectProperty.homMk
    { map := fun _ => f
      map_base := fun _ => hf
      map_structureMap := fun V W h p => by
        obtain ⟨z, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact hf
        | coe _ => rfl }

/-- `KE = LKιE` over a one-member indexing set: `K(ιE)` is already a spectrum, and `η = 1`. -/
def cylinderOfSubsingleton (E : Spectrum A) : E.CylinderSpectrum where
  spectrum := ⟨E.obj.cylinder, isSpectrum_of_subsingleton _⟩
  unit := 𝟙 _
  universal E' := by
    refine ⟨fun g g' h => ObjectProperty.hom_ext _ ?_, fun f => ⟨ObjectProperty.homMk f, ?_⟩⟩
    · simpa using h
    · simp

/-- `Σ^∞_V X` is the spectrum with level `X`, the unit being `η_W(a, x) = x` for `a ≠ ∞`. -/
def shiftDesuspensionOfPointed {X : Type*} [TopologicalSpace X] (x₀ : X) (V : A) :
    ShiftDesuspension V x₀ where
  spectrum := pointedSpectrum A x₀
  unit :=
    { map := fun W _ => ⟨fun p => p.1.elim x₀ fun _ => p.2,
        continuous_prod_of_discrete_left.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id⟩
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ p => by induction p using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ _ _ _ _ => rfl }
  universal Y g := by
    have hg : ∀ W h (p : ↥(W.1 ⊓ V.1ᗮ)) x,
        g.map W h (OnePoint.some p, x) = g.map W (le_of_subsingleton V W) (OnePoint.some 0, x) :=
      fun W h p x => by rw [Subsingleton.elim p 0]
    let F : Prespectrum.Hom (pointedSpectrum A x₀).obj Y.obj :=
      { map := fun W => (g.map W (le_of_subsingleton V W)).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩
        map_base := fun W => g.map_base W _ _
        map_structureMap := fun W W' h p => by
          obtain ⟨x, a⟩ := p
          induction a using OnePoint.rec with
          | infty => exact (g.map_base W' _ _).trans (Y.obj.structureMap_infty W W' h _).symm
          | coe a =>
            exact (hg W' ((le_of_subsingleton V W).trans h) _ x).symm.trans
              (g.map_structureMap W W' (le_of_subsingleton V W) h 0 a x) }
    refine ⟨ObjectProperty.homMk F, fun W h => ContinuousMap.ext fun q => ?_, fun f hf => ?_⟩
    · obtain ⟨a, x⟩ := q
      induction a using OnePoint.rec with
      | infty => exact (g.map_base W _ _).trans (g.map_infty W h x).symm
      | coe a => exact (hg W h a x).symm
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun W =>
        ContinuousMap.ext fun x => ?_))
      exact DFunLike.congr_fun (hf W (le_of_subsingleton V W)) (OnePoint.some 0, x)

end OneMember

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
def lineIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

instance : Subsingleton lineIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `ℝ` of `{ℝ}`, of dimension `q = 1`. -/
def lineTop : lineIndexing := ⟨⊤, rfl⟩

/-- The spectrum over `{ℝ}` with level the circle `S¹ = ℝ ∪ {∞}`, based at `∞`. -/
def circleSpectrum : Spectrum.{0, 0} lineIndexing :=
  pointedSpectrum lineIndexing (∞ : OnePoint ℝ)

/-- The cylinder `KE = LKιE` of the spectrum `E` with level `S¹` over `{ℝ}`: the spectrum
`K(ιE)`, `(KE)(ℝ) = hocolim_{V₀ ≤ ℝ} Σ^{ℝ-V₀} S¹`, with its universal property (`η = 1`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467. -/
def circleCylinder : Spectrum.CylinderSpectrum.{0, 0} circleSpectrum :=
  cylinderOfSubsingleton circleSpectrum

/-- `S⁰ = Bool` (discrete, basepoint `false`) is a finite CW complex: two `0`-cells. -/
instance finite_bool : Topology.CWComplex.Finite (Set.univ : Set Bool) := by
  refine Topology.RelCWComplex.finite_of_finite_cells (Finite.of_injective
    (fun s : Σ n, Topology.RelCWComplex.cell (Set.univ : Set Bool) n => (?_ : Bool)) ?_)
  · exact match s with
    | ⟨0, i⟩ => i.1
    | ⟨_ + 1, i⟩ => i.elim
  · rintro ⟨_ | m, i⟩ ⟨_ | n, j⟩ h
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
    · exact j.elim
    · exact i.elim
    · exact i.elim

/-- The `0`-cell `false` of `S⁰`. -/
def boolBaseCell : Topology.RelCWComplex.cell (Set.univ : Set Bool) 0 := ⟨false, trivial⟩

theorem bool_map_zero (j : Topology.RelCWComplex.cell (Set.univ : Set Bool) 0) :
    Topology.RelCWComplex.map (C := (Set.univ : Set Bool)) 0 j ![] = j.1 := rfl

/-- The subcomplex `* = {false}` of `S⁰`. -/
def boolBase : Topology.CWComplex.Subcomplex (Set.univ : Set Bool) :=
  Topology.CWComplex.Subcomplex.mk' _ {false} (fun n => match n with
    | 0 => {boolBaseCell}
    | _ + 1 => ∅)
    (by
      rintro (_ | n) ⟨i, hi⟩
      · obtain rfl : i = boolBaseCell := hi
        rw [Topology.RelCWComplex.closedCell_zero_eq_singleton, bool_map_zero]
        rfl
      · exact hi.elim)
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(_ | n), ⟨i, hi⟩, hx⟩
        · obtain rfl : i = boolBaseCell := hi
          rw [Topology.RelCWComplex.openCell_zero_eq_singleton, bool_map_zero] at hx
          exact hx
        · exact hi.elim
      · rintro rfl
        refine ⟨0, ⟨boolBaseCell, rfl⟩, ?_⟩
        rw [Topology.RelCWComplex.openCell_zero_eq_singleton, bool_map_zero]
        rfl)

theorem false_mem_boolBase : false ∈ boolBase := rfl

theorem false_mem_skeleton : false ∈ Topology.CWComplex.skeleton (Set.univ : Set Bool) 0 := by
  rw [← SetLike.mem_coe, Topology.RelCWComplex.coe_skeletonLT]
  refine Or.inr (Set.mem_iUnion₂.2 ⟨0, by norm_num, Set.mem_iUnion.2 ⟨boolBaseCell, ?_⟩⟩)
  rw [Topology.RelCWComplex.closedCell_zero_eq_singleton, bool_map_zero]
  rfl

/-- `Σ^∞_ℝ *`, the shift desuspension of the subcomplex `*` of `S⁰`. -/
def pairSource : ShiftDesuspension.{0, 0, 0} lineTop
    (⟨false, false_mem_boolBase⟩ : boolBase) :=
  shiftDesuspensionOfPointed _ lineTop

/-- `Σ^∞_ℝ S⁰ = S^{-1}`, the shift desuspension of `S⁰`. -/
def pairTarget : ShiftDesuspension.{0, 0, 0} lineTop false :=
  shiftDesuspensionOfPointed _ lineTop

/-- `Σ^∞_ℝ` of the inclusion `* ⊆ S⁰`. -/
def pairMap : pairSource.spectrum ⟶ pairTarget.spectrum :=
  pointedSpectrumMap lineIndexing ⟨Subtype.val, continuous_subtype_val⟩ rfl

/-- The finite pair of spectra `Σ^∞_ℝ * → Σ^∞_ℝ S⁰` of the finite CW pair `(S⁰, *)`, `q = 1`
(the `0`-cell `Σ^∞_q S^{-1}_+ → Σ^∞_q D⁰_+`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VII.
See more: Rognes, Spectral Sequences; Malkiewich, Spectra and stable homotopy theory, Proposition
2.6.11. -/
def zeroSpherePair : Spectrum.FinitePairData pairMap where
  level := lineTop
  space := Bool
  subcomplex := boolBase
  basepoint := false
  basepoint_mem_skeleton := false_mem_skeleton
  basepoint_mem := false_mem_boolBase
  source := pairSource
  target := pairTarget
  sourceIso := Iso.refl _
  targetIso := Iso.refl _
  comm W h := by
    ext ⟨a, x⟩
    induction a using OnePoint.rec <;> rfl

end HT.Witnesses.AlgebraicTopology.Spectrum.LEC.Cylinder

