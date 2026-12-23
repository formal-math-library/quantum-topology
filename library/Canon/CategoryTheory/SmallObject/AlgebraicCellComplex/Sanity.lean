import Canon.CategoryTheory.SmallObject.AlgebraicCellComplex

universe u

open CategoryTheory Limits

namespace TopCat.AlgebraicCellComplex.Sanity

/-- The `(-1)`-sphere `∂𝔻 0` is empty. -/
instance isEmpty_diskBoundary_zero : IsEmpty (∂𝔻 0 : TopCat.{u}) :=
  ⟨fun p => by
    obtain ⟨⟨x, hx⟩⟩ := p
    simp only [Subsingleton.elim x 0, mem_sphere_iff_norm, sub_self, norm_zero, zero_ne_one] at hx⟩

/-- The empty map out of `S^(-1) = ∂𝔻 0`. -/
noncomputable def fromDiskBoundaryZero (X : TopCat.{u}) : (∂𝔻 0 : TopCat.{u}) ⟶ X :=
  ofHom ⟨isEmptyElim, continuous_of_const fun x => isEmptyElim x⟩

/-- Two maps out of `∂𝔻 0` agree. -/
theorem diskBoundaryZero_hom_ext {X : TopCat.{u}} (f g : (∂𝔻 0 : TopCat.{u}) ⟶ X) : f = g := by
  ext x
  exact isEmptyElim x

/-- The stratum on the empty space with a single `0`-cell. -/
noncomputable def pointStratum : Stratum.{u} where
  boundary := TopCat.of PEmpty
  cells n := match n with
    | 0 => PUnit
    | _ + 1 => PEmpty
  attach n := match n with
    | 0 => fun _ => fromDiskBoundaryZero _
    | _ + 1 => fun c => c.elim

/-- The stratum on `X` with no cells. -/
def emptyStratum (X : TopCat.{u}) : Stratum.{u} :=
  ⟨X, fun _ => PEmpty, fun _ c => c.elim⟩

/-- With no cells, the body of a stratum is its boundary: `X ⟶ X̄` is an isomorphism. -/
theorem isIso_toBody_of_isEmpty (s : Stratum.{u}) [h : ∀ n, IsEmpty (s.cells n)] :
    IsIso s.toBody := by
  have : IsEmpty (Σ n, s.cells n) := ⟨fun c => (h c.1).false c.2⟩
  have : IsIso s.boundaryInclusion :=
    ⟨⟨Sigma.desc fun c => isEmptyElim c, Sigma.hom_ext _ _ fun c => isEmptyElim c,
      Sigma.hom_ext _ _ fun c => isEmptyElim c⟩⟩
  unfold Stratum.toBody
  infer_instance

/-- A `0`-cell attached to the empty space gives a nonempty body (`S^(-1) = ∅`, `D^0 = pt`). -/
theorem exists_stratum_isEmpty_boundary_nonempty_body :
    ∃ s : Stratum.{u}, IsEmpty s.boundary ∧ Nonempty s.body :=
  ⟨pointStratum, ⟨fun x => PEmpty.elim x⟩,
    ⟨pointStratum.characteristicMap 0 PUnit.unit ⟨⟨0, by simp⟩⟩⟩⟩

/-- The characteristic map of a cell restricts on `S^(n-1)` to its attaching map. -/
theorem diskBoundaryInclusion_comp_characteristicMap (s : Stratum.{u}) (n : ℕ) (c : s.cells n) :
    diskBoundaryInclusion n ≫ s.characteristicMap n c = s.attach n c ≫ s.toBody := by
  have h := Sigma.ι (fun c : Σ n, s.cells n => ∂𝔻 c.1) ⟨n, c⟩ ≫=
    pushout.condition (f := s.boundaryInclusion) (g := s.attachingMap)
  simp only [Stratum.boundaryInclusion, Stratum.attachingMap, Sigma.ι_map_assoc,
    colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app] at h
  exact h

/-- The algebraic cell complex with the single stratum `s` followed by empty strata. -/
noncomputable def single (s : Stratum.{u}) : AlgebraicCellComplex.{u} where
  stratum k := match k with
    | 0 => s
    | _ + 1 => emptyStratum s.body
  connect k := match k with
    | 0 => Iso.refl _
    | _ + 1 =>
      haveI : ∀ n, IsEmpty ((emptyStratum s.body).cells n) := fun _ => inferInstanceAs
        (IsEmpty PEmpty)
      haveI := isIso_toBody_of_isEmpty (emptyStratum s.body)
      (asIso (emptyStratum s.body).toBody).symm
  proper := by
    rintro (_ | k) n c j hj b
    · exact absurd hj (Nat.not_lt_zero _)
    · exact c.elim

/-- There is an algebraic cell complex with a cell (a `0`-cell in stratum `0`). -/
theorem exists_algebraicCellComplex_nonempty_cells :
    ∃ K : AlgebraicCellComplex.{u}, Nonempty ((K.stratum 0).cells 0) :=
  ⟨single pointStratum, ⟨PUnit.unit⟩⟩

/-- In an algebraic cell complex every `0`-cell lies in stratum `0`. -/
theorem isEmpty_cells_zero (K : AlgebraicCellComplex.{u}) {k : ℕ} (hk : 0 < k) :
    IsEmpty ((K.stratum k).cells 0) :=
  ⟨fun c => K.proper k 0 c 0 hk (fromDiskBoundaryZero _) (diskBoundaryZero_hom_ext _ _)⟩

/-- A morphism of algebraic cell complexes is determined by its map `X_0 ⟶ X'_0` and its maps of
cells. -/
theorem hom_ext_of_f_zero {K L : AlgebraicCellComplex.{u}} (φ ψ : K ⟶ L)
    (h0 : Stratum.Hom.f (φ.stratum 0) = Stratum.Hom.f (ψ.stratum 0))
    (hg : ∀ k, Stratum.Hom.g (φ.stratum k) = Stratum.Hom.g (ψ.stratum k)) : φ = ψ := by
  refine AlgebraicCellComplex.Hom.ext (funext fun k => ?_)
  induction k with
  | zero => exact Stratum.Hom.ext h0 (hg 0)
  | succ k ih => exact Stratum.Hom.ext (by rw [← φ.comm, ← ψ.comm, ih]) (hg (k + 1))

/-- A cell of `T` lies in at most one `T_k`. -/
theorem stageCells_unique (K : AlgebraicCellComplex.{u}) {T : Stratum.{u}} (e : T.boundary ≅ K.body)
    {k k' n : ℕ} (t : K.stageCells e k n) (t' : K.stageCells e k' n) (h : t.1 = t'.1) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := t.2.1
    rw [h] at this
    exact absurd this (t'.2.2 k hk)
  · exact hk
  · have := t'.2.1
    rw [← h] at this
    exact absurd this (t.2.2 k' hk)

/-- Every `0`-cell of `T` lies in `T_0`: its attaching map `S^(-1) ⟶ Y` factors through `X_0`. -/
theorem exists_stageCells_zero (K : AlgebraicCellComplex.{u}) {T : Stratum.{u}}
    (e : T.boundary ≅ K.body) (t : T.cells 0) : ∃ t' : K.stageCells e 0 0, t'.1 = t :=
  ⟨⟨t, ⟨fromDiskBoundaryZero _, diskBoundaryZero_hom_ext _ _⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩, rfl⟩

/-- A cell of `T_k` is attached to `Z_k` by a factorisation of its attaching map through `X_k`,
followed by `X_k ⟶ Z_k`. -/
theorem verticalComposite_attach_inr (K : AlgebraicCellComplex.{u}) {T : Stratum.{u}}
    (e : T.boundary ≅ K.body) {k n : ℕ} (t : K.stageCells e k n) :
    ∃ b : ∂𝔻 n ⟶ (K.stratum k).boundary, b ≫ K.ι k = T.attach n t.1 ≫ e.hom ∧
      ((K.verticalComposite e).stratum k).attach n (Sum.inr t) =
        b ≫ (K.compositeBoundary e k).2 :=
  ⟨t.2.1.choose, t.2.1.choose_spec, rfl⟩

/-- The maps `X_k ⟶ Z_k` commute with the structure maps `X_k ⟶ X_(k+1)` and `Z_k ⟶ Z_(k+1)`. -/
theorem diagram_map_comp_compositeBoundary_succ (K : AlgebraicCellComplex.{u}) {T : Stratum.{u}}
    (e : T.boundary ≅ K.body) (k : ℕ) :
    K.diagram.map (homOfLE (Nat.le_succ k)) ≫ (K.compositeBoundary e (k + 1)).2 =
      (K.compositeBoundary e k).2 ≫
        (K.verticalComposite e).diagram.map (homOfLE (Nat.le_succ k)) := by
  erw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
  show ((K.stratum k).toBody ≫ (K.connect k).hom) ≫ (K.connect k).inv ≫
      Stratum.Hom.bodyMap (K.compositeStratumIncl e k (K.compositeBoundary e k)) =
    (K.compositeBoundary e k).2 ≫ (K.compositeStratum e k (K.compositeBoundary e k)).toBody ≫ 𝟙 _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  erw [Category.comp_id]
  exact pushout.inr_desc _ _ _

namespace Prep

/-- The `0`-sphere `∂𝔻 1 = {±1} ⊆ ℝ` is nonempty. -/
theorem nonempty_diskBoundary_one : Nonempty (∂𝔻 1 : TopCat.{u}) :=
  ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩

/-- The stratum on a pointed space `X` with a single `1`-cell attached at the base point. -/
noncomputable def oneCellStratum (X : TopCat.{u}) (x : X) : Stratum.{u} where
  boundary := X
  cells n := match n with
    | 1 => PUnit
    | _ => PEmpty
  attach n := match n with
    | 1 => fun _ => ofHom (ContinuousMap.const _ x)
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim

/-- The stratum on a pointed space `X` with a set `ι` of `1`-cells, each attached at the base
point; on a point its body is the wedge `⋁_ι S¹`. -/
noncomputable def wedgeStratum (X : TopCat.{u}) (x : X) (ι : Type u) : Stratum.{u} where
  boundary := X
  cells n := match n with
    | 1 => ι
    | _ => PEmpty
  attach n := match n with
    | 1 => fun _ => ofHom (ContinuousMap.const _ x)
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim

/-- The figure-eight stratum `(pt, {a, b})`: two `1`-cells attached to a point. -/
noncomputable def figureEightStratum : Stratum.{u} :=
  wedgeStratum (TopCat.of PUnit) PUnit.unit (ULift Bool)

/-- The point of the body of `(∅, {e⁰})`: the image of the `0`-cell. -/
noncomputable def basePoint : (pointStratum.{u}).body :=
  pointStratum.characteristicMap 0 PUnit.unit ⟨⟨0, by simp⟩⟩

/-- The second stratum `(pt, {e¹})` of the circle, with `pt` the body of `(∅, {e⁰})`. -/
noncomputable def circleStratumOne : Stratum.{u} :=
  oneCellStratum pointStratum.body basePoint

/-- The strata of the circle: `(∅, {e⁰})`, `(pt, {e¹})`, then `(S¹, ∅)` forever. -/
noncomputable def circleStrata : ℕ → Stratum.{u}
  | 0 => pointStratum
  | 1 => circleStratumOne
  | _ + 2 => emptyStratum circleStratumOne.body

instance isEmpty_circleStrata_cells (k : ℕ) : ∀ n, IsEmpty ((circleStrata.{u} (k + 2)).cells n) :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

end Prep

open Prep in
/-- Inhabitant of `Stratum`: the circle stratum `(pt, {e¹})`, a `1`-cell attached to a point
along `S⁰ ⟶ pt`; its body is the circle `S¹`.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def circleStratum_prepWitness : Stratum.{u} :=
  oneCellStratum (TopCat.of PUnit) PUnit.unit

open Prep in
/-- Inhabitant of `Stratum.Hom`: the inclusion `(pt, {e¹}) ⟶ (pt, {a, b})` of the circle as the
first loop of the figure eight (identity on the point, `e¹ ↦ a`).
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def circleToFigureEightStratum_prepWitness :
    Stratum.Hom.{u} circleStratum_prepWitness figureEightStratum where
  f := 𝟙 _
  g n := match n with
    | 1 => fun _ => ULift.up false
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim
  w n c := match n, c with
    | 1, _ => rfl
    | 0, c => c.elim
    | _ + 2, c => c.elim

open Prep in
/-- Inhabitant of `AlgebraicCellComplex`: the standard CW structure on the circle,
`(∅, {e⁰}), (pt, {e¹}), (S¹, ∅), …`.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def circleCellComplex_prepWitness : AlgebraicCellComplex.{u} where
  stratum := circleStrata
  connect k := match k with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
    | k + 2 =>
      haveI := isIso_toBody_of_isEmpty (circleStrata (k + 2))
      (asIso (circleStrata (k + 2)).toBody).symm
  proper := by
    rintro (_ | _ | k) n c j hj b
    · exact absurd hj (Nat.not_lt_zero _)
    · obtain rfl : j = 0 := by omega
      rcases n with _ | _ | n
      · exact c.elim
      · exact fun _ => (b nonempty_diskBoundary_one.some : PEmpty).elim
      · exact c.elim
    · exact c.elim

/-- Inhabitant of `StratumSequence`: the connected sequence of strata underlying the CW
structure on the circle.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def circleStratumSequence_prepWitness : StratumSequence.{u} :=
  circleCellComplex_prepWitness.toStratumSequence

namespace Prep

/-- The point complex `(∅, {e⁰}), (pt, ∅), …`: the `0`-skeleton of the circle. -/
noncomputable def pointCellComplex : AlgebraicCellComplex.{u} :=
  single pointStratum

/-- The components of the inclusion of the `0`-skeleton into the circle. -/
noncomputable def skeletonInclusionStratum :
    ∀ k, pointCellComplex.{u}.stratum k ⟶ circleCellComplex_prepWitness.{u}.stratum k
  | 0 => 𝟙 pointStratum
  | k + 1 =>
    (⟨(pointCellComplex.connect k).inv ≫ Stratum.Hom.bodyMap (skeletonInclusionStratum k) ≫
      (circleCellComplex_prepWitness.connect k).hom, fun _ c => PEmpty.elim c,
      fun _ c => PEmpty.elim c⟩ : Stratum.Hom _ _)

end Prep

open Prep in
/-- Inhabitant of `AlgebraicCellComplex.Hom`: the cellular inclusion of the `0`-skeleton (a
point) into the circle.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def skeletonInclusion_prepWitness :
    AlgebraicCellComplex.Hom.{u} pointCellComplex circleCellComplex_prepWitness where
  stratum := skeletonInclusionStratum
  comm _ := rfl

/-- The circle complex is not the point complex: its stratum `1` carries a `1`-cell. -/
theorem nonempty_circleCellComplex_cells_one :
    Nonempty ((circleCellComplex_prepWitness.{u}.stratum 1).cells 1) :=
  ⟨PUnit.unit⟩

end TopCat.AlgebraicCellComplex.Sanity

