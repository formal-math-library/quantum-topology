/-
The rest of a world sheet cut along a circle as a part of both sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart

/-!
# The rest of a cut as a part

What is left of a world sheet cut along a circle identifies the complement of the circle with an
open part of the cut sheet which holds the boundary, with the old insertions.

## Main definitions

* `DefectTQFT.FRS.CircleCut.sheetPart`: this identification.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- The circle that is cut has no boundary points. -/
theorem IsCircleCollar.boundary_notMem (hf : IsCircleCollar X f ε) {x : X.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary X.carrier) : x ∉ f '' equator := fun ⟨p, hp, e⟩ =>
  disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hf.interior ⟨p,
    show p ∈ equatorialAnnulus ε from ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩, e⟩) hx

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ') (hf : IsCircleCollar X f ε)

include hf in
theorem exists_restPart : ∃ P : OpenPartialHomeomorph X.carrier Y.sheet.carrier,
    P.source = (f '' equator)ᶜ ∧ P.target = Y.rest '' (f '' equator)ᶜ ∧ ⇑P = Y.rest ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ P P.source ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ P.symm P.target :=
  have : Nonempty X.carrier := ⟨f 0⟩
  DefectTQFT.exists_openPartialHomeomorph_of_injOn hf.isClosed_circle.isOpen_compl
    (fun _ hx => Y.isLocalDiffeomorphAt_rest hf hx) Y.rest_injOn

/-- The rest as a partial homeomorphism. -/
def restPart : OpenPartialHomeomorph X.carrier Y.sheet.carrier :=
  (Y.exists_restPart hf).choose

theorem restPart_source : (Y.restPart hf).source = (f '' equator)ᶜ :=
  (Y.exists_restPart hf).choose_spec.1

theorem restPart_target : (Y.restPart hf).target = Y.rest '' (f '' equator)ᶜ :=
  (Y.exists_restPart hf).choose_spec.2.1

@[simp]
theorem coe_restPart : ⇑(Y.restPart hf) = Y.rest :=
  (Y.exists_restPart hf).choose_spec.2.2.1

theorem isSmoothPart_restPart : Net.IsSmoothPart (Y.restPart hf) :=
  ⟨(Y.exists_restPart hf).choose_spec.2.2.2.1, (Y.exists_restPart hf).choose_spec.2.2.2.2⟩

include hf in
theorem boundary_subset_restPart_source :
    (𝓡∂ 2).boundary X.carrier ⊆ (Y.restPart hf).source := fun x hx => by
  rw [restPart_source]
  exact hf.boundary_notMem hx

include hf in
theorem boundary_subset_restPart_target :
    (𝓡∂ 2).boundary Y.sheet.carrier ⊆ (Y.restPart hf).target := fun y hy => by
  rw [restPart_target]
  rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
  · exact mem_image_of_mem _ hx
  · exact absurd hy
      (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Y.cap_positive b p hp).1)

/-- The rest of a cut as a part of both sheets, with the old insertions. -/
def sheetPart : SheetPart X Y.sheet where
  toPart := Y.restPart hf
  isSmoothPart := Y.isSmoothPart_restPart hf
  preserves x hx := by
    rw [coe_restPart]
    exact (Y.rest_smooth x (by rwa [restPart_source] at hx)).2.1
  boundary_source := Y.boundary_subset_restPart_source hf
  boundary_iff x hx := by
    rw [coe_restPart]
    exact (Y.rest_smooth x (by rwa [restPart_source] at hx)).2.2
  boundary_target := Y.boundary_subset_restPart_target hf
  bulk b := Y.bulkEquiv (Sum.inl b)
  bulk_injective := Y.bulkEquiv.injective.comp Sum.inl_injective
  bulk_source b := by
    rw [restPart_source]
    exact hf.bulk_notMem b
  bulk_pt b := by
    rw [coe_restPart]
    exact (Y.bulk_old b).1
  bulk_vec b := by
    rw [coe_restPart]
    exact (Y.bulk_old b).2.1
  bulk_left b := (Y.bulk_old b).2.2.1
  bulk_right b := (Y.bulk_old b).2.2.2.1
  bulk_field b := (Y.bulk_old b).2.2.2.2
  bdry := Y.bdryEquiv.subtypeEquiv fun b => iff_of_true
    (Y.boundary_subset_restPart_source hf (X.bdryPt_boundary b))
    (Y.boundary_subset_restPart_target hf (Y.sheet.bdryPt_boundary _))
  bdry_pt b := by
    rw [coe_restPart]
    exact (Y.bdry_old b.1).1
  bdry_vec b := by
    rw [coe_restPart]
    exact (Y.bdry_old b.1).2.1
  bdry_colour b := (Y.bdry_old b.1).2.2.1
  bdry_source b := (Y.bdry_old b.1).2.2.2.1
  bdry_target b := (Y.bdry_old b.1).2.2.2.2.1
  bdry_field b := (Y.bdry_old b.1).2.2.2.2.2
  segment x y _ h := Y.segment_old x y (by rwa [coe_restPart] at h)

/-- A new insertion is not carried. -/
theorem bulkEquiv_inr_notMem_range (b : Bool) :
    Y.bulkEquiv (Sum.inr b) ∉ range (Y.sheetPart hf).bulk := fun ⟨_, h⟩ =>
  Sum.inl_ne_inr (Y.bulkEquiv.injective h)

/-- Doubles with equal heights on the rest and marks on proportional vectors correspond. -/
theorem sheetPart_matches [RightRigidCategory C] {D : Double X} {D' : Double Y.sheet}
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (hm : ∀ b, ∀ m' ∈ D'.surface.marks,
      (D'.incl m'.pt).1 = Y.sheet.bulkPt (Y.bulkEquiv (Sum.inl b)) →
      ∃ m ∈ D.surface.marks, D.incl m.pt = (X.bulkPt b, (D'.incl m'.pt).2) ∧ ∃ c > (0 : ℝ),
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) m'.pt m'.vec :
          EuclideanSpace ℝ (Fin 2)) =
        c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bulkPt b)
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec) :
            EuclideanSpace ℝ (Fin 2))) :
    (Y.sheetPart hf).toSheetPatch.Matches D D' where
  height x hx := by
    show D'.height (Y.restPart hf x) = _
    rw [coe_restPart]
    exact hh x (by rwa [sheetPart, restPart_source] at hx)
  marks b m' h h' := by
    show ∃ m ∈ D.surface.marks, _
    rw [show ⇑(Y.sheetPart hf).toPart = Y.rest from Y.coe_restPart hf]
    exact hm b m' h h'

end CircleCut

end DefectTQFT.FRS

end
