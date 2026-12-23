import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Segal's `Γ`-space `C(U)` of orthogonal subspaces

For a complex inner product space `U`, the functor `C(U)` from finite based sets to based spaces
whose value at `A` is the space of families, indexed by the elements of `A` other than the
basepoint, of finite-dimensional, pairwise orthogonal subspaces of `U`; a based map sums the
subspaces over its fibres.
-/

universe u

noncomputable section

open CategoryTheory

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℂ U]

namespace TopCat.orthogonalSubspaces

/-- The points of `C(U, A)`, for the set `ι` of the elements of `A` other than the basepoint: the
families `(E_a)`, `a ∈ ι`, of finite-dimensional, pairwise orthogonal subspaces of `U`. -/
def Family (ι : Type u) : Type u :=
  {E : ι → Submodule ℂ U //
    (∀ a, FiniteDimensional ℂ (E a)) ∧ Pairwise fun a a' => E a ⟂ E a'}

namespace Family

variable {U} {ι κ μ : Type u}

/-- The subspace `E_a` of a family. -/
def space (E : Family U ι) (a : ι) : Submodule ℂ U := E.1 a

instance finiteDimensional_space (E : Family U ι) (a : ι) : FiniteDimensional ℂ (E.space a) :=
  E.2.1 a

/-- The subspace `E_a` of a family as a point of a Grassmannian of `U`, given by its orthogonal
projection, an operator on `U`. -/
def projection (E : Family U ι) (a : ι) : U →L[ℂ] U :=
  haveI := FiniteDimensional.complete ℂ (E.space a)
  (E.space a).starProjection

/-- The topology of `C(U, A)`, that of a subspace of a product of Grassmannians of `U`: on the
families that lie in one finite-dimensional subspace `W` of `U` it is induced by the orthogonal
projections (with the operator norm), and a set of families is open when, for every such `W`, its
families in `W` form an open set of these. -/
instance instTopologicalSpace : TopologicalSpace (Family U ι) :=
  ⨆ W : {W : Submodule ℂ U // FiniteDimensional ℂ W},
    TopologicalSpace.coinduced
      (Subtype.val : {E : Family U ι // ∀ a, E.space a ≤ W.1} → Family U ι)
      (TopologicalSpace.induced (fun E a => E.1.projection a)
        (inferInstance : TopologicalSpace (ι → U →L[ℂ] U)))

/-- The basepoint of `C(U, A)`: the family in which every subspace is zero. -/
def zero : Family U ι :=
  ⟨fun _ => ⊥, fun _ => inferInstance, fun _ _ _ => Submodule.isOrtho_bot_left⟩

/-- The map `C(U, α)` of a based map `α`, given by its values on the elements other than the
basepoint (`none` is the basepoint of the target): `(E_a) ↦ (F_b)` with `F_b = ⊕_{α a = b} E_a`,
so the subspaces that `α` sends to the basepoint are dropped. -/
def push [Finite ι] (α : ι → Option κ) (E : Family U ι) : Family U κ :=
  ⟨fun b => ⨆ a : {a // α a = some b}, E.space a,
    fun _ => Submodule.finiteDimensional_iSup _,
    fun _ _ h => Submodule.isOrtho_iSup_left.2 fun a => Submodule.isOrtho_iSup_right.2 fun a' =>
      E.2.2 fun ha => h (Option.some_injective _ (a.2.symm.trans ((congrArg α ha).trans a'.2)))⟩

/-- `C(U, α)` preserves the basepoints. -/
theorem push_zero [Finite ι] (α : ι → Option κ) : (zero (U := U)).push α = zero :=
  Subtype.ext (funext fun _ => iSup_eq_bot.2 fun _ => rfl)

/-- The identity map induces the identity of `C(U, A)`. -/
theorem push_some [Finite ι] (E : Family U ι) : E.push some = E :=
  Subtype.ext (funext fun b => le_antisymm
    (iSup_le fun a => by
      obtain ⟨a, ha⟩ := a
      cases Option.some_injective _ ha
      exact le_rfl)
    (le_iSup_of_le (f := fun a : {a // some a = some b} => E.space a) ⟨b, rfl⟩ le_rfl))

/-- `C(U, –)` respects composition; the composite of the partial maps `α`, `β` is
`fun a => (α a).bind β`. -/
theorem push_push [Finite ι] [Finite κ] (α : ι → Option κ) (β : κ → Option μ) (E : Family U ι) :
    (E.push α).push β = E.push fun a => (α a).bind β := by
  refine Subtype.ext (funext fun c => le_antisymm (iSup_le fun b => ?_) (iSup_le fun a => ?_))
  · exact iSup_le fun a => le_iSup_of_le (f := fun a : {a // (α a).bind β = some c} =>
      E.space a) ⟨a.1, by rw [a.2]; exact b.2⟩ le_rfl
  · obtain ⟨b, hb, hbc⟩ := Option.bind_eq_some_iff.1 a.2
    exact le_iSup_of_le (f := fun b : {b // β b = some c} => (E.push α).space b) ⟨b, hbc⟩
      (le_iSup_of_le (f := fun a : {a // α a = some b} => E.space a) ⟨a.1, hb⟩ le_rfl)

/-- The orthogonal projection onto a member of `C(U, α) E` is the sum of the projections onto the
members of `E` over the fibre of `α`. -/
theorem projection_push [Finite ι] (α : ι → Option κ) (E : Family U ι) (b : κ)
    [Fintype {a // α a = some b}] :
    (E.push α).projection b = ∑ a : {a // α a = some b}, E.projection a.1 := by
  classical
  refine ContinuousLinearMap.ext fun x => ?_
  rw [sum_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem_iSup fun a => Submodule.starProjection_apply_mem _ x) ?_
  change x - _ ∈ (⨆ a : {a // α a = some b}, E.space a)ᗮ
  rw [← Submodule.iInf_orthogonal]
  refine (Submodule.mem_iInf _).2 fun a₀ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), ← sub_sub]
  refine Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal x)
    (Submodule.sum_mem _ fun a ha => ?_)
  have hE : E.space a.1 ⟂ E.space a₀.1 :=
    E.2.2 fun h => (Finset.mem_erase.1 ha).1 (Subtype.ext h)
  exact hE (Submodule.starProjection_apply_mem _ x)

/-- The map `C(U, α)` is continuous. -/
theorem continuous_push [Finite ι] (α : ι → Option κ) : Continuous (push (U := U) α) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t : TopologicalSpace {E : Family U ι // ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  let t' : TopologicalSpace {E : Family U κ // ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  have h1 : Continuous (Subtype.val : {E : Family U κ // ∀ a, E.space a ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have hW : ∀ (E : {E : Family U ι // ∀ a, E.space a ≤ W.1}) b,
      (E.1.push α).space b ≤ W.1 := fun E b => iSup_le fun a => E.2 a.1
  have h2 : Continuous fun E : {E : Family U ι // ∀ a, E.space a ≤ W.1} =>
      (⟨E.1.push α, hW E⟩ : {E : Family U κ // ∀ a, E.space a ≤ W.1}) := by
    refine continuous_induced_rng.2 (continuous_pi fun b => ?_)
    have := Fintype.ofFinite {a // α a = some b}
    have h0 : (fun E : {E : Family U ι // ∀ a, E.space a ≤ W.1} =>
        (E.1.push α).projection b) =
        fun E => ∑ a : {a // α a = some b}, E.1.projection a.1 :=
      funext fun E => projection_push α E.1 b
    refine h0 ▸ continuous_finsetSum _ fun a _ => ?_
    exact (continuous_apply a.1).comp (continuous_induced_dom (f := fun (E :
      {E : Family U ι // ∀ a, E.space a ≤ W.1}) a => E.1.projection a))
  exact h1.comp h2

open scoped Classical in
/-- The partial map that a based map `α : A → B` induces on the elements other than the
basepoints: `none` at the elements that `α` sends to the basepoint of `B`. -/
def restrict {A B : Pointed.{u}} (α : A ⟶ B) :
    {a : A // a ≠ A.point} → Option {b : B // b ≠ B.point} :=
  fun a => if h : α.toFun a.1 = B.point then none else some ⟨α.toFun a.1, h⟩

/-- The identity map induces the total map `some`. -/
theorem restrict_id (A : Pointed.{u}) : restrict (𝟙 A) = some :=
  funext fun a => dif_neg a.2

/-- The partial map of a composite is the composite of the partial maps. -/
theorem restrict_comp {A B C : Pointed.{u}} (α : A ⟶ B) (β : B ⟶ C) :
    restrict (α ≫ β) = fun a => (restrict α a).bind (restrict β) := by
  funext a
  by_cases h : α.toFun a.1 = B.point
  · have h' : (α ≫ β).toFun a.1 = C.point := (congrArg β.toFun h).trans β.map_point
    simp only [restrict, dif_pos h, dif_pos h', Option.bind_none]
  · simp only [restrict, dif_neg h, Option.bind_some]
    rfl

end Family

end TopCat.orthogonalSubspaces

open TopCat.orthogonalSubspaces in
/-- Segal's **`Γ`-space `C(U)` of orthogonal subspaces** of a complex inner product space `U`:
the functor from finite based sets to based spaces (spaces under the point) that sends `A` to
the space `C(U, A)` of families `(E_a)`, indexed by the elements of `A` other than the basepoint,
of finite-dimensional, pairwise orthogonal subspaces of `U`, based at the family of zero
subspaces, and a based map `α : A → B` to the map `(E_a) ↦ (F_b)` with `F_b = ⊕_{α a = b} E_a`.
The value `C(U, K)` of its prolongation at a based space `K`, given by the coend formula, is
`TopCat.labelledConfiguration`.

See more: schwede-global-homotopy-theory p.645
See more: schwede-symmetric-spectra p.21
See more: schwede-global-homotopy-theory p.645
Convention: `U`: any complex inner product space (source: countable dimension). `C(U, A)` has the colimit topology over the finite-dimensional `W ≤ U` of the families in `W`, topologised by their projections (operator norm). Based spaces: spaces under the point. `C(U, K)` is `TopCat.labelledConfiguration`. -/
def TopCat.orthogonalSubspaces :
    ObjectProperty.FullSubcategory (fun A : Pointed.{u} => Finite A) ⥤
      Under (TopCat.of PUnit.{u + 1}) where
  obj A := Under.mk (Y := TopCat.of (Family U {a : A.obj // a ≠ A.obj.point}))
    (TopCat.ofHom (ContinuousMap.const _ Family.zero))
  map {A B} α :=
    have : Finite A.obj := A.property
    Under.homMk (TopCat.ofHom ⟨Family.push (Family.restrict α.hom), Family.continuous_push _⟩)
      (by ext; exact Family.push_zero _)
  map_id A := by
    have : Finite A.obj := A.property
    ext E
    exact (congrArg (fun α => Family.push α E) (Family.restrict_id A.obj)).trans
      (Family.push_some E)
  map_comp {A B C} α β := by
    have : Finite A.obj := A.property
    have : Finite B.obj := B.property
    ext E
    exact (congrArg (fun γ => Family.push γ E) (Family.restrict_comp α.hom β.hom)).trans
      (Family.push_push _ _ E).symm
