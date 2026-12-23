/-
The universal cover of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Canon.Lemmas.PL.SelectionAlgebra

/-!
# The universal cover of a disc times a torus

The coordinates in `S` are those of the torus, the others run through the unit interval.

## Main definitions

* `KirbySiebenmann.strip S`: the universal cover of the disc times the torus.
* `KirbySiebenmann.toStrip S`: the retraction of the whole space to it.
* `KirbySiebenmann.extendStrip`: homeomorphisms of the strip that fix its boundary, extended by the
  identity.
-/

open Set Topology

noncomputable section

namespace KirbySiebenmann

variable {ι : Type*} {S : Set ι}

/-- The universal cover of a disc times a torus: the coordinates outside `S` lie in the unit
interval. -/
def strip (S : Set ι) : Set (ι → ℝ) := {x | ∀ i ∉ S, x i ∈ Icc (0 : ℝ) 1}

open Classical in
/-- The retraction of the whole space to the strip. -/
def toStrip (S : Set ι) (x : ι → ℝ) : strip S :=
  ⟨fun i => if i ∈ S then x i else projIcc (0 : ℝ) 1 zero_le_one (x i), fun i hi => by
    simp only [if_neg hi, Subtype.coe_prop]⟩

/-- The retraction fixes the points of the strip. -/
theorem toStrip_coe (x : strip S) : toStrip S x = x := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i ∈ S
  · simp [toStrip, hi]
  · simp [toStrip, hi, projIcc_of_mem zero_le_one (x.2 i hi)]

/-- The retraction is continuous. -/
theorem continuous_toStrip : Continuous (toStrip S) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases hi : i ∈ S
  · simpa [hi] using continuous_apply i
  · simp only [hi, if_false]
    exact continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply i))

/-- A point outside the strip retracts to the boundary of the disc. -/
theorem exists_toStrip_notMem {x : ι → ℝ} (hx : ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1) :
    ∃ i ∉ S, (toStrip S x : ι → ℝ) i ∉ Ioo (0 : ℝ) 1 := by
  obtain ⟨i, hi, h⟩ := hx
  refine ⟨i, hi, ?_⟩
  rcases le_or_gt (x i) 0 with h0 | h0
  · simp [toStrip, hi, projIcc_of_le_left zero_le_one h0]
  · simp [toStrip, hi, projIcc_of_right_le zero_le_one (le_of_not_gt fun h1 => h ⟨h0, h1⟩)]

/-- The retraction to the unit interval keeps functions piecewise linear. -/
theorem _root_.PL.IsAffineSelectionAt.projIcc {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    [Module ℝ V] {κ : X → V} {f : X → ℝ} {x : X} (hf : PL.IsAffineSelectionAt κ f x) :
    PL.IsAffineSelectionAt κ (fun y => (Set.projIcc (0 : ℝ) 1 zero_le_one (f y) : ℝ)) x :=
  (PL.isAffineSelectionAt_const 0).max ((PL.isAffineSelectionAt_const 1).min hf)

/-- The retraction is piecewise linear. -/
theorem isAffineSelectionAt_toStrip [Finite ι] (x : ι → ℝ) :
    PL.IsAffineSelectionAt id (fun y => (toStrip S y : ι → ℝ)) x := .pi fun i => by
  have h : PL.IsAffineSelectionAt id (fun y : ι → ℝ => y i) x :=
    PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.proj i) (.of_forall fun _ => rfl)
  by_cases hi : i ∈ S <;> simp only [toStrip, hi, if_true, if_false]
  exacts [h, h.projIcc]

/-- The homeomorphisms of the group preserve the strip. -/
theorem apply_mem_strip [Finite ι] {f : (ι → ℝ) ≃ₜ (ι → ℝ)} (hf : f ∈ torusGroup S) {x : ι → ℝ}
    (hx : x ∈ strip S) : f x ∈ strip S := fun i hi => by
  by_contra h
  have h1 : f (f x) = f x := hf.2.2 _ i hi fun h' => h (Ioo_subset_Icc_self h')
  exact h (by rw [f.injective h1]; exact hx i hi)

/-- A map of the strip to itself, extended by the identity if it fixes the boundary. -/
def extendMap (g : strip S → strip S) (x : ι → ℝ) : ι → ℝ := x - toStrip S x + g (toStrip S x)

/-- The extension agrees with the map on the strip. -/
theorem extendMap_coe (g : strip S → strip S) (x : strip S) : extendMap g x = g x := by
  rw [extendMap, toStrip_coe, sub_self, zero_add]

/-- The maps of the strip that fix the boundary of the disc. -/
def FixesBoundary (g : strip S → strip S) : Prop :=
  ∀ x : strip S, (∃ i ∉ S, (x : ι → ℝ) i ∉ Ioo (0 : ℝ) 1) → g x = x

/-- The extension is the identity off the interior of the strip. -/
theorem FixesBoundary.extendMap_of_exists {g : strip S → strip S} (hg : FixesBoundary g) {x : ι → ℝ}
    (hx : ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1) : extendMap g x = x := by
  rw [extendMap, hg _ (exists_toStrip_notMem hx), sub_add_cancel]

/-- A point off the strip has a coordinate outside the open unit interval. -/
theorem exists_notMem_Ioo {x : ι → ℝ} (hx : x ∉ strip S) : ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1 := by
  by_contra! h
  exact hx fun i hi => Ioo_subset_Icc_self (h i hi)

/-- Extensions compose. -/
theorem FixesBoundary.extendMap_comp {g h : strip S → strip S} (hg : FixesBoundary g)
    (hh : FixesBoundary h) (x : ι → ℝ) : extendMap g (extendMap h x) = extendMap (g ∘ h) x := by
  by_cases hx : x ∈ strip S
  · lift x to strip S using hx
    rw [extendMap_coe, extendMap_coe, extendMap_coe, Function.comp_apply]
  · have h1 := exists_notMem_Ioo hx
    rw [hh.extendMap_of_exists h1, hg.extendMap_of_exists h1]
    exact (FixesBoundary.extendMap_of_exists (g := g ∘ h)
      (fun y hy => (congrArg g (hh y hy)).trans (hg y hy)) h1).symm

/-- A homeomorphism of the strip that fixes the boundary, extended by the identity. -/
def extendStrip (e : strip S ≃ₜ strip S) (he : FixesBoundary e) : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun := extendMap e
  invFun := extendMap e.symm
  left_inv x := by
    rw [FixesBoundary.extendMap_comp (fun y hy => e.symm_apply_eq.2 (he y hy).symm) he]
    simp [extendMap]
  right_inv x := by
    rw [FixesBoundary.extendMap_comp he fun y hy => e.symm_apply_eq.2 (he y hy).symm]
    simp [extendMap]
  continuous_toFun := (continuous_id.sub (continuous_subtype_val.comp continuous_toStrip)).add
    (continuous_subtype_val.comp (e.continuous.comp continuous_toStrip))
  continuous_invFun := (continuous_id.sub (continuous_subtype_val.comp continuous_toStrip)).add
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_toStrip))

/-- The values of the extended homeomorphism. -/
@[simp] theorem extendStrip_apply (e : strip S ≃ₜ strip S) (he : FixesBoundary e) (x : ι → ℝ) :
    extendStrip e he x = extendMap e x := rfl

end KirbySiebenmann

end
