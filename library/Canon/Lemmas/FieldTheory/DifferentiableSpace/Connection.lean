/-
The flat connection of a convenient vector space.
-/
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Derivation
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Maps
import Canon.Lemmas.FieldTheory.SmoothBilinear

/-!
# Convenient vector spaces are differentiable vector spaces

The smooth maps to a convenient vector space can be differentiated along vector fields.  This is a
flat connection on the sheaf of smooth maps.

## Main definitions

* `DifferentiableSpace.differentiation`: the flat connection of a convenient vector space.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DifferentiableSpace

universe v

variable {ι : Type*} {E : Type v} [AddCommGroup E] [Module ℝ E] {l : ι → Module.Dual ℝ E}
  {M N : SmallSmoothManifoldCat}

section Derivative

variable (hE : IsConvenientOn (fun i (x : E) => l i x) univ)
include hE

theorem eq_of_component {s t : Sections (smoothMaps l) M} (h : ∀ i, component i s = component i t) :
    s = t :=
  value_ext fun p => sub_eq_zero.1 (hE.eq_zero _ trivial fun i => by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (h i) p)

/-- **Smooth maps to a convenient vector space have derivatives** along vector fields. -/
theorem exists_derivative (X : Derivation ℝ (Functions M) (Functions M))
    (s : Sections (smoothMaps l) M) :
    ∃ t : Sections (smoothMaps l) M, ∀ i, component i t = X (component i s) := by
  have h (p : M) : ∃ a : E, ∀ i, l i a = X (component i s) p := by
    obtain ⟨γ, hγ, rfl, hX⟩ := Manifold.exists_curve_of_derivation X p
    obtain ⟨a, -, ha⟩ := ConvenientCurves.exists_deriv hE (c := fun t => value s (γ t))
      (fun _ => trivial) (fun i => ((component i s).contMDiff.comp hγ).contDiff) 0
    exact ⟨a, fun i => (ha i).trans (hX (component i s)).symm⟩
  choose a ha using h
  exact ⟨ofValue a fun i => (X (component i s)).contMDiff.congr fun p => ha p i,
    fun i => ContMDiffMap.ext fun p => ha p i⟩

/-- The derivative of a smooth map along a vector field. -/
def derivative (X : Derivation ℝ (Functions M) (Functions M)) (s : Sections (smoothMaps l) M) :
    Sections (smoothMaps l) M :=
  (exists_derivative hE X s).choose

theorem component_derivative (X : Derivation ℝ (Functions M) (Functions M))
    (s : Sections (smoothMaps l) M) (i : ι) :
    component i (derivative hE X s) = X (component i s) :=
  (exists_derivative hE X s).choose_spec i

/-- **The flat connection of a convenient vector space**: differentiation of smooth maps. -/
def differentiation : FlatConnection (smoothMaps l) where
  nabla M :=
    { toFun X := AddMonoidHom.mk' (derivative hE X) fun s t => eq_of_component hE fun i => by
        simp only [component_derivative, map_add]
      map_add' X Y := AddMonoidHom.ext fun s => eq_of_component hE fun i => by
        simp [component_derivative]
      map_smul' a X := AddMonoidHom.ext fun s => eq_of_component hE fun i => by
        simp [component_derivative] }
  nabla_smul M X a s := eq_of_component hE fun i => by
    simp [component_derivative, add_comm, mul_comm]
  nabla_lie M X Y s := eq_of_component hE fun i => by
    simp [component_derivative, Derivation.commutator_apply]
  nabla_restrict f X k a Y h s := eq_of_component hE fun i => by
    simp [component_derivative, component_restrict, h]

end Derivative

section Subspace

variable {V : Type v} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ} {S : Set V}

/-- The subspace of a convenient vector space. -/
def carrier (h : IsConvenientOn φ S) : Submodule ℝ V where
  carrier := S
  add_mem' hx hy := h.add_mem _ hx _ hy
  zero_mem' := h.zero_mem
  smul_mem' c _ hx := h.smul_mem c _ hx

/-- The linear forms of a convenient vector space. -/
def form (h : IsConvenientOn φ S) (i : ι) : Module.Dual ℝ (carrier h) where
  toFun x := φ i x
  map_add' x y := h.map_add i _ x.2 _ y.2
  map_smul' c x := h.map_smul i c _ x.2

theorem isConvenientOn_form (h : IsConvenientOn φ S) :
    IsConvenientOn (fun i (x : carrier h) => form h i x) univ where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add i x _ y _ := map_add _ x y
  map_smul i c x _ := map_smul _ c x
  eq_zero x _ hx := Subtype.ext (h.eq_zero _ x.2 hx)
  exists_tendsto x t B _ _ hB ht hx := by
    obtain ⟨a, ha, hl⟩ := h.exists_tendsto (fun j => (x j : V)) t (Subtype.val '' B)
      (fun j => (x j).2) (by rintro _ ⟨b, -, rfl⟩; exact b.2)
      (fun i => (hB i).imp fun C hC => by rintro _ ⟨b, hb, rfl⟩; exact hC b hb) ht fun j k => by
        obtain ⟨b, hb, e⟩ := hx j k
        exact ⟨b, ⟨b, hb, rfl⟩, congrArg Subtype.val e⟩
    exact ⟨⟨a, ha⟩, trivial, hl⟩

end Subspace

end DifferentiableSpace
