/-
The space of actions of the group of order two on a spectrum.
-/
import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar
import Mathlib.Topology.Instances.ZMod

/-!
# The space of `ℤ/2`-actions on a spectrum

Freed and Hopkins say what an action of the group `ℤ/2` on a spectrum `X` is up to homotopy: a
map of spaces from the classifying space `Bℤ/2` to the classifying space `B hAut(X)` of the
monoid of the self homotopy equivalences of `X`. These maps form a space, the space of
`ℤ/2`-actions on `X`.

* `CoordinateFree.Spectrum.Homotopic f g`: two maps of spectra are homotopic.
* `CoordinateFree.Spectrum.HomotopyAut X`: the monoid `hAut(X)` of the self homotopy
  equivalences of a spectrum, with its topology.
* `CoordinateFree.Spectrum.ZTwoActionSpace X`: the space of `ℤ/2`-actions on `X`.
-/

universe u v

open CategoryTheory

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Two maps of spectra `f, g : X ⟶ Y` are homotopic: there are maps of spectra `h t`, one for
every `t` in the unit interval, with `h 0 = f` and `h 1 = g`, such that on every level `V` the
map `(t, x) ↦ (h t)_V x` is continuous. Such a family is a map of spectra `X ∧ I₊ ⟶ Y`. -/
def Homotopic {X Y : Spectrum.{u, v} A} (f g : X ⟶ Y) : Prop :=
  ∃ h : unitInterval → (X ⟶ Y), h 0 = f ∧ h 1 = g ∧
    ∀ V : A, Continuous fun p : unitInterval × X.obj.space V => (h p.1).hom.map V p.2

namespace Homotopic

variable {X Y Z : Spectrum.{u, v} A}

/-- A map of spectra is homotopic to itself. -/
protected theorem refl (f : X ⟶ Y) : Homotopic f f :=
  ⟨fun _ => f, rfl, rfl, fun V => (f.hom.map V).continuous.comp continuous_snd⟩

/-- A homotopy of maps of spectra can be run backwards. -/
protected theorem symm {f g : X ⟶ Y} (h₁ : Homotopic f g) : Homotopic g f := by
  obtain ⟨h, h0, h1, hc⟩ := h₁
  exact ⟨fun t => h (unitInterval.symm t), (congrArg h unitInterval.symm_zero).trans h1,
    (congrArg h unitInterval.symm_one).trans h0,
    fun V => (hc V).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩

/-- Homotopies of maps of spectra can be run one after the other. -/
protected theorem trans {f g k : X ⟶ Y} (h₁ : Homotopic f g) (h₂ : Homotopic g k) :
    Homotopic f k := by
  obtain ⟨h, h0, h1, hc⟩ := h₁
  obtain ⟨h', h0', h1', hc'⟩ := h₂
  let F : ∀ V : A, ContinuousMap.Homotopy (f.hom.map V) (g.hom.map V) := fun V =>
    { toFun := fun p => (h p.1).hom.map V p.2
      continuous_toFun := hc V
      map_zero_left := fun x => by rw [h0]
      map_one_left := fun x => by rw [h1] }
  let G : ∀ V : A, ContinuousMap.Homotopy (g.hom.map V) (k.hom.map V) := fun V =>
    { toFun := fun p => (h' p.1).hom.map V p.2
      continuous_toFun := hc' V
      map_zero_left := fun x => by rw [h0']
      map_one_left := fun x => by rw [h1'] }
  have key : ∀ V : A, (fun p : unitInterval × X.obj.space V =>
      (if ht : (p.1 : ℝ) ≤ 1 / 2 then
        h ⟨2 * p.1, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨unitInterval.nonneg p.1, ht⟩⟩
      else h' ⟨2 * p.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 ht).le, unitInterval.le_one p.1⟩⟩).hom.map V p.2) =
      ⇑((F V).trans (G V)) := fun V => funext fun p => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> rfl
  refine ⟨fun t => if ht : (t : ℝ) ≤ 1 / 2 then
      h ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨unitInterval.nonneg t, ht⟩⟩
    else h' ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ht).le, unitInterval.le_one t⟩⟩, ?_, ?_, fun V => ?_⟩
  · have h2 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    exact (dif_pos h2).trans ((congrArg h (Subtype.ext (by norm_num))).trans h0)
  · have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    exact (dif_neg h2).trans ((congrArg h' (Subtype.ext (by norm_num))).trans h1')
  · rw [key V]
    exact ((F V).trans (G V)).continuous

/-- Composites of homotopic maps of spectra are homotopic. -/
protected theorem comp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : Homotopic f f')
    (hg : Homotopic g g') : Homotopic (f ≫ g) (f' ≫ g') := by
  obtain ⟨h, h0, h1, hc⟩ := hf
  obtain ⟨k, k0, k1, kc⟩ := hg
  exact ⟨fun t => h t ≫ k t, congrArg₂ (· ≫ ·) h0 k0, congrArg₂ (· ≫ ·) h1 k1,
    fun V => (kc V).comp (continuous_fst.prodMk (hc V))⟩

end Homotopic

/-- The self homotopy equivalences of a spectrum `X`: the maps of spectra `f : X ⟶ X` with a
map `g : X ⟶ X` such that both composites are homotopic to the identity. -/
def HomotopyAut (X : Spectrum.{u, v} A) : Type (max u v) :=
  {f : X ⟶ X // ∃ g : X ⟶ X, Homotopic (f ≫ g) (𝟙 X) ∧ Homotopic (g ≫ f) (𝟙 X)}

namespace HomotopyAut

variable {X : Spectrum.{u, v} A}

/-- The monoid `hAut(X)`: the self homotopy equivalences are multiplied by composition,
`(f * g)_V x = f_V (g_V x)`, and the unit is the identity. -/
instance : Monoid (HomotopyAut X) where
  mul f g := ⟨g.1 ≫ f.1, by
    obtain ⟨f', hf, hf'⟩ := f.2
    obtain ⟨g', hg, hg'⟩ := g.2
    refine ⟨f' ≫ g', ?_, ?_⟩
    · have h := (Homotopic.refl g.1).comp ((hf.comp (Homotopic.refl g')))
      rw [Category.id_comp] at h
      have e : (g.1 ≫ f.1) ≫ f' ≫ g' = g.1 ≫ (f.1 ≫ f') ≫ g' := by
        simp only [Category.assoc]
      rw [e]
      exact h.trans hg
    · have h := (Homotopic.refl f').comp ((hg'.comp (Homotopic.refl f.1)))
      rw [Category.id_comp] at h
      have e : (f' ≫ g') ≫ g.1 ≫ f.1 = f' ≫ (g' ≫ g.1) ≫ f.1 := by
        simp only [Category.assoc]
      rw [e]
      exact h.trans hf'⟩
  one := ⟨𝟙 X, 𝟙 X, by rw [Category.comp_id]; exact Homotopic.refl _,
    by rw [Category.comp_id]; exact Homotopic.refl _⟩
  mul_assoc f g h := Subtype.ext (Category.assoc _ _ _).symm
  one_mul f := Subtype.ext (Category.comp_id _)
  mul_one f := Subtype.ext (Category.id_comp _)

/-- The topology of `hAut(X)`: that of a subspace of the maps of spectra `X ⟶ X`, which carry
the topology induced from the product over the levels `V` of the mapping spaces
`C(X_V, X_V)` with the compact-open topology. -/
instance instTopologicalSpace : TopologicalSpace (HomotopyAut X) :=
  instTopologicalSpaceSubtype

end HomotopyAut

/-- The space of `ℤ/2`-actions on a spectrum `X`: the space of the maps
`Bℤ/2 → B hAut(X)`, from the classifying space of the cyclic group `ℤ/2` of order two to the
classifying space of the monoid `hAut(X)` of the self homotopy equivalences of `X`, multiplied
by composition.

A spectrum is a coordinate-free spectrum `CoordinateFree.Spectrum`, indexed on an indexing set
`A` of a real inner product space; its self homotopy equivalences are the maps of spectra
`X ⟶ X` with an inverse up to homotopy of maps of spectra (`CoordinateFree.Spectrum.Homotopic`),
and they form the monoid `CoordinateFree.Spectrum.HomotopyAut X`, a subspace of the space of
the maps of spectra. Both classifying spaces are `Monoid.classifyingSpace`, the realisation of
the bar construction, the group `ℤ/2` being discrete; the maps are the continuous maps, with the
compact-open topology, and no base point is kept.

See more: freed-hopkins-reflection-positivity-invertible-phases p.48
Convention: a spectrum is a coordinate-free spectrum on any indexing set; `hAut(X)` has the topology of a subspace of the maps of spectra (compact-open on every level) and `B` is the thin realisation of the bar construction; the space of actions has the compact-open topology. -/
noncomputable def ZTwoActionSpace (X : Spectrum.{u, v} A) : TopCat.{max u v} :=
  TopCat.of C(Monoid.classifyingSpace (Multiplicative (ZMod 2)),
    Monoid.classifyingSpace (HomotopyAut X))

namespace ZTwoActionSpace

variable {X : Spectrum.{u, v} A}

/-- A `ℤ/2`-action on a spectrum is applied to the points of `Bℤ/2`, as the map it is. -/
instance : FunLike (ZTwoActionSpace X) (Monoid.classifyingSpace (Multiplicative (ZMod 2)))
    (Monoid.classifyingSpace (HomotopyAut X)) :=
  inferInstanceAs (FunLike C(_, _) _ _)

/-- A `ℤ/2`-action on a spectrum is a continuous map. -/
protected theorem continuous (a : ZTwoActionSpace X) : Continuous a :=
  ContinuousMap.continuous (show C(_, _) from a)

end ZTwoActionSpace

end CoordinateFree.Spectrum
