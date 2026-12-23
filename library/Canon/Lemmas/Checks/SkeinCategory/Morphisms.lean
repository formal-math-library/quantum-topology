/-
The morphisms of the skein category of a surface are diagrams modulo relations.
-/
import Canon.Lemmas.Checks.SkeinCategory.Laws
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.StackRelation

/-!
# The morphisms of the skein category of a surface

The skein category sets to zero the composites of relators with arbitrary morphisms. Every two
composable diagrams have a stack, and the stacks of a relation in a cube are a relation in a cube.
So the relators between two boundaries suffice: over a Hausdorff surface the morphisms are the
linear combinations of diagrams modulo isotopy and the relations in cubes.

## Main statements

* `Checks.SkeinCategory.proj_map_eq_zero_iff`: the morphisms set to zero are the combinations of
  relators, without composites.
* `Checks.SkeinCategory.ker_linearCombination_homMk`: the morphisms are the diagrams modulo isotopy
  and the relations in cubes.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The linear combinations of diagrams that are zero in the category of ribbon diagrams over a
Hausdorff surface are those of the differences of two isomorphic diagrams. -/
theorem mem_span_of_linearCombination_toHom_eq_zero [T2Space M] {r : SurfaceDiagram U X Y →₀ k}
    (hr : Finsupp.linearCombination k (fun T : SurfaceDiagram U X Y => T.toHom k) r = 0) :
    r ∈ Submodule.span k {r | ∃ T T' : SurfaceDiagram U X Y, T.Isomorphic T' ∧
      r = Finsupp.single T 1 - Finsupp.single T' 1} := by
  have hout : ∀ t : SurfaceDiagram U X Y →₀ k,
      t - Finsupp.mapDomain (Quot.out ∘ Quot.mk SurfaceDiagram.Isomorphic) t ∈
        Submodule.span k {r | ∃ T T' : SurfaceDiagram U X Y, T.Isomorphic T' ∧
          r = Finsupp.single T 1 - Finsupp.single T' 1} := fun t => by
    induction t using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, sub_zero]; exact Submodule.zero_mem _
    | add t t' h h' =>
      rw [Finsupp.mapDomain_add, add_sub_add_comm]
      exact Submodule.add_mem _ h h'
    | single T a =>
      have h : T.Isomorphic (Quot.mk SurfaceDiagram.Isomorphic T).out :=
        (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _).symm)
      rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one T, ← Finsupp.smul_single_one _ a,
        ← smul_sub]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_, _, h, rfl⟩)
  obtain ⟨b, hb⟩ := exists_basis_toHom k X Y
  have e : Finsupp.linearCombination k (fun T : SurfaceDiagram U X Y => T.toHom k) =
      b.repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain k k (Quot.mk SurfaceDiagram.Isomorphic) :=
    Finsupp.lhom_ext fun T a => by simp [hb]
  have h0 : Finsupp.mapDomain (Quot.mk SurfaceDiagram.Isomorphic) r = 0 :=
    (LinearEquiv.map_eq_zero_iff b.repr.symm).1 ((LinearMap.congr_fun e r).symm.trans hr)
  have h := hout r
  rwa [Finsupp.mapDomain_comp, h0, Finsupp.mapDomain_zero, sub_zero] at h

variable [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A morphism of the category of ribbon diagrams is zero in the skein category exactly when it is a
linear combination of relators between the same boundaries. -/
theorem proj_map_eq_zero_iff (f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) :
    (SkeinCat.proj k θ U).map f = 0 ↔
      f ∈ Submodule.span k {g | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → SurfaceDiagram U X Y),
        SurfaceDiagram.IsCubeRelation k θ c T ∧ g = ∑ i, c i • (T i).toHom k} := by
  rw [SkeinCat.proj_map_eq_zero_iff]
  constructor
  · intro h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨A, B, n, c, T, hT, rfl⟩, a, b, rfl⟩
    have ha := SurfaceRibbonCat.mem_span_range_toHom k (fun F G => exists_isStack F G) a
    have hb := SurfaceRibbonCat.mem_span_range_toHom k (fun F G => exists_isStack F G) b
    rw [SetLike.mem_coe]
    induction ha using Submodule.span_induction with
    | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
    | add a a' _ _ iha iha' => rw [Preadditive.add_comp]; exact Submodule.add_mem _ iha iha'
    | smul r a _ iha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨F, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | zero => rw [Limits.comp_zero, Limits.comp_zero]; exact Submodule.zero_mem _
      | add b b' _ _ ihb ihb' =>
        rw [Preadditive.comp_add, Preadditive.comp_add]; exact Submodule.add_mem _ ihb ihb'
      | smul r b _ ihb =>
        rw [Linear.comp_smul, Linear.comp_smul]; exact Submodule.smul_mem _ r ihb
      | mem b hb =>
        obtain ⟨G, rfl⟩ := hb
        choose S hS using fun i => exists_isStack (T i) G
        choose H hH using fun i => exists_isStack F (S i)
        refine Submodule.subset_span ⟨n, c, H, (hT.stack_below G hS).stack_above F hH, ?_⟩
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Linear.smul_comp, Linear.comp_smul, SurfaceRibbonCat.toHom_comp_toHom k (hS i),
          SurfaceRibbonCat.toHom_comp_toHom k (hH i)]
  · refine fun h => Submodule.span_mono ?_ h
    rintro _ ⟨n, c, T, hT, rfl⟩
    exact ⟨⟨X, Y, _⟩, ⟨X, Y, n, c, T, hT, rfl⟩, 𝟙 _, 𝟙 _,
      by rw [Category.id_comp, Category.comp_id]⟩

/-- **The morphisms of the skein category are the diagrams modulo isotopy and the relations in
cubes**: a linear combination of diagrams over a Hausdorff surface is zero in the skein category
exactly when it is a linear combination of differences of two isomorphic diagrams and of
combinations of diagrams that vanish in a cube. -/
theorem ker_linearCombination_homMk [T2Space M] :
    LinearMap.ker (Finsupp.linearCombination k
        fun T : SurfaceDiagram U X Y => SkeinCat.homMk k θ T) =
      Submodule.span k ({r | ∃ T T' : SurfaceDiagram U X Y, T.Isomorphic T' ∧
          r = Finsupp.single T 1 - Finsupp.single T' 1} ∪
        {r | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → SurfaceDiagram U X Y),
          SurfaceDiagram.IsCubeRelation k θ c T ∧ r = ∑ i, Finsupp.single (T i) (c i)}) := by
  let φ : (SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) →ₗ[k]
    (SkeinCat.obj k θ X ⟶ SkeinCat.obj k θ Y) := (SkeinCat.proj k θ U).mapLinearMap k
  let L := Finsupp.linearCombination k fun T : SurfaceDiagram U X Y => T.toHom k
  have hL : Finsupp.linearCombination k (fun T : SurfaceDiagram U X Y => SkeinCat.homMk k θ T) =
      φ ∘ₗ L :=
    Finsupp.lhom_ext fun T a => by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        map_smul]
      rfl
  refine le_antisymm (fun r hr => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨s, hs, hsr⟩ : ∃ s ∈ Submodule.span k {r | ∃ (n : ℕ) (c : Fin n → k)
        (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ c T ∧
          r = ∑ i, Finsupp.single (T i) (c i)}, L s = L r := by
      rw [hL] at hr
      rw [← Submodule.mem_map, Submodule.map_span]
      refine Submodule.span_mono ?_ ((proj_map_eq_zero_iff k θ (L r)).1 hr)
      rintro _ ⟨n, c, T, hT, rfl⟩
      refine ⟨_, ⟨n, c, T, hT, rfl⟩, ?_⟩
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _
    have h0 : L (r - s) = 0 := by rw [map_sub, hsr, sub_self]
    rw [← sub_add_cancel r s, Submodule.span_union]
    exact Submodule.add_mem_sup (mem_span_of_linearCombination_toHom_eq_zero k h0) hs
  · rintro _ (⟨T, T', h, rfl⟩ | ⟨n, c, T, h, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, SkeinCat.homMk_eq_of_isomorphic k θ h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum, ← SkeinCat.sum_smul_homMk_eq_zero k θ c T h]
      exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _

end Checks.SkeinCategory

end
