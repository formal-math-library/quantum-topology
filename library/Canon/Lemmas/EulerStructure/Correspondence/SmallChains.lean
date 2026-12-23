/-
Small chains, and maps which move points near a contractible set only.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Carried
import Mathlib.Analysis.Convex.Contractible

/-!
# Small one-chains

A singular simplex of dimension one is cut into small pieces.  So every one-chain is the sum of a
boundary and of chains carried by given neighbourhoods of the points, and a map which moves only
points of a closed subset of an open set `N`, inside `N`, changes it by a boundary and a chain
carried by `N`.

## Main definitions

* `AlgebraicTopology.mapChains`: the map of the chains induced by a continuous map.

## Main results

* `AlgebraicTopology.mem_range_sup_iSup_carriedChains`: small chains.
* `AlgebraicTopology.mapChains_sub_mem`: the change of a chain by a map.
-/

universe u

open CategoryTheory Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- The map of the integral singular chains induced by a continuous map. -/
abbrev mapChains (f : C(X, Y)) (n : ℕ) : (intChains X).X n →ₗ[ℤ] (intChains Y).X n :=
  ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).f n).hom

theorem mapChains_simplexChain (f : C(X, Y)) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    mapChains f n (simplexChain σ) = simplexChain (f.comp σ) :=
  map_simplexChain f σ

theorem d_mapChains (f : C(X, Y)) (c : (intChains X).X (n + 1)) :
    ((intChains Y).d (n + 1) n).hom (mapChains f (n + 1) c) =
      mapChains f n (((intChains X).d (n + 1) n).hom c) :=
  congrArg (fun g => g.hom c) ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).comm (n + 1) n)

theorem mapChains_id (c : (intChains X).X n) : mapChains (ContinuousMap.id X) n c = c := by
  have h : mapChains (ContinuousMap.id X) n = LinearMap.id := simplexChain_linearMap_ext fun σ => by
    rw [mapChains_simplexChain]
    rfl
  rw [h, LinearMap.id_apply]

theorem mapChains_comp (g : C(Y, Z)) (f : C(X, Y)) (c : (intChains X).X n) :
    mapChains (g.comp f) n c = mapChains g n (mapChains f n c) := by
  have h : mapChains (g.comp f) n = (mapChains g n).comp (mapChains f n) :=
    simplexChain_linearMap_ext fun σ => by
      rw [LinearMap.comp_apply, mapChains_simplexChain, mapChains_simplexChain,
        mapChains_simplexChain]
      rfl
  rw [h, LinearMap.comp_apply]

/-- A map sends boundaries to boundaries. -/
theorem mapChains_mem_range (f : C(X, Y)) {c : (intChains X).X 1}
    (hc : c ∈ LinearMap.range ((intChains X).d 2 1).hom) :
    mapChains f 1 c ∈ LinearMap.range ((intChains Y).d 2 1).hom := by
  obtain ⟨w, rfl⟩ := hc
  exact ⟨mapChains f 2 w, d_mapChains f w⟩

/-- The image of a chain carried by a set is carried by the image. -/
theorem mapChains_mem_carriedChains {f : C(X, Y)} {V : Set X} {W : Set Y} (h : MapsTo f V W)
    {c : (intChains X).X n} (hc : c ∈ carriedChains V n) : mapChains f n c ∈ carriedChains W n :=
  carriedChains_le (N := (carriedChains W n).comap (mapChains f n)) (fun σ hσ => by
    rw [Submodule.mem_comap, mapChains_simplexChain]
    refine simplexChain_mem_carriedChains ?_
    rintro _ ⟨t, rfl⟩
    exact h (hσ ⟨t, rfl⟩)) hc

/-- **Small chains.**  Every one-chain is the sum of a boundary and of chains carried by given
neighbourhoods of the points. -/
theorem mem_range_sup_iSup_carriedChains {U : X → Set X} (hU : ∀ x, U x ∈ 𝓝 x)
    (c : (intChains X).X 1) :
    c ∈ LinearMap.range ((intChains X).d 2 1).hom ⊔ ⨆ x, carriedChains (U x) 1 := by
  set N := LinearMap.range ((intChains X).d 2 1).hom ⊔ ⨆ x, carriedChains (U x) 1 with hN
  suffices h : ∀ σ : C(stdSimplex ℝ (Fin 2), X), simplexChain σ ∈ N by
    induction (simplexChainBasis X 1).mem_span c using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      rw [simplexChainBasis_apply]
      exact h σ
    | zero => exact N.zero_mem
    | add x y _ _ hx hy => exact N.add_mem hx hy
    | smul a x _ hx => exact N.smul_mem a hx
  intro σ
  -- the simplex as a map of the line, and the segments in the line
  let p : ℝ → stdSimplex ℝ (Fin 2) := fun t =>
    stdSimplexHomeomorphUnitInterval.symm (projIcc 0 1 zero_le_one t)
  have hp : Continuous p := by fun_prop
  let f : C(ULift.{u} ℝ, X) := ⟨fun t => σ (p t.down), by fun_prop⟩
  have h1 : Continuous fun t : stdSimplex ℝ (Fin 2) => t 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  let seg : ℝ → ℝ → C(stdSimplex ℝ (Fin 2), ULift.{u} ℝ) := fun a b =>
    ⟨fun t => ULift.up (a + t 1 * (b - a)),
      continuous_uliftUp.comp (continuous_const.add (h1.mul continuous_const))⟩
  have hseg0 : ∀ a b, seg a b (stdSimplex.vertex 0) = ULift.up a := fun a b => by
    simp [seg]
  have hseg1 : ∀ a b, seg a b (stdSimplex.vertex 1) = ULift.up b := fun a b => by
    simp [seg]
  have hsegI : ∀ a b, a ≤ b → ∀ t, (seg a b t).down ∈ Icc a b := fun a b hab t => by
    have h2 : 0 ≤ t 1 := t.2.1 1
    have h3 : t 1 ≤ 1 := (stdSimplexHomeomorphUnitInterval t).2.2
    exact ⟨le_add_of_nonneg_right (mul_nonneg h2 (sub_nonneg.2 hab)), by
      show a + t 1 * (b - a) ≤ b
      nlinarith⟩
  have hσ : f.comp (seg 0 1) = σ := ContinuousMap.ext fun t => by
    show σ (p (0 + t 1 * (1 - 0))) = σ t
    rw [zero_add, sub_zero, mul_one]
    refine congrArg σ ((Homeomorph.symm_apply_eq _).2 ?_)
    exact projIcc_of_mem zero_le_one (stdSimplexHomeomorphUnitInterval t).2
  obtain ⟨t, ht0, ht, ⟨m, hm⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : X => (fun t : unitInterval => σ (p t)) ⁻¹' interior (U x))
    (fun x => isOpen_interior.preimage (by fun_prop)) fun s _ => mem_iUnion.2
      ⟨σ (p s), mem_interior_iff_mem_nhds.2 (hU _)⟩
  have hd : ∀ a b, ((intChains (ULift.{u} ℝ)).d 1 0).hom (simplexChain (seg a b)) =
      pointChain (ULift.up b) - pointChain (ULift.up a) := fun a b => by
    rw [d_simplexChain_one, hseg0, hseg1]
  have hsum : ((intChains (ULift.{u} ℝ)).d 1 0).hom (simplexChain (seg 0 1) -
      ∑ k ∈ Finset.range m, simplexChain (seg (t k) (t (k + 1)))) = 0 := by
    rw [map_sub, map_sum, hd]
    simp only [hd]
    rw [Finset.sum_range_sub fun k => pointChain (ULift.up (t k : ℝ)), ht0, hm m le_rfl]
    exact sub_self _
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace f _ hsum
  have h2 : simplexChain σ = ((intChains X).d 2 1).hom w +
      ∑ k ∈ Finset.range m, simplexChain (f.comp (seg (t k) (t (k + 1)))) := by
    refine eq_add_of_sub_eq (Eq.trans ?_ hw.symm)
    rw [map_sub, map_sum, mapChains_simplexChain, hσ]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (mapChains_simplexChain _ _).symm)
  rw [h2]
  refine N.add_mem (Submodule.mem_sup_left ⟨w, rfl⟩) (N.sum_mem fun k _ => ?_)
  obtain ⟨x, hx⟩ := htU k
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem x (simplexChain_mem_carriedChains ?_))
  rintro _ ⟨r, rfl⟩
  have h3 := hsegI (t k) (t (k + 1)) (ht (Nat.le_succ k)) r
  exact interior_subset (hx (a := ⟨_, (t k).2.1.trans h3.1, h3.2.trans (t (k + 1)).2.2⟩) h3)

/-- A map which moves only points of a closed subset of an open set `N`, inside `N`, changes every
one-chain by a boundary and a chain carried by `N`. -/
theorem mapChains_sub_mem {f : C(X, X)} {K N : Set X} (hK : IsClosed K) (hN : IsOpen N)
    (hKN : K ⊆ N) (hf : ∀ x ∉ K, f x = x) (hfN : MapsTo f N N) (c : (intChains X).X 1) :
    mapChains f 1 c - c ∈ LinearMap.range ((intChains X).d 2 1).hom ⊔ carriedChains N 1 := by
  classical
  let P := (LinearMap.range ((intChains X).d 2 1).hom ⊔ carriedChains N 1).comap
    (mapChains f 1 - LinearMap.id)
  have hU : ∀ x, (if x ∈ N then N else Kᶜ) ∈ 𝓝 x := fun x => by
    split_ifs with h
    · exact hN.mem_nhds h
    · exact hK.isOpen_compl.mem_nhds fun h' => h (hKN h')
  refine (sup_le (fun a ha => ?_) (iSup_le fun x => ?_) :
    LinearMap.range ((intChains X).d 2 1).hom ⊔ ⨆ x, carriedChains (if x ∈ N then N else Kᶜ) 1 ≤ P)
    (mem_range_sup_iSup_carriedChains hU c)
  · exact Submodule.mem_sup_left (sub_mem (mapChains_mem_range f ha) ha)
  · split_ifs with h
    · exact fun a ha => Submodule.mem_sup_right (sub_mem (mapChains_mem_carriedChains hfN ha) ha)
    · refine carriedChains_le fun σ hσ => ?_
      have h1 : f.comp σ = σ := ContinuousMap.ext fun t => hf _ (hσ ⟨t, rfl⟩)
      refine Submodule.mem_comap.2 ?_
      rw [LinearMap.sub_apply, LinearMap.id_apply, mapChains_simplexChain, h1, sub_self]
      exact zero_mem _

/-- A cycle which is the sum of a boundary and a chain carried by a contractible set bounds. -/
theorem mem_range_of_mem_sup_carriedChains {N : Set X} [ContractibleSpace N]
    {c : (intChains X).X 1}
    (h : c ∈ LinearMap.range ((intChains X).d 2 1).hom ⊔ carriedChains N 1)
    (hc : ((intChains X).d 1 0).hom c = 0) : c ∈ LinearMap.range ((intChains X).d 2 1).hom := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  refine add_mem ha (mem_range_of_mem_carriedChains hb ?_)
  obtain ⟨w, rfl⟩ := ha
  have h1 : ((intChains X).d 1 0).hom (((intChains X).d 2 1).hom w) = 0 :=
    congrArg (fun f => f.hom w) ((intChains X).d_comp_d 2 1 0)
  rwa [map_add, h1, zero_add] at hc

end AlgebraicTopology
