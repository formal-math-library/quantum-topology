/-
Spherical classes of simply connected spaces.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Null
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SkeletalDeformation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CocycleLabels

/-!
# Homology and homotopy in degrees two and three

In a simply connected space the singular simplices are deformed, compatibly with faces, until
their edges go to the base point.  A deformed triangle then has a class in `π₂`, this assignment
kills boundaries, and a loop of the square is the class of its two triangles; so `π₂` vanishes
when every 2-cycle bounds.  In the same way every 3-cycle bounds when `π₁`, `π₂` and `π₃` vanish.

## Main results

* `Elliptisation.subsingleton_piTwo_of_forall_exists_boundary`: the Hurewicz injection in degree
  two.
* `Elliptisation.exists_boundary_eq_of_subsingleton_homotopyGroup`: the vanishing of the third
  homology from that of the homotopy groups.
-/

noncomputable section

open Set Finsupp
open scoped Topology Topology.Homotopy

namespace Elliptisation

open Canon

variable {X : Type} [TopologicalSpace X]

/-- The first homotopy group of a simply connected space is trivial. -/
theorem subsingleton_piOne [SimplyConnectedSpace X] (x : X) : Subsingleton (π_ 1 X x) :=
  (HomotopyGroup.pi1EquivFundamentalGroup).subsingleton

/-- The simplices of dimension at most three of a simply connected space are deformed, compatibly
with faces, to simplices based on their edges, and the constant ones at the base point stay
there. -/
theorem exists_based_deformation [SimplyConnectedSpace X] (x₀ : X) :
    ∃ G : ∀ p, SingularSimplex X p → C(ClosedSimplex p × unitInterval, X),
      (∀ p ≤ 3, ∀ σ, (∀ t, G p σ (t, 0) = σ t) ∧ IsBasedBelow x₀ 2 (endSimplex (G p σ)) ∧
        ((∀ t, σ t = x₀) → ∀ t u, G p σ (t, u) = x₀)) ∧
      ∀ p < 3, ∀ σ i s u, G (p + 1) σ (facetInclusion i s, u) = G p (σ.face i) (s, u) := by
  have : Nonempty X := ⟨x₀⟩
  refine exists_compatible_family (A := fun p => SingularSimplex X p) isFaceSystem_face 3
    (fun p σ G => (∀ t, G (t, 0) = σ t) ∧ IsBasedBelow x₀ 2 (endSimplex G) ∧
      ((∀ t, σ t = x₀) → ∀ t u, G (t, u) = x₀)) (fun σ => ?_) fun p _ σ F hF hcoh => ?_
  · by_cases hσ : ∀ t, σ t = x₀
    · exact ⟨ContinuousMap.const _ x₀, fun t => (hσ t).symm, fun _ _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined (σ (simplexVertex 0)) x₀
    exact ⟨(γ : C(unitInterval, X)).comp ContinuousMap.snd,
      fun t => γ.source.trans (congrArg σ (Subsingleton.elim _ _)), fun _ _ => γ.target,
      fun h => absurd h hσ⟩
  by_cases hσ : ∀ t, σ t = x₀
  · refine ⟨ContinuousMap.const _ x₀,
      ⟨fun t => (hσ t).symm, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun i s u => ?_⟩
    exact ((hF i).2.2 (fun t => hσ _) s u).symm
  rcases lt_or_ge (p + 1) 2 with hp | hp
  · obtain rfl : p = 0 := by omega
    obtain ⟨G, h₀, h₁, hG⟩ :=
      exists_homotopy_between_of_faces (subsingleton_piOne x₀) σ
      (ContinuousMap.const _ x₀) hcoh (fun i => (hF i).1)
      (fun i s => (hF i).2.1 s ((Set.ncard_le_card _).trans (by simp)))
      ⟨simplexVertex 0, rfl⟩
    exact ⟨G, ⟨h₀, fun t _ => h₁ t, fun h => absurd h hσ⟩, hG⟩
  · obtain ⟨G, h₀, hG⟩ := exists_homotopy_of_faces σ hcoh fun i => (hF i).1
    refine ⟨G, ⟨h₀, fun t ht => ?_, fun h => absurd h hσ⟩, hG⟩
    obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      by_contra h
      simp only [not_exists] at h
      rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
      omega
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
    rw [endSimplex_apply, hG]
    exact (hF i).2.1 s (ncard_support_facetInclusion i s ▸ ht)

/-- Weights with a zero at some place have at most `n` non-zero places. -/
theorem ncard_support_le {n : ℕ} (w : Fin (n + 1) → ℝ) {c : Fin (n + 1)} (hc : w c = 0) :
    {k | w k ≠ 0}.ncard ≤ n := by
  refine (Set.ncard_le_ncard (t := ({c}ᶜ : Set (Fin (n + 1))))
    fun k (hk : w k ≠ 0) (h : k ∈ ({c} : Set _)) => hk ?_).trans ?_
  · rw [Set.mem_singleton_iff.1 h, hc]
  · rw [Set.ncard_compl, Set.ncard_singleton]; simp

/-- A simplex as a map of all weights, the base point off the standard simplex. -/
def weightMap (x₀ : X) {n : ℕ} (σ : SingularSimplex X n) (w : Fin (n + 1) → ℝ) : X :=
  open scoped Classical in
  if h : w ∈ stdSimplex ℝ (Fin (n + 1)) then σ ⟨w, h⟩ else x₀

/-- The value of a simplex at weights in the standard simplex. -/
theorem weightMap_of_mem (x₀ : X) {n : ℕ} (σ : SingularSimplex X n) {w : Fin (n + 1) → ℝ}
    (h : w ∈ stdSimplex ℝ (Fin (n + 1))) : weightMap x₀ σ w = σ ⟨w, h⟩ :=
  dif_pos h

/-- A simplex, read on weights, is continuous on the standard simplex. -/
theorem continuousOn_weightMap (x₀ : X) {n : ℕ} (σ : SingularSimplex X n) :
    ContinuousOn (weightMap x₀ σ) (stdSimplex ℝ (Fin (n + 1))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine σ.continuous.congr fun t => ?_
  exact (weightMap_of_mem x₀ σ t.2).symm

/-- The non-empty sets of vertices of a simplex. -/
def nonemptySets (n : ℕ) : Set (Finset (Fin n)) := {s | s.Nonempty}

/-- The non-empty sets of vertices are closed under non-empty subsets. -/
theorem nonemptySets_down {n : ℕ} : ∀ s ∈ nonemptySets n, ∀ t ⊆ s, t.Nonempty →
    t ∈ nonemptySets n :=
  fun _ _ _ _ h => h

/-- The image of a map from a non-empty index type is a non-empty set of vertices. -/
theorem image_mem_nonemptySets {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → Fin n) :
    Finset.univ.image g ∈ nonemptySets n :=
  Finset.univ_nonempty.image g

/-- A closed face of the standard simplex lies in it. -/
theorem cell_subset_stdSimplex {n : ℕ} (s : Finset (Fin n)) :
    PiTwo.cell s ⊆ stdSimplex ℝ (Fin n) := fun w hw =>
  ⟨hw.1, by
    rw [← hw.2.2]
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hw.2.1 v hv).symm⟩

/-- A simplex which is based on its edges, with the trivial deformation. -/
theorem isDeformation_weightMap {x₀ : X} {n : ℕ} {σ : SingularSimplex X n}
    (hσ : IsBasedBelow x₀ 2 σ) (k : ℕ) :
    PiTwo.IsDeformation (nonemptySets (n + 1)) (weightMap x₀ σ) x₀ 0 k
      fun p => weightMap x₀ σ p.1 := by
  have hb : ∀ (s : Finset (Fin (n + 1))), s.card ≤ 2 → ∀ w ∈ PiTwo.cell s,
      weightMap x₀ σ w = x₀ := fun s hs w hw => by
    rw [weightMap_of_mem x₀ σ (cell_subset_stdSimplex s hw)]
    refine hσ _ (le_trans ?_ hs)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun k hk => by_contra fun hks => hk (hw.2.1 k hks)
  refine ⟨fun s _ _ => ?_, fun _ _ _ _ _ => rfl, fun s _ _ hs w hw => hb s hs w hw,
    fun s _ _ hs w hw _ _ => hb s (hs.trans one_le_two) w hw, fun _ => hb {0} (by simp) _ ?_⟩
  · exact ((continuousOn_weightMap x₀ σ).comp continuous_fst.continuousOn
      fun p hp => cell_subset_stdSimplex s hp.1)
  · exact ⟨fun v => by by_cases h : v = 0 <;> simp [h], fun v hv => by
      simp at hv; simp [hv], by simp⟩

/-- The triangle map of a triangle based on its edges. -/
theorem isTriangleMap_weightMap {x₀ : X} {σ : SingularSimplex X 2}
    (hσ : IsBasedBelow x₀ 2 σ) : PiTwo.IsTriangleMap x₀ (weightMap x₀ σ) :=
  ⟨continuousOn_weightMap x₀ σ, fun w hw c hc => by
    rw [weightMap_of_mem x₀ σ hw]
    exact hσ _ (ncard_support_le w hc)⟩

/-- Pushing weights forward along the inclusion of a facet is the facet inclusion. -/
theorem pushWeights_succAbove {n : ℕ} (i : Fin (n + 2)) (t : ClosedSimplex n) :
    PiTwo.pushWeights i.succAbove t.1 = (facetInclusion i t).1 := by
  funext v
  show _ = (stdSimplex.map i.succAbove t).1 v
  simp only [stdSimplex.map, PiTwo.pushWeights, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  rfl

/-- Triangle maps with the same values on the triangle have the same class. -/
theorem triangleClass_congr {x₀ : X} {Φ Ψ : (Fin 3 → ℝ) → X} (h : PiTwo.IsTriangleMap x₀ Φ)
    (h' : PiTwo.IsTriangleMap x₀ Ψ) (he : ∀ w ∈ stdSimplex ℝ (Fin 3), Φ w = Ψ w) :
    h.triangleClass = h'.triangleClass :=
  congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => he _ (PiTwo.collapse_mem y))

/-- The classes of the faces of a tetrahedron based on its edges cancel. -/
theorem sum_triangleClass_faces {x₀ : X} {τ : SingularSimplex X 3} (hτ : IsBasedBelow x₀ 2 τ)
    (hf : ∀ i, IsBasedBelow x₀ 2 (τ.face i)) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      Additive.ofMul (isTriangleMap_weightMap (hf i)).triangleClass = 0 := by
  have hH := isDeformation_weightMap hτ 4
  have h := (PiTwo.isTriangleCocycle_triangleValue hH nonemptySets_down).boundary id
    (image_mem_nonemptySets id)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) h
  rw [PiTwo.triangleValue_of_mem hH nonemptySets_down (image_mem_nonemptySets _)]
  refine congrArg Additive.ofMul (triangleClass_congr _ _ fun w hw => ?_)
  rw [weightMap_of_mem x₀ _ hw, Function.id_comp]
  show _ = weightMap x₀ τ (PiTwo.pushWeights i.succAbove w)
  rw [pushWeights_succAbove i ⟨w, hw⟩, weightMap_of_mem x₀ τ (facetInclusion i ⟨w, hw⟩).2]
  rfl

/-- Turning a based triangle does not change its class. -/
theorem triangleClass_rotate {x₀ : X} {σ : SingularSimplex X 2} (hσ : IsBasedBelow x₀ 2 σ)
    {Ψ : (Fin 3 → ℝ) → X} (hΨ : PiTwo.IsTriangleMap x₀ Ψ)
    (he : ∀ w ∈ stdSimplex ℝ (Fin 3), Ψ w = weightMap x₀ σ ![w 1, w 2, w 0]) :
    hΨ.triangleClass = (isTriangleMap_weightMap hσ).triangleClass := by
  have hH := isDeformation_weightMap hσ 4
  have hc := PiTwo.isTriangleCocycle_triangleValue hH nonemptySets_down
  have h₁ : (id ∘ Equiv.swap (0 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2 = ![(2 : Fin 3), 0, 1] := by
    decide
  have h := hc.swap (id ∘ Equiv.swap (0 : Fin 3) 2) 1 2 (by decide)
  rw [h₁, hc.swap id 0 2 (by decide), neg_neg,
    PiTwo.triangleValue_of_mem hH nonemptySets_down (image_mem_nonemptySets _),
    PiTwo.triangleValue_of_mem hH nonemptySets_down (image_mem_nonemptySets _)] at h
  refine (triangleClass_congr _ _ fun w hw => ?_).trans
    ((Additive.ofMul.injective h).trans (triangleClass_congr _ _ fun w hw => ?_))
  · rw [he w hw]
    refine congrArg (weightMap x₀ σ) (funext fun v => ?_)
    fin_cases v <;> simp [PiTwo.pushWeights, Fin.sum_univ_three]
  · refine congrArg (weightMap x₀ σ) (funext fun v => ?_)
    fin_cases v <;> simp [PiTwo.pushWeights]

/-- Weights on a triangle given by three functions of a point of the square. -/
def squareTriangle (f₀ f₁ f₂ : C(Fin 2 → unitInterval, ℝ))
    (h : ∀ y, 0 ≤ f₀ y ∧ 0 ≤ f₁ y ∧ 0 ≤ f₂ y ∧ f₀ y + f₁ y + f₂ y = 1) :
    C(Fin 2 → unitInterval, ClosedSimplex 2) where
  toFun y := ⟨![f₀ y, f₁ y, f₂ y], fun c => by
    fin_cases c <;> simp [(h y).1, (h y).2.1, (h y).2.2.1], by
    simp [Fin.sum_univ_three, (h y).2.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun c => by
    fin_cases c <;> simp <;> fun_prop) _

/-- The weights of `squareTriangle`. -/
@[simp]
theorem squareTriangle_apply (f₀ f₁ f₂ : C(Fin 2 → unitInterval, ℝ))
    (h : ∀ y, 0 ≤ f₀ y ∧ 0 ≤ f₁ y ∧ 0 ≤ f₂ y ∧ f₀ y + f₁ y + f₂ y = 1)
    (y : Fin 2 → unitInterval) (c : Fin 3) :
    squareTriangle f₀ f₁ f₂ h y c = ![f₀ y, f₁ y, f₂ y] c :=
  rfl

/-- A point of the square in the triangle below the diagonal. -/
def lowerPoint : C(Fin 2 → unitInterval, ClosedSimplex 2) :=
  squareTriangle ⟨fun y => 1 - y 0, by fun_prop⟩
    ⟨fun y => y 0 - min (y 0 : ℝ) (y 1), by fun_prop⟩ ⟨fun y => min (y 0 : ℝ) (y 1), by fun_prop⟩
    fun y => ⟨sub_nonneg.2 (y 0).2.2, sub_nonneg.2 (min_le_left _ _),
      le_min (y 0).2.1 (y 1).2.1, by simp⟩

/-- A point of the square in the triangle above the diagonal. -/
def upperPoint : C(Fin 2 → unitInterval, ClosedSimplex 2) :=
  squareTriangle ⟨fun y => 1 - y 1, by fun_prop⟩ ⟨fun y => min (y 0 : ℝ) (y 1), by fun_prop⟩
    ⟨fun y => y 1 - min (y 0 : ℝ) (y 1), by fun_prop⟩
    fun y => ⟨sub_nonneg.2 (y 1).2.2, le_min (y 0).2.1 (y 1).2.1,
      sub_nonneg.2 (min_le_right _ _), by simp⟩

/-- The coordinates in the square of a point of a triangle, two affine combinations. -/
def trianglePoint (a b : Fin 3 → unitInterval) : C(ClosedSimplex 2, Fin 2 → unitInterval) :=
  have hc : ∀ j : Fin 3, Continuous fun t : ClosedSimplex 2 => t j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  ⟨fun t => ![projIcc 0 1 zero_le_one (t 0 * a 0 + t 1 * a 1 + t 2 * a 2),
    projIcc 0 1 zero_le_one (t 0 * b 0 + t 1 * b 1 + t 2 * b 2)],
    continuous_pi fun c => by
      fin_cases c <;> simp <;> exact continuous_projIcc.comp
        ((((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
          ((hc 2).mul continuous_const))⟩

/-- A three-term sum along a facet. -/
theorem facet_coords (i : Fin 3) (s : ClosedSimplex 1) :
    (facetInclusion i s).1 = ![![0, s 0, s 1], ![s 0, 0, s 1], ![s 0, s 1, 0]] i := by
  funext c
  show facetInclusion i s c = _
  fin_cases i <;> fin_cases c <;>
    first
      | exact facetInclusion_apply_self _ _
      | exact facetInclusion_apply_succAbove _ _ (0 : Fin 2)
      | exact facetInclusion_apply_succAbove _ _ (1 : Fin 2)

/-- **Hurewicz injection in degree two.** A simply connected space in which every 2-cycle bounds
has trivial second homotopy group. -/
theorem subsingleton_piTwo_of_forall_exists_boundary [SimplyConnectedSpace X]
    (h₂ : ∀ z : singularChains X 2, singularBoundary X 1 z = 0 →
      ∃ a, singularBoundary X 2 a = z) (x₀ : X) : Subsingleton (π_ 2 X x₀) := by
  obtain ⟨G, hG, hGn⟩ := exists_based_deformation x₀
  have hb : ∀ σ : SingularSimplex X 2, IsBasedBelow x₀ 2 (endSimplex (G 2 σ)) := fun σ =>
    (hG 2 (by norm_num) σ).2.1
  -- the class of a deformed triangle, extended to chains, kills boundaries
  let c : SingularSimplex X 2 → Additive (π_ 2 X x₀) := fun σ =>
    Additive.ofMul (isTriangleMap_weightMap (hb σ)).triangleClass
  have hc₀ : c (ContinuousMap.const _ x₀) = 0 := by
    refine congrArg Additive.ofMul (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => ?_))
    refine (weightMap_of_mem x₀ _ (PiTwo.collapse_mem y)).trans ?_
    exact (hG 2 (by norm_num) _).2.2 (fun _ => rfl) _ 1
  have hkill : ∀ a, evalChain c (singularBoundary X 2 a) = 0 := fun a => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain c).comp (singularBoundary X 2)) (g := 0) fun τ => ?_) a
    rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply]
    have hfb : ∀ i, IsBasedBelow x₀ 2 ((endSimplex (G 3 τ)).face i) := fun i =>
      (hG 3 le_rfl τ).2.1.face i
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sum_triangleClass_faces (hG 3 le_rfl τ).2.1 hfb)
    rw [map_zsmul, evalChain_toChain]
    refine congrArg (HSMul.hSMul _) (congrArg Additive.ofMul (triangleClass_congr _ _ fun w hw => ?_))
    rw [weightMap_of_mem x₀ _ hw, weightMap_of_mem x₀ _ hw]
    exact (hGn 2 (by norm_num) τ i ⟨w, hw⟩ 1).symm
  rw [HomotopyGroup.subsingleton_iff]
  intro f
  -- the two triangles of the square
  let L := trianglePoint ![0, 1, 1] ![0, 0, 1]
  let U := trianglePoint ![0, 1, 0] ![0, 1, 1]
  let σ₁ : SingularSimplex X 2 := f.1.comp L
  let σ₂ : SingularSimplex X 2 := f.1.comp U
  have hL : ∀ y : Fin 2 → unitInterval, (y 1 : ℝ) ≤ y 0 → L (lowerPoint y) = y := fun y hy => by
    funext j
    fin_cases j <;> simp [L, trianglePoint, lowerPoint, min_eq_right hy, projIcc_val]
  have hU : ∀ y : Fin 2 → unitInterval, (y 0 : ℝ) ≤ y 1 → U (upperPoint y) = y := fun y hy => by
    funext j
    fin_cases j <;> simp [U, trianglePoint, upperPoint, min_eq_left hy, projIcc_val]
  -- the four outer edges are constant and the diagonals agree
  have hLv : ∀ t : ClosedSimplex 2, (L t 0 : ℝ) = t 1 + t 2 ∧ (L t 1 : ℝ) = t 2 := fun t => by
    have ht := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at ht
    have h0 : (0 : ℝ) ≤ t 0 := t.2.1 0
    have h1 : (0 : ℝ) ≤ t 1 := t.2.1 1
    have h2 : (0 : ℝ) ≤ t 2 := t.2.1 2
    constructor <;> simp only [L, trianglePoint, ContinuousMap.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, coe_projIcc] <;>
      simp [h1, h2, add_nonneg,
        show t 1 + t 2 ≤ 1 by linarith, show t 2 ≤ 1 by linarith]
  have hUv : ∀ t : ClosedSimplex 2, (U t 0 : ℝ) = t 1 ∧ (U t 1 : ℝ) = t 1 + t 2 := fun t => by
    have ht := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at ht
    have h0 : (0 : ℝ) ≤ t 0 := t.2.1 0
    have h1 : (0 : ℝ) ≤ t 1 := t.2.1 1
    have h2 : (0 : ℝ) ≤ t 2 := t.2.1 2
    constructor <;> simp only [U, trianglePoint, ContinuousMap.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, coe_projIcc] <;>
      simp [h1, h2, add_nonneg,
        show t 1 + t 2 ≤ 1 by linarith, show t 1 ≤ 1 by linarith]
  have e : ∀ (i : Fin 3) (s : ClosedSimplex 1) (c : Fin 3), facetInclusion i s c =
      ![![0, s 0, s 1], ![s 0, 0, s 1], ![s 0, s 1, 0]] i c := fun i s =>
    congrFun (facet_coords i s)
  have hs : ∀ s : ClosedSimplex 1, s 0 + s 1 = 1 := fun s => by
    rw [← Fin.sum_univ_two]; exact stdSimplex.sum_eq_one s
  have hLb : ∀ i ≠ (1 : Fin 3), ∀ s, σ₁.face i s = x₀ := fun i hi s => by
    show f (L (facetInclusion i s)) = x₀
    refine GenLoop.boundary f _ ?_
    fin_cases i
    · exact ⟨0, Or.inr (Subtype.ext ((hLv _).1.trans (by rw [e, e]; simpa using hs s)))⟩
    · exact absurd rfl hi
    · exact ⟨1, Or.inl (Subtype.ext ((hLv _).2.trans (by rw [e]; simp)))⟩
  have hUb : ∀ i ≠ (2 : Fin 3), ∀ s, σ₂.face i s = x₀ := fun i hi s => by
    show f (U (facetInclusion i s)) = x₀
    refine GenLoop.boundary f _ ?_
    fin_cases i
    · exact ⟨1, Or.inr (Subtype.ext ((hUv _).2.trans (by rw [e, e]; simpa using hs s)))⟩
    · exact ⟨0, Or.inl (Subtype.ext ((hUv _).1.trans (by rw [e]; simp)))⟩
    · exact absurd rfl hi
  have hdiag : σ₁.face 1 = σ₂.face 2 := ContinuousMap.ext fun s => by
    refine congrArg f (funext fun j => Subtype.ext ?_)
    show (L (facetInclusion (1 : Fin 3) s) j : ℝ) = U (facetInclusion (2 : Fin 3) s) j
    fin_cases j
    · refine (hLv _).1.trans (Eq.trans ?_ (hUv _).1.symm)
      rw [e, e, e]; simp
    · refine (hLv _).2.trans (Eq.trans ?_ (hUv _).2.symm)
      rw [e, e, e]; simp
  -- the chain of the square is a cycle
  let k₂ : SingularSimplex X 2 := ContinuousMap.const _ x₀
  let k₁ : SingularSimplex X 1 := ContinuousMap.const _ x₀
  have hcyc : singularBoundary X 1
      (σ₁.toChain + σ₂.toChain - (2 : ℤ) • k₂.toChain) = 0 := by
    have hf₁ : σ₁.face 0 = k₁ ∧ σ₁.face 2 = k₁ :=
      ⟨ContinuousMap.ext (hLb 0 (by decide)), ContinuousMap.ext (hLb 2 (by decide))⟩
    have hf₂ : σ₂.face 0 = k₁ ∧ σ₂.face 1 = k₁ :=
      ⟨ContinuousMap.ext (hUb 0 (by decide)), ContinuousMap.ext (hUb 1 (by decide))⟩
    have hk : ∀ i, k₂.face i = k₁ := fun _ => rfl
    rw [map_sub, map_add, map_zsmul, singularBoundary_toChain, singularBoundary_toChain,
      singularBoundary_toChain, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      hf₁.1, hf₁.2, hf₂.1, hf₂.2, hdiag, hk, hk, hk]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      even_two.neg_one_pow]
    abel
  obtain ⟨a, ha⟩ := h₂ _ hcyc
  have hsum : c σ₁ + c σ₂ = 0 := by
    have := hkill a
    simpa [ha, k₂, hc₀] using this
  -- the deformed square
  let K : unitInterval × (Fin 2 → unitInterval) → X := fun q =>
    if (q.2 1 : ℝ) ≤ q.2 0 then G 2 σ₁ (lowerPoint q.2, q.1) else G 2 σ₂ (upperPoint q.2, q.1)
  have hedge : ∀ (σ : SingularSimplex X 2) (i : Fin 3), (∀ s, σ.face i s = x₀) →
      ∀ (t : ClosedSimplex 2) u, t i = 0 → G 2 σ (t, u) = x₀ := fun σ i h t u ht => by
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq ht
    rw [hGn 1 (by norm_num) σ i s u]
    exact (hG 1 (by norm_num) _).2.2 h s u
  have hagree : ∀ y : Fin 2 → unitInterval, (y 1 : ℝ) = y 0 → ∀ u,
      G 2 σ₁ (lowerPoint y, u) = G 2 σ₂ (upperPoint y, u) := fun y hq u => by
    obtain ⟨s, hs⟩ := exists_facetInclusion_eq (t := lowerPoint y) (i := (1 : Fin 3))
      (by simp [lowerPoint, hq])
    obtain ⟨s', hs'⟩ := exists_facetInclusion_eq (t := upperPoint y) (i := (2 : Fin 3))
      (by simp [upperPoint, hq])
    obtain rfl : s = s' := by
      refine stdSimplex.ext (funext fun j => ?_)
      rw [← facetInclusion_apply_succAbove (1 : Fin 3) s, hs,
        ← facetInclusion_apply_succAbove (2 : Fin 3) s', hs']
      fin_cases j <;> simp [lowerPoint, upperPoint, hq, Fin.succAbove, Fin.lt_def]
    rw [← hs, ← hs', hGn 1 (by norm_num), hGn 1 (by norm_num), hdiag]
  have hKc : Continuous K := by
    refine continuous_if_le (by fun_prop) (by fun_prop) ?_ ?_ fun q hq => ?_
    · exact ((G 2 σ₁).continuous.comp
        (((lowerPoint).continuous.comp continuous_snd).prodMk continuous_fst)).continuousOn
    · exact ((G 2 σ₂).continuous.comp
        (((upperPoint).continuous.comp continuous_snd).prodMk continuous_fst)).continuousOn
    · exact hagree _ hq _
  have hKb : ∀ u, ∀ y ∈ Cube.boundary (Fin 2), K (u, y) = x₀ := fun u y hy => by
    obtain ⟨j, hj⟩ := hy
    have h0 : ∀ a : unitInterval, (0 : ℝ) ≤ a := fun a => a.2.1
    have h1 : ∀ a : unitInterval, (a : ℝ) ≤ 1 := fun a => a.2.2
    simp only [K]
    split_ifs with h
    · by_cases hy1 : (y 1 : ℝ) = 0
      · exact hedge σ₁ 2 (hLb 2 (by decide)) _ u (by
          simp [lowerPoint, hy1, h0])
      · refine hedge σ₁ 0 (hLb 0 (by decide)) _ u ?_
        have : (y 0 : ℝ) = 1 := by
          fin_cases j <;> rcases hj with hj | hj <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj
          · refine absurd (le_antisymm (h.trans ?_) (h0 (y 1))) hy1
            simp [hj]
          · simp [hj]
          · exact absurd (by simp [hj]) hy1
          · exact le_antisymm (h1 (y 0)) (le_trans (by simp [hj]) h)
        simp [lowerPoint, this]
    · by_cases hy0 : (y 0 : ℝ) = 0
      · exact hedge σ₂ 1 (hUb 1 (by decide)) _ u (by
          simp [upperPoint, hy0, h0])
      · refine hedge σ₂ 0 (hUb 0 (by decide)) _ u ?_
        have : (y 1 : ℝ) = 1 := by
          fin_cases j <;> rcases hj with hj | hj <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hj
          · exact absurd (by simp [hj]) hy0
          · exact le_antisymm (h1 (y 1)) (le_trans (by simp [hj]) (not_le.1 h).le)
          · refine absurd (le_antisymm ((not_le.1 h).le.trans ?_) (h0 (y 0))) hy0
            simp [hj]
          · simp [hj]
        simp [upperPoint, this]
  let f₁ : Ω^ (Fin 2) X x₀ :=
    ⟨⟨fun y => K (1, y), hKc.comp (Continuous.prodMk_right (1 : unitInterval))⟩,
      fun y hy => hKb 1 y hy⟩
  have hff : GenLoop.Homotopic f f₁ := by
    refine ⟨⟨⟨⟨K, hKc⟩, fun y => ?_, fun _ => rfl⟩, fun u y hy => ?_⟩⟩
    · simp only [K]
      split_ifs with h
      · rw [(hG 2 (by norm_num) σ₁).1]
        exact congrArg f (hL y h)
      · rw [(hG 2 (by norm_num) σ₂).1]
        exact congrArg f (hU y (not_le.1 h).le)
    · exact (hKb u y hy).trans (GenLoop.boundary f y hy).symm
  refine hff.trans (Quotient.exact (?_ : PiTwo.piClass f₁ = PiTwo.piClass GenLoop.const))
  let Φ₂' : (Fin 3 → ℝ) → X := fun w => weightMap x₀ (endSimplex (G 2 σ₂)) ![w 1, w 2, w 0]
  have hrot : ∀ w ∈ stdSimplex ℝ (Fin 3), ![w 1, w 2, w 0] ∈ stdSimplex ℝ (Fin 3) := fun w hw =>
    ⟨fun c => by fin_cases c <;> simp [hw.1], by
      have := hw.2
      simp [Fin.sum_univ_three] at this ⊢
      linarith⟩
  have hΦ₂' : PiTwo.IsTriangleMap x₀ Φ₂' := ⟨
    (continuousOn_weightMap x₀ _).comp (continuous_pi fun c => by
      fin_cases c <;> simp <;> fun_prop).continuousOn hrot,
    fun w hw d hd => (isTriangleMap_weightMap (hb σ₂)).edge _ (hrot w hw)
      (![2, 0, 1] d) (by fin_cases d <;> simpa using hd)⟩
  have hloc : ∀ r : unitInterval, PiTwo.localPos 1 0 r = r := fun r => by
    simp [PiTwo.localPos, projIcc_val]
  rw [PiTwo.mk_eq_mul_of_diagonal (n := 1) (a := 0) (b := 0) one_pos one_pos
    (isTriangleMap_weightMap (hb σ₁)) (isTriangleMap_weightMap (hb σ₂)) hΦ₂' (fun _ => rfl)
    (G := f₁) (fun y hy => ?_) fun y hy => ?_,
    triangleClass_rotate (hb σ₂) hΦ₂' fun _ _ => rfl]
  · exact Additive.ofMul.injective hsum
  · rw [hloc, hloc] at hy ⊢
    show (if _ then _ else _) = _
    rw [if_pos hy, show ![1 - (y 0 : ℝ), y 0 - y 1, y 1] = (lowerPoint y).1 by
      funext c
      show _ = lowerPoint y c
      fin_cases c <;> simp [lowerPoint, min_eq_right hy], weightMap_of_mem x₀ _ (lowerPoint y).2]
    rfl
  · rw [hloc, hloc] at hy ⊢
    show (if _ then _ else _) = _
    rw [show ![1 - (y 1 : ℝ), y 0, y 1 - y 0] = (upperPoint y).1 by
      funext c
      show _ = upperPoint y c
      fin_cases c <;> simp [upperPoint, min_eq_left hy], weightMap_of_mem x₀ _ (upperPoint y).2]
    split_ifs with h
    · exact hagree y (le_antisymm h hy) 1
    · rfl

/-- When the homotopy groups of degrees one to three of a path connected space vanish, its
3-cycles bound. -/
theorem exists_boundary_eq_of_subsingleton_homotopyGroup [PathConnectedSpace X] (x₀ : X)
    (hπ : ∀ p, 0 < p → p ≤ 3 → Subsingleton (π_ p X x₀)) {z : singularChains X 3}
    (hz : singularBoundary X 2 z = 0) : ∃ w, singularBoundary X 3 w = z := by
  obtain ⟨G, hG, hGn⟩ :=
    exists_skeletal_deformation x₀ (N := 4) (fun p hp hp' => hπ p hp (by omega)) 3
  obtain ⟨w, hw⟩ := exists_boundary_eq_evalChain_end_sub (G 3) (G 2)
    (fun σ => (hG 3 le_rfl σ).1) (hGn 2 (by norm_num)) hz
  let k : SingularSimplex X 3 := ContinuousMap.const _ x₀
  let k' : SingularSimplex X 4 := ContinuousMap.const _ x₀
  have hk : singularBoundary X 3 k'.toChain = k.toChain := by
    rw [singularBoundary_toChain]
    show ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • k.toChain = k.toChain
    simp [Fin.sum_univ_five]
  refine ⟨evalChain (fun _ : SingularSimplex X 3 => k'.toChain) z - w, ?_⟩
  rw [map_sub, hw, sub_eq_iff_eq_add]
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X 3).comp (evalChain fun _ => k'.toChain))
    (g := evalChain fun σ => (endSimplex (G 3 σ)).toChain) fun σ => ?_) z |>.trans ?_
  · rw [AddMonoidHom.comp_apply, evalChain_toChain, evalChain_toChain, hk]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    exact ((hG 3 le_rfl σ).2 t ((Set.ncard_le_card _).trans (by simp))).symm
  · abel

end Elliptisation
