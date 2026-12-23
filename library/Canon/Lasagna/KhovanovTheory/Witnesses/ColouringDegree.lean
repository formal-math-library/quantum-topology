/-
The degree of functions of colourings with two colours, and lasagna diagrams.
-/
import Canon.Lasagna.KhovanovTheory.Witnesses.LowDegree
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Parity
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.SkeinCount.Path.Types
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The degree of functions of colourings

The colourings of the components of a link by the field with two elements are a vector space.  A
function of colourings that is a polynomial of degree `m` has quantum degree `2 m` less the number
of components, as products of `m` dots do.  The sums over the colourings of a surface raise the
quantum degree by at most minus the Euler characteristic, because the Euler characteristic and the
number of boundary circles add up to at most twice the number of components.

## Main definitions and results

* `Lasagna.colourPart K p`: the functions of colourings of quantum degree at most `p.2`.
* `Lasagna.stateSum_mem_colourPart`: sums over the colourings of a surface.
-/

open scoped Manifold ContDiff
open Metric Set AlgebraicTopology Module FloerLinks.ColouringTheory KhovanovStudies.LasagnaOne

noncomputable section

namespace Lasagna

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}

/-- Colourings by two colours form a vector space of dimension the number of components. -/
theorem finite_and_finrank_colouring (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Finite (ConnectedComponents X)] : Finite (LocallyConstant X (ZMod 2)) ∧
      finrank (ZMod 2) (LocallyConstant X (ZMod 2)) = Nat.card (ConnectedComponents X) := by
  have := Fintype.ofFinite (ConnectedComponents X)
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let e : (ConnectedComponents X → ZMod 2) →ₗ[ZMod 2] LocallyConstant X (ZMod 2) :=
    { toFun := fun g => ⟨g ∘ ConnectedComponents.mk,
        (IsLocallyConstant.of_discrete g).comp_continuous ConnectedComponents.continuous_coe⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e := by
    refine ⟨fun g g' h => funext fun c => ?_, fun f =>
      ⟨f.isLocallyConstant.continuous.connectedComponentsLift, LocallyConstant.ext fun x => rfl⟩⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact LocallyConstant.congr_fun h x
  refine ⟨Finite.of_surjective e he.2, ?_⟩
  rw [← (LinearEquiv.ofBijective e he).finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- Injective continuous maps of compact sets keep the number of components. -/
theorem card_components_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {A : Set X} (hA : IsCompact A) (hf : Continuous f) (hi : Function.Injective f) :
    Nat.card (ConnectedComponents (f '' A)) = Nat.card (ConnectedComponents A) :=
  (Nat.card_congr (nonempty_equiv_image hA hf.continuousOn hi.injOn).some).symm

/-- **The Euler characteristic and the number of boundary circles** of the surface of a diagram add
up to at most twice the number of its components. -/
theorem eulerCharacteristic_add_componentCount_le (D : Diagram L T) :
    eulerCharacteristic D.surface.carrier + (∑ i, (componentCount (L i) : ℤ) + componentCount T) ≤
      2 * Nat.card (ConnectedComponents D.surface.carrier) := by
  obtain ⟨S, _, _, _, _, _, o, j, -, hj, hji, -, -, -, -, hcar, hbdy, -, -⟩ :=
    D.surface.exists_parametrization'
  let A : Option ι → Set (EuclideanSpace ℝ (Fin 4)) := fun a =>
    a.elim (Subtype.val '' T.carrier) fun i => (D.ball i).sphereMap '' (L i).carrier
  have hinj (i : ι) : Function.Injective (D.ball i).sphereMap := by
    obtain ⟨U, -, hU, -, hUi, -⟩ := (D.ball i).exists_open'
    exact fun p q h => Subtype.ext (hUi (hU (sphere_subset_closedBall p.2))
      (hU (sphere_subset_closedBall q.2)) h)
  have hball (i : ι) : A (some i) ⊆ (D.ball i).image := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
  have hT (i : ι) : Disjoint (A none) (A (some i)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ hp
    exact (mem_ball_zero_iff.1 (D.image_subset' i (hball i hp))).ne (mem_sphere_zero_iff_norm.1 p.2)
  have hc : ∀ a, IsCompact (A a) := by
    rintro (_ | i)
    exacts [(ShiftedTheory.isCompact_carrier T).image continuous_subtype_val,
      (ShiftedTheory.isCompact_carrier (L i)).image (continuous_sphereMap _)]
  obtain ⟨e⟩ := nonempty_equiv_iUnion hc (by
    rintro (_ | a) (_ | b) h
    exacts [absurd rfl h, hT b, (hT a).symm,
      (D.disjoint' fun e => h (congrArg some e)).mono (hball a) (hball b)])
  have hU : ⋃ a, A a = j '' (𝓡∂ 2).boundary S := by
    rw [← hbdy, D.boundary_eq', iUnion_option]
    rfl
  have hS := card_components_image ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isCompact
    hj.continuous hji
  let e' : S ≃ₜ D.surface.carrier :=
    (hj.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hcar.symm)
  rw [← hU, ← Nat.card_congr e] at hS
  have h := SkeinsOnBranes.eulerCharacteristic_add_card_boundary_le o
  have hA : ∀ a, Finite (ConnectedComponents (A a)) ∧ Nat.card (ConnectedComponents (A a)) =
      a.elim (componentCount T) fun i => componentCount (L i) := by
    rintro (_ | i)
    · obtain ⟨e⟩ := nonempty_equiv_image (ShiftedTheory.isCompact_carrier T)
        continuous_subtype_val.continuousOn Subtype.val_injective.injOn
      have := finite_connectedComponents T
      exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm⟩
    · obtain ⟨e⟩ := nonempty_equiv_image (ShiftedTheory.isCompact_carrier (L i))
        (continuous_sphereMap (D.ball i)).continuousOn (hinj i).injOn
      have := finite_connectedComponents (L i)
      exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm⟩
  have := fun a => (hA a).1
  rw [← hS, Nat.card_sigma, Finset.sum_congr rfl fun a _ => (hA a).2, Fintype.sum_option,
    eulerCharacteristic_eq_of_homeomorph e',
    Nat.card_congr (nonempty_equiv_of_homeomorph e').some] at h
  rw [add_comm (∑ i, _)]
  exact_mod_cast h

/-- The colourings of a link by two colours form a vector space of dimension the number of its
components. -/
theorem finite_and_finrank_link (K : SphereLink) :
    Finite (LocallyConstant K.carrier (ZMod 2)) ∧
      finrank (ZMod 2) (LocallyConstant K.carrier (ZMod 2)) = componentCount K :=
  have := isCompact_iff_compactSpace.1 (ShiftedTheory.isCompact_carrier K)
  have := finite_connectedComponents K
  finite_and_finrank_colouring _

/-- **The sums over the colourings of a surface** of products of functions of low degree have a
degree that is bounded by the numbers of components. -/
theorem stateSum_mem_lowDegree (D : Diagram L T)
    {u : ∀ i, LocallyConstant (L i).carrier (ZMod 2) → ZMod 2} {m : ι → ℕ}
    (hu : ∀ i, u i ∈ lowDegree _ (m i + 1)) {r : ℕ}
    (h : ∑ i, m i + 1 + componentCount T ≤
      Nat.card (ConnectedComponents D.surface.carrier) + r) :
    stateSum D u ∈ lowDegree _ r := by
  classical
  have := (compactSpace_carrier D.surface).1
  have := (compactSpace_carrier D.surface).2
  have : Finite (ConnectedComponents D.surface.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (LocallyConstant D.surface.carrier (ZMod 2))
  have := (finite_and_finrank_link T).1
  let φ : LocallyConstant D.surface.carrier (ZMod 2) →ₗ[ZMod 2]
      LocallyConstant T.carrier (ZMod 2) :=
    { toFun := out D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := prod_mem_lowDegree Finset.univ (f := fun i f => u i (inp D i f)) fun i _ =>
    comp_mem_lowDegree (AddMonoidHom.mk' (inp D i) fun _ _ => rfl) (hu i)
  have h2 := sum_fibre_mem_lowDegree (r := r) φ h1 (by
    rwa [(finite_and_finrank_link T).2, (finite_and_finrank_colouring _).2])
  convert h2 using 1
  funext c
  refine Finset.sum_congr ?_ fun f _ =>
    (Finset.prod_apply f Finset.univ fun i f => u i (inp D i f)).symm
  ext f
  rw [mem_extensions, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ f)).symm

/-- The functions of colourings of a link of quantum degree at most `p.2`: the polynomials of degree
at most half the sum of `p.2` and the number of components if `p.1 = 0`, and zero otherwise. -/
def colourPart (K : SphereLink) (p : ℤ × ℤ) :
    Submodule (ZMod 2) (LocallyConstant K.carrier (ZMod 2) → ZMod 2) :=
  if p.1 = 0 then lowDegree _ ((p.2 + componentCount K) / 2 + 1).toNat else ⊥

/-- The quantum degrees are filtered. -/
theorem colourPart_mono (K : SphereLink) {p q : ℤ × ℤ} (h : p.1 = q.1) (h' : p.2 ≤ q.2) :
    colourPart K p ≤ colourPart K q := by
  unfold colourPart
  rw [h]
  split_ifs
  · exact lowDegree_mono (Int.toNat_le_toNat (by omega))
  · exact le_rfl

/-- **The quantum degree of a sum over the colourings of a surface.** -/
theorem stateSum_mem_colourPart (D : Diagram L T) {d : ι → ℤ × ℤ}
    {u : ∀ i, LocallyConstant (L i).carrier (ZMod 2) → ZMod 2}
    (hu : ∀ i, u i ∈ colourPart (L i) (d i)) :
    stateSum D u ∈ colourPart T (D.surface.degree 2 d) := by
  by_cases h0 : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [show stateSum D u = 0 from funext fun c => stateSum_eq_zero D hi c]
    exact zero_mem _
  rw [not_exists] at h0
  have hd : ∀ i, (d i).1 = 0 ∧ 0 ≤ ((d i).2 + componentCount (L i)) / 2 ∧
      u i ∈ lowDegree _ ((((d i).2 + componentCount (L i)) / 2).toNat + 1) := fun i => by
    have h := hu i
    unfold colourPart at h
    split_ifs at h with h1
    · by_cases h2 : 0 ≤ ((d i).2 + componentCount (L i)) / 2
      · refine ⟨h1, h2, ?_⟩
        rwa [show ((((d i).2 + componentCount (L i)) / 2).toNat + 1) =
          (((d i).2 + componentCount (L i)) / 2 + 1).toNat by omega]
      · rw [show (((d i).2 + componentCount (L i)) / 2 + 1).toNat = 0 by omega] at h
        exact absurd (mem_lowDegree_zero.1 h) (h0 i)
    · exact absurd ((Submodule.mem_bot _).1 h) (h0 i)
  have hq : (D.surface.degree 2 d).1 = 0 := by
    simp [Surface.degree, Prod.fst_sum, fun i => (hd i).1]
  unfold colourPart
  rw [if_pos hq]
  refine stateSum_mem_lowDegree D (fun i => (hd i).2.2) ?_
  have h1 := eulerCharacteristic_add_componentCount_le D
  have h2 : (D.surface.degree 2 d).2 = ∑ i, (d i).2 - eulerCharacteristic D.surface.carrier := by
    simp [Surface.degree, Prod.snd_sum]
    ring
  have h3 : 2 * ∑ i, ((((d i).2 + componentCount (L i)) / 2).toNat : ℤ) ≤
      ∑ i, (d i).2 + ∑ i, (componentCount (L i) : ℤ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by have := (hd i).2.1; omega
  rw [← Nat.cast_sum] at h3
  rw [h2]
  omega

end Lasagna

end
