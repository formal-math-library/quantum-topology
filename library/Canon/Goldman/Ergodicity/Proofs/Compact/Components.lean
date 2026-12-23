/-
The components of the classes of representations as the values of a lifted relator.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Clauses
import Canon.Lemmas.Goldman.Ergodicity.RelatorLaw

/-!
# Components of the classes of representations

Let `c` lift the commutator of a compact connected group `G` through a homomorphism `j` with
discrete kernel, and suppose that all fibres of the product of the lifted commutators on
`G ^ (2g)` are connected.  The value of this product on the generators is then an invariant of a
conjugacy class of representations with values in the kernel, and its level sets are the
connected components: these are open, finitely many, and each value of the kernel occurs.  An
open component has positive Liouville measure.

## Main results

* `Goldman.CompactErgodicity.exists_componentLabel`: the invariant.
* `Goldman.CompactErgodicity.measure_connectedComponent_ne_zero`: open components are not null.
-/

open Set Function MeasureTheory Topology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff commutatorElement

universe u v

noncomputable section

namespace Goldman.CompactErgodicity

section Label

variable {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ConnectedSpace G]
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {c : G → G → P} (hc : Continuous fun p : G × G => c p.1 p.2) (j : P →* G)
  [DiscreteTopology j.ker] (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hfib : ∀ k : P, IsConnected
    ((fun x : Fin g ⊕ Fin g → G => (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G]
  [TopologicalSpace P] [IsTopologicalGroup P] [DiscreteTopology j.ker] in
include hcomm in
/-- A product of lifted commutators lies over the value of the relator. -/
private theorem map_prod_eq_lift_freeRelator (x : Fin g ⊕ Fin g → G) :
    j (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod =
      FreeGroup.lift x (freeRelator g) := by
  rw [freeRelator, map_commutatorPrefix, commutatorPrefix, List.take_of_length_le (by simp),
    map_list_prod, List.map_ofFn]
  simp [comp_def, hcomm]

include hc hcomm hfib in
/-- **The invariant of the components.**  The product of the lifted commutators of the generators
is constant on conjugacy classes; its values are the kernel, finitely many, and its level sets
are the connected components, which are open. -/
theorem exists_componentLabel :
    letI := homConjTopology π G
    ∃ lab : HomConj π G → P,
      (∀ φ, lab (HomConj.mk φ) =
        (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod) ∧
      range lab = j.ker ∧ (range lab).Finite ∧
      (∀ y, connectedComponent y = lab ⁻¹' {lab y}) ∧
      ∀ y : HomConj π G, IsOpen (connectedComponent y) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let μ : (Fin g ⊕ Fin g → G) → P := fun x =>
    (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod
  have hμ : Continuous μ := by
    simp only [μ, List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ => hc.comp (f := fun x : Fin g ⊕ Fin g → G =>
      (x (Sum.inl i), x (Sum.inr i))) (by fun_prop)
  have hker : ∀ φ : π →* G, μ (genValues e φ) ∈ j.ker := fun φ => by
    rw [MonoidHom.mem_ker, map_prod_eq_lift_freeRelator j hcomm, lift_genValues_freeRelator]
  let ℓ : (π →* G) → j.ker := fun φ => ⟨μ (genValues e φ), hker φ⟩
  have hgv : IsInducing (genValues (G := G) e) := isInducing_genValues e
  have hℓ : Continuous ℓ := (hμ.comp hgv.continuous).subtype_mk _
  -- conjugation is a connected motion, so it does not change the value
  have hconj : ∀ (k : G) (φ : π →* G), ℓ ((MulAut.conj k).toMonoidHom.comp φ) = ℓ φ := by
    intro k φ
    have hcont : Continuous fun h : G => (MulAut.conj h).toMonoidHom.comp φ :=
      continuous_induced_rng.2 (continuous_pi fun γ => by
        exact (continuous_id.mul continuous_const).mul continuous_inv)
    refine (PreconnectedSpace.constant inferInstance (hℓ.comp hcont) (x := k) (y := 1)).trans ?_
    exact congrArg ℓ (MonoidHom.ext fun γ => by simp)
  let lab' : HomConj π G → j.ker := Quotient.lift ℓ fun φ ψ ⟨k, h⟩ => h ▸ (hconj k φ).symm
  have hlab' : Continuous lab' := continuous_coinduced_dom.2 hℓ
  have hfibre : ∀ k : j.ker, IsConnected (lab' ⁻¹' {k}) := by
    intro k
    have himage : genValues e '' (ℓ ⁻¹' {k}) = μ ⁻¹' {(k : P)} := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨φ, hφ, rfl⟩
        exact congrArg Subtype.val hφ
      · have hx1 : FreeGroup.lift x (freeRelator g) = 1 := by
          rw [← map_prod_eq_lift_freeRelator j hcomm]
          change j (μ x) = 1
          rw [show μ x = k from hx]
          exact k.2
        refine ⟨homOfValues e x hx1, Subtype.ext ?_, genValues_homOfValues e x hx1⟩
        change μ (genValues e (homOfValues e x hx1)) = k
        rw [genValues_homOfValues]
        exact hx
    have hcon : IsConnected (ℓ ⁻¹' {k}) := by
      obtain ⟨⟨x, hx⟩, hpre⟩ := hfib (k : P)
      refine ⟨?_, hgv.isPreconnected_image.1 (himage ▸ hpre)⟩
      obtain ⟨φ, hφ, -⟩ := himage.symm ▸ hx
      exact ⟨φ, hφ⟩
    have himage' : lab' ⁻¹' {k} = HomConj.mk '' (ℓ ⁻¹' {k}) := by
      refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun φ hφ => hφ)
      obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = y := ⟨_, Quotient.out_eq y⟩
      exact ⟨φ, hy, rfl⟩
    rw [himage']
    exact hcon.image _ continuous_coinduced_rng.continuousOn
  have hcomp : ∀ y, connectedComponent y = lab' ⁻¹' {lab' y} := fun y =>
    Subset.antisymm
      (fun z hz => (isPreconnected_connectedComponent.image lab' hlab'.continuousOn).subsingleton
        ⟨z, hz, rfl⟩ ⟨y, mem_connectedComponent, rfl⟩)
      ((hfibre (lab' y)).isPreconnected.subset_connectedComponent rfl)
  have hrange : range (fun y => (lab' y : P)) = j.ker := by
    refine Subset.antisymm (range_subset_iff.2 fun y => (lab' y).2) fun k hk => ?_
    obtain ⟨y, hy⟩ := (hfibre ⟨k, hk⟩).nonempty
    exact ⟨y, congrArg Subtype.val hy⟩
  refine ⟨fun y => (lab' y : P), fun φ => rfl, hrange, ?_, fun y => ?_, fun y => ?_⟩
  · rw [show (fun y => (lab' y : P)) = Subtype.val ∘ lab' from rfl, range_comp]
    refine Set.Finite.image _ ?_
    rw [← image_univ]
    exact ((isCompact_univ_homConj π G).image hlab').finite_of_discrete
  · rw [hcomp]
    ext z
    exact Subtype.ext_iff
  · rw [hcomp]
    exact (isOpen_discrete _).preimage hlab'

end Label

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
  (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
  (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
    (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)

include hS hg hsymm hpos hinv in
/-- **Open components are not null.**  If a component of the space of classes is open then its
Liouville measure on the classes with central centraliser is not zero. -/
theorem measure_connectedComponent_ne_zero {c}
    (hc : IsFundamentalGroupCycle oS x c)
    {ν : letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
      @Measure (HomConj (FundamentalGroup.Concat S x) G) (borel _)}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) ν)
    (y : HomConj (FundamentalGroup.Concat S x) G)
    (hopen : letI := homConjTopology (FundamentalGroup.Concat S x) G
      IsOpen (connectedComponent y)) :
    ν (letI := homConjTopology (FundamentalGroup.Concat S x) G; connectedComponent y) ≠ 0 := by
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  have himage : HomConj.mk '' (HomConj.mk ⁻¹' connectedComponent y) = connectedComponent y :=
    image_preimage_eq _ Quotient.mk_surjective
  rw [← himage]
  exact (isOpen_image_mk_measure_ne_zero oS g hS hg x B hsymm hpos hinv hc hν
    (hopen.preimage continuous_coinduced_rng)).2
    ⟨y.out, by rw [mem_preimage, show HomConj.mk y.out = y from Quotient.out_eq y]; exact
      mem_connectedComponent⟩

end Goldman.CompactErgodicity
