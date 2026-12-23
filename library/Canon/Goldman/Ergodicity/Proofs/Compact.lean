/-
Ergodicity of mapping classes on the classes of representations in a compact connected group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CommutatorCover
import Canon.Goldman.Ergodicity.Proofs.Compact.ComponentInvariant
import Canon.Goldman.Ergodicity.Proofs.Compact.FiniteMeasure
import Canon.Goldman.Ergodicity.Proofs.Compact.OpenComponents
import Canon.Goldman.Ergodicity.Proofs.Compact.TwistMotions
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ClassGluing
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossData
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingSet
import Canon.Goldman.Ergodicity.Statements
import Canon.Lemmas.Lie.FaithfulRepresentation

/-!
# Ergodicity of mapping classes for compact connected groups

The theorem of Pickrell and Xia.  A component of the space of classes is the set of classes over
one value `k` of the product of the lifted commutators of the handles.  On the representations
over `k` the lifted commutators of all handles but the last form the value map to which the
invariant sets descend.

## Main results

* `Goldman.CompactErgodicity.measure_label_inter_eq_zero_or_sdiff_eq_zero`: over one label.
* `Goldman.mappingClassGroup_ergodic_of_compact_connected_proved`: the theorem.
-/

open MeasureTheory Set Function LieGroup.ChartCalculus
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

universe u

namespace Goldman

namespace CompactErgodicity

section Steps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G]
  {π : Type} [Group π] {n : ℕ} (hn : 1 ≤ n) (e : π ≃* SurfaceGroup (n + 1))
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y)
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {z : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z (centralLocus π G) ν)
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  (hval : ∀ e' : π ≃* SurfaceGroup (n + 1), ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
        r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1))
          fun a b => f (e'.symm a) (e'.symm b))
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j)
  (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hcconj : ∀ (h : P) (h' : G), p h = h' → ∀ a b,
    c (h' * a * h'⁻¹) (h' * b * h'⁻¹) = h * c a b * h⁻¹)
  (hfib : ∀ g, 1 ≤ g → ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
    (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}))
  (k : P)

include hn hBc hB hsym hpos hcyc hν hfin hsq hval hι hinj hu hp hj hjp hc hcomm hcconj hfib in
/-- An invariant set is null or conull among the classes over one label. -/
theorem measure_label_inter_eq_zero_or_sdiff_eq_zero
    (hne : ∀ V : Set (π →* G), IsOpen[homTopology π G] V → V.Nonempty → ν (HomConj.mk '' V) ≠ 0)
    {A : Set (HomConj π G)}
    (hA : letI := homConjTopology π G; letI : MeasurableSpace (HomConj π G) := borel _
      MeasurableSet A)
    (hAinv : ∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A = A) :
    ν (HomConj.mk '' {φ : π →* G | (List.ofFn fun i =>
        c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} ∩ A) = 0 ∨
      ν (HomConj.mk '' {φ : π →* G | (List.ofFn fun i =>
        c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} \ A) = 0 := by
  let _ := homTopology π G
  have := secondCountableTopology_of_compact E G
  obtain ⟨O, R, hO, hR, hreg, hnull, hloc⟩ := Orbit.exists_crossData hn e B hBc hB hsym hpos hcyc
    hν hfin hsq hval hι hinj hu hp hj hjp hc hcomm hcconj hfib k hA hAinv
  obtain ⟨V, hV, hVW⟩ := Orbit.exists_sewingSet hn e B hBc hB hsym hpos hcyc hν hfin hsq hval hι
    hinj hu hp hj hjp hc hcomm hfib k hne hA hAinv
  set C : Set (π →* G) := {φ : π →* G | (List.ofFn fun i =>
    c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k}
  obtain ⟨W, hW⟩ : ∃ W : Set (π →* G), W = {φ ∈ C | (fun i : Fin n =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R ∧
        ∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O} := ⟨_, rfl⟩
  obtain ⟨hWo, hopen, hcross⟩ := Orbit.crossSet_geometry e j hcomm k hB hsym hpos hι hinj hp hjp
    hc hfib hO hR hreg W hW
  have hWC : W ⊆ C := fun φ hφ => (hW.subset hφ).1
  -- almost every representation over the label lies on a cross
  have hnW : ν (HomConj.mk '' (C \ W)) = 0 := by
    refine measure_mono_null ?_ hnull
    rintro _ ⟨φ, ⟨hφC, hφW⟩, rfl⟩
    refine ⟨φ, ⟨hφC, ?_⟩, rfl⟩
    by_contra hcon
    push Not at hcon
    exact hφW (hW ▸ ⟨hφC, hcon.1, 0, fun l _ => hcon.2 l⟩)
  obtain ⟨h1, h2, hone⟩ := hVW W hWo hWC hnW
  have hC : ν (HomConj.mk '' C \ HomConj.mk '' W) = 0 :=
    measure_mono_null (by
      rintro _ ⟨⟨φ, hφ, rfl⟩, hn⟩
      exact ⟨φ, ⟨hφ, fun hφW => hn ⟨φ, hφW, rfl⟩⟩, rfl⟩) hnW
  exact Orbit.null_or_conull_of_tuples hWo (fun N hN _ h => hne N hN h) e hopen hcross
    (fun φ h => hloc φ (hW.subset h).1 (hW.subset h).2.1 (hW.subset h).2.2) hV h1 h2 hone hC

end Steps

end CompactErgodicity

open CompactErgodicity

/-- **Ergodicity of mapping classes** (Pickrell–Xia).

Route: the steps of the paper in its numbering, each with the lemma that stands for it.
* The invariant measure that it quotes from Atiyah–Bott and Goldman, with the manifold and the
  pairing: `Goldman.CompactErgodicity.centralLocus_space`,
  `Goldman.CompactErgodicity.centralLocus_measure`.
* (A.1), (A.2), quoted there from Bhosle–Ramanathan, are proved by covering theory and
  by descent of a defect, whose critical points of small positive value have index at least two
  (`Goldman.CompactErgodicity.isConnected_setOf_eq_zero`,
  `Goldman.CompactErgodicity.isConnected_preimage_prod_commutatorLift`).  The group is not reduced
  to a torus times a simply connected one: the commutator lifts to the universal cover of `G`
  modulo its centre (`Goldman.CompactErgodicity.exists_commutatorCover`), and the values of the
  lifted relator label the components as in (A.3)
  (`Goldman.CompactErgodicity.exists_componentLabel`).  That mapping classes keep them comes from
  generation by Dehn twists (`Surface.exists_closure_dehnTwists_eq_top_proved`), each joined to the
  identity by a path (`Goldman.CompactErgodicity.image_connectedComponent_outAction`).
* (2.1.9), (2.1.16): in place of Peter–Weyl the mean ergodic theorem and the powers of a generic
  element give invariance under twist flows, using only squares of automorphisms
  (`Goldman.CompactErgodicity.exists_ae_eq_invariant_closure_powers`,
  `Goldman.CompactErgodicity.ae_forall_fixed_mem_closure_zpow`,
  `Goldman.CompactErgodicity.Orbit.exists_null_forall_pairTwist_mem_iff`).  The analytic fields of
  centralisers are `Goldman.CompactErgodicity.exists_centralizerFields`, the codimension three of
  singular elements is `Goldman.CompactErgodicity.exists_cover_singularElements`.  Trotter's
  formula is not needed: finitely many moves with spanning velocities suffice
  (`Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_isFullAt`).
* (2.1.24), (2.1.34): in place of the Baker–Campbell–Hausdorff formula the fixed vectors near the
  identity are expanded to second order (`Goldman.CompactErgodicity.exists_fixed_expansion`).  With
  analyticity in both letters, the handles whose flows fill their fibres are shown to be conull, no
  more (`Goldman.CompactErgodicity.exists_goodPair`,
  `Goldman.CompactErgodicity.exists_isOpen_goodHandle`).  In place of codimension two, one bad
  handle is allowed: nine twists exchange it with a neighbour, and the representations with at
  most one bad handle have connected fibres over the tuples of lifted commutators
  (`Goldman.CompactErgodicity.Orbit.exists_swap_of_twist_closed`,
  `Goldman.CompactErgodicity.Orbit.exists_crossData`,
  `Goldman.CompactErgodicity.Orbit.crossSet_geometry`).
* The Lebesgue class of the values in (2.1.5) is replaced by regular values at almost every class
  (`Goldman.CompactErgodicity.Orbit.measure_exists_not_regularValue_eq_zero`) and dense values
  (`Goldman.CompactErgodicity.Orbit.dense_image_commutatorTuple`).
* Section 3, for the classes of the closed surface alone: no induction on the genus by the sewing
  lemma (1.3) and no two-holed torus (2.2.3).  An invariant set is a function of the tuple of the
  lifted commutators of all handles
  (`Goldman.CompactErgodicity.Orbit.null_or_conull_of_tuples`).  In place of
  the interior of an image in (3.10), the rates of twists along curves through two neighbouring
  handles span the tuples at representations with all handles turned to one torus
  (`Goldman.CompactErgodicity.mem_centerSubmodule_of_orthogonal_pairRates`,
  `Goldman.CompactErgodicity.Orbit.exists_mem_isFullAt_fibre`,
  `Goldman.CompactErgodicity.Orbit.exists_sewingSet`), which exist off the exceptional values of
  codimension two as in (B.1) and (B.5) (`Goldman.CompactErgodicity.exists_regular_pair`,
  `Goldman.CompactErgodicity.exists_smallValues`). -/
theorem mappingClassGroup_ergodic_of_compact_connected_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let U := centralLocus (FundamentalGroup.Concat S x) G
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    let d := (2 * g - 2) * Module.finrank ℝ E +
      2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    IsCompact (Set.univ : Set (HomConj (FundamentalGroup.Concat S x) G)) ∧
    IsOpen (HomConj.mk '' U) ∧ Dense (HomConj.mk '' U) ∧
    (∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
      IsHomeomorph
        (outAction (G := G) (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)))) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      (∀ φ ∈ U, ∀ u : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
          cupPairing 𝓘(ℝ, E) B φ c u u = 0 ∧
          ((∀ v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
              cupPairing 𝓘(ℝ, E) B φ c u v = 0) ↔
            ∃ X, ∀ γ, u γ = LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X - X)) ∧
      ∃ ν : Measure (HomConj (FundamentalGroup.Concat S x) G),
        IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν' → ν' = ν) ∧
        (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
          ν.map (outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f))) = ν) ∧
        (∀ B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), B'.IsSymm →
          (∀ X, X ≠ 0 → 0 < B' X X) →
          (∀ (h : G) X Y, B' (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
            (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B' X Y) →
          ∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' → ∀ A, ν' A = 0 ↔ ν A = 0) ∧
        ∀ y : HomConj (FundamentalGroup.Concat S x) G,
          (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
            outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) ''
              connectedComponent y = connectedComponent y) ∧
          ν (connectedComponent y) ≠ 0 ∧
          ∀ A ⊆ connectedComponent y, MeasurableSet A →
            (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
              outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) '' A = A) →
            ν A = 0 ∨ ν (connectedComponent y \ A) = 0 := by
  intro U
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨hcpt, hUo, hUd, hM, hhom, hex⟩ := centralLocus_space oS g hS hg x B hsymm hpos hinv
  refine ⟨hcpt, hUo, hUd, hM, hhom, hex, fun z hz => ?_⟩
  obtain ⟨hpair, ν, hν, huniq, hinvν, hB'⟩ := centralLocus_measure oS g hS hg x B hsymm hpos hinv hz
  refine ⟨hpair, ν, hν, huniq, hinvν, hB', fun y => ⟨fun f hf => ?_,
    (connectedComponent_clauses oS g hS hg x B hsymm hpos hinv hz hν y).2,
    fun A hAC hA hAinv => ?_⟩⟩
  · have : T2Space S := hS.t2Space
    exact image_connectedComponent_outAction x E G oS hS (by omega) f hf y
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, hposc, -⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨N, ι, hι, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation (E := E) (G := G)
  obtain ⟨P, _, _, _, _, _, _, _, p, j, c, hp, -, -, hj, hjp, _, hc, hcomm, -, hcconj, hfib⟩ :=
    exists_commutatorCover Bc hB hsym hposc
  obtain ⟨lab, hlab, -, -, hcomp, -⟩ :=
    exists_componentLabel e hc j hcomm (hfib (n + 1) (by omega))
  have key := measure_label_inter_eq_zero_or_sdiff_eq_zero (E := E) (by omega : 1 ≤ n) e B hBc hB
    hsym hposc (exists_evaluation oS (n + 1) hS x hg hz e).1 hν
    (measure_univ_lt_top_centralLocus hS hg hsymm hpos hinv hz hν)
    (fun β => map_comap_mul_self_eq hS (by omega) hinvν β)
    (fun e' => (exists_evaluation oS (n + 1) hS x hg hz e').2) hι hinj hu hp hj hjp hc hcomm
    hcconj hfib (lab y)
    (fun V hV => (isOpen_image_mk_measure_ne_zero oS (n + 1) hS hg x B hsymm hpos hinv hz hν hV).2)
    hA (preimage_comap_mul_self_eq hS (by omega) hAinv)
  have hCk : HomConj.mk '' {φ : FundamentalGroup.Concat S x →* G |
      (List.ofFn fun i => c (genValues e φ (Sum.inl i)) (genValues e φ (Sum.inr i))).prod = lab y} =
        connectedComponent y := by
    rw [hcomp y]
    refine Subset.antisymm (image_subset_iff.2 fun φ hφ => (hlab φ).trans hφ) fun w hw => ?_
    obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = w := ⟨_, Quotient.out_eq w⟩
    exact ⟨φ, (hlab φ).symm.trans hw, rfl⟩
  rw [hCk, inter_eq_right.2 hAC] at key
  exact key

end Goldman
