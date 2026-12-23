/-
Transfers for finite groups.
-/
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.BallCollapse
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Naturality
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Transfers for finite groups

For a finite group `G` the adjoint bundles are zero, and the transfer for a subgroup `K` is the
transfer of the finite cover `E/K → E/G`.  A map from a compact space `E` to `ℝ^N` that is constant
on the `K`-orbits and separates the `K`-orbits of each `G`-orbit gives one, by the collapse onto
small balls.

## Main results

* `ComplementaryLemmas.exists_finiteCollapse`: the collapse exists.
* `ComplementaryLemmas.exists_finiteTransfer`: it is a transfer.
-/

universe w v u t

open CategoryTheory Topology Unitary OnePoint

namespace ComplementaryLemmas


variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G K : Subgroup (unitary A)}

/-- A differentiable curve through `1` in a finite group is constant near the start. -/
theorem eventually_eq_one_of_hasDerivAt [Finite G] {γ : ℝ → G} {X : A} (h0 : γ 0 = 1)
    (hγ : HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0) : ∀ᶠ t in nhds 0, γ t = 1 := by
  let F : Set A := Set.range fun g : {g : G // g ≠ 1} => ((g.1 : unitary A) : A)
  have hF : IsOpen Fᶜ := (Set.finite_range _).isClosed.isOpen_compl
  have h1 : ((γ 0 : unitary A) : A) ∈ Fᶜ := by
    rintro ⟨g, hg⟩
    rw [h0] at hg
    exact g.2 (Subtype.ext (Subtype.ext hg))
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (hF.mem_nhds h1)] with t ht
  by_contra hne
  exact ht ⟨⟨γ t, hne⟩, rfl⟩

/-- The Lie algebra of a finite group is zero. -/
theorem subsingleton_lieAlgebra [Finite G] : Subsingleton (lieAlgebra G) := by
  refine subsingleton_of_forall_eq 0 fun X => Subtype.ext ?_
  obtain ⟨γ, h0, hγ⟩ := X.2
  refine hγ.unique ((hasDerivAt_const (0 : ℝ) (1 : A)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_eq_one_of_hasDerivAt h0 hγ] with t ht
  rw [ht]
  rfl

variable {P : Action TopCat.{t} G}

/-- For a finite group the Thom space over a compact Hausdorff space is a Hausdorff space. -/
theorem t2Space_adjointThom [Finite G] [CompactSpace P.V] [T2Space P.V] :
    T2Space (adjointThom G P).right := by
  have := subsingleton_lieAlgebra (G := G)
  let Z := (P.V × OnePoint (lieAlgebra G)) ⊕ PUnit.{t + 1}
  let act (g : G) : Z → Z := Sum.map (Prod.map (P.ρ g).hom id) id
  let mk : Z → (adjointThom G P).right := Quot.mk _
  have hact (g : G) (a : Z) : mk (act g a) = mk a := by
    rcases a with ⟨x, X⟩ | _
    · induction X using OnePoint.rec with
      | infty => exact (adjointThom_infty _).trans (adjointThom_infty x).symm
      | coe X => exact (adjointThomMk_eq_iff.2 ⟨g, rfl, Subsingleton.elim _ _⟩).symm
    · rfl
  let I : Set Z := {a | Sum.elim (fun p => p.2 = ∞) (fun _ => True) a}
  have hI : IsClosed I := by
    refine isClosed_sum_iff.2 ⟨?_, isClosed_univ⟩
    exact (isClosed_infty (X := lieAlgebra G)).preimage
      (continuous_snd : Continuous fun p : P.V × OnePoint (lieAlgebra G) => p.2)
  have hI' (a : Z) (ha : a ∈ I) : mk a = (adjointThom G P).pt := by
    rcases a with ⟨x, X⟩ | _
    · obtain rfl : X = ∞ := ha
      exact adjointThom_infty x
    · rfl
  refine IsQuotientMap.t2Space_of_isClosed_ker (X := Z) (π := mk) isQuotientMap_quot_mk ?_
  convert (hI.prod hI).union (isClosed_iUnion_of_finite fun g : G =>
    isClosed_eq ((show Continuous (act g) from
      (((P.ρ g).hom.continuous.prodMap continuous_id).sumMap continuous_id)).comp continuous_fst)
      continuous_snd) using 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_iUnion]
  constructor
  · intro h
    rcases a with ⟨x, X⟩ | _ <;> rcases b with ⟨y, Y⟩ | _
    · induction X using OnePoint.rec with
      | infty =>
        induction Y using OnePoint.rec with
        | infty => exact .inl ⟨rfl, rfl⟩
        | coe Y => exact (adjointThomMk_ne_pt y Y (h.symm.trans (adjointThom_infty x))).elim
      | coe X =>
        induction Y using OnePoint.rec with
        | infty => exact (adjointThomMk_ne_pt x X (h.trans (adjointThom_infty y))).elim
        | coe Y =>
          obtain ⟨g, rfl, -⟩ := adjointThomMk_eq_iff.1 h
          exact .inr ⟨g, by rw [Subsingleton.elim Y X]; rfl⟩
    · induction X using OnePoint.rec with
      | infty => exact .inl ⟨rfl, trivial⟩
      | coe X => exact (adjointThomMk_ne_pt x X h).elim
    · induction Y using OnePoint.rec with
      | infty => exact .inl ⟨trivial, rfl⟩
      | coe Y => exact (adjointThomMk_ne_pt y Y h.symm).elim
    · exact .inl ⟨trivial, trivial⟩
  · rintro (⟨ha, hb⟩ | ⟨g, hg⟩)
    · exact (hI' a ha).trans (hI' b hb).symm
    · exact (hact g a).symm.trans (congrArg mk hg)

/-- The zero section of the Thom space is continuous. -/
theorem continuous_adjointThomMk_zero :
    Continuous fun x : P.V => adjointThomMk (P := P) G x 0 :=
  continuous_quot_mk.comp (continuous_inl.comp (continuous_id.prodMk continuous_const))

/-- For a finite group the zero section of the Thom space is an open map on `P`. -/
theorem isOpenMap_adjointThomMk_zero [Finite G] :
    IsOpenMap fun x : P.V => adjointThomMk (P := P) G x 0 := by
  have := subsingleton_lieAlgebra (G := G)
  intro U hU
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert (isOpen_iUnion fun g : G => hU.preimage (P.ρ g).hom.continuous).prod
      (isOpen_range_coe (X := lieAlgebra G)) using 1
    ext ⟨x, X⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨y, hy, h⟩
      induction X using OnePoint.rec with
      | infty => exact (adjointThomMk_ne_pt y 0 (h.trans (adjointThom_infty x))).elim
      | coe X =>
        obtain ⟨g, h', -⟩ := adjointThomMk_eq_iff.1 h.symm
        exact ⟨⟨g, by rwa [h']⟩, X, rfl⟩
    · rintro ⟨⟨g, hg⟩, X, rfl⟩
      exact ⟨_, hg, (adjointThomMk_eq_iff.2 ⟨g, rfl, Subsingleton.elim _ _⟩).symm⟩
  · convert isOpen_empty using 1
    ext a
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, -, h⟩
    exact adjointThomMk_ne_pt y 0 h

/-- **Finite covers.** For a finite group `G` and a map from a compact space `P` to `ℝ^N` that is
constant on the `K`-orbits and keeps different `K`-orbits in one `G`-orbit at least `2r` apart, the
collapse onto the balls of radius `r` exists. -/
theorem exists_finiteCollapse [Finite G] [CompactSpace P.V] [T2Space P.V] (hK : K ≤ G) {N : ℕ}
    (c : C(P.V, EuclideanSpace ℝ (Fin N)))
    (hc : ∀ (k : K) (x : P.V), c ((P.ρ (Subgroup.inclusion hK k)).hom x) = c x) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ (g : G) (x : P.V), (g : unitary A) ∉ K → r + r ≤ dist (c x) (c ((P.ρ g).hom x))) :
    ∃ C : AdjointCollapse hK P N, C.emb = c ∧ C.radius = r := by
  have := subsingleton_lieAlgebra (G := G)
  have hKf : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective hK)
  have := subsingleton_lieAlgebra (G := K)
  have := t2Space_adjointThom (P := P)
  let P' : Action TopCat.{t} K := (Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P
  obtain ⟨m, hin, hout⟩ := exists_ball_collapse (X := adjointThom G P) (Y := adjointThom K P')
    (N := N) (Q := P.V) (π := fun x => adjointThomMk G x 0)
    (ρ := fun x => adjointThomMk (P := P') K x 0)
    continuous_adjointThomMk_zero isOpenMap_adjointThomMk_zero (fun x => adjointThomMk_ne_pt x 0)
    (continuous_adjointThomMk_zero (P := P')) c.continuous hr (by
      intro x y h
      obtain ⟨g, rfl, -⟩ := adjointThomMk_eq_iff.1 h
      by_cases hg : (g : unitary A) ∈ K
      · exact .inl ⟨adjointThomMk_eq_iff.2 ⟨⟨g, hg⟩, rfl, Subsingleton.elim _ _⟩,
          (hc ⟨g, hg⟩ x).symm⟩
      · exact .inr (Metric.ball_disjoint_ball (hsep g x hg)))
  refine ⟨{ emb := c
            emb_smul := hc
            deriv := fun _ => 0
            hasDerivAt := fun x γ X h0 hγ => ?_
            retract := 0
            retract_of_mem := fun _ _ => Subsingleton.elim _ _
            retract_adjointRep := fun _ _ => Subsingleton.elim _ _
            radius := r
            radius_pos := hr
            map := m
            map_tube := fun x X y _ => ?_
            map_outside := fun x X z h => ?_ }, rfl, rfl⟩
  · refine (hasDerivAt_const (0 : ℝ) (c x)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_eq_one_of_hasDerivAt h0 hγ] with t ht
    rw [ht, map_one]
    rfl
  · rw [Subsingleton.elim X 0, LinearMap.zero_apply, LinearMap.zero_apply, zero_add]
    exact hin x y
  · rw [Subsingleton.elim X 0]
    refine hout x z fun y hy hz => ?_
    obtain ⟨g, rfl, -⟩ := adjointThomMk_eq_iff.1 hy.symm
    rw [← OpenPartialHomeomorph.univBall_target _ hr] at hz
    exact h g _ (fun _ => inner_zero_left _) (OpenPartialHomeomorph.right_inv _ hz)

/-- **Transfers of finite covers.**  The collapse of a compact free `G`-space `E` for a finite group
`G` is a transfer. -/
theorem exists_finiteTransfer [Finite G] {E : Action TopCat.{t} G} [CompactSpace E.V] [T2Space E.V]
    (hE : ∀ (g : G) (x : E.V), (E.ρ g).hom x = x → g = 1) (hK : K ≤ G) {N : ℕ}
    (c : C(E.V, EuclideanSpace ℝ (Fin N)))
    (hc : ∀ (k : K) (x : E.V), c ((E.ρ (Subgroup.inclusion hK k)).hom x) = c x) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ (g : G) (x : E.V), (g : unitary A) ∉ K → r + r ≤ dist (c x) (c ((E.ρ g).hom x)))
    {D : Type u} [Category.{v} D] (Φ : Topology.FormalSuspension.{t} ⥤ D) :
    ∃ (C : AdjointCollapse hK E N) (R : AdjointThomTransfer hK E Φ),
      C.emb = c ∧ C.radius = r ∧ R.tr = Φ.map (desuspend C.map) := by
  have := subsingleton_lieAlgebra (G := G)
  have hKf : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective hK)
  obtain ⟨C, h1, h2⟩ := exists_finiteCollapse hK c hc hr hsep
  refine ⟨C, ⟨inferInstance, (Set.toFinite (K : Set (unitary A))).isClosed,
    continuous_prod_of_discrete_left.2 fun g => (E.ρ g).hom.continuous, hE,
    Φ.map (desuspend C.map), fun P f _ _ _ => ?_⟩, h1, h2, rfl⟩
  have hf (g : G) (x : P.V) : f.hom.hom ((P.ρ g).hom x) = (E.ρ g).hom (f.hom.hom x) :=
    ConcreteCategory.congr_hom (f.comm g) x
  obtain ⟨C', h1', h2'⟩ := exists_finiteCollapse hK (P := P) (c.comp f.hom.hom)
    (fun k x => (congrArg c (hf _ x)).trans (hc k _)) hr
    (fun g x hg => (hsep g _ hg).trans_eq (congrArg (dist _) (congrArg c (hf g x).symm)))
  refine ⟨N, C', (Φ.map_comp _ _).symm.trans (congrArg Φ.map ?_)⟩
  refine AdjointCollapse.natural_desuspend f C C' (fun x => by rw [h1, h1']; rfl)
    (fun x => LinearMap.ext fun X => ?_) (h2'.trans h2.symm) (LinearMap.ext fun X => ?_)
  · rw [Subsingleton.elim X 0, map_zero, map_zero]
  · rw [Subsingleton.elim X 0, map_zero, map_zero]

end ComplementaryLemmas
