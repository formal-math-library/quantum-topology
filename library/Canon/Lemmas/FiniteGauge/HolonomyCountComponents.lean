/-
The integral of the action over the flat bundles on a space with several components.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.HolonomyExists

/-!
# The integral of the action over flat bundles, by connected components

On a compact locally path-connected space the flat bundles are the families of flat bundles on
the connected components, and a flat bundle on a component is classified by its holonomy at a
base point up to conjugation.  So the integral of the action over all flat bundles, each with
the mass `1 / #Aut`, is the product over the components of the sums of the actions of the
homomorphisms from the fundamental group to the gauge group, divided by the order of the group.

The proof is the one for a path-connected space
(`FiniteGauge.bundleIntegral_univ_eq_finsum_holonomy`), with a base point `x c` in every
connected component `c`: the gauge classes of the path transports are the orbits of the
families of homomorphisms `γ c` from the fundamental groups at the base points to `G` under the
conjugations by the families of elements `g c` of `G`, with the same stabilisers.

## Main results

* `PathTransport.ofComponents`: the path transport made of one path transport for every
  connected component; `PathTransport.exists_forall_holonomyHom_eq`: every family of
  homomorphisms is the family of the holonomies of a path transport.
* `PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj`: path transports with conjugate
  holonomies at the base points differ by a gauge transformation.
* `FiniteGauge.card_stabilizer_eq_card_forall_conj`: the gauge transformations which fix a path
  transport correspond to the families of elements that commute with its holonomies.
* `FiniteGauge.bundleIntegral_univ_eq_finsum_forall_holonomy`: the integral over all flat
  bundles of a gauge invariant function is its sum over the families of homomorphisms, divided
  by the number of the families of elements of the group.
* `FiniteGauge.bundleIntegral_chainPhase_finsum_eq_finprod`: the integral of the action.
-/

open AlgebraicTopology

noncomputable section

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

namespace PathTransport

/-- The path transport made of a family of path transports, one for every connected component:
a path is transported by the member of the family for the component of its source. -/
def ofComponents (T : ConnectedComponents X → PathTransport X G) : PathTransport X G where
  toFun {a _} p := (T (ConnectedComponents.mk a)).toFun p
  map_trans {a b _} p q := by
    have h : ConnectedComponents.mk b = ConnectedComponents.mk a :=
      ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component a ⟨p⟩)
    rw [(T _).map_trans, h]
  map_homotopic h := (T _).map_homotopic h

/-- The holonomy at a point of the path transport made of a family is the holonomy of the
member of the family for the component of the point. -/
theorem holonomyHom_ofComponents (T : ConnectedComponents X → PathTransport X G) (a : X) :
    (ofComponents T).holonomyHom a = (T (ConnectedComponents.mk a)).holonomyHom a :=
  MonoidHom.ext fun c => by
    induction c using Quotient.inductionOn with
    | _ p => rfl

/-- **Every family of homomorphisms is a family of holonomies.**  For base points `x c` in the
connected components `c` of a space, every family of homomorphisms from the fundamental groups
at the base points to `G` is the family of the holonomies of one path transport. -/
theorem exists_forall_holonomyHom_eq (x : ConnectedComponents X → X)
    (hx : ∀ c, ConnectedComponents.mk (x c) = c) (γ : ∀ c, FundamentalGroup X (x c) →* G) :
    ∃ τ : PathTransport X G, ∀ c, τ.holonomyHom (x c) = γ c := by
  choose T hT using fun c => exists_holonomyHom_eq_of_point (x c) (γ c)
  refine ⟨ofComponents T, fun c => ?_⟩
  rw [holonomyHom_ofComponents, hx c, hT c]

/-- In a locally path-connected space every point is joined by a path to the base point of its
connected component. -/
theorem nonempty_path_of_connectedComponents_mk_eq [LocallyPathConnectedSpace X]
    (x : ConnectedComponents X → X) (hx : ∀ c, ConnectedComponents.mk (x c) = c)
    (c : ConnectedComponents X) (a : X) (ha : ConnectedComponents.mk a = c) :
    Nonempty (Path (x c) a) := by
  have h1 : a ∈ connectedComponent (x c) :=
    ConnectedComponents.coe_eq_coe'.1 (ha.trans (hx c).symm)
  rw [← pathComponent_eq_connectedComponent] at h1
  exact h1

/-- Two path transports on a locally path-connected space whose values on the loops at the
base point `x c` of every connected component `c` are conjugate by an element `g c` of the
group differ by a gauge transformation with the values `g c` at the base points. -/
theorem exists_eq_gauge_of_forall_loop_conj [LocallyPathConnectedSpace X]
    (ρ ρ' : PathTransport X G) (x : ConnectedComponents X → X)
    (hx : ∀ c, ConnectedComponents.mk (x c) = c) (g : ConnectedComponents X → G)
    (h : ∀ c (p : Path (x c) (x c)), ρ'.toFun p = (g c)⁻¹ * ρ.toFun p * g c) :
    ∃ k : X → G, (∀ c, k (x c) = g c) ∧ ρ' = ρ.gauge k := by
  let Q : ∀ (c : ConnectedComponents X) (a : X), ConnectedComponents.mk a = c → Path (x c) a :=
    fun c a ha => (nonempty_path_of_connectedComponents_mk_eq x hx c a ha).some
  let kfun : ∀ (c : ConnectedComponents X) (a : X), ConnectedComponents.mk a = c → G :=
    fun c a ha => (ρ.toFun (Q c a ha))⁻¹ * g c * ρ'.toFun (Q c a ha)
  let k : X → G := fun a => kfun _ a rfl
  have hk : ∀ (c : ConnectedComponents X) (a : X) (ha : ConnectedComponents.mk a = c),
      k a = kfun c a ha := by
    intro c a ha
    subst ha
    rfl
  refine ⟨k, fun c => ?_, ext' fun {a b} p => ?_⟩
  · rw [hk c (x c) (hx c)]
    change (ρ.toFun (Q c (x c) (hx c)))⁻¹ * g c * ρ'.toFun (Q c (x c) (hx c)) = g c
    rw [h c]
    group
  · have hb : ConnectedComponents.mk b = ConnectedComponents.mk a :=
      ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component a ⟨p⟩)
    rw [gauge_toFun, hk _ b hb]
    change ρ'.toFun p = ((ρ.toFun (Q _ a rfl))⁻¹ * g _ * ρ'.toFun (Q _ a rfl))⁻¹ * ρ.toFun p *
      ((ρ.toFun (Q _ b hb))⁻¹ * g _ * ρ'.toFun (Q _ b hb))
    have hℓ := h _ (((Q _ a rfl).trans p).trans (Q _ b hb).symm)
    rw [ρ'.map_trans, ρ'.map_trans, ρ.map_trans, ρ.map_trans, toFun_symm, toFun_symm] at hℓ
    have e : ρ'.toFun p = (ρ'.toFun (Q _ a rfl))⁻¹ *
        (ρ'.toFun (Q _ a rfl) * ρ'.toFun p * (ρ'.toFun (Q _ b hb))⁻¹) * ρ'.toFun (Q _ b hb) := by
      group
    rw [e, hℓ]
    group

/-- Two path transports on a locally path-connected space whose holonomies at the base point
`x c` of every connected component `c` are conjugate by an element `g c` of the group differ by
a gauge transformation with the values `g c` at the base points. -/
theorem exists_eq_gauge_of_forall_holonomyHom_conj [LocallyPathConnectedSpace X]
    (ρ ρ' : PathTransport X G) (x : ConnectedComponents X → X)
    (hx : ∀ c, ConnectedComponents.mk (x c) = c) (g : ConnectedComponents X → G)
    (h : ∀ c (u : FundamentalGroup X (x c)),
      ρ'.holonomyHom (x c) u = (g c)⁻¹ * ρ.holonomyHom (x c) u * g c) :
    ∃ k : X → G, (∀ c, k (x c) = g c) ∧ ρ' = ρ.gauge k := by
  refine exists_eq_gauge_of_forall_loop_conj ρ ρ' x hx g fun c p => ?_
  have h1 := h c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  rw [holonomyHom_mk, holonomyHom_mk] at h1
  have h2 : ρ'.toFun p = ((ρ'.toFun p)⁻¹)⁻¹ := (inv_inv _).symm
  rw [h2, h1]
  group

/-- A gauge transformation that leaves a path transport on a locally path-connected space
unchanged is determined by its values at the base points of the connected components. -/
theorem eq_of_gauge_eq_self_of_forall_eq [LocallyPathConnectedSpace X] (ρ : PathTransport X G)
    (x : ConnectedComponents X → X) (hx : ∀ c, ConnectedComponents.mk (x c) = c)
    {k k' : X → G} (hk : ρ.gauge k = ρ) (hk' : ρ.gauge k' = ρ) (h : ∀ c, k (x c) = k' (x c)) :
    k = k' := by
  funext a
  obtain ⟨q⟩ := nonempty_path_of_connectedComponents_mk_eq x hx _ a rfl
  have h1 := congrArg (fun τ : PathTransport X G => τ.toFun q) hk
  have h2 := congrArg (fun τ : PathTransport X G => τ.toFun q) hk'
  simp only [gauge_toFun] at h1 h2
  have e : k a = (ρ.toFun q)⁻¹ * k (x (ConnectedComponents.mk a)) *
      ((k (x (ConnectedComponents.mk a)))⁻¹ * ρ.toFun q * k a) := by group
  have e' : k' a = (ρ.toFun q)⁻¹ * k' (x (ConnectedComponents.mk a)) *
      ((k' (x (ConnectedComponents.mk a)))⁻¹ * ρ.toFun q * k' a) := by group
  rw [e, e', h1, h2, h]

end PathTransport

namespace FiniteGauge

/-- On a locally path-connected space, the gauge transformations that leave a path transport
unchanged correspond, by their values at the base points `x c` of the connected components, to
the families of elements of the group that commute with the holonomies at the base points: the
automorphisms of a flat bundle are the centralisers of its holonomies, one in each component. -/
theorem card_stabilizer_eq_card_forall_conj [LocallyPathConnectedSpace X] (ρ : PathTransport X G)
    (x : ConnectedComponents X → X) (hx : ∀ c, ConnectedComponents.mk (x c) = c) :
    Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧ ρ.gauge k = ρ} =
      Nat.card {g : ConnectedComponents X → G // ∀ c (u : FundamentalGroup X (x c)),
        g c * ρ.holonomyHom (x c) u * (g c)⁻¹ = ρ.holonomyHom (x c) u} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun k => ⟨fun c => k.1 (x c), fun c u => ?_⟩) ⟨fun k k' h => ?_, fun g => ?_⟩)
  · have h1 := PathTransport.holonomyHom_gauge ρ k.1 (x c) u
    rw [k.2.2] at h1
    conv_lhs => rw [h1]
    group
  · refine Subtype.ext (PathTransport.eq_of_gauge_eq_self_of_forall_eq ρ x hx k.2.2 k'.2.2
      fun c => ?_)
    exact congrFun (congrArg Subtype.val h) c
  · obtain ⟨k, hk, e⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj ρ ρ x hx g.1
      fun c u => by
        have h1 := g.2 c u
        conv_rhs => rw [← h1]
        group
    exact ⟨⟨k, fun y hy => absurd hy (Set.notMem_empty _), e.symm⟩, Subtype.ext (funext hk)⟩

/-- **The integral over all flat bundles is a sum over the families of homomorphisms.**  On a
locally path-connected space with finitely many connected components, with a base point `x c`
in every component `c`, for a finite group `G`, the integral over the flat `G`-bundles of a
gauge invariant function `F`, each bundle with the mass `1 / #Aut`, is the sum of `F` over the
families `γ` of homomorphisms from the fundamental groups at the base points to `G`, divided
by the number of the families of elements of `G`; the value at `γ` is taken on a path transport
`τ γ` with the holonomies `γ`. -/
theorem bundleIntegral_univ_eq_finsum_forall_holonomy [LocallyPathConnectedSpace X]
    [Finite (ConnectedComponents X)] [Finite G] (x : ConnectedComponents X → X)
    (hx : ∀ c, ConnectedComponents.mk (x c) = c)
    [∀ c, Finite (FundamentalGroup X (x c) →* G)] (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ)
    (τ : (∀ c, FundamentalGroup X (x c) →* G) → PathTransport X G)
    (hτ : ∀ γ c, (τ γ).holonomyHom (x c) = γ c) :
    bundleIntegral (∅ : Set X) Set.univ F =
      (Nat.card (ConnectedComponents X → G) : ℂ)⁻¹ *
        ∑ᶠ γ : ∀ c, FundamentalGroup X (x c) →* G, F (τ γ) := by
  let _ : ∀ c, MulAction G (FundamentalGroup X (x c) →* G) :=
    fun c => MonoidHom.conjMulAction (FundamentalGroup X (x c)) G
  have hsmul : ∀ (g : ConnectedComponents X → G) (γ : ∀ c, FundamentalGroup X (x c) →* G)
      (c : ConnectedComponents X) (u : FundamentalGroup X (x c)),
      (g • γ) c u = g c * γ c u * (g c)⁻¹ := fun g γ c u => rfl
  let f : (∀ c, FundamentalGroup X (x c) →* G) →
      Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ) :=
    fun γ => Quotient.mk _ ⟨τ γ, Set.mem_univ _⟩
  have hout : ∀ γ, ∃ k : X → G, τ γ = (f γ).out.1.gauge k := by
    intro γ
    obtain ⟨k, -, e⟩ : (gaugeSetoid (G := G) (∅ : Set X) Set.univ).r (f γ).out
        ⟨τ γ, Set.mem_univ _⟩ := Quotient.exact (Quotient.out_eq (f γ))
    exact ⟨k, e⟩
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ ρ =>
      obtain ⟨k, -, e⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj
        (τ fun c => ρ.1.holonomyHom (x c)) ρ.1 x hx (fun _ => 1) fun c u => by
          rw [hτ]
          group
      exact ⟨fun c => ρ.1.holonomyHom (x c), Quotient.sound
        ⟨k, fun y hy => absurd hy (Set.notMem_empty _), e⟩⟩
  have hfiber : ∀ γ γ' : ∀ c, FundamentalGroup X (x c) →* G,
      f γ = f γ' ↔ γ ∈ MulAction.orbit (ConnectedComponents X → G) γ' := by
    intro γ γ'
    constructor
    · intro h
      obtain ⟨k, -, e⟩ : (gaugeSetoid (G := G) (∅ : Set X) Set.univ).r ⟨τ γ, Set.mem_univ _⟩
          ⟨τ γ', Set.mem_univ _⟩ := Quotient.exact h
      refine ⟨fun c => k (x c), funext fun c => MonoidHom.ext fun u => ?_⟩
      have h1 := PathTransport.holonomyHom_gauge (τ γ) k (x c) u
      rw [← e, hτ, hτ] at h1
      change k (x c) * γ' c u * (k (x c))⁻¹ = γ c u
      rw [h1]
      group
    · rintro ⟨g, rfl⟩
      obtain ⟨k, -, e⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj
        (τ (g • γ')) (τ γ') x hx g fun c u => by
          rw [hτ, hτ, hsmul]
          group
      exact Quotient.sound ⟨k, fun y hy => absurd hy (Set.notMem_empty _), e⟩
  have hn : ∀ γ : ∀ c, FundamentalGroup X (x c) →* G,
      Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧
        (f γ).out.1.gauge k = (f γ).out.1} =
        Nat.card (MulAction.stabilizer (ConnectedComponents X → G) γ) := by
    intro γ
    obtain ⟨k, e⟩ := hout γ
    rw [card_stabilizer_eq_card_forall_conj _ x hx]
    have h1 : (fun c => (f γ).out.1.holonomyHom (x c)) = (fun c => k (x c)) • γ :=
      funext fun c => MonoidHom.ext fun u => by
        have h2 := PathTransport.holonomyHom_gauge (f γ).out.1 k (x c) u
        rw [← e, hτ] at h2
        rw [hsmul, h2]
        group
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_))
      (Nat.card_congr (MulAction.stabilizerEquivStabilizer h1).toEquiv).symm
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      exact funext fun c => MonoidHom.ext fun u => h c u
    · intro h c u
      exact DFunLike.congr_fun (congrFun h c) u
  have key := MulAction.finsum_div_eq_finsum_comp_div_card (ConnectedComponents X → G)
    (∀ c, FundamentalGroup X (x c) →* G) ℂ f hf hfiber
    (fun q => Nat.card {k : X → G // (∀ y ∈ (∅ : Set X), k y = 1) ∧
      q.out.1.gauge k = q.out.1}) hn (fun q => F q.out.1)
  unfold bundleIntegral
  rw [key, div_eq_inv_mul]
  congr 1
  refine finsum_congr fun γ => ?_
  obtain ⟨k, e⟩ := hout γ
  rw [e, hF]

variable {α : G → G → G → Circle}

/-- The value of a cochain on a finite sum of chains is the product of the values. -/
theorem chainPhase_sum_right {n : ℕ} {ι : Type*} (φ : singularCochain X (Additive Circle) n)
    (s : Finset ι) (z : ι → singularChain X n) :
    chainPhase φ (∑ i ∈ s, z i) = ∏ i ∈ s, chainPhase φ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, chainPhase_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, chainPhase_add_right, ih]

/-- The action of the holonomy of a path transport at a point of a path-connected set is the
action of the path transport, for a cocycle, on the chains without boundary carried by the
set. -/
theorem holonomyAction₃_holonomyHom_of_mem (hα : groupCohomology.IsMulCocycle₃B α)
    (τ : PathTransport X G) {S : Set X} (hS : IsPathConnected S) {x₀ : X} (hx₀ : x₀ ∈ S)
    {w : singularChain X 3} (hwS : w ∈ singularChainsIn X S 3)
    (hw : singularChainBoundary X 3 w = 0) :
    holonomyAction₃ α x₀ (τ.holonomyHom x₀) w = chainPhase (τ.cochain₃ α) w := by
  have h := exists_pathTransport_holonomy x₀ (τ.holonomyHom x₀)
  exact chainPhase_cochain₃_eq_of_forall_loop_of_mem hα τ h.choose hS hx₀
    (fun p => inv_injective ((h.choose_spec p).symm.trans (PathTransport.holonomyHom_mk τ p)))
    hwS hw

/-- **The integral of the action over the flat bundles, by components.**  On a compact locally
path-connected space, for base points `x c` and cycles `w c` in the connected components `c`,
the integral over all flat bundles of the action on the sum of the cycles is the product, over
the components, of the sums of the actions of the homomorphisms from the fundamental group at
`x c` to `G` on `w c`, divided by the order of `G`. -/
theorem bundleIntegral_chainPhase_finsum_eq_finprod [CompactSpace X]
    [LocallyPathConnectedSpace X] [Finite G] (hα : groupCohomology.IsMulCocycle₃B α)
    (x : ConnectedComponents X → X) (hx : ∀ c, ConnectedComponents.mk (x c) = c)
    (hfin : ∀ c, Finite (FundamentalGroup X (x c) →* G))
    (w : ConnectedComponents X → singularChain X 3)
    (hw : ∀ c, w c ∈ singularChainsIn X (connectedComponent (x c)) 3)
    (hb : ∀ c, singularChainBoundary X 3 (w c) = 0) :
    bundleIntegral (∅ : Set X) Set.univ
        (fun ρ => (chainPhase (ρ.cochain₃ α) (∑ᶠ c, w c) : ℂ)) =
      ∏ᶠ c, (Nat.card G : ℂ)⁻¹ *
        ∑ᶠ γ : FundamentalGroup X (x c) →* G, (holonomyAction₃ α (x c) γ (w c) : ℂ) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have := fun c => Fintype.ofFinite (FundamentalGroup X (x c) →* G)
  have hsum : ∑ᶠ c, w c = ∑ c, w c := finsum_eq_sum_of_fintype _
  have hbsum : singularChainBoundary X 3 (∑ᶠ c, w c) = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun c _ => hb c
  have hconn : ∀ c, IsPathConnected (connectedComponent (x c)) := fun c => by
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  choose τ hτ using fun γ : ∀ c, FundamentalGroup X (x c) →* G =>
    PathTransport.exists_forall_holonomyHom_eq x hx γ
  have hterm : ∀ γ : ∀ c, FundamentalGroup X (x c) →* G,
      (chainPhase ((τ γ).cochain₃ α) (∑ᶠ c, w c) : ℂ) =
        ∏ c, (holonomyAction₃ α (x c) (γ c) (w c) : ℂ) := by
    intro γ
    rw [hsum, chainPhase_sum_right]
    change Circle.coeHom _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← hτ γ c, holonomyAction₃_holonomyHom_of_mem hα (τ γ) (hconn c) mem_connectedComponent
      (hw c) (hb c)]
    rfl
  rw [bundleIntegral_univ_eq_finsum_forall_holonomy x hx _
    (fun ρ k => by rw [chainPhase_cochain₃_gauge_of_boundary_eq_zero hα ρ k hbsum]) τ hτ,
    finsum_congr hterm, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Nat.card_fun,
    ← Nat.card_eq_fintype_card (α := ConnectedComponents X)]
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum]
  push_cast
  rw [inv_pow]

end FiniteGauge
