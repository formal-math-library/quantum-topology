/-
The lower bound for the Thurston norm of the class of a fibration over the circle.
-/
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Lemmas.CircleFibration.DualPieces
import Canon.Lemmas.CircleFibration.LineCover
import Canon.Lemmas.ContinuousLog.CircleLift
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.PlanarProduct
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleClass

/-!
# A fibre minimises the complexity of the surfaces dual to its class

Let `f : N → S¹` be a locally trivial fibration of a compact connected `3`-manifold whose fibre
over `f x₀` is the union of `d` disjoint open pieces, each a compact surface of genus `g` with
`n` boundary circles, and let `φ` be the class of `f` on the fundamental group. Then every surface
dual to `φ` has complexity at least `d * chiMinusOfType g n`, the complexity of the fibre:
`Topology.CircleBundle.mul_chiMinusOfType_le_of_forall_isOfType` for given pieces, and
`Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface` when the fibre has `d` components,
all open and permuted transitively by its homeomorphisms, one of them of genus `g` with `n`
boundary circles.

The proof unwraps `N` to the product of the line and the fibre
(`Topology.CircleBundle.exists_cover_of_bundle`), finds for every piece of the fibre a piece of
the dual surface that maps onto it with an injection of first cohomology
(`Topology.CircleBundle.exists_pieces_of_fibre`), and compares the two pieces through the rank
of the first cohomology of a compact surface (`Surface.IsOfType.finrank_H1`) and the fact that
boundary points of a product of a `1`-manifold and a surface are seen in the `3`-manifold
(`Surface.isPlanarAt_iff_of_isLocalHomeomorph`).
-/

open Surface Bruschlinsky Bundle

namespace Bruschlinsky

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map under which real logarithms descend is injective on classes of maps to the circle. -/
theorem pullback_injective_of_forall_exists_lift (ρ : C(X, Y))
    (h : ∀ u : C(Y, Circle), (∃ v : C(X, ℝ), ∀ c, Circle.exp (v c) = u (ρ c)) →
      ∃ w : C(Y, ℝ), ∀ y, Circle.exp (w y) = u y) : Function.Injective (pullback ρ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨u, rfl⟩ := cls_surjective a
  rw [pullback_cls, cls_eq_zero_iff] at ha
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := h u ⟨v, fun c => (hv c).symm⟩
  exact cls_eq_zero_iff.2 ⟨w, fun y => (hw y).symm⟩

end Bruschlinsky

namespace Topology.CircleBundle

/-- A product structure near a fibre of a map to the circle may be taken to restrict to the
identity of the fibre. -/
theorem exists_homeomorph_symm_apply_eq {N : Type*} [TopologicalSpace N] (g : C(N, Circle))
    {U : Set Circle} {p : Circle} (hp : p ∈ U) (h : ↥(g ⁻¹' U) ≃ₜ ↥U × ↥(g ⁻¹' {p}))
    (hh : ∀ x, ((h x).1 : Circle) = g x) :
    ∃ e : ↥(g ⁻¹' U) ≃ₜ ↥U × ↥(g ⁻¹' {p}), (∀ x, ((e x).1 : Circle) = g x) ∧
      ∀ c : ↥(g ⁻¹' {p}), ((e.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)) : N) = c := by
  have hmem : ∀ x : ↥(g ⁻¹' {p}), (x : N) ∈ g ⁻¹' U := fun x => by
    show g x ∈ U
    rw [show g x = p from x.2]
    exact hp
  have hfib : ∀ c : ↥(g ⁻¹' {p}), ((h.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)) : N) ∈ g ⁻¹' {p} :=
    fun c => by
      show g (h.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)) = p
      rw [← hh, h.apply_symm_apply]
  have hfst : ∀ x : ↥(g ⁻¹' {p}), h ⟨x, hmem x⟩ = (⟨p, hp⟩, (h ⟨x, hmem x⟩).2) := fun x =>
    Prod.ext (Subtype.ext ((hh _).trans x.2)) rfl
  let σ : ↥(g ⁻¹' {p}) ≃ₜ ↥(g ⁻¹' {p}) :=
    { toFun := fun x => (h ⟨x, hmem x⟩).2
      invFun := fun c => ⟨(h.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)), hfib c⟩
      left_inv := fun x => by
        apply Subtype.ext
        show ((h.symm (⟨p, hp⟩, (h ⟨x, hmem x⟩).2) : ↥(g ⁻¹' U)) : N) = x
        rw [← hfst x, h.symm_apply_apply]
      right_inv := fun c => by
        show (h ⟨((h.symm (⟨p, hp⟩, c) : ↥(g ⁻¹' U)) : N), _⟩).2 = c
        rw [Subtype.coe_eta, h.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (h.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (h.symm.continuous.comp (Continuous.prodMk_right _))) _ }
  refine ⟨h.trans ((Homeomorph.refl ↥U).prodCongr σ.symm), fun x => hh x, fun c => ?_⟩
  show ((h.symm (⟨p, hp⟩, σ c) : ↥(g ⁻¹' U)) : N) = c
  show ((h.symm (⟨p, hp⟩, (h ⟨c, hmem c⟩).2) : ↥(g ⁻¹' U)) : N) = c
  rw [← hfst c, h.symm_apply_apply]

/-- Every point of an open subset of the circle has a neighbourhood homeomorphic to an open
subset of the line. -/
theorem exists_openPartialHomeomorph_real_of_isOpen {U : Set Circle} (hU : IsOpen U) (t : ↥U) :
    ∃ ψ : OpenPartialHomeomorph ↥U ℝ, t ∈ ψ.source := by
  obtain ⟨s, hs⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (t : Circle)
  obtain ⟨ψ₁, hψ₁, hexp⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph s
  have hne : Nonempty ↥U := ⟨t⟩
  refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans ψ₁.symm,
    Set.mem_univ t, ?_⟩
  show (t : Circle) ∈ ψ₁.target
  rw [← hs, hexp]
  exact ψ₁.map_source hψ₁

/-- **The lower bound for the Thurston norm of a fibred class, for a fibre cut into pieces.**
Let `f : N → S¹` be a locally trivial bundle on a compact connected `3`-manifold that induces
`φ`, whose fibre over `f x₀` is the union of `d` disjoint open pieces of type `(g, n, 0)`. Then
every surface dual to `φ` has complexity at least `d * chiMinusOfType g n`. -/
theorem mul_chiMinusOfType_le_of_forall_isOfType {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] (x₀ : N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    {d g n : ℕ} (C : Fin d → Set ↥(f ⁻¹' {f x₀})) (hopen : ∀ i, IsOpen (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ i, C i = Set.univ)
    (htype : ∀ i, IsOfType (C i) g n 0)
    {S : Set N} {c : ℕ} (hS : Manifold3.IsDualSurface φ S) (hc : HasChiMinus S c) :
    d * chiMinusOfType g n ≤ c := by
  classical
  obtain ⟨g₁, p, U, h, hU, hp, hfib, hh, hg₁φ⟩ := hS
  subst hfib
  obtain ⟨k, C', g', n', hopen', hdisj', hcover', htype', rfl⟩ := hc
  -- the topology of `N`
  have hlpc : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
  have hpc : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the dual map is `f` times an exponential
  obtain ⟨L, hL⟩ := Circle.exists_lift_div_of_fundamentalGroupEquiv_map_eq g₁ f x₀ (fun γ => by
    have h1 := (hg₁φ γ).trans (hφ γ).symm
    rwa [show Circle.windingNumber (g₁ x₀) (FundamentalGroup.map g₁ x₀ γ) =
        Circle.fundamentalGroupEquiv (g₁ x₀) (FundamentalGroup.map g₁ x₀ γ) from
        Circle.ofAdd_round_monodromy_exp _ _,
      show Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) =
        Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) from
        Circle.ofAdd_round_monodromy_exp _ _] at h1)
  -- the product structure near the dual surface, the identity on it
  obtain ⟨e, he, hesymm⟩ := exists_homeomorph_symm_apply_eq g₁ hp h hh
  -- the covering by the product of the line and the fibre
  obtain ⟨q, hq, hqf, -, hqi, hqs⟩ := exists_cover_of_bundle f hf (f x₀)
  -- the pieces of the dual surface that carry the pieces of the fibre
  have hconn : ∀ i, IsConnected (C i) := fun i =>
    isConnected_iff_connectedSpace.2 (htype i).connectedSpace
  have hconn' : ∀ j, IsConnected (C' j) := fun j =>
    isConnected_iff_connectedSpace.2 (htype' j).connectedSpace
  obtain ⟨J, hJ, hρ⟩ := exists_pieces_of_fibre f (f x₀) q hqf hqi hqs C hopen
    hconn hdisj hcover g₁ L hL hU hp e he C' hopen' hconn' hdisj' hcover'
  -- each piece of the fibre is bounded by its piece of the dual surface
  have hpiece : ∀ i, chiMinusOfType g n ≤ chiMinusOfType (g' (J i)) (n' (J i)) := by
    intro i
    obtain ⟨ρ, hρs, hρq, hρl⟩ := hρ i
    -- the ranks of the first cohomology groups
    obtain ⟨-, hpos, hzero⟩ := (htype i).finrank_H1
    obtain ⟨hfin', hpos', hzero'⟩ := (htype' (J i)).finrank_H1
    have hrank : Module.finrank ℤ (H1 ↥(C i)) ≤ Module.finrank ℤ (H1 ↥(C' (J i))) :=
      LinearMap.finrank_le_finrank_of_injective
        (Bruschlinsky.pullback_injective_of_forall_exists_lift ρ hρl)
    -- planar points of the two pieces and Euclidean points of `N`
    have hA : ∀ (s : ℝ) (y : ↥(C i)), IsPlanarAt y ↔
        ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
          q (s, (y : ↥(f ⁻¹' {f x₀}))) ∈ ψ.source := fun s y =>
      isPlanarAt_iff_of_isLocalHomeomorph
        (fun t : ℝ => ⟨OpenPartialHomeomorph.refl ℝ, Set.mem_univ t⟩) (htype i)
        (fun a : ℝ × ↥(C i) => q (a.1, (a.2 : ↥(f ⁻¹' {f x₀}))))
        (hq.isLocalHomeomorph.comp (Topology.IsOpenEmbedding.id.prodMap
          (hopen i).isOpenEmbedding_subtypeVal).isLocalHomeomorph) s y
    have hB : ∀ c : ↥(C' (J i)), IsPlanarAt c ↔
        ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
          ((c : ↥(g₁ ⁻¹' {p})) : N) ∈ ψ.source := fun c => by
      have h1 := isPlanarAt_iff_of_isLocalHomeomorph
        (exists_openPartialHomeomorph_real_of_isOpen hU) (htype' (J i))
        (fun a : ↥U × ↥(C' (J i)) =>
          ((e.symm (a.1, (a.2 : ↥(g₁ ⁻¹' {p}))) : ↥(g₁ ⁻¹' U)) : N))
        ((hU.preimage g₁.continuous).isOpenEmbedding_subtypeVal.comp
          (e.symm.isOpenEmbedding.comp (Topology.IsOpenEmbedding.id.prodMap
            (hopen' (J i)).isOpenEmbedding_subtypeVal))).isLocalHomeomorph ⟨p, hp⟩ c
      rwa [show ((e.symm ((⟨p, hp⟩ : ↥U), (c : ↥(g₁ ⁻¹' {p}))) : ↥(g₁ ⁻¹' U)) : N) =
        ((c : ↥(g₁ ⁻¹' {p})) : N) from hesymm c] at h1
    -- the two pieces have boundary circles together
    have hn : n' (J i) = 0 ↔ n = 0 := by
      have hall : ∀ {F : Type} [TopologicalSpace F] {g₀ n₀ : ℕ}, IsOfType F g₀ n₀ 0 →
          ((∀ s : F, IsPlanarAt s) ↔ n₀ = 0) := fun h₀ =>
        h₀.isTopologicalManifold.boundary_eq_empty_iff.symm.trans
          h₀.topManifold_boundary_eq_empty_iff
      rw [← hall (htype i), ← hall (htype' (J i))]
      constructor
      · intro hall y
        obtain ⟨c, rfl⟩ := hρs y
        obtain ⟨s, hs⟩ := hρq c
        exact (hA s (ρ c)).2 (hs ▸ (hB c).1 (hall c))
      · intro hall c
        obtain ⟨s, hs⟩ := hρq c
        exact (hB c).2 (hs ▸ (hA s (ρ c)).1 (hall (ρ c)))
    unfold chiMinusOfType
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 := hzero h0
      have h2 := hzero' (hn.2 h0)
      have h3 := hn.2 h0
      omega
    · have h1 := hpos h0
      have h3 : 0 < n' (J i) := Nat.pos_of_ne_zero fun h4 => h0.ne' (hn.1 h4)
      have h2 := hpos' h3
      omega
  -- the sum over the pieces
  calc d * chiMinusOfType g n = ∑ _i : Fin d, chiMinusOfType g n := by simp
    _ ≤ ∑ i : Fin d, chiMinusOfType (g' (J i)) (n' (J i)) :=
      Finset.sum_le_sum fun i _ => hpiece i
    _ = ∑ j ∈ Finset.univ.image J, chiMinusOfType (g' j) (n' j) :=
      (Finset.sum_image (f := fun j => chiMinusOfType (g' j) (n' j))
        fun a _ b _ hab => hJ hab).symm
    _ ≤ ∑ j, chiMinusOfType (g' j) (n' j) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **The lower bound for the Thurston norm of a fibred class.** Let `f : N → S¹` be a locally
trivial bundle on a compact connected `3`-manifold that induces `φ`, whose fibre over `f x₀` has
`d` components, all open and permuted transitively by homeomorphisms of the fibre, the component
of `x₀` being of type `(g, n, 0)`. Then every surface dual to `φ` has complexity at least
`d * chiMinusOfType g n`. -/
theorem mul_chiMinusOfType_le_of_isDualSurface {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] (x₀ : N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    {d g n : ℕ} (hcard : Nat.card (ConnectedComponents ↥(f ⁻¹' {f x₀})) = d)
    (hopen : ∀ y : ↥(f ⁻¹' {f x₀}), IsOpen (connectedComponent y))
    (htrans : ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}),
      e y ∈ connectedComponent z)
    (htype : IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0)
    {S : Set N} {c : ℕ} (hS : Manifold3.IsDualSurface φ S) (hc : HasChiMinus S c) :
    d * chiMinusOfType g n ≤ c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hfin : Finite (ConnectedComponents ↥(f ⁻¹' {f x₀})) :=
    Nat.finite_of_card_ne_zero (hcard ▸ hd.ne')
  let σ : Fin d ≃ ConnectedComponents ↥(f ⁻¹' {f x₀}) := (Finite.equivFinOfCardEq hcard).symm
  -- every component of the fibre is homeomorphic to that of `x₀`
  have hcomp : ∀ z : ↥(f ⁻¹' {f x₀}), IsOfType ↥(connectedComponent z) g n 0 := by
    intro z
    obtain ⟨e, he⟩ := htrans ⟨x₀, rfl⟩ z
    have h1 : connectedComponentIn (f ⁻¹' {f x₀}) x₀ =
        Subtype.val '' connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀})) :=
      connectedComponentIn_eq_image (F := f ⁻¹' {f x₀}) (x := x₀) rfl
    have h2 : e '' connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀})) = connectedComponent z := by
      rw [connectedComponent_eq he]
      refine (e.continuous.image_connectedComponent_subset _).antisymm fun w hw => ?_
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have h3 := e.symm.continuous.image_connectedComponent_subset _ (Set.mem_image_of_mem _ hw)
      rwa [e.symm_apply_apply] at h3
    exact htype.of_homeomorph (((Homeomorph.setCongr h1).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      ((e.image _).trans (Homeomorph.setCongr h2)))
  -- the components of the fibre, indexed by `Fin d`
  have hC : ∀ i, ∃ z : ↥(f ⁻¹' {f x₀}), ConnectedComponents.mk ⁻¹' {σ i} = connectedComponent z :=
    fun i => by
      obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (σ i)
      refine ⟨z, Set.ext fun w => ?_⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← hz]
      exact ConnectedComponents.coe_eq_coe'
  refine mul_chiMinusOfType_le_of_forall_isOfType x₀ φ f hf hφ
    (fun i => ConnectedComponents.mk ⁻¹' {σ i}) (fun i => ?_) (fun i j hij => ?_) ?_ (fun i => ?_)
    hS hc
  · obtain ⟨z, hz⟩ := hC i
    rw [hz]
    exact hopen z
  · exact Set.disjoint_left.2 fun w hi hj => hij (σ.injective (hi.symm.trans hj))
  · refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨σ.symm (ConnectedComponents.mk w), ?_⟩
    show ConnectedComponents.mk w = σ (σ.symm (ConnectedComponents.mk w))
    rw [σ.apply_symm_apply]
  · obtain ⟨z, hz⟩ := hC i
    exact (hcomp z).of_homeomorph (Homeomorph.setCongr hz.symm)

end Topology.CircleBundle
