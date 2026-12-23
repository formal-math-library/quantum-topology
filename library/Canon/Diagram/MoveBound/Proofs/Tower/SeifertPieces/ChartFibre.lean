/-
A new fibre for two matched levels with a commutative group.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCircleMaps
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CommutativeLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SeifertFibre
import Canon.Lemmas.Jordan.Arc
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSlope

/-!
# The fibre of a chart

In a level with a commutative group and more than one torus every primitive class of a torus is a
fibre.  For two matched levels the first circle of any chart of a torus gives such classes that
the map matches: as the maps to the circle correspond, so do the two isomorphisms of the groups
given by the two tori.  So a bounded chart gives a bounded fibre.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.annulus_of_commute`: the two tori of a commutative level.
* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_commute`: a level matched with a commutative one is
  commutative.
* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_chart_fibre`: the matched fibres of a chart.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath mapOfEq)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.SeifertClass
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A chart of a component of the frontier of a set. -/
structure IsFrontierChart {X : Set (EuclideanSpace ℝ (Fin 3))} (φ : C(Circle × Circle, X)) :
    Prop where
  isEmbedding : IsEmbedding φ
  range_eq : Subtype.val '' range φ =
    connectedComponentIn (frontier X) (φ (1, 1) : EuclideanSpace ℝ (Fin 3))

/-- The class of the first circle of the torus. -/
def firstCircle : FundamentalGroup (Circle × Circle) (1, 1) :=
  (FundamentalGroup.torusEquiv (1 : Circle) 1).symm (Multiplicative.ofAdd 1, 1)

/-- A map with the range of an embedded torus carries the group if that torus does. -/
theorem surjective_map_of_range_eq {Y : Type*} [TopologicalSpace Y]
    {φ ψ : C(Circle × Circle, Y)} (hφ : IsEmbedding φ) (hψ : IsEmbedding ψ)
    (hr : range φ = range ψ) (hs : Function.Surjective (FundamentalGroup.map ψ (1, 1))) :
    Function.Surjective (FundamentalGroup.map φ (1, 1)) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    (hφ.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hψ.toHomeomorph.symm
  have he : φ = ψ.comp (e : C(Circle × Circle, Circle × Circle)) := ContinuousMap.ext fun u =>
    (congrArg Subtype.val (hψ.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (hφ.toHomeomorph u)))).symm
  suffices key : ∀ φ', φ' = ψ.comp (e : C(Circle × Circle, Circle × Circle)) →
      Function.Surjective (FundamentalGroup.map φ' (1, 1)) from key φ he
  rintro _ rfl v
  let p : Path ((1 : Circle), (1 : Circle)) (e (1, 1)) := PathConnectedSpace.somePath _ _
  obtain ⟨v, rfl⟩ := (fundamentalGroupMulEquivOfPath (p.map ψ.continuous)).surjective v
  obtain ⟨w, rfl⟩ := hs v
  obtain ⟨u, hu⟩ := (FundamentalGroup.map_homeomorph_bijective e (1, 1)).2
    (fundamentalGroupMulEquivOfPath p w)
  refine ⟨u, ?_⟩
  rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← hu]
  exact FundamentalGroup.map_comp_apply ψ (e : C(Circle × Circle, Circle × Circle)) (1, 1) u

/-- Loops in the circle with the same values have the same degree. -/
theorem circleHom_eq_of_values {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    (G : C(N, Circle)) (G' : C(N', Circle)) {x : N} {x' : N'} (l : Path x x) (l' : Path x' x')
    (heq : ∀ s, G (l s) = G' (l' s)) :
    circleHom G x (fromPath (qmk l)) = circleHom G' x' (fromPath (qmk l')) := by
  have key : ∀ (z z' : Circle) (p : Path z z) (q : Path z' z'), (∀ s, p s = q s) →
      Circle.fundamentalGroupEquiv z (fromPath (qmk p)) =
        Circle.fundamentalGroupEquiv z' (fromPath (qmk q)) := by
    intro z z' p q hpq
    obtain rfl : z = z' := by rw [← p.source, hpq, q.source]
    rw [Path.ext (funext hpq)]
  exact key _ _ (l.map G.continuous) (l'.map G'.continuous) heq

/-- An injective circle gives simple loops of its class and of the inverse class. -/
theorem exists_simple_loops {Y : Type*} [TopologicalSpace Y] (c : C(Circle, Y)) {y : Y}
    (hc : c 1 = y) (hi : Function.Injective c) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ∃ l : Path y y, (∀ s, l s ∈ range c) ∧ InjOn l {s | (s : ℝ) < 1} ∧
      fromPath (qmk l) = mapOfEq c hc (Circle.positiveGenerator 1) ^ d := by
  subst hc
  let p : Path (1 : Circle) 1 := FundamentalGroup.circleLoop (ContinuousMap.id Circle)
  let l : Path (c 1) (c 1) := p.map c.continuous
  have hcls : fromPath (qmk l) = mapOfEq c rfl (Circle.positiveGenerator 1) := by
    rw [positiveGenerator_one]
    exact (FundamentalGroup.mapOfEq_apply c rfl (fromPath (qmk p))).symm
  have hexp : ∀ a b : unitInterval, l a = l b →
      Circle.exp (2 * Real.pi * (a : ℝ)) = Circle.exp (2 * Real.pi * (b : ℝ)) := fun a b h => by
    simpa [l, p, FundamentalGroup.circleLoop] using hi h
  have hinj : ∀ a b : ℝ, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 →
      Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) → a = b := fun a b ha hb h => by
    have hπ := Real.two_pi_pos
    refine mul_left_cancel₀ hπ.ne' (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
      ⟨by positivity [ha.1], ?_⟩ ⟨by positivity [hb.1], ?_⟩ h)
    · nlinarith [ha.2]
    · nlinarith [hb.2]
  rcases hd with rfl | rfl
  · refine ⟨l, fun s => mem_range_self _, fun a ha b hb h => Subtype.ext ?_,
      by rw [zpow_one, hcls]⟩
    exact hinj _ _ ⟨a.2.1, ha⟩ ⟨b.2.1, hb⟩ (hexp _ _ h)
  · refine ⟨l.symm, fun s => mem_range_self _, fun a ha b hb h => Subtype.ext ?_,
      by rw [zpow_neg, zpow_one, ← hcls, FundamentalGroup.inv_def,
        Path.Homotopic.Quotient.mk_symm]⟩
    have he := hexp (unitInterval.symm a) (unitInterval.symm b) h
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, mul_sub, mul_sub, mul_one,
      Circle.exp_sub, Circle.exp_sub, Circle.exp_two_pi, div_right_inj] at he
    exact hinj _ _ ⟨a.2.1, ha⟩ ⟨b.2.1, hb⟩ he

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertLevel

variable (hX : IsSeifertLevel t X h)
include hX

/-- A chart at each point of the frontier. -/
theorem exists_frontierChart {x : X} (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X) :
    ∃ φ : C(Circle × Circle, X), IsFrontierChart φ ∧ φ (1, 1) = x := by
  have hsub : frontier X ⊆ X := hX.polyhedron.isCompact.isClosed.frontier_subset
  obtain ⟨T⟩ := hX.tori _ hx
  let T' := T.trans (Homeomorph.mulRight (T ⟨x, mem_connectedComponentIn hx⟩)⁻¹)
  have hT : T'.symm (1, 1) = ⟨x, mem_connectedComponentIn hx⟩ :=
    T'.symm_apply_eq.2 (mul_inv_cancel _).symm
  let φ : C(Circle × Circle, X) :=
    ⟨fun u => ⟨T'.symm u, hsub (connectedComponentIn_subset _ _ (T'.symm u).2)⟩, by fun_prop⟩
  have h11 : φ (1, 1) = x := Subtype.ext (congrArg Subtype.val hT :)
  have hemb : IsEmbedding (Subtype.val ∘ φ) :=
    show IsEmbedding (Subtype.val ∘ T'.symm) from IsEmbedding.subtypeVal.comp T'.symm.isEmbedding
  refine ⟨φ, ⟨IsEmbedding.of_comp φ.continuous continuous_subtype_val hemb, ?_⟩, h11⟩
  rw [h11, ← range_comp, show (Subtype.val ∘ φ) = Subtype.val ∘ T'.symm from rfl, range_comp,
    T'.symm.surjective.range_eq, image_univ, Subtype.range_coe]

/-- A level with a commutative group has two tori, and each carries the group. -/
theorem annulus_of_commute (hnc : ¬ IsConnected (frontier X)) {x₀ : X}
    (hcomm : ∀ a b : FundamentalGroup X x₀, Commute a b) :
    IsToralPiece X ∧ (∃ A B, IsPreconnected A ∧ IsPreconnected B ∧ frontier X = A ∪ B) ∧
      ∀ φ : C(Circle × Circle, X), IsFrontierChart φ →
        Function.Surjective (FundamentalGroup.map φ (1, 1)) := by
  obtain ⟨hT, r, n, α, β, φ, e, hn, hα, -, hφ, hd, hcov, hper, -⟩ :=
    hX.exists_borderedGroup_tori hnc x₀
  obtain ⟨rfl, rfl⟩ := eq_annulus_of_commute_of_two_le hn hα fun a b => by
    simpa using (hcomm (e.symm a) (e.symm b)).map e
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hsub : frontier X ⊆ X := hX.polyhedron.isCompact.isClosed.frontier_subset
  have hfr : frontier X = ⋃ i, Subtype.val '' range (φ i) := by
    rw [← image_iUnion, hcov, hX.manifoldBoundary_eq,
      image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
  have hpre : ∀ i, IsPreconnected (Subtype.val '' range (φ i)) := fun i =>
    (isPreconnected_range (φ i).continuous).image _ continuous_subtype_val.continuousOn
  refine ⟨hT, ⟨_, _, hpre 0, hpre 1, hfr.trans ?_⟩, fun ψ hψ => ?_⟩
  · refine Subset.antisymm (iUnion_subset fun i => ?_)
      (union_subset (subset_iUnion (fun i => Subtype.val '' range (φ i)) 0)
        (subset_iUnion (fun i => Subtype.val '' range (φ i)) 1))
    fin_cases i
    exacts [subset_union_left, subset_union_right]
  have hy : ((ψ (1, 1) : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X :=
    connectedComponentIn_subset _ _ (hψ.range_eq.subset (mem_image_of_mem _ (mem_range_self _)))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr.subset hy)
  have hr : range ψ = range (φ i) := by
    refine Subtype.val_injective.image_injective (hψ.range_eq.trans ?_)
    rw [hfr]
    exact (eq_connectedComponentIn_of_iUnion
      (fun k => ((hX.polyhedron.isCompact.isClosed.isClosedEmbedding_subtypeVal).comp
        (hφ k)).isClosed_range |> fun h => by rwa [range_comp] at h)
      hpre (fun a b hab => (hd hab).image Subtype.val_injective.injOn (subset_univ _)
        (subset_univ _)) i hi).symm
  obtain ⟨p, hp⟩ := hper i
  exact surjective_map_of_range_eq hψ.isEmbedding (hφ i).isEmbedding hr
    (surjective_map_of_annulus e p hp)

/-- The group at the base point of a chart that carries it is commutative. -/
theorem commute_of_surjective {φ : C(Circle × Circle, X)}
    (hs : Function.Surjective (FundamentalGroup.map φ (1, 1)))
    (x : X) (a b : FundamentalGroup X x) : Commute a b := by
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  let P := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (φ (1, 1)) x)
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨u, rfl⟩ := hs a
  obtain ⟨v, rfl⟩ := hs b
  refine Commute.map ?_ P
  refine Commute.map ?_ (FundamentalGroup.map φ (1, 1))
  exact (FundamentalGroup.torusEquiv (1 : Circle) 1).injective
    (by rw [map_mul, map_mul, mul_comm])

/-- **The first circle of a chart is a fibre** when every torus carries the group. -/
theorem exists_isFibreClass_firstCircle (hT : IsToralPiece X)
    (hsurj : ∀ φ : C(Circle × Circle, X), IsFrontierChart φ →
      Function.Surjective (FundamentalGroup.map φ (1, 1)))
    {φ : C(Circle × Circle, X)} (hφ : IsFrontierChart φ) :
    ∃ h₂ : ∀ x : X, FundamentalGroup X x, IsFibreClass X h₂ ∧
      h₂ (φ (1, 1)) = FundamentalGroup.map φ (1, 1) firstCircle ∧ fibreOrders h₂ = {1} := by
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  have hcomm := hX.commute_of_surjective (hsurj φ hφ)
  have hbij : ∀ ψ : C(Circle × Circle, X), IsFrontierChart ψ →
      Function.Bijective (FundamentalGroup.map ψ (1, 1)) := fun ψ hψ =>
    ⟨hX.injective_map_torus hT hψ.isEmbedding hψ.range_eq, hsurj ψ hψ⟩
  set c₀ := FundamentalGroup.map φ (1, 1) firstCircle with hc₀
  let h₂ : ∀ x : X, FundamentalGroup X x := fun x =>
    fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (φ (1, 1)) x) c₀
  have hnat : ∀ (x y : X) (p : Path x y), fundamentalGroupMulEquivOfPath p (h₂ x) = h₂ y :=
    fun x y p => by
      rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact mulEquivOfPath_eq_of_central (fun a => (hcomm _ a c₀).eq) _ _
  have h0 : h₂ (φ (1, 1)) = c₀ := by
    show fundamentalGroupMulEquivOfPath _ c₀ = _
    rw [mulEquivOfPath_eq_of_central (fun a => (hcomm _ a c₀).eq) _ (Path.refl _),
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  let E : FundamentalGroup X (φ (1, 1)) ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (hbij φ hφ)).symm.trans (FundamentalGroup.torusEquiv 1 1)
  have hE : E c₀ = (Multiplicative.ofAdd 1, 1) := by
    show FundamentalGroup.torusEquiv (1 : Circle) 1 ((MulEquiv.ofBijective _ (hbij φ hφ)).symm
      (MulEquiv.ofBijective _ (hbij φ hφ) firstCircle)) = _
    rw [MulEquiv.symm_apply_apply, firstCircle, MulEquiv.apply_symm_apply]
  have hfin : ∀ x, ¬ IsOfFinOrder (h₂ x) := fun x hf => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_zpow_eq_one.1 hf
    have h1 : c₀ ^ k = 1 := (fundamentalGroupMulEquivOfPath _).injective
      (by rw [map_zpow, map_one]; exact hk1)
    have h2 : (E (c₀ ^ k)).1.toAdd = 0 := by rw [h1, map_one]; rfl
    rw [map_zpow, hE, Prod.pow_fst, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h2
    exact hk h2
  have hloop : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → ∃ l : Path x x,
      (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X) ∧
      InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = h₂ x := fun x hx => by
    obtain ⟨ψ, hψ, rfl⟩ := hX.exists_frontierChart hx
    obtain ⟨a, ha⟩ := hsurj ψ hψ (h₂ (ψ (1, 1)))
    let P := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (φ (1, 1)) (ψ (1, 1)))
    have ha1 : a ≠ 1 := fun e => by
      have h1 : c₀ = 1 := P.injective (by rw [map_one]; exact ha.symm.trans (by rw [e, map_one]))
      have h2 : (E c₀).1.toAdd = 0 := by rw [h1, map_one]; rfl
      rw [hE] at h2
      exact one_ne_zero h2
    obtain ⟨c, hc, d, hci, -, hda⟩ :=
      Chambers.exists_primitive_curve (Homeomorph.refl (Circle × Circle))
        ((1 : Circle), (1 : Circle)) ha1
    set w := mapOfEq c hc (Circle.positiveGenerator 1)
    have hd : d = 1 ∨ d = -1 := by
      have h1 := congrArg (fun v => (E (P.symm v)).1.toAdd) ha
      simp only [h₂, P, MulEquiv.symm_apply_apply, hE, toAdd_ofAdd] at h1
      rw [← hda, map_zpow, map_zpow, map_zpow, Prod.pow_fst, toAdd_zpow, smul_eq_mul] at h1
      exact Int.eq_one_or_neg_one_of_mul_eq_one h1
    obtain ⟨l, hl, hsimple, hcls⟩ := exists_simple_loops (ψ.comp c) (congrArg ψ hc)
      (hψ.isEmbedding.injective.comp hci) hd
    refine ⟨l, fun s => ?_, hsimple, ?_⟩
    · obtain ⟨z, hz⟩ := hl s
      rw [← hz]
      exact connectedComponentIn_subset _ _
        (hψ.range_eq.subset (mem_image_of_mem _ (mem_range_self (c z))))
    · rw [hcls, ← ha, ← hda, map_zpow, ← NormalSurfaces.SeifertClass.mapOfEq_rfl,
        NormalSurfaces.SeifertClass.mapOfEq_mapOfEq ψ c hc rfl]
  have hh : IsFibreClass X h₂ := ⟨hnat, hfin, hloop⟩
  refine ⟨h₂, hh, h0, Set.ext fun k => ?_⟩
  rw [mem_fibreOrders_iff_at hh hX.isPathConnected (φ (1, 1)), h0]
  constructor
  · rintro ⟨hk, a, ha, hmin⟩
    obtain ⟨j, hj⟩ := ha
    have h1 := congrArg (fun v => (E v).2.toAdd) hj
    simp [hE, hk.ne'] at h1
    have h2 : k ≤ 1 := hmin 1 one_pos ⟨(E a).1.toAdd, E.injective (by
      rw [map_zpow, map_pow, hE, pow_one]
      refine Prod.ext ?_ ?_
      · rw [Prod.pow_fst, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      · rw [Prod.pow_snd, one_zpow]; exact h1.symm)⟩
    exact le_antisymm h2 hk
  · rintro rfl
    exact ⟨one_pos, 1, by rw [one_pow]; exact one_mem _, fun m hm _ => hm⟩

end IsSeifertLevel

/-- A component goes onto a component under a bijection continuous on a compact set. -/
theorem image_connectedComponentIn_of_bijOn {E E' : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [T2Space E'] {f : E → E'} {F : Set E} {F' : Set E'} (hF : IsCompact F)
    (hc : ContinuousOn f F) (hb : BijOn f F F') {y : E} (hy : y ∈ F) :
    f '' connectedComponentIn F y = connectedComponentIn F' (f y) := by
  have : Nonempty E := ⟨y⟩
  have hcI : ContinuousOn (Function.invFunOn f F) F' :=
    hb.image_eq ▸ Jordan.continuousOn_invFunOn hF hc hb.injOn
  refine (hb.image_eq ▸ hc.image_connectedComponentIn_subset hy).antisymm fun z hz => ?_
  have hz' := connectedComponentIn_subset _ _ hz
  have hI := hcI.image_connectedComponentIn_subset (hb.mapsTo hy) (mem_image_of_mem _ hz)
  rw [hb.injOn.leftInvOn_invFunOn hy, ← hb.image_eq,
    hb.injOn.leftInvOn_invFunOn.image_image] at hI
  exact ⟨_, hI, hb.surjOn.rightInvOn_invFunOn hz'⟩

/-- A bijection of frontiers carries charts to charts. -/
theorem IsFrontierChart.exists_image (hX : IsSeifertLevel t X h) (hc : IsClosed X')
    (hgc : ContinuousOn g (frontier X)) (hgb : BijOn g (frontier X) (frontier X'))
    {φ : C(Circle × Circle, X)} (hφ : IsFrontierChart φ) :
    ∃ φ' : C(Circle × Circle, X'), IsFrontierChart φ' ∧ ∀ u,
      (φ u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∧
      (φ' u : EuclideanSpace ℝ (Fin 3)) = g (φ u) := by
  have hmem : ∀ u, (φ u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun u =>
    connectedComponentIn_subset _ _ (hφ.range_eq.subset (mem_image_of_mem _ (mem_range_self u)))
  have hcont : Continuous fun u => g (φ u : EuclideanSpace ℝ (Fin 3)) :=
    hgc.comp_continuous (continuous_subtype_val.comp φ.continuous) hmem
  let φ' : C(Circle × Circle, X') :=
    ⟨fun u => ⟨g (φ u), hc.frontier_subset (hgb.mapsTo (hmem u))⟩, hcont.subtype_mk _⟩
  have hinj : Function.Injective φ' := fun a b hab =>
    hφ.isEmbedding.injective (Subtype.ext (hgb.injOn (hmem a) (hmem b) (congrArg Subtype.val hab)))
  refine ⟨φ', ⟨(φ'.continuous.isClosedEmbedding hinj).isEmbedding, ?_⟩, fun u => ⟨hmem u, rfl⟩⟩
  have hF : IsCompact (frontier X) :=
    hX.polyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hX.polyhedron.isCompact.isClosed.frontier_subset
  show Subtype.val '' range φ' = connectedComponentIn (frontier X') (g (φ (1, 1)))
  rw [← image_connectedComponentIn_of_bijOn hF hgc hgb (hmem (1, 1)), ← hφ.range_eq, image_image,
    ← range_comp, ← range_comp]
  rfl

namespace IsSeifertMatched

variable (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
  (hm : IsSeifertMatched X h X' h' g)
include hX hX' hm

omit hX' in
/-- Matched levels have connected frontiers together. -/
theorem not_isConnected_frontier (hnc : ¬ IsConnected (frontier X)) :
    ¬ IsConnected (frontier X') := fun hc' => by
  refine hnc ?_
  have hcI := Jordan.continuousOn_invFunOn (hX.polyhedron.isCompact.of_isClosed_subset
    isClosed_frontier hX.polyhedron.isCompact.isClosed.frontier_subset) hm.continuousOn
      hm.bijOn.injOn
  rw [hm.bijOn.image_eq] at hcI
  have h := hc'.image _ hcI
  rwa [← hm.bijOn.image_eq, hm.bijOn.injOn.leftInvOn_invFunOn.image_image] at h

/-- **A level matched with a commutative one is commutative.** -/
theorem exists_commute (hnc : ¬ IsConnected (frontier X)) {x₀ : X}
    (hcomm : ∀ a b : FundamentalGroup X x₀, Commute a b) :
    ∃ x₀' : X', ∀ a b : FundamentalGroup X' x₀', Commute a b := by
  obtain ⟨hT, ⟨A, B, hA, hB, hAB⟩, hsurj⟩ := hX.annulus_of_commute hnc hcomm
  obtain ⟨x₀', hx₀'⟩ := hX'.isConnected.nonempty
  obtain ⟨-, r, n, α, β, φ, e, hn, hα, hco, hφ, hd, hcov, hper, -⟩ :=
    hX'.exists_borderedGroup_tori (hm.not_isConnected_frontier hX hnc) ⟨x₀', hx₀'⟩
  have hXc := hX'.polyhedron.isCompact.isClosed
  have hfr : frontier X' = ⋃ i, Subtype.val '' range (φ i) := by
    rw [← image_iUnion, hcov, hX'.manifoldBoundary_eq,
      image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hXc.frontier_subset)]
  have hclosed : ∀ i, IsClosed (Subtype.val '' range (φ i)) := fun i =>
    hXc.isClosedEmbedding_subtypeVal.isClosedMap _ (hφ i).isClosed_range
  have hpre : ∀ i, IsPreconnected (Subtype.val '' range (φ i)) := fun i =>
    (isPreconnected_range (φ i).continuous).image _ continuous_subtype_val.continuousOn
  have hdis : Pairwise fun i k => Disjoint (Subtype.val '' range (φ i))
      (Subtype.val '' range (φ k)) :=
    fun a b hab => (hd hab).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  have hcomp : ∀ i, Subtype.val '' range (φ i) =
      connectedComponentIn (frontier X') (φ i (1, 1) : EuclideanSpace ℝ (Fin 3)) := fun i =>
    hfr ▸ eq_connectedComponentIn_of_iUnion hclosed hpre hdis i
      (mem_image_of_mem _ (mem_range_self _))
  have hin : ∀ i, (φ i (1, 1) : EuclideanSpace ℝ (Fin 3)) ∈ g '' A ∪ g '' B := fun i => by
    rw [← image_union, ← hAB, hm.bijOn.image_eq, hfr]
    exact mem_iUnion_of_mem i (mem_image_of_mem _ (mem_range_self _))
  -- two tori: more would put two into the image of one connected part
  obtain rfl : n = 2 := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) hn
    have hsep : ∀ i k (s : Set _), IsPreconnected s → s ⊆ frontier X →
        (φ i (1, 1) : EuclideanSpace ℝ (Fin 3)) ∈ g '' s →
        (φ k (1, 1) : EuclideanSpace ℝ (Fin 3)) ∈ g '' s → i = k := fun i k s hs hsX hi hk => by
      by_contra hik
      have hsub := (hs.image g (hm.continuousOn.mono hsX)).subset_connectedComponentIn hi
        (hm.bijOn.image_eq ▸ image_mono hsX)
      rw [← hcomp] at hsub
      exact disjoint_left.1 (hdis hik) (hsub hk) (mem_image_of_mem _ (mem_range_self _))
    have hAX : A ⊆ frontier X := hAB ▸ subset_union_left
    have hBX : B ⊆ frontier X := hAB ▸ subset_union_right
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, h3⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, h3⟩ := by simp
    rcases hin ⟨0, by omega⟩ with a | a <;> rcases hin ⟨1, by omega⟩ with b | b <;>
      rcases hin ⟨2, h3⟩ with c | c
    all_goals first
      | exact h01 (hsep _ _ A hA hAX a b) | exact h01 (hsep _ _ B hB hBX a b)
      | exact h02 (hsep _ _ A hA hAX a c) | exact h02 (hsep _ _ B hB hBX a c)
      | exact h12 (hsep _ _ A hA hAX b c) | exact h12 (hsep _ _ B hB hBX b c)
  -- no cones: every class of a torus extends, as it does to the commutative level
  obtain ⟨p, hp⟩ := hper 0
  have hFX := hX.polyhedron.isCompact.of_isClosed_subset isClosed_frontier
    hX.polyhedron.isCompact.isClosed.frontier_subset
  have hinv : BijOn (Function.invFunOn g (frontier X)) (frontier X') (frontier X) :=
    hm.bijOn.invOn_invFunOn.symm.bijOn hm.bijOn.surjOn.mapsTo_invFunOn hm.bijOn.mapsTo
  have hinvc : ContinuousOn (Function.invFunOn g (frontier X)) (frontier X') :=
    hm.bijOn.image_eq ▸ Jordan.continuousOn_invFunOn hFX hm.continuousOn hm.bijOn.injOn
  obtain ⟨ψ, hψ, hψφ⟩ :=
    IsFrontierChart.exists_image hX' hX.polyhedron.isCompact.isClosed hinvc hinv
      (φ := φ 0) ⟨(hφ 0).isEmbedding, hcomp 0⟩
  let M := MulEquiv.ofBijective (FundamentalGroup.map ψ (1, 1))
    ⟨hX.injective_map_torus hT hψ.isEmbedding hψ.range_eq, hsurj ψ hψ⟩
  obtain rfl : r = 0 := no_cones_of_extension hn hα hco 0 fun χ => by
    let χ' : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ := χ.comp
      (((e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom).comp
        (FundamentalGroup.map (φ 0) (1, 1))).codRestrict (peripheralSubgroup 0) fun u =>
          hp.le (Subgroup.mem_map_of_mem _ ⟨u, rfl⟩))
    obtain ⟨G, hG⟩ := exists_circleMap_of_hom hX.polyhedron hX.isManifold hX.isConnected _
      (χ'.comp M.symm.toMonoidHom)
    obtain ⟨G', hG'⟩ := hm.circle_pushforward G
    refine ⟨(circleHom G' _).comp e.symm.toMonoidHom, ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hp.ge hv
    have hG1 : circleHom G (ψ (1, 1)) (FundamentalGroup.map ψ (1, 1) u) = χ' u := by
      rw [hG]
      exact congrArg χ' (M.symm_apply_apply u)
    have heq : G'.comp (φ 0) = G.comp ψ := ContinuousMap.ext fun w =>
      (hG' (ψ w) (φ 0 w) ((hψφ w).2 ▸ hinv.mapsTo (hψφ w).1)
        (by rw [(hψφ w).2, hm.bijOn.surjOn.rightInvOn_invFunOn (hψφ w).1])).symm
    show circleHom G' _ (e.symm (e (fundamentalGroupMulEquivOfPath p _))) = _
    rw [e.symm_apply_apply, circleHom_mulEquivOfPath, ← circleHom_comp]
    have key : ∀ H : C(Circle × Circle, Circle), H = G.comp ψ →
        circleHom H (1, 1) u = circleHom (G.comp ψ) (1, 1) u := by rintro _ rfl; rfl
    rw [key _ heq, circleHom_comp, hG1]
    rfl
  exact ⟨_, fun a b => by simpa using (commute_of_annulus (e a) (e b)).map e.symm⟩

/-- **Matched fibres from a chart** of matched levels with a commutative group: the first circle
of any chart and its image. -/
theorem exists_chart_fibre (hnc : ¬ IsConnected (frontier X)) {x₀ : X}
    (hcomm : ∀ a b : FundamentalGroup X x₀, Commute a b) {φ : C(Circle × Circle, X)}
    (hφ : IsFrontierChart φ) :
    ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x),
      IsSeifertLevel t X h₂ ∧ IsSeifertLevel t' X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
      h₂ (φ (1, 1)) = FundamentalGroup.map φ (1, 1) firstCircle := by
  obtain ⟨hT, -, hsurj⟩ := hX.annulus_of_commute hnc hcomm
  obtain ⟨x₀', hcomm'⟩ := hm.exists_commute hX hX' hnc hcomm
  obtain ⟨hT', -, hsurj'⟩ :=
    hX'.annulus_of_commute (hm.not_isConnected_frontier hX hnc) hcomm'
  obtain ⟨φ', hφ', hφφ'⟩ := hφ.exists_image hX hX'.polyhedron.isCompact.isClosed hm.continuousOn
    hm.bijOn
  obtain ⟨h₂, hh, h0, ho⟩ := hX.exists_isFibreClass_firstCircle hT hsurj hφ
  obtain ⟨h₂', hh', h0', ho'⟩ := hX'.exists_isFibreClass_firstCircle hT' hsurj' hφ'
  refine ⟨h₂, h₂', { hX with isFibreClass := hh }, { hX' with isFibreClass := hh' },
    { hm with fibre := fun x x' hx hxx' => ?_, orders := ho.trans ho'.symm }, h0⟩
  obtain ⟨l, hl, -, hcls⟩ := hh.exists_loop x hx
  let l' : Path x' x' :=
    { toFun := fun s => ⟨g (l s),
        hX'.polyhedron.isCompact.isClosed.frontier_subset (hm.bijOn.mapsTo (hl s))⟩
      continuous_toFun := (hm.continuousOn.comp_continuous
        (continuous_subtype_val.comp l.continuous) hl).subtype_mk _
      source' := Subtype.ext ((congrArg (fun z : X => g z) l.source).trans hxx'.symm)
      target' := Subtype.ext ((congrArg (fun z : X => g z) l.target).trans hxx'.symm) }
  refine ⟨l, l', fun s => ⟨hl s, rfl⟩, hcls, ?_⟩
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  have : ConnectedSpace X' := isConnected_iff_connectedSpace.1 hX'.isConnected
  have := hX'.isManifold.pathConnectedSpace
  let E : FundamentalGroup X' x' ≃* Multiplicative ℤ × Multiplicative ℤ :=
    ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (φ' (1, 1)) x')).symm.trans
      (MulEquiv.ofBijective _ ⟨hX'.injective_map_torus hT' hφ'.isEmbedding hφ'.range_eq,
        hsurj' φ' hφ'⟩).symm).trans (FundamentalGroup.torusEquiv 1 1)
  have hkey : ∀ ψ : FundamentalGroup X' x' →* Multiplicative ℤ,
      ψ (fromPath (qmk l')) = ψ (h₂' x') := fun ψ => by
    obtain ⟨G', rfl⟩ :=
      exists_circleMap_of_hom hX'.polyhedron hX'.isManifold hX'.isConnected x' ψ
    obtain ⟨G, hG⟩ := hm.circle_pullback G'
    have heq : G'.comp φ' = G.comp φ :=
      ContinuousMap.ext fun u => (hG (φ u) (φ' u) (hφφ' u).1 (hφφ' u).2).symm
    have key : ∀ H : C(Circle × Circle, Circle), H = G.comp φ →
        circleHom H (1, 1) firstCircle = circleHom (G.comp φ) (1, 1) firstCircle := by
      rintro _ rfl; rfl
    rw [circleHom_eq_of_values G' G l' l fun s => (hG (l s) (l' s) (hl s) rfl).symm, hcls,
      ← hh.natural _ _ (PathConnectedSpace.somePath (φ (1, 1)) x),
      ← hh'.natural _ _ (PathConnectedSpace.somePath (φ' (1, 1)) x'),
      circleHom_mulEquivOfPath, circleHom_mulEquivOfPath, h0, h0', ← circleHom_comp,
      ← circleHom_comp, key _ heq]
  exact E.injective (Prod.ext (hkey ((MonoidHom.fst _ _).comp E.toMonoidHom))
    (hkey ((MonoidHom.snd _ _).comp E.toMonoidHom)))

end IsSeifertMatched

end LowDimensionalTopology.Tower
