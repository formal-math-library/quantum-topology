/-
The cones of a drilled level in the two sides of a separating torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledToral
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Orders
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideNoncommute
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideTorsion
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitLevels
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# The cones in the sides of a separating torus

The two sides of a torus that splits a drilled level are levels whose groups are not commutative,
so each has a cone.  Modulo the fibre torsion lies in one side only, and the orders of the whole
are one and the divisors of two coprime numbers, so each side has the divisors of one of them.

## Main results

* `LowDimensionalTopology.Tower.exists_conj_pow_of_orderOf_eq`: torsion of one order modulo the fibre.
* `LowDimensionalTopology.Tower.IsCablingSplit.exists_sideLevels`: the sides are levels.
* `LowDimensionalTopology.Tower.IsCablingSplit.exists_sideOrders`: **the orders of the sides**.
-/

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered Monoid
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An element of finite order, two at least, is conjugate into a cone whose order it divides. -/
theorem exists_cone_of_orderOf {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ}
    {x : FactorProduct ε g m α} {k : ℕ} (hk : 2 ≤ k) (hx : orderOf x = k) :
    ∃ (i : Fin r) (a : Multiplicative (ZMod (α i))) (w : FactorProduct ε g m α),
      k ∣ α i ∧ orderOf a = k ∧ w * CoprodI.of (i := Sum.inl i) a * w⁻¹ = x := by
  classical
  rcases isEmpty_or_nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) with hE | hE
  · have h1 : x = 1 := CoprodI.induction_on (motive := fun x => x = 1) x rfl
      (fun i => hE.elim i) fun a b ha hb => by simp [ha, hb]
    rw [h1, orderOf_one] at hx
    omega
  obtain ⟨f, a, w, rfl⟩ := CoprodI.exists_conj_of_isOfFinOrder
    (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x)))
    (orderOf_pos_iff.1 (hx.symm ▸ (by omega : 0 < k)))
  have ha : orderOf a = k := by
    rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq,
      orderOf_injective _ (CoprodI.of_injective _)] at hx
  rcases f with i | f
  · refine ⟨i, a, w, ?_, ha, rfl⟩
    exact ha ▸ (orderOf_dvd_natCard (G := Multiplicative (ZMod (α i))) a).trans
      (by simp [Nat.card_congr Multiplicative.toAdd])
  · have h0 : IsOfFinOrder (a : Multiplicative ℤ) := orderOf_pos_iff.1 (lt_of_lt_of_eq (by omega)
      ha.symm)
    have h1 : orderOf a = 1 :=
      orderOf_eq_one_iff.2 (IsOfFinOrder.eq_one' (G := Multiplicative ℤ) h0)
    omega

/-- In a finite cyclic group elements of the same order generate the same subgroup. -/
theorem mem_zpowers_of_orderOf_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] {a b : G}
    (h : orderOf b = orderOf a) : b ∈ Subgroup.zpowers a := by
  classical
  let _ := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers a : Set G).toFinset ⊆
      Finset.univ.filter fun x : G => x ^ orderOf a = 1 := fun x hx => by
    obtain ⟨j, rfl⟩ := Set.mem_toFinset.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show (a ^ j) ^ orderOf a = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have heq := Finset.eq_of_subset_of_card_le hsub <|
    (IsCyclic.card_pow_eq_one_le (orderOf_pos a)).trans (by
      rw [Set.toFinset_card, ← Fintype.card_zpowers]; rfl)
  refine Set.mem_toFinset.1 (heq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  rw [← h, pow_orderOf_eq_one]

/-- **Elements of the same order** modulo the fibre are conjugate to powers of one another when the
cones have coprime orders. -/
theorem exists_conj_pow_of_orderOf_eq {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ}
    (hα : ∀ i, α i ≠ 0) (hco : Pairwise fun i k => Nat.Coprime (α i) (α k))
    {x y : FactorProduct ε g m α} {k : ℕ} (hk : 2 ≤ k) (hx : orderOf x = k) (hy : orderOf y = k) :
    ∃ (w : FactorProduct ε g m α) (s : ℤ), w * x ^ s * w⁻¹ = y := by
  obtain ⟨i, a, u, hki, ha, rfl⟩ := exists_cone_of_orderOf hk hx
  obtain ⟨j, b, v, hkj, hb, rfl⟩ := exists_cone_of_orderOf hk hy
  obtain rfl : j = i := by
    by_contra hne
    exact absurd (Nat.eq_one_of_dvd_coprimes (hco hne) hkj hki) (by omega)
  have : NeZero (α j) := ⟨hα j⟩
  obtain ⟨s, rfl⟩ := mem_zpowers_of_orderOf_eq (hb.trans ha.symm)
  refine ⟨v * u⁻¹, s, Eq.trans ?_ (congrArg (fun z => v * z * v⁻¹) (map_zpow _ a s).symm)⟩
  rw [conj_zpow]
  group
  rfl

/-- A level with two tori whose group is not commutative has an order of two at least. -/
theorem IsSeifertLevel.exists_two_le_mem_fibreOrders {w : ℕ} {S A A' : Set E3}
    {hS : ∀ x : S, FundamentalGroup S x} (hSl : IsSeifertLevel w S hS)
    (hfS : frontier S = A ∪ A') (hA : IsClosed A) (hA' : IsClosed A') (hAc : IsConnected A)
    (hA'c : IsConnected A') (hdis : Disjoint A A')
    (hcomm : ∀ x : S, ∃ a b : FundamentalGroup S x, ¬ Commute a b) :
    ∃ k, 2 ≤ k ∧ k ∈ fibreOrders hS := by
  have hne : ¬ IsConnected (frontier S) := fun hc => by
    obtain ⟨z, -, hzA, hzA'⟩ := isPreconnected_closed_iff.1 hc.isPreconnected A A' hA hA'
      hfS.subset (hAc.nonempty.imp fun z hz => ⟨hfS.superset (Or.inl hz), hz⟩)
      (hA'c.nonempty.imp fun z hz => ⟨hfS.superset (Or.inr hz), hz⟩)
    exact disjoint_left.1 hdis hzA hzA'
  obtain ⟨x₀, hx₀⟩ := hSl.isConnected.nonempty
  obtain ⟨r, m, γ, δ, φ, e, hm, hγ, -, -, -, hd, hcomp, -, -, he, hr⟩ :=
    hSl.exists_borderedGroup_sideFibre hne ⟨_, hcomm ⟨x₀, hx₀⟩⟩ ⟨x₀, hx₀⟩
  have hkind : ∀ i, Subtype.val '' range (φ i) = A ∨ Subtype.val '' range (φ i) = A' := fun i => by
    rw [← hcomp i (1, 1), hfS]
    rcases hfS.subset (connectedComponentIn_subset _ _ ((hcomp i (1, 1)).superset
      (mem_image_of_mem _ (mem_range_self _)))) with h1 | h1
    · exact .inl (connectedComponentIn_union_eq hA hA' hdis hAc.isPreconnected h1)
    · rw [union_comm]
      exact .inr (connectedComponentIn_union_eq hA' hA hdis.symm hA'c.isPreconnected h1)
  obtain rfl : m = 1 := by
    by_contra hne1
    have hinj : ∀ i i' : Fin (m + 1),
        Subtype.val '' range (φ i) = Subtype.val '' range (φ i') → i = i' := fun i i' hii => by
      by_contra hne'
      obtain ⟨w, ⟨v, rfl⟩, hw⟩ := hii.subset (mem_image_of_mem _ (mem_range_self (1, 1)))
      exact disjoint_left.1 (hd hne') ⟨(1, 1), rfl⟩ ⟨v, Subtype.ext hw⟩
    rcases hkind ⟨0, by omega⟩ with h0 | h0 <;> rcases hkind ⟨1, by omega⟩ with h1 | h1 <;>
      rcases hkind ⟨2, by omega⟩ with h2 | h2 <;>
      first
        | exact absurd (hinj _ _ (h0.trans h1.symm)) (by simp [Fin.ext_iff])
        | exact absurd (hinj _ _ (h0.trans h2.symm)) (by simp [Fin.ext_iff])
        | exact absurd (hinj _ _ (h1.trans h2.symm)) (by simp [Fin.ext_iff])
  exact ⟨γ ⟨0, hr rfl⟩, hγ _, (mem_fibreOrders_iff hSl.isFibreClass hSl.isPathConnected e he
    fun i => by have := hγ i; omega).2 (.inr ⟨_, dvd_rfl⟩)⟩

variable {B t N u : ℕ} {X T V C : Set E3} {h : ∀ x : X, FundamentalGroup X x}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}

namespace IsCablingSplit

/-- The two sides cover the drilled level and meet in the torus. -/
theorem sides_eq (hs : IsCablingSplit B X τ T V C) :
    C ⊆ X \ τ.openSet ∧ C ∪ (V \ τ.openSet) = X \ τ.openSet ∧
      (Subtype.val ⁻¹' (C ∩ (V \ τ.openSet)) : Set ↥(X \ τ.openSet)) = Subtype.val ⁻¹' T := by
  have hCY : C ⊆ X \ τ.openSet := fun z hz => ⟨hs.union.subset (Or.inr hz), fun hzτ =>
    (interior_subset (hs.subset_interior (hs.inter.subset
      ⟨interior_subset (hs.tube_subset (subset_closure hzτ)), hz⟩))).2 hzτ⟩
  refine ⟨hCY, Subset.antisymm (union_subset hCY fun z hz =>
    ⟨hs.union.subset (Or.inl hz.1), hz.2⟩) fun z hz =>
      (hs.union.superset hz.1).elim (fun h => Or.inr ⟨h, hz.2⟩) Or.inl, ?_⟩
  ext z
  exact ⟨fun h => hs.inter.subset ⟨h.2.1, h.1⟩, fun h =>
    ⟨(hs.inter.superset h).2, (hs.inter.superset h).1, z.2.2⟩⟩

/-- **No root of the fibre modulo the fibre in the torus.** -/
theorem mem_zpowers_of_mem_torus (hs : IsCablingSplit B X τ T V C)
    (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (z : (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet))) {v : FundamentalGroup ↥(X \ τ.openSet) z}
    (hv : v ∈ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)), ↥(X \ τ.openSet))) z).range)
    {k : ℕ} (hk : 0 < k) (hvk : v ^ k ∈ Subgroup.zpowers (hY z)) :
    v ∈ Subgroup.zpowers (hY z) := by
  obtain ⟨α, β, -, e, hα, -, -, -, -, he⟩ :=
    hd.exists_borderedGroup_drilledFibre hX hconn hT hYl hincl z
  obtain ⟨ρ, -, hker, -⟩ := exists_toFreeProduct true 0 1 α β
  have hiff : ∀ w, w ∈ Subgroup.zpowers (hY z) ↔ ρ (e w) = 1 := fun w => by
    rw [← MonoidHom.mem_ker, hker, ← he]
    exact (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm.trans
      (by rw [MonoidHom.map_zpowers]; rfl)
  rw [hiff] at hvk ⊢
  by_contra hne
  have hfin : IsOfFinOrder (ρ (e v)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [← map_pow, ← map_pow]; exact hvk⟩
  obtain ⟨⟨kc, hkc, -, hkF⟩, hinj⟩ := id hs.isInnerTorus
  let ψ : (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)) ≃ₜ Circle × Circle :=
    ((hkc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hkF)).symm
  let E : FundamentalGroup _ z ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective ψ z)).trans
      (FundamentalGroup.torusEquiv (ψ z).1 (ψ z).2)
  set J := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)), ↥(X \ τ.openSet))) z
  obtain ⟨v₀, rfl⟩ := hv
  have hall : ∀ w, ∃ n : ℤ, n ≠ 0 ∧ J w ^ n ∈ Subgroup.zpowers (hY z) := fun w => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1
      (isOfFinOrder_of_commute_torsion (fun i => by have := hα i; omega) hfin hne
        ((((show Commute w v₀ from E.injective (by rw [map_mul, map_mul, mul_comm])).map J).map
          e.toMonoidHom).map ρ))
    exact ⟨n, hn, (hiff _).2 (by rw [map_zpow, map_zpow]; exact h1)⟩
  obtain ⟨n, hn, a, ha⟩ := hall (E.symm (.ofAdd 1, 1))
  obtain ⟨n', hn', b, hb⟩ := hall (E.symm (1, .ofAdd 1))
  simp only at ha hb
  have h1 : E.symm (.ofAdd 1, 1) ^ (n * b) = E.symm (1, .ofAdd 1) ^ (n' * a) := hinj z (by
    rw [map_zpow, map_zpow, zpow_mul, zpow_mul, ← ha, ← hb, ← zpow_mul, ← zpow_mul, mul_comm])
  have h2 := congrArg (fun w => ((E w).1.toAdd, (E w).2.toAdd)) h1
  simp at h2
  obtain ⟨hb0, ha0⟩ : b = 0 ∧ a = 0 :=
    ⟨(h2.1).resolve_left hn, (h2.2).resolve_left hn'⟩
  rw [ha0, zpow_zero, eq_comm, ← map_zpow] at ha
  have h4 : E.symm (.ofAdd 1, 1) ^ n = 1 := hinj z (ha.trans (map_one J).symm)
  have h3 := congrArg (fun w => w.1.toAdd)
    ((map_zpow E _ n).symm.trans ((congrArg E h4).trans (map_one E)))
  simp at h3
  exact hn h3

/-- **The sides of a split are levels** with fibres that go to that of the drilled level. -/
theorem exists_sideLevels (hs : IsCablingSplit B X τ T V C)
    (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (hfW : frontier (V \ τ.openSet) = frontier τ.openSet ∪ T)
    (hside : ∀ S, S = C ∨ S = V \ τ.openSet →
      IsPolyhedronWith B S ∧ IsConnected S ∧ TopManifold.IsTopologicalManifold 3 S ∧
        Manifold3.IsIrreducible S ∧
        (∀ z ∈ frontier S, Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
        IsToralPiece S) :
    ∃ (hC : ∀ x : C, FundamentalGroup C x)
      (hW : ∀ x : ↥(V \ τ.openSet), FundamentalGroup ↥(V \ τ.openSet) x),
      IsSeifertLevel B C hC ∧ IsSeifertLevel B (V \ τ.openSet) hW ∧
      (∀ (hCY : C ⊆ X \ τ.openSet) (x : C), FundamentalGroup.map
        (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, ↥(X \ τ.openSet))) x (hC x) =
          hY (inclusion hCY x)) ∧
      ∀ (hWY : V \ τ.openSet ⊆ X \ τ.openSet) (x : ↥(V \ τ.openSet)), FundamentalGroup.map
        (⟨inclusion hWY, continuous_inclusion hWY⟩ : C(↥(V \ τ.openSet), ↥(X \ τ.openSet))) x
          (hW x) = hY (inclusion hWY x) := by
  obtain ⟨hCY, hU, hI⟩ := hs.sides_eq
  have hWY : V \ τ.openSet ⊆ X \ τ.openSet := hU ▸ subset_union_right
  have hXc := hX.polyhedron.isCompact.isClosed
  have hfrY := frontier_drilled hXc hd.closure_subset
  have hdis : Disjoint (frontier X) (frontier τ.openSet) :=
    (disjoint_frontier_closure_openSet hd.closure_subset).mono_right frontier_subset_closure
  obtain ⟨hCp, hCc, hCm, hCi, hCt, -⟩ := hside C (Or.inl rfl)
  obtain ⟨hWp, hWc, hWm, hWi, hWt, -⟩ := hside (V \ τ.openSet) (Or.inr rfl)
  have hloop := fun y hy => hs.exists_loop hd hX hconn hT hYl hincl y hy
  have hpc : ∀ {S : Set E3}, IsConnected S → TopManifold.IsTopologicalManifold 3 S →
      IsPathConnected S := fun {S} hc hm => by
    have := isConnected_iff_connectedSpace.1 hc
    have := hm.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨hC, hCf, hCmap⟩ := hYl.exists_fibreClass_side hCY hCp.isClosed (hpc hCc hCm)
    (hconn.nonempty.mono (hs.frontierC ▸ subset_union_left)) isClosed_frontier isClosed_frontier
    hdis hfrY hs.frontierC
    (hs.injective_map_outer hYl.isManifold hYl.isConnected.isPreconnected hconn.nonempty hCY) hloop
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨b, hb⟩ : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact (univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)).image _
  have haY : a ∈ frontier (X \ τ.openSet) := hfrY ▸ Or.inl ha
  have hbY : b ∈ frontier (X \ τ.openSet) := hfrY ▸ Or.inr hb
  have haT : a ∉ T := fun h' => haY.2 (hs.subset_interior h')
  have hbT : b ∉ T := fun h' => hbY.2 (hs.subset_interior h')
  have haC : a ∈ C := hCp.isClosed.frontier_subset (hs.frontierC.superset (Or.inl ha))
  have hbW : b ∈ V \ τ.openSet := hWp.isClosed.frontier_subset (hfW.superset (Or.inl hb))
  obtain ⟨hW, hWf, hWmap⟩ := hYl.exists_fibreClass_side hWY hWp.isClosed (hpc hWc hWm)
    ⟨b, hfW.superset (Or.inl hb)⟩ isClosed_frontier isClosed_frontier hdis.symm
    (hfrY.trans (union_comm _ _)) hfW
    (fun x => injective_map_side hYl.isManifold.toOther hYl.isConnected.isPreconnected
      hs.isInnerTorus hWp.isClosed hCp.isClosed ((union_comm _ _).trans hU)
      (by rw [inter_comm]; exact hI) ⟨b, hbW, fun h' => hbT (hs.inter.subset ⟨hbW.1, h'⟩)⟩
      ⟨a, haC, fun h' => haT (hs.inter.subset ⟨h'.1, haC⟩)⟩ hWY x) hloop
  exact ⟨hC, hW, ⟨hCp, hCc, hCi, hCm, hCt, hCf⟩, ⟨hWp, hWc, hWi, hWm, hWt, hWf⟩,
    fun _ x => hCmap x, fun _ x => hWmap x⟩

/-- **The orders of the sides of a split**: each side has the divisors of one cone of the drilled
level, and neither group is commutative. -/
theorem exists_sideOrders (hs : IsCablingSplit B X τ T V C)
    (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (hfW : frontier (V \ τ.openSet) = frontier τ.openSet ∪ T)
    {hC : ∀ x : C, FundamentalGroup C x}
    {hW : ∀ x : ↥(V \ τ.openSet), FundamentalGroup ↥(V \ τ.openSet) x}
    (hCl : IsSeifertLevel B C hC) (hWl : IsSeifertLevel B (V \ τ.openSet) hW)
    (hCmap : ∀ (hCY : C ⊆ X \ τ.openSet) (x : C), FundamentalGroup.map
      (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, ↥(X \ τ.openSet))) x (hC x) =
        hY (inclusion hCY x))
    (hWmap : ∀ (hWY : V \ τ.openSet ⊆ X \ τ.openSet) (x : ↥(V \ τ.openSet)), FundamentalGroup.map
      (⟨inclusion hWY, continuous_inclusion hWY⟩ : C(↥(V \ τ.openSet), ↥(X \ τ.openSet))) x
        (hW x) = hY (inclusion hWY x)) :
    ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q ∧ (∀ k, k ∈ fibreOrders hY ↔ k ∣ p ∨ k ∣ q) ∧
      (∀ k, k ∈ fibreOrders hW ↔ k ∣ p) ∧ (∀ k, k ∈ fibreOrders hC ↔ k ∣ q) ∧
      (∀ x : C, ∃ a b : FundamentalGroup C x, ¬ Commute a b) ∧
      ∀ x : ↥(V \ τ.openSet), ∃ a b : FundamentalGroup ↥(V \ τ.openSet) x, ¬ Commute a b := by
  obtain ⟨hCY, hU, hI⟩ := hs.sides_eq
  have hWY : V \ τ.openSet ⊆ X \ τ.openSet := hU ▸ subset_union_right
  have hYT := hd.isToralPiece hX
  have hfrY := frontier_drilled hX.polyhedron.isCompact.isClosed hd.closure_subset
  have hTY : Disjoint T (frontier (X \ τ.openSet)) :=
    disjoint_left.2 fun z hz hz' => hz'.2 (hs.subset_interior hz)
  have hτc : IsConnected (frontier τ.openSet) := ⟨by
    rw [frontier_openSet_eq]
    exact (univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)).image _,
    by rw [frontier_openSet_eq]; exact τ.isPreconnected_torus 0⟩
  obtain ⟨b, hb⟩ := hτc.nonempty
  obtain ⟨a, ha⟩ := hconn.nonempty
  have hAX : frontier X ⊆ frontier (X \ τ.openSet) := hfrY ▸ subset_union_left
  have hAτ : frontier τ.openSet ⊆ frontier (X \ τ.openSet) := hfrY ▸ subset_union_right
  have hcC : ∀ x : C, ∃ a b : FundamentalGroup C x, ¬ Commute a b := hs.exists_not_commute hYT hYl
    hCl hCY hs.frontierC hconn hAX (hTY.symm.mono_left hAX)
  have hcW : ∀ x : ↥(V \ τ.openSet), ∃ a b : FundamentalGroup ↥(V \ τ.openSet) x,
      ¬ Commute a b :=
    hs.exists_not_commute hYT hYl hWl hWY hfW hτc hAτ (hTY.symm.mono_left hAτ)
  -- an order of two at least in a side
  have hTne : T.Nonempty := by
    obtain ⟨⟨k, -, -, hkF⟩, -⟩ := hs.isInnerTorus
    exact ⟨_, hkF.subset ⟨(1, 1), rfl⟩⟩
  have hTcl : IsClosed T := hs.inter ▸ hs.polyhedronV.isClosed.inter hs.polyhedronC.isClosed
  have hTc : IsPreconnected T := by
    obtain ⟨⟨k, hk, -, hkF⟩, -⟩ := hs.isInnerTorus
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hr : range (fun p : Circle × Circle => (k (p, 0) : E3)) = T := by
      rw [range_comp', hkF, Subtype.image_preimage_coe,
        inter_eq_right.2 (hs.subset_interior.trans interior_subset)]
    rw [← hr]
    exact isPreconnected_range (continuous_subtype_val.comp
      (hk.continuous.comp (Continuous.prodMk_left 0)))
  obtain ⟨kC, hkC, hkC'⟩ := hCl.exists_two_le_mem_fibreOrders hs.frontierC isClosed_frontier hTcl
    hconn ⟨hTne, hTc⟩ (hTY.symm.mono_left hAX) hcC
  obtain ⟨kW, hkW, hkW'⟩ := hWl.exists_two_le_mem_fibreOrders hfW isClosed_frontier hTcl hτc
    ⟨hTne, hTc⟩ (hTY.symm.mono_left hAτ) hcW
  -- the group of the drilled level
  have haY : a ∈ frontier (X \ τ.openSet) := hAX ha
  have hbY : b ∈ frontier (X \ τ.openSet) := hAτ hb
  have haC : a ∈ C := hCl.polyhedron.isClosed.frontier_subset (hs.frontierC.superset (Or.inl ha))
  have hbW : b ∈ V \ τ.openSet :=
    hWl.polyhedron.isClosed.frontier_subset (hfW.superset (Or.inl hb))
  let a' : ↥(X \ τ.openSet) := ⟨a, hCY haC⟩
  let b' : ↥(X \ τ.openSet) := ⟨b, hWY hbW⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hYl.isPathConnected
  let δ : Path a' b' := PathConnectedSpace.somePath _ _
  obtain ⟨α, β, -, e, hα, hco, -, -, -, he⟩ :=
    hd.exists_borderedGroup_drilledFibre hX hconn hT hYl hincl a'
  have hα0 : ∀ i, α i ≠ 0 := fun i => by have := hα i; omega
  have hmemY : ∀ k, k ∈ fibreOrders hY ↔ k = 1 ∨ ∃ i, k ∣ α i := fun k =>
    mem_fibreOrders_iff hYl.isFibreClass hYl.isPathConnected e he hα0
  obtain ⟨ρ, hsurj, hker, -⟩ := exists_toFreeProduct true 0 1 α β
  have hiff : ∀ w, w ∈ Subgroup.zpowers (hY a') ↔ ρ (e w) = 1 := fun w => by
    rw [← MonoidHom.mem_ker, hker, ← he]
    exact (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm.trans
      (by rw [MonoidHom.map_zpowers]; rfl)
  let jC : C(C, ↥(X \ τ.openSet)) := ⟨inclusion hCY, continuous_inclusion hCY⟩
  let jW : C(↥(V \ τ.openSet), ↥(X \ τ.openSet)) := ⟨inclusion hWY, continuous_inclusion hWY⟩
  let P := fundamentalGroupMulEquivOfPath δ
  have hinjC : ∀ x, Function.Injective (FundamentalGroup.map jC x) :=
    hs.injective_map_outer hYl.isManifold hYl.isConnected.isPreconnected hconn.nonempty hCY
  have hinjW : ∀ x, Function.Injective (FundamentalGroup.map jW x) := fun x =>
    injective_map_side hYl.isManifold.toOther hYl.isConnected.isPreconnected
      hs.isInnerTorus hWl.polyhedron.isClosed hCl.polyhedron.isClosed ((union_comm _ _).trans hU)
      (by rw [inter_comm]; exact hI)
      ⟨b, hbW, fun h' => disjoint_left.1 hTY (hs.inter.subset ⟨hbW.1, h'⟩) hbY⟩
      ⟨a, haC, fun h' => disjoint_left.1 hTY (hs.inter.subset ⟨h'.1, haC⟩) haY⟩ hWY x
  have hCsub : fibreOrders hC ⊆ fibreOrders hY := fibreOrders_subset_of_map jC
    (fun x => by rw [FundamentalGroup.mapOfEq_rfl_apply]; exact hCmap hCY x)
    fun x v w e' => hinjC x (by
      rwa [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.mapOfEq_rfl_apply] at e')
  have hWsub : fibreOrders hW ⊆ fibreOrders hY := fibreOrders_subset_of_map jW
    (fun x => by rw [FundamentalGroup.mapOfEq_rfl_apply]; exact hWmap hWY x)
    fun x v w e' => hinjW x (by
      rwa [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.mapOfEq_rfl_apply] at e')
  -- exponents in a side
  have hexpC : ∀ (v : FundamentalGroup C ⟨a, haC⟩) (n : ℕ),
      v ^ n ∈ Subgroup.zpowers (hC ⟨a, haC⟩) ↔ ρ (e (FundamentalGroup.map jC _ v)) ^ n = 1 :=
    fun v n => by
      rw [← pow_mem_zpowers_map_iff (FundamentalGroup.map jC _) (hinjC _) (hCmap hCY _), hiff,
        map_pow, map_pow]
  have hexpW : ∀ (v : FundamentalGroup ↥(V \ τ.openSet) ⟨b, hbW⟩) (n : ℕ),
      v ^ n ∈ Subgroup.zpowers (hW ⟨b, hbW⟩) ↔
        ρ (e (P.symm (FundamentalGroup.map jW _ v))) ^ n = 1 := fun v n => by
    rw [← pow_mem_zpowers_map_iff (FundamentalGroup.map jW _) (hinjW _) (hWmap hWY _),
      ← pow_mem_zpowers_map_iff P.symm.toMonoidHom P.symm.injective
        (d := hY a') ((MulEquiv.symm_apply_eq P).2 (hYl.isFibreClass.natural a' b' δ).symm), hiff,
      map_pow, map_pow]
    rfl
  have hord : ∀ {G : Type} [Group G] {cS : G} (F : G → FactorProduct true 0 1 α),
      (∀ v n, v ^ n ∈ Subgroup.zpowers cS ↔ F v ^ n = 1) → ∀ {k : ℕ} {v : G}, 0 < k →
        ((v ^ k ∈ Subgroup.zpowers cS ∧ ∀ n, 0 < n → v ^ n ∈ Subgroup.zpowers cS → k ≤ n) ↔
          orderOf (F v) = k) := fun {G} _ {cS} F hF {k} {v} hk => by
    rw [orderOf_eq_iff hk, hF]
    refine and_congr_right fun _ => ⟨fun h1 n hn hn0 h2 => ?_, fun h1 n hn0 h2 => ?_⟩
    · exact absurd (h1 n hn0 ((hF v n).2 h2)) (by omega)
    · exact Nat.le_of_not_lt fun hn => h1 n hn hn0 ((hF v n).1 h2)
  -- one side only
  have hnot : ∀ k, 2 ≤ k → k ∈ fibreOrders hC → k ∉ fibreOrders hW := by
    intro k hk hkC hkW
    obtain ⟨hk0, v, hv⟩ :=
      (mem_fibreOrders_iff_at hCl.isFibreClass hCl.isPathConnected ⟨a, haC⟩).1 hkC
    obtain ⟨-, v', hv'⟩ :=
      (mem_fibreOrders_iff_at hWl.isFibreClass hWl.isPathConnected ⟨b, hbW⟩).1 hkW
    have ho := (hord _ hexpC hk0).1 hv
    have ho' := (hord _ hexpW hk0).1 hv'
    obtain ⟨w, s, hws⟩ := exists_conj_pow_of_orderOf_eq hα0 hco hk ho ho'
    obtain ⟨w, rfl⟩ := hsurj w
    obtain ⟨g, rfl⟩ := e.surjective w
    set x := FundamentalGroup.map jC _ v ^ s with hx
    set x' := P.symm (FundamentalGroup.map jW _ v') with hx'
    obtain ⟨n, hn⟩ : (g * x * g⁻¹)⁻¹ * x' ∈ Subgroup.zpowers (hY a') := by
      rw [hiff, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_mul, map_inv,
        map_inv, hx, map_zpow, map_zpow, hws, inv_mul_cancel]
    have hxW : P (g * x * g⁻¹) ∈ (FundamentalGroup.map jW ⟨b, hbW⟩).range := by
      rw [show g * x * g⁻¹ = x' * (hY a' ^ n)⁻¹ by rw [show hY a' ^ n = _ from hn]; group,
        map_mul, map_inv, map_zpow, hYl.isFibreClass.natural, hx', MulEquiv.apply_symm_apply]
      exact mul_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩)
        (inv_mem (zpow_mem (MonoidHom.mem_range.2 ⟨_, hWmap hWY _⟩) n))
    have hxk : x ^ k ∈ Subgroup.zpowers (hY a') := by
      have h1 : FundamentalGroup.map jC _ v ^ k ∈ Subgroup.zpowers (hY a') := by
        rw [hiff, map_pow, map_pow, ← ho, pow_orderOf_eq_one]
      rw [hx, ← zpow_natCast, zpow_comm, zpow_natCast]
      exact zpow_mem h1 s
    have hx0 := (hiff x).1 (hYl.mem_zpowers_of_mem_sides hs.isInnerTorus
      hCl.polyhedron.isClosed hWl.polyhedron.isClosed hU hI hCY hWY (a := a') (b := b') haY hbY
      haC hbW δ (fun z w hw n hn' => hs.mem_zpowers_of_mem_torus hd hX hconn hT hYl hincl z hw hn')
      hk0 hxk (zpow_mem (MonoidHom.mem_range.2 ⟨v, rfl⟩) s) hxW)
    rw [← hws, ← map_zpow, ← map_zpow, hx0, mul_one, mul_inv_cancel, orderOf_one] at ho'
    omega
  -- some side
  have hsome : ∀ k, k ∈ fibreOrders hY → k ∈ fibreOrders hC ∨ k ∈ fibreOrders hW := by
    intro k hk
    obtain ⟨hk0, v, hv⟩ := (mem_fibreOrders_iff_at hYl.isFibreClass hYl.isPathConnected a').1 hk
    have ho : orderOf (ρ (e v)) = k :=
      (hord (fun v => ρ (e v)) (fun v n => by rw [hiff, map_pow, map_pow]) hk0).1 hv
    obtain ⟨g, hg⟩ := hYl.exists_conj_mem_side hs.isInnerTorus hCl.polyhedron.isClosed
      hWl.polyhedron.isClosed hU hI hCY hWY (a := a') (b := b') haY hbY haC hbW δ hk0 hv.1
    have hoc : orderOf (ρ (e (g * v * g⁻¹))) = k := by
      rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, ← MulAut.conj_apply,
        MulEquiv.orderOf_eq, ho]
    rcases hg with ⟨w, hw⟩ | ⟨w, hw⟩
    · refine .inl ((mem_fibreOrders_iff_at hCl.isFibreClass hCl.isPathConnected ⟨a, haC⟩).2
        ⟨hk0, w, (hord _ hexpC hk0).2 ?_⟩)
      rw [show FundamentalGroup.map jC _ w = g * v * g⁻¹ from hw]
      exact hoc
    · refine .inr ((mem_fibreOrders_iff_at hWl.isFibreClass hWl.isPathConnected ⟨b, hbW⟩).2
        ⟨hk0, w, (hord _ hexpW hk0).2 ?_⟩)
      rw [show P.symm (FundamentalGroup.map jW _ w) = g * v * g⁻¹ from
        (MulEquiv.symm_apply_eq P).2 hw]
      exact hoc
  have hpos : ∀ i, α i ∈ fibreOrders hY := fun i => (hmemY _).2 (.inr ⟨i, dvd_rfl⟩)
  have hone : ∀ {k : ℕ}, k ∈ fibreOrders hY → 2 ≤ k → k ∣ α 0 ∨ k ∣ α 1 := fun {k} hk hk2 => by
    obtain rfl | ⟨i, hi⟩ := (hmemY k).1 hk
    · omega
    · fin_cases i
      exacts [.inl hi, .inr hi]
  -- a side holds one cone
  have key : ∀ i j : Fin 2, i ≠ j → α i ∈ fibreOrders hW → α j ∈ fibreOrders hC →
      ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q ∧ (∀ k, k ∈ fibreOrders hY ↔ k ∣ p ∨ k ∣ q) ∧
        (∀ k, k ∈ fibreOrders hW ↔ k ∣ p) ∧ ∀ k, k ∈ fibreOrders hC ↔ k ∣ q := by
    intro i j hij hi hj
    have hall : ∀ l, l = i ∨ l = j := fun l =>
      (by decide : ∀ i j l : Fin 2, i ≠ j → l = i ∨ l = j) i j l hij
    refine ⟨α i, α j, hα i, hα j, hco hij, fun k => ⟨fun hk => ?_, ?_⟩,
      fun k => ⟨fun hk => ?_, fun hk => mem_fibreOrders_of_dvd hi hk⟩,
      fun k => ⟨fun hk => ?_, fun hk => mem_fibreOrders_of_dvd hj hk⟩⟩
    · obtain rfl | ⟨l, hl⟩ := (hmemY k).1 hk
      · exact .inl (one_dvd _)
      · rcases hall l with rfl | rfl
        exacts [.inl hl, .inr hl]
    · exact fun hk => (hmemY k).2 (.inr (hk.elim (fun h1 => ⟨i, h1⟩) fun h1 => ⟨j, h1⟩))
    · obtain rfl | ⟨l, hl⟩ := (hmemY k).1 (hWsub hk)
      · exact one_dvd _
      · rcases hall l with rfl | rfl
        · exact hl
        · by_contra hn
          have h2 : 2 ≤ k := by
            have := hk.1
            rcases eq_or_ne k 1 with rfl | hne
            · exact absurd (one_dvd _) hn
            · omega
          exact hnot k h2 (mem_fibreOrders_of_dvd hj hl) hk
    · obtain rfl | ⟨l, hl⟩ := (hmemY k).1 (hCsub hk)
      · exact one_dvd _
      · rcases hall l with rfl | rfl
        · by_contra hn
          have h2 : 2 ≤ k := by
            have := hk.1
            rcases eq_or_ne k 1 with rfl | hne
            · exact absurd (one_dvd _) hn
            · omega
          exact hnot k h2 hk (mem_fibreOrders_of_dvd hi hl)
        · exact hl
  suffices h' : ∃ i j : Fin 2, i ≠ j ∧ α i ∈ fibreOrders hW ∧ α j ∈ fibreOrders hC by
    obtain ⟨i, j, hij, hi, hj⟩ := h'
    obtain ⟨p, q, hp, hq, hpq, hY', hW', hC'⟩ := key i j hij hi hj
    exact ⟨p, q, hp, hq, hpq, hY', hW', hC', hcC, hcW⟩
  rcases hsome _ (hpos 0) with h0 | h0 <;> rcases hsome _ (hpos 1) with h1 | h1
  · rcases hone (hWsub hkW') hkW with hd0 | hd0
    exacts [absurd hkW' (hnot _ hkW (mem_fibreOrders_of_dvd h0 hd0)),
      absurd hkW' (hnot _ hkW (mem_fibreOrders_of_dvd h1 hd0))]
  · exact ⟨1, 0, by decide, h1, h0⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · rcases hone (hCsub hkC') hkC with hd0 | hd0
    exacts [absurd (mem_fibreOrders_of_dvd h0 hd0) (hnot _ hkC hkC'),
      absurd (mem_fibreOrders_of_dvd h1 hd0) (hnot _ hkC hkC')]

end IsCablingSplit

end LowDimensionalTopology.Tower

end
