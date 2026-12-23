/-
The orders of a level and of the pieces of its split along a separating torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSides
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledFilling
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSide
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPieces
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.TorusSideCones

/-!
# The orders of a split level

Filling the tube of a drilled level kills, modulo the fibre, the free factor of the tube, so the
level has the orders of the drilled level.  A separating torus then splits the level into a solid
torus with the divisors of one of two coprime numbers as orders and a level with two tori with the
divisors of the other.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.fibreOrders_drilled`: drilling keeps the orders.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_solidSplit_orders`: **the split with its orders**.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered Monoid
open NormalSurfaces.SeifertClass (surfaceWord_eq)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- With one circle killed the base is the free product of the two cones: a homomorphism that
kills the fibre and that circle factors through it. -/
theorem exists_killPeriph {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} (j : Fin 2) :
    ∃ f : BorderedGroup true 0 2 α β →* FactorProduct true 0 1 α,
      f fibre = 1 ∧ f (periph j) = 1 ∧
      (∀ i, orderOf (f (PresentedGroup.of (some (factorGen (.inl i))))) = α i) ∧
      ∀ {Q : Type} [Group Q] (q : BorderedGroup true 0 2 α β →* Q),
        q fibre = 1 → q (periph j) = 1 → ∀ x, f x = 1 → q x = 1 := by
  obtain ⟨ρ, hsurj, hker, hρ⟩ := exists_toFreeProduct true 0 1 α β
  have h₀ : ρ (periph 0) = factorUnit (.inr (.inl 0)) := map_periph_castSucc hρ 0
  have h₁ : ρ (periph 1) = lastValue := map_periph_last hρ
  have hfib : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker.ge (Subgroup.mem_zpowers _))
  let w : FactorProduct true 0 1 α :=
    if j = 0 then 1 else (factorUnit (.inl 0) * factorUnit (.inl 1))⁻¹
  obtain ⟨E, hE, hlast⟩ := exists_factorHom (α := α) (ε := true) (g := 0) (m := 1)
    (Sum.elim (fun i => (factorUnit (.inl i) : FactorProduct true 0 1 α))
      (Sum.elim (fun _ => w) fun p => p.1.elim0)) (by
    rintro (i | i | p)
    · show factorUnit (.inl i) ^ α i = 1
      conv_lhs => arg 2; rw [← orderOf_factorUnit_inl (ε := true) (g := 0) (m := 1) (α := α) i]
      exact pow_orderOf_eq_one _
    · simp
    · exact p.1.elim0)
  simp only [Sum.elim_inl, Sum.elim_inr, surfaceWord_eq, List.ofFn_zero, List.prod_nil,
    map_one, one_mul, List.ofFn_succ, List.prod_cons, mul_one, map_inv,
    Fin.succ_zero_eq_one] at hlast
  refine ⟨E.comp ρ, by simp [hfib], ?_, fun i => ?_, fun {Q} _ q hqf hqj x hx => ?_⟩
  · fin_cases j
    · exact ((congrArg E h₀).trans (hE _)).trans (if_pos rfl : w = 1)
    · refine (congrArg E h₁).trans (inv_injective ?_)
      rw [hlast, inv_one]
      simp [w]
  · rw [MonoidHom.comp_apply, hρ, hE]
    exact orderOf_factorUnit_inl i
  · have hle : ρ.ker ≤ q.ker := hker.trans_le (Subgroup.zpowers_le.2 (MonoidHom.mem_ker.2 hqf))
    set K := ρ.liftOfSurjective hsurj ⟨q, hle⟩
    have hK : ∀ v, K (ρ v) = q v := fun v =>
      MonoidHom.liftOfRightInverse_comp_apply ρ _ _ ⟨q, hle⟩ v
    have hKw : K w = K (factorUnit (.inr (.inl 0))) := by
      have hj : K (ρ (periph j)) = 1 := (hK _).trans hqj
      fin_cases j
      · exact ((congrArg K (if_pos rfl)).trans (map_one K)).trans
          (((congrArg K h₀).symm.trans hj).symm)
      · rw [show w = (factorUnit (.inl 0) * factorUnit (.inl 1))⁻¹ from if_neg (by decide)]
        have h2 := (congrArg K h₁).symm.trans hj
        simp [lastValue, surfaceWord_eq] at h2 ⊢
        exact (eq_inv_of_mul_eq_one_right h2).trans (inv_inv _)
    have hKE : K.comp E = K := by
      refine CoprodI.ext_hom _ _ fun x => MonoidHom.ext fun a => ?_
      obtain ⟨n, -, hn⟩ := exists_zpow_factorUnit x a
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hn, map_zpow,
        map_zpow, map_zpow, hE]
      congr 1
      rcases x with i | i | p
      · rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hKw
      · exact p.1.elim0
    rw [← hK, ← hKE, MonoidHom.comp_apply, ← MonoidHom.comp_apply E ρ, hx, map_one]

namespace IsCollarDrilled

variable {X T V C : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u B : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}

/-- **A drilled level has the orders of the level.** -/
theorem fibreOrders_drilled (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y)) :
    fibreOrders h = fibreOrders hY := by
  have := isPathConnected_iff_pathConnectedSpace.1 hYl.isPathConnected
  obtain ⟨y₀, hy₀⟩ := hYl.isConnected.nonempty
  let y : ↥(X \ τ.openSet) := ⟨y₀, hy₀⟩
  obtain ⟨α, β, φ, e, hα, -, hφ, hcov, hper, he⟩ :=
    hd.exists_borderedGroup_drilledFibre hX hconn hT hYl hincl y
  let ι : C(↥(X \ τ.openSet), X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  have hfr := frontier_drilled hX.polyhedron.isCompact.isClosed hd.closure_subset
  have hdis : Disjoint (frontier X) (frontier τ.openSet) :=
    (disjoint_frontier_closure_openSet hd.closure_subset).mono_right frontier_subset_closure
  -- the circle of the tube
  have hone : ∀ k a, (φ k a : E3) ∈ frontier X → ∀ v, (φ k v : E3) ∈ frontier X :=
    fun k a ha v => by
      by_contra hv
      have hsub : range (fun v => (φ k v : E3)) ⊆ frontier X ∪ frontier τ.openSet :=
        range_subset_iff.2 fun v => hfr.subset
          (hYl.manifoldBoundary_eq.subset (hcov.subset (mem_iUnion_of_mem k (mem_range_self v))))
      have := FundamentalGroup.pathConnectedSpace_torus
      obtain ⟨z, -, hzX, hzτ⟩ := isPreconnected_closed_iff.1
        (isPreconnected_range (continuous_subtype_val.comp (φ k).continuous)) _ _
        isClosed_frontier isClosed_frontier hsub ⟨_, ⟨a, rfl⟩, ha⟩
        ⟨_, ⟨v, rfl⟩, (hsub ⟨v, rfl⟩).resolve_left hv⟩
      exact disjoint_left.1 hdis hzX hzτ
  have hcover : ∀ z : ↥(X \ τ.openSet), (z : E3) ∈ frontier (X \ τ.openSet) →
      ∃ k a, φ k a = z := fun z hz =>
    mem_iUnion.1 (hcov.superset (hYl.manifoldBoundary_eq.superset hz))
  obtain ⟨x₁, hx₁⟩ := hconn.nonempty
  obtain ⟨jX, aX, hjX⟩ := hcover ⟨x₁, hYl.polyhedron.isClosed.frontier_subset
    (hfr.superset (Or.inl hx₁))⟩ (hfr.superset (Or.inl hx₁))
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ z : ↥(X \ τ.openSet), (z : E3) ∈ frontier τ.openSet →
      z ∈ range (φ j) := by
    refine ⟨if jX = 0 then 1 else 0, fun z hz => ?_⟩
    obtain ⟨k, a, rfl⟩ := hcover z (hfr.superset (Or.inr hz))
    have hne : k ≠ jX := by
      rintro rfl
      exact disjoint_left.1 hdis (hone k aX (by rw [hjX]; exact hx₁) a) hz
    rw [show (if jX = 0 then 1 else 0) = k from
      (by decide : ∀ a b : Fin 2, b ≠ a → (if a = 0 then 1 else 0) = b) jX k hne]
    exact mem_range_self a
  obtain ⟨p, hp⟩ := hper j
  obtain ⟨f, hff, hfp, hford, hfq⟩ := exists_killPeriph (α := α) (β := β) j
  have hkill : ∀ (z : ↥(X \ τ.openSet)) (γ : Path z y) (l : Path z z),
      (∀ s, (l s : E3) ∈ frontier τ.openSet) →
        (f.comp e.toMonoidHom) (fundamentalGroupMulEquivOfPath γ (fromPath (qmk l))) = 1 := by
    intro z γ l hl
    choose l₀ hl₀ using fun s => hj (l s) (hl s)
    obtain rfl : φ j (l₀ 0) = z := (hl₀ 0).trans l.source
    let l' : Path (l₀ 0) (l₀ 0) := ⟨⟨l₀, (hφ j).continuous_iff.2
      (l.continuous.congr fun s => (hl₀ s).symm)⟩, rfl,
        (hφ j).injective ((hl₀ 1).trans l.target)⟩
    have := FundamentalGroup.pathConnectedSpace_torus
    let δ : Path ((1, 1) : Circle × Circle) (l₀ 0) := PathConnectedSpace.somePath _ _
    obtain ⟨v, hv⟩ := (fundamentalGroupMulEquivOfPath δ).surjective (fromPath (qmk l'))
    have hper' : f (e (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ j) (1, 1) v))) =
        1 := by
      obtain ⟨m, n, hmn⟩ := mem_peripheralSubgroup.1 (hp ▸ ⟨_, ⟨v, rfl⟩, rfl⟩ :
        e (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (φ j) (1, 1) v)) ∈
          peripheralSubgroup j)
      rw [← hmn, map_mul, map_zpow, map_zpow, hff, hfp, one_zpow, one_zpow, one_mul]
    have hl' : fromPath (qmk l) = FundamentalGroup.map (φ j) (l₀ 0) (fromPath (qmk l')) :=
      congrArg fromPath (congrArg qmk (Path.ext (funext fun s => (hl₀ s).symm)))
    set π' := (δ.map (φ j).continuous).trans γ with hπ'
    rw [hl', ← hv, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hπ',
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p
        (FundamentalGroup.map (φ j) (1, 1) v),
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop]
    simp only [MulAut.conj_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul,
      map_inv, hper', mul_one, mul_inv_cancel]
  obtain ⟨hsurj, hext⟩ := surjective_and_exists_monoidHom_of_drilled hd.closure_subset y
  obtain ⟨F, hF⟩ := hext (f.comp e.toMonoidHom) hkill
  let Z := Subgroup.zpowers (h (ι y))
  have : Z.Normal := ⟨fun v hv a => by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [← conj_zpow, hX.commute_fibreClass, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers _) _⟩
  let q : BorderedGroup true 0 2 α β →* FundamentalGroup X (ι y) ⧸ Z :=
    (QuotientGroup.mk' Z).comp ((FundamentalGroup.map ι y).comp e.symm.toMonoidHom)
  have hqf : q SeifertBordered.fibre = 1 := by
    obtain ⟨i, hi⟩ : SeifertBordered.fibre ∈ Subgroup.zpowers (e (hY y)) :=
      he ▸ Subgroup.mem_zpowers _
    refine (QuotientGroup.eq_one_iff _).2 ⟨i, ?_⟩
    show h (ι y) ^ i = FundamentalGroup.map ι y (e.symm SeifertBordered.fibre)
    rw [← hi, map_zpow, e.symm_apply_apply, map_zpow, hincl y]
    rfl
  have hqp : q (periph j) = 1 := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hp.ge (mem_peripheralSubgroup.2 ⟨1, 0, by simp⟩ :
      periph j ∈ peripheralSubgroup j)
    refine (QuotientGroup.eq_one_iff _).2 ?_
    show FundamentalGroup.map ι y (e.symm (periph j)) ∈ Z
    rw [← hv]
    show FundamentalGroup.map ι y (e.symm (e (fundamentalGroupMulEquivOfPath p _))) ∈ Z
    rw [e.symm_apply_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      ← FundamentalGroup.map_comp_apply]
    induction v using Path.Homotopic.Quotient.ind with
    | mk l =>
      have hτ : ∀ s, (φ j (l s) : E3) ∈ closure τ.openSet := fun s => by
        refine frontier_subset_closure ((hfr.subset (hYl.manifoldBoundary_eq.subset
          (hcov.subset (mem_iUnion_of_mem j (mem_range_self _))))).resolve_left fun hm => ?_)
        obtain ⟨b, hb⟩ : (frontier τ.openSet).Nonempty := by
          rw [frontier_openSet_eq]
          exact (univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)).image _
        have hbY : b ∈ X \ τ.openSet :=
          hYl.polyhedron.isClosed.frontier_subset (hfr.superset (Or.inr hb))
        obtain ⟨a, ha⟩ := hj ⟨b, hbY⟩ hb
        exact disjoint_left.1 hdis (hone j (l s) hm a) (by rw [ha]; exact hb)
      obtain ⟨i, hi⟩ := hd.mem_zpowers_of_tube hX (l.map (ι.comp (φ j)).continuous) hτ
      refine ⟨i, ?_⟩
      show h (ι y) ^ i = fundamentalGroupMulEquivOfPath (p.map ι.continuous)
        (fromPath (qmk (l.map (ι.comp (φ j)).continuous)))
      rw [← hi, map_zpow]
      exact congrArg (· ^ i) (hX.isFibreClass.natural _ _ (p.map ι.continuous)).symm
  have hFh : F (h (ι y)) = 1 := by
    rw [show h (ι y) = FundamentalGroup.map ι y (hY y) from (hincl y).symm, hF]
    obtain ⟨i, hi⟩ : e (hY y) ∈ Subgroup.zpowers SeifertBordered.fibre :=
      he ▸ Subgroup.mem_zpowers _
    show f (e (hY y)) = 1
    rw [← hi, map_zpow, hff, one_zpow]
  have hiff : ∀ v (n : ℕ), FundamentalGroup.map ι y v ^ n ∈ Z ↔ f (e v) ^ n = 1 := fun v n => by
    constructor
    · rintro ⟨i, hi⟩
      show (f.comp e.toMonoidHom) v ^ n = 1
      rw [← hF v, ← map_pow, ← show h (ι y) ^ i = FundamentalGroup.map ι y v ^ n from hi,
        map_zpow, hFh, one_zpow]
    · intro hn
      have h1 := hfq q hqf hqp (e v ^ n) (by rwa [map_pow])
      rw [map_pow] at h1
      have h2 : q (e v) = QuotientGroup.mk (FundamentalGroup.map ι y v) := by simp [q]
      rw [h2, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
      exact h1
  ext k
  rw [mem_fibreOrders_iff hYl.isFibreClass hYl.isPathConnected e he
    (fun i => by have := hα i; omega), mem_fibreOrders_iff_at hX.isFibreClass hX.isPathConnected
      (ι y)]
  have hord : ∀ v, 0 < k → ((FundamentalGroup.map ι y v ^ k ∈ Z ∧
      ∀ m, 0 < m → FundamentalGroup.map ι y v ^ m ∈ Z → k ≤ m) ↔ orderOf (f (e v)) = k) :=
    fun v hk => by
    rw [orderOf_eq_iff hk, hiff]
    refine and_congr_right fun _ => ⟨fun h1 n hn hn0 h2 => ?_, fun h1 n hn0 h2 => ?_⟩
    · exact absurd (h1 n hn0 ((hiff v n).2 h2)) (by omega)
    · exact Nat.le_of_not_lt fun hn => h1 n hn hn0 ((hiff v n).1 h2)
  constructor
  · rintro ⟨hk, a, ha⟩
    obtain ⟨v, rfl⟩ := hsurj a
    have ho := (hord v hk).1 ha
    rcases exists_dvd_cone_of_isOfFinOrder (orderOf_pos_iff.1 (ho.symm ▸ hk)) with h1 | ⟨i, hi⟩
    · rw [h1, orderOf_one] at ho
      exact .inl ho.symm
    · exact .inr ⟨i, ho ▸ hi⟩
  · intro hk'
    obtain ⟨hk, v, hv⟩ : 0 < k ∧ ∃ v, orderOf (f (e v)) = k := by
      rcases hk' with rfl | ⟨i, hi⟩
      · exact ⟨one_pos, 1, by rw [map_one, map_one, orderOf_one]⟩
      · have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by
          subst h0
          have := hα i
          simp at hi
          omega
        refine ⟨hk, e.symm (PresentedGroup.of (some (factorGen (.inl i)))) ^ (α i / k), ?_⟩
        have h0 : α i / k ≠ 0 := Nat.div_ne_zero_iff.2 ⟨hk.ne',
          Nat.le_of_dvd (by have := hα i; omega) hi⟩
        rw [map_pow, map_pow, e.apply_symm_apply, orderOf_pow_of_dvd h0
          (by rw [hford]; exact Nat.div_dvd_of_dvd hi), hford,
          Nat.div_div_self hi (by have := hα i; omega)]
    exact ⟨hk, _, (hord v hk).2 hv⟩

/-- **The split level with its orders.**  The sides of a separating torus of a drilled level give
a solid torus and a level whose group is not commutative; each has the divisors of one of two
coprime numbers as orders, and the level both. -/
theorem exists_solidSplit_orders (hd : IsCollarDrilled X h c ci N χ d τ)
    (hX : IsSeifertLevel t X h) (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (hs : IsCablingSplit B X τ T V C) (hirrV : Manifold3.IsIrreducible V)
    (hfW : frontier (V \ τ.openSet) = frontier τ.openSet ∪ T)
    (hside : ∀ S, S = C ∨ S = V \ τ.openSet →
      IsPolyhedronWith B S ∧ IsConnected S ∧ TopManifold.IsTopologicalManifold 3 S ∧
        Manifold3.IsIrreducible S ∧
        (∀ z ∈ frontier S, Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
        IsToralPiece S) :
    ∃ (hV : ∀ x : V, FundamentalGroup V x) (hC : ∀ x : C, FundamentalGroup C x) (p q : ℕ),
      IsSolidSplit B X h V C hV hC ∧ 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q ∧
      (∀ x : C, ∃ a b : FundamentalGroup C x, ¬ Commute a b) ∧
      (∀ k, k ∈ fibreOrders h ↔ k ∣ p ∨ k ∣ q) ∧
      (∀ k, k ∈ fibreOrders hV ↔ k ∣ p) ∧ ∀ k, k ∈ fibreOrders hC ↔ k ∣ q := by
  obtain ⟨hC₀, hW, hCl, hWl, hCmap, hWmap⟩ :=
    hs.exists_sideLevels hd hX hconn hT hYl hincl hfW hside
  obtain ⟨p, q, hp, hq, hpq, hY', hW', hC', hcC, hcW⟩ :=
    hs.exists_sideOrders hd hX hconn hT hYl hincl hfW hCl hWl hCmap hWmap
  have hWY : V \ τ.openSet ⊆ X \ τ.openSet := hs.sides_eq.2.1 ▸ subset_union_right
  obtain ⟨⟨eV⟩, hVord⟩ := hs.nonempty_solidTorus hd hX hirrV hWl hfW hcW (fun _ y => by
    refine Eq.trans ?_ (hincl (inclusion hWY y))
    rw [← hWmap hWY y]
    exact FundamentalGroup.map_comp_apply
      (⟨inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X))
      ⟨inclusion hWY, continuous_inclusion hWY⟩ y (hW y)) hp hW'
  obtain ⟨hV, hC, hsplit⟩ := hd.exists_solidSplit hX hconn hYl hincl hs hirrV
    (hside C (Or.inl rfl)).2.2.2.1 eV
    (fun hCY => hs.injective_map_outer hYl.isManifold hYl.isConnected.isPreconnected
      hconn.nonempty hCY) (fun y hy => hs.exists_loop hd hX hconn hT hYl hincl y hy)
  refine ⟨hV, hC, p, q, hsplit, hp, hq, hpq, hcC,
    fun k => by rw [hd.fibreOrders_drilled hX hconn hT hYl hincl]; exact hY' k,
    hVord hV hsplit.map_left, ?_⟩
  have hne := hsplit.not_isConnected_frontier hconn
  obtain ⟨x, hx⟩ := hs.isConnectedC.nonempty
  rcases hCl.eq_or_eq_inv_of_not_commute hsplit.level_right hne ⟨_, hcC ⟨x, hx⟩⟩ with he | he
  · rwa [show hC = hC₀ from funext he]
  · rwa [fibreOrders_eq_of_forall_eq_inv he]

end IsCollarDrilled

end LowDimensionalTopology.Tower

end
