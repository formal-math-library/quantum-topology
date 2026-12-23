/-
The orders of the outer piece of a split.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandDepth
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitCharts
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPeriods

/-!
# The orders of the outer piece of a split

In a split with a solid torus of winding `q` let the outer piece have an exceptional order `p`,
and let a map of the whole wind `p q` times along the fibre.  Then the outer piece has a group
that is not commutative, and its orders are the divisors of `p`: the cone orders
divide the winding of every map along the fibre, and the outside of the solid torus has a map that
winds prime to `q`.

## Main results

* `LowDimensionalTopology.Tower.exponent_eq_one_of_torus`: a simple loop of a torus is no proper power.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_outer_winding`: a winding prime to that of the inside.
* `LowDimensionalTopology.Tower.IsSolidSplit.outer_orders`: **the orders of the outer piece**.

This file contains auxiliary lemmas only.
-/

open Set Complex Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.SeifertClass
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A simple loop of a torus is no proper power, so nothing has a proper exponent into its
powers. -/
theorem exponent_eq_one_of_torus {z w : Circle} (l : Path (z, w) (z, w))
    (hs : InjOn l {s | (s : ℝ) < 1}) (hne : fromPath (qmk l) ≠ 1)
    {u : FundamentalGroup (Circle × Circle) (z, w)} {k : ℕ} (hk : 0 < k)
    (hu : u ^ k ∈ Subgroup.zpowers (fromPath (qmk l)))
    (hmin : ∀ m, 0 < m → u ^ m ∈ Subgroup.zpowers (fromPath (qmk l)) → k ≤ m) : k = 1 := by
  set L := fromPath (qmk l) with hL
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hu
  set E := FundamentalGroup.torusEquiv z w
  have hcomm : Commute u L := E.injective (by rw [map_mul, map_mul, mul_comm])
  have hcop : IsCoprime (k : ℤ) j := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g := Int.gcd (k : ℤ) j
    obtain ⟨k', hk'⟩ : g ∣ k := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left (k : ℤ) j)
    obtain ⟨j', hj'⟩ : (g : ℤ) ∣ j := Int.gcd_dvd_right (k : ℤ) j
    have hk0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by omega)
    have hroot : u ^ k' ∈ Subgroup.zpowers L := by
      refine Subgroup.mem_zpowers_iff.2 ⟨j', E.injective ?_⟩
      have h1 := congrArg E hj
      rw [map_zpow, map_pow] at h1 ⊢
      refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_) <;>
        [have h2 := congrArg (fun v => (v.1).toAdd) h1;
          have h2 := congrArg (fun v => (v.2).toAdd) h1] <;>
        simp [hk', hj'] at h2 ⊢ <;>
        exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hk0.ne') (by linear_combination h2)
    have hle := hmin k' (Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk'; omega) hroot
    nlinarith
  obtain ⟨a, b, hab⟩ := hcop
  have hpow : L = (L ^ a * u ^ b) ^ (k : ℤ) := by
    rw [(hcomm.symm.zpow_zpow _ _).mul_zpow, ← zpow_mul L, ← zpow_mul u, mul_comm b (k : ℤ),
      zpow_mul u, zpow_natCast u k, ← hj, ← zpow_mul, ← zpow_add,
      show a * (k : ℤ) + j * b = 1 by linarith, zpow_one]
  rcases eq_one_or_neg_one_of_torus_loop l hs hne hpow with h | h <;> omega

/-- A natural class winds alike at all points. -/
theorem circleHom_fibre_eq {P : Set E3} {h : ∀ x : P, FundamentalGroup P x}
    (hh : IsFibreClass P h) (hP : IsPathConnected P) (F : C(P, Circle)) (x y : P) :
    circleHom F x (h x) = circleHom F y (h y) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hP
  rw [← hh.natural x y (PathConnectedSpace.somePath x y), circleHom_mulEquivOfPath]

/-- A cone order divides the value on the fibre of a homomorphism to the integers. -/
theorem cone_dvd_fibre_value {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    (F : BorderedGroup true 0 n α β →* Multiplicative ℤ) (i : Fin r) :
    (α i : ℤ) ∣ (F fibre).toAdd := by
  obtain ⟨C, hC, -⟩ := exists_hom_values_iff.1
    ⟨F, (ofAdd_toAdd _).symm, fun j => (ofAdd_toAdd (F (periph j))).symm⟩
  exact (hco i).dvd_of_dvd_mul_left ⟨-C i, by linear_combination hC i⟩

/-- **A level with a proper exceptional order is not commutative.** -/
theorem IsSeifertLevel.exists_not_commute_of_mem_fibreOrders {t k : ℕ} {P : Set E3}
    {h : ∀ x : P, FundamentalGroup P x} (hP : IsSeifertLevel t P h)
    (hne : ¬ IsConnected (frontier P)) (hk : 2 ≤ k) (hmem : k ∈ fibreOrders h) (x₀ : P) :
    ∃ a b : FundamentalGroup P x₀, ¬ Commute a b := by
  by_contra hall
  push Not at hall
  obtain ⟨r, n, α, β, φ, e, hn, hα, -, hφ, -, hfr, hcomp, -, hper, -⟩ :=
    exists_levelTori hP hne x₀
  obtain ⟨rfl, rfl⟩ := eq_annulus_of_commute_of_two_le hn hα fun a b => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact (hall a b).map e
  obtain ⟨p, hp⟩ := hper 0
  have hsurj := surjective_map_of_annulus e p hp
  have hinj := hP.injective_map_torus (isToralPiece_of_not_isConnected_frontier
    hP.polyhedron.isCompact hP.isConnected hP.isIrreducible hP.isManifold hP.tori hne)
    (hφ 0).isEmbedding (hcomp 0 (1, 1)).symm
  obtain ⟨l, hl, hsimple, hlh⟩ := hP.isFibreClass.exists_loop (φ 0 (1, 1))
    (hfr 0 (mem_image_of_mem _ (mem_range_self _)))
  have hlr : ∀ s, l s ∈ range (φ 0) := fun s => by
    obtain ⟨q, hq, he⟩ : ((l s : P) : E3) ∈ Subtype.val '' range (φ 0) := by
      rw [← hcomp 0 (1, 1)]
      exact (isPreconnected_range (continuous_subtype_val.comp l.continuous))
        |>.subset_connectedComponentIn ⟨0, congrArg Subtype.val l.source⟩
          (range_subset_iff.2 hl) ⟨s, rfl⟩
    exact Subtype.ext he ▸ hq
  choose c hc using hlr
  let l' : Path ((1, 1) : Circle × Circle) (1, 1) :=
    ⟨⟨c, (hφ 0).isEmbedding.continuous_iff.2 (l.continuous.congr fun u => (hc u).symm)⟩,
      (hφ 0).injective ((hc 0).trans l.source), (hφ 0).injective ((hc 1).trans l.target)⟩
  have hs' : InjOn l' {s | (s : ℝ) < 1} := fun u hu v hv huv =>
    hsimple hu hv (by rw [← hc u, ← hc v]; exact congrArg (φ 0) huv)
  have hmap : FundamentalGroup.map (φ 0) (1, 1) (fromPath (qmk l')) = h (φ 0 (1, 1)) := by
    rw [← hlh]
    exact congrArg fromPath (congrArg qmk (Path.ext (funext fun u => hc u)))
  obtain ⟨hk0, a, ha, hmin⟩ :=
    (mem_fibreOrders_iff_at hP.isFibreClass hP.isPathConnected (φ 0 (1, 1))).1 hmem
  obtain ⟨u, rfl⟩ := hsurj a
  have hiff := pow_mem_zpowers_map_iff _ hinj hmap u
  have := exponent_eq_one_of_torus l' hs' (fun h1 => hP.isFibreClass.infinite (φ 0 (1, 1)) (by
      rw [← hmap, h1, map_one]
      exact IsOfFinOrder.one))
    hk0 ((hiff k).1 ha) fun m hm hmem' => hmin m hm ((hiff m).2 hmem')
  omega

namespace IsSolidSplit

variable {B t : ℕ} {X V C : Set E3} {h : ∀ x : X, FundamentalGroup X x}
  {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}

/-- **A winding of the outer piece along the fibre** prime to that of the solid torus. -/
theorem exists_outer_winding (hs : IsSolidSplit B X h V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X))
    (hcomm : ∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b)
    {q : ℕ} (hordV : ∀ k, k ∈ fibreOrders hV ↔ k ∣ q) :
    ∃ (ψ : C(C, Circle)) (x : C), IsCoprime (q : ℤ) (toAdd (circleHom ψ x (hC x))) := by
  classical
  obtain ⟨eV⟩ := hs.solidTorus
  obtain ⟨χ, d, cV, dV, -, hcV, -, -, hfibV, hfibC⟩ := hs.exists_charts hX hconn hcomm
  have hVc := hs.level_left.polyhedron.isCompact
  let bV : C(ℂ, frontier V) := ⟨fun z => ⟨cV z, hcV.apply_mem z⟩, hcV.continuous.subtype_mk _⟩
  have hlat : IsLatticeCover bV := hcV.isLatticeCover fun _ => rfl
  obtain ⟨-, v, -, -, hSV⟩ := hs.level_left.exists_sidePeriods_of_solidTorus eV hcV
    (b := bV) (fun _ => rfl) hfibV hordV
  obtain ⟨z, hz⟩ := interior_nonempty_of_isTopologicalManifold hs.level_left.isManifold
    hs.level_left.isConnected.nonempty
  obtain ⟨u, w, hdet, hu, hw⟩ := hlat.exists_slopes (A := V) (B := closure Vᶜ) hVc isClosed_closure
    (eq_univ_of_forall fun x => (em (x ∈ V)).imp_right fun h => subset_closure h)
    (by rw [frontier_eq_closure_inter_closure, hVc.isClosed.closure_eq])
    ⟨z, interior_subset hz, fun h => h.2 hz⟩
  obtain ⟨i, hi⟩ : u ∈ range fun j : ℤ => j • ((q : ℤ), v) :=
    hSV ▸ hu.symm ▸ ⟨1, one_smul _ _⟩
  have hcop : IsCoprime (q : ℤ) w.1 := by
    rw [← hi] at hdet
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet
    rcases (abs_eq (zero_le_one' ℤ)).1 hdet with h1 | h1
    exacts [⟨i * w.2, -(i * v), by linear_combination h1⟩,
      ⟨-(i * w.2), i * v, by linear_combination -h1⟩]
  obtain ⟨f, g, hf, hgf, hper⟩ : w ∈ sidePeriods bV (closure Vᶜ) := hw.symm ▸ ⟨1, one_smul _ _⟩
  have hCout : C ⊆ closure Vᶜ := fun x hx => by
    by_cases hxV : x ∈ V
    · rw [closure_compl]
      exact (hs.inter_eq.subset ⟨hxV, hx⟩).2
    · exact subset_closure hxV
  let ψ : C(C, Circle) := ⟨C.domRestrict f, (hf.mono hCout).domRestrict⟩
  have hmem : cV 0 ∈ C := hs.level_right.polyhedron.isClosed.frontier_subset
    (hs.frontier_right.ge (Or.inr (hcV.apply_mem 0)))
  obtain ⟨l, hl, hlh⟩ := hfibC ⟨cV 0, hmem⟩ rfl
  refine ⟨ψ, ⟨cV 0, hmem⟩, ?_⟩
  obtain ⟨G, hG, hGper⟩ := hlat.exists_lift_periods g
  rw [hper] at hGper
  let cC : ℂ → C := fun z => ⟨cV z, hs.level_right.polyhedron.isClosed.frontier_subset
    (hs.frontier_right.ge (Or.inr (hcV.apply_mem z)))⟩
  have hG' : ∀ z, Circle.exp (2 * Real.pi * G z) = ψ (cC z) := fun z => by
    rw [hG, hgf]
    rfl
  rw [← hlh, circleHom_line ψ hG' hGper 1 0 l fun s => Subtype.ext (by simp [cC, hl])]
  simpa using hcop

/-- **The orders of the outer piece.**  If it has the order `p`, the solid torus winds `q` times,
and a map of the whole winds `p q` times along the fibre, its group is not
commutative and its orders are the divisors of `p`. -/
theorem outer_orders (hs : IsSolidSplit B X h V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) {p q : ℕ} (hp : 2 ≤ p)
    (hordV : ∀ k, k ∈ fibreOrders hV ↔ k ∣ q) (hmem : p ∈ fibreOrders hC)
    {f : C(X, Circle)} {x : X} (hf : toAdd (circleHom f x (h x)) = (p : ℤ) * q) :
    (∀ y : C, ∃ a b : FundamentalGroup C y, ¬ Commute a b) ∧
      ∀ k, k ∈ fibreOrders hC ↔ k ∣ p := by
  have hl := hs.level_right
  have hne := hs.not_isConnected_frontier hconn
  have hnc := fun y => hl.exists_not_commute_of_mem_fibreOrders hne hp hmem y
  refine ⟨hnc, ?_⟩
  obtain ⟨ψ, y₀, hψ⟩ := hs.exists_outer_winding hX hconn
    (⟨_, hnc ⟨_, hl.isConnected.nonempty.some_mem⟩⟩) hordV
  obtain ⟨r, m, α, β, -, e, -, hα, hco, hcop, -, -, -, -, -, he, -⟩ :=
    hl.exists_borderedGroup_sideFibre hne ⟨_, hnc y₀⟩ y₀
  have hiff := fun k => mem_fibreOrders_iff hl.isFibreClass hl.isPathConnected e he
    (fun i => by have := hα i; omega) (k := k)
  -- every map winds a multiple of each cone order
  have hdvd : ∀ (F : C(C, Circle)) i, (α i : ℤ) ∣ toAdd (circleHom F y₀ (hC y₀)) := fun F i => by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (he ▸ Subgroup.mem_zpowers (e (hC y₀)))
    obtain ⟨k, hk⟩ := cone_dvd_fibre_value hco
      ((circleHom F y₀).comp e.symm.toMonoidHom) i
    refine ⟨j * k, ?_⟩
    rw [← e.symm_apply_apply (hC y₀), ← hj, map_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
    have hk' : toAdd (circleHom F y₀ (e.symm fibre)) = (α i : ℤ) * k := hk
    rw [hk']
    ring
  have hin : ∀ i, α i ∣ p := fun i => by
    have h1 := hdvd ψ i
    let j : C(C, X) := ⟨inclusion hs.subset_right, continuous_inclusion _⟩
    have h2 := hdvd (f.comp j) i
    have hval : toAdd (circleHom (f.comp j) y₀ (hC y₀)) = (p : ℤ) * q := by
      rw [circleHom_comp, hs.map_right hs.subset_right y₀]
      exact (congrArg toAdd (circleHom_fibre_eq hX.isFibreClass hX.isPathConnected f _ x)).trans hf
    rw [hval] at h2
    exact_mod_cast (hψ.symm.of_isCoprime_of_dvd_left h1).dvd_of_dvd_mul_right h2
  obtain ⟨i₀, hi₀⟩ := ((hiff p).1 hmem).resolve_left (by omega)
  have hp₀ : α i₀ = p := Nat.dvd_antisymm (hin i₀) hi₀
  have huniq : ∀ i, i = i₀ := fun i => by_contra fun hii => by
    have := (hcop hii).eq_one_of_dvd (hp₀.symm ▸ hin i)
    have := hα i
    omega
  intro k
  rw [hiff]
  exact ⟨fun hk => hk.elim (fun h1 => h1 ▸ one_dvd _) fun ⟨i, hi⟩ => hp₀ ▸ huniq i ▸ hi,
    fun hk => Or.inr ⟨i₀, hp₀ ▸ hk⟩⟩

end IsSolidSplit

end LowDimensionalTopology.Tower

end
