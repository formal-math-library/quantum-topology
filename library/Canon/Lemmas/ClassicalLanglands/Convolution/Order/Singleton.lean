/-
Finite torus-stable sets in a semi-infinite orbit.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Cosets
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.PolarForm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The lowest semi-infinite orbit meets an orbit once

The constant points of the torus fix `t^η` and act on the cosets in `N(k((t))) t^η`.  Over an
algebraically closed field they form a divisible group, so they fix every finite stable set
pointwise, and `t^η` is their only fixed point.  In particular a finite intersection
`Gr^l ∩ S_η` has at most one point.

## Main results

* `HopfAlgebra.CellDatum.mem_range_of_forall_tor_conj`: only arcs of `N` are fixed by the torus.
* `HopfAlgebra.CellDatum.subsingleton_of_finite`: finite stable sets in `N t^η` are singletons.
* `HopfAlgebra.BorelTorus.subsingleton_arcOrbit_inter`: the consequence for `Gr^l ∩ S_η`.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry LaurentSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The constant points of the torus form a subgroup of the loop group, by a homomorphism. -/
def constTor : (Multiplicative X →* kˣ) →* LoopGroup k H k where
  toFun t := D.tor (((algebraMap k (LaurentSeries k) : k →+* LaurentSeries k) : k →* _).comp
    ((Units.coeHom k).comp t))
  map_one' := by
    rw [tor]
    convert torusPoint_one D.torus (R := LaurentSeries k)
    ext x; simp
  map_mul' t s := by
    rw [tor, tor, tor, ← torusPoint_mul]
    congr 1
    ext x; simp

/-- The constant points of the torus are arcs. -/
theorem constTor_mem_range (t : Multiplicative X →* kˣ) :
    D.constTor t ∈ (ArcGroup.toLoopGroup k H k).range :=
  D.torusArcs_le_range ⟨_, fun _ => algebraMap_mem_degreeGE _, rfl⟩

/-- A constant point of the torus scales a root point by the value of the root. -/
theorem constTor_x (t : Multiplicative X →* kˣ) (i : ι) (r : LaurentSeries k) :
    D.constTor t * D.x i r * (D.constTor t)⁻¹ =
      D.x i (algebraMap k (LaurentSeries k) (t (ofAdd (D.P.root i))) * r) :=
  D.tor_x _ i r

variable [Infinite k] [Finite ι] [D.P.IsReduced]

/-- An element of `N(k((t)))` that every constant point of the torus moves within its coset
modulo arcs is an arc. -/
theorem mem_range_of_forall_tor_conj {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)
    (h : ∀ t, (D.constTor t * u * (D.constTor t)⁻¹)⁻¹ * u ∈ (ArcGroup.toLoopGroup k H k).range) :
    u ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  have := Fintype.ofFinite ι
  set L := (Finset.univ.filter fun i => b.IsPos i).toList with hLdef
  have hL : ∀ i, i ∈ L ↔ b.IsPos i := by simp [hLdef]
  have hnd : L.Nodup := Finset.nodup_toList _
  obtain ⟨y, hy, huy⟩ := D.exists_mem_unipotentGE b hu
  obtain ⟨a, ha, z, hz, rfl⟩ := D.exists_polarForm b hnd hL (ν := y) (μ := 0)
    (fun i hi => by simpa using hy i hi) huy
  have hzK : z ∈ (ArcGroup.toLoopGroup k H k).range := by
    simpa [ofAdd_zero] using D.tpow_unipotentGE b 0 hz
  have hpol : ∀ i ∈ L, ∀ m : ℤ, 0 ≤ m → (a i).coeff m = 0 := fun i hi m hm => by
    by_contra hne
    exact (hm.trans_lt (by simpa using (ha i hi m hne).2)).false
  set A := (L.map fun i => D.x i (a i)).prod with hA
  have hfix : ∀ (t : Multiplicative X →* kˣ), ∀ i ∈ L,
      algebraMap k (LaurentSeries k) (t (ofAdd (D.P.root i))) * a i = a i := by
    intro t
    refine D.polar_injective b hnd (fun i hi => (hL i).1 hi) (fun i hi m hm => ?_) hpol ?_
    · rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hpol i hi m hm, mul_zero]
    · have hc : (L.map fun i => D.x i
          (algebraMap k (LaurentSeries k) (t (ofAdd (D.P.root i))) * a i)).prod =
            D.constTor t * A * (D.constTor t)⁻¹ := by
        rw [hA, ← MulAut.conj_apply, map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun i _ => (D.constTor_x t i (a i)).symm)
      rw [hc]
      have h1 := mul_mem (mul_mem (mul_mem (mul_mem (D.constTor_mem_range t) hzK)
        (inv_mem (D.constTor_mem_range t))) (h t)) (inv_mem hzK)
      convert h1 using 1
      rw [← hA]
      group
  have ha0 : ∀ i ∈ L, a i = 0 := fun i hi => by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have h2 := hfix ((zpowersHom kˣ (Units.mk0 c hc.1)).comp
      (D.P.coroot' i).toAddMonoidHom.toMultiplicative) i hi
    simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      LinearMap.toAddMonoidHom_coe, zpowersHom_apply,
      RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same] at h2
    by_contra hne
    have h3 := (mul_eq_right₀ hne).1 h2
    rw [← map_one (algebraMap k (LaurentSeries k))] at h3
    have h4 : c ^ 2 = 1 := by
      simpa [sq, zpow_two] using (algebraMap k (LaurentSeries k)).injective h3
    rcases sq_eq_one_iff.1 h4 with h5 | h5
    · exact hc.2.1 h5
    · exact hc.2.2 h5
  rw [hA, List.prod_eq_one fun w hw => ?_, one_mul]
  · exact hzK
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    rw [ha0 i hi, x_zero]

omit [Infinite k] [Finite ι] [D.P.IsReduced] in
/-- Over an algebraically closed field the characters of a free group into `kˣ` form a divisible
group. -/
theorem exists_pow_eq [IsAlgClosed k] [Module.Free ℤ X] {m : ℕ} (hm : 0 < m)
    (t : Multiplicative X →* kˣ) : ∃ s : Multiplicative X →* kˣ, s ^ m = t := by
  let B := Module.Free.chooseBasis ℤ X
  have hroot : ∀ v : kˣ, ∃ w : kˣ, w ^ m = v := fun v => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (v : k) hm
    refine ⟨Units.mk0 w fun h => ?_, Units.ext hw⟩
    rw [h, zero_pow hm.ne'] at hw
    exact v.ne_zero hw.symm
  choose w hw using fun j => hroot (t (ofAdd (B j)))
  let f : X →ₗ[ℤ] Additive kˣ := B.constr ℕ fun j => Additive.ofMul (w j)
  refine ⟨AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom, ?_⟩
  have he : (m • f : X →ₗ[ℤ] Additive kˣ) = (MonoidHom.toAdditiveRight t).toIntLinearMap := by
    refine B.ext fun j => ?_
    simp only [LinearMap.smul_apply, f, Module.Basis.constr_basis, ← ofMul_pow, hw]
    rfl
  exact MonoidHom.ext fun x =>
    congrArg Additive.toMul (LinearMap.congr_fun he x.toAdd)

/-- A finite set of cosets in `N(k((t))) t^η` that the constant points of the torus preserve has
at most one element. -/
theorem subsingleton_of_finite [IsAlgClosed k] [Module.Free ℤ X] {η : Y}
    {S : Set (LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range)} (hS : S.Finite)
    (hN : ∀ c ∈ S, ∃ n ∈ D.loopUnipotent b,
      c = (↑(n * D.tpow (ofAdd η)) : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range))
    (hT : ∀ t, ∀ c ∈ S, D.constTor t • c ∈ S) : S.Subsingleton := by
  suffices h : ∀ c ∈ S,
      c = (↑(D.tpow (ofAdd η)) : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) from
    fun c hc c' hc' => (h c hc).trans (h c' hc').symm
  intro c hc
  let : MulAction (Multiplicative X →* kˣ)
      (LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) :=
    MulAction.compHom _ D.constTor
  -- the stabiliser has finite index, and every element is a power with that exponent
  have hsub : MulAction.orbit (Multiplicative X →* kˣ) c ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact hT t c hc
  have hidx : (MulAction.stabilizer (Multiplicative X →* kˣ) c).index ≠ 0 := by
    rw [MulAction.index_stabilizer]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self c) (hS.subset hsub)
  have : (MulAction.stabilizer (Multiplicative X →* kˣ) c).Normal :=
    ⟨fun a ha s => by
      rwa [show s * a * s⁻¹ = a from MonoidHom.ext fun x => by simp]⟩
  have hfix : ∀ t, D.constTor t • c = c := fun t => by
    obtain ⟨s, rfl⟩ := exists_pow_eq (Nat.pos_of_ne_zero hidx) t
    exact MulAction.mem_stabilizer_iff.1
      (Subgroup.pow_index_mem (MulAction.stabilizer (Multiplicative X →* kˣ) c) s)
  obtain ⟨n, hn, rfl⟩ := hN c hc
  set T := D.tpow (ofAdd η) with hT'
  have huN : T⁻¹ * n * T ∈ D.loopUnipotent b := by
    simpa using D.tpow_loopUnipotent b (ofAdd η)⁻¹ hn
  have hu : T⁻¹ * n * T ∈ (ArcGroup.toLoopGroup k H k).range := by
    refine D.mem_range_of_forall_tor_conj b huN fun t => ?_
    have h1 : (D.constTor t * (n * T))⁻¹ * (n * T) ∈ (ArcGroup.toLoopGroup k H k).range :=
      QuotientGroup.eq.1 (hfix t)
    have h2 : D.constTor t * T = T * D.constTor t := D.tor_comm _ _
    have h3 := mul_mem (D.constTor_mem_range t) h1
    convert h3 using 1
    have h4 : (D.constTor t)⁻¹ * T⁻¹ = T⁻¹ * (D.constTor t)⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, h2]
    calc (D.constTor t * (T⁻¹ * n * T) * (D.constTor t)⁻¹)⁻¹ * (T⁻¹ * n * T)
        = D.constTor t * (T⁻¹ * n⁻¹ * T * ((D.constTor t)⁻¹ * T⁻¹) * n * T) := by group
      _ = D.constTor t * (T⁻¹ * n⁻¹ * T * (T⁻¹ * (D.constTor t)⁻¹) * n * T) := by rw [h4]
      _ = _ := by group
  refine (QuotientGroup.eq.2 ?_).symm
  simpa [mul_assoc] using hu

end HopfAlgebra.CellDatum

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {ι : Type*} [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (b : D.P.Base)

/-- If the loops in `N` are those of the positive root subgroups, a finite intersection
`Gr^l ∩ S_η` has at most one point. -/
theorem subsingleton_arcOrbit_inter (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hD : D.torus = P.torus)
    (hN : ∀ n, n ∈ D.loopUnipotent b ↔ ∀ a ∈ P.radical, n.val.ofConv a = 0) {l η : X →+ ℤ}
    (hfin : (P.arcOrbit l ∩ P.semiInfiniteOrbit η).Finite) :
    (P.arcOrbit l ∩ P.semiInfiniteOrbit η).Subsingleton := by
  have hy : D.tpow (ofAdd η) = P.loopPoint η := (loopPoint_eq_tpow hev hD η).symm
  set S : Set (LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) :=
    QuotientGroup.mk '' (loopQuotientPoint k H (CommAlgCat.of k k) ⁻¹'
      (P.arcOrbit l ∩ P.semiInfiniteOrbit η)) with hSdef
  suffices hS : S.Subsingleton by
    intro p hp q hq
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective p
    obtain ⟨g', rfl⟩ := loopQuotientPoint_ground_surjective q
    exact loopQuotientPoint_ground_eq_iff.2
      (QuotientGroup.eq.1 (hS ⟨g, hp, rfl⟩ ⟨g', hq, rfl⟩))
  refine D.subsingleton_of_finite b (η := η) ?_ ?_ ?_
  · choose s hs using fun p : (loopQuotient k H).obj (CommAlgCat.of k k) =>
      loopQuotientPoint_ground_surjective p
    refine (hfin.image fun p => (QuotientGroup.mk (s p) :
      LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, hg, QuotientGroup.eq.2 (loopQuotientPoint_ground_eq_iff.1 (hs _))⟩
  · rintro _ ⟨g, ⟨-, n, hn, hng⟩, rfl⟩
    refine ⟨n, (hN n).2 hn, ?_⟩
    rw [hy]
    exact (QuotientGroup.eq.2 (loopQuotientPoint_ground_eq_iff.1 hng)).symm
  · rintro t _ ⟨g, ⟨⟨a, ha⟩, n, hn, hng⟩, rfl⟩
    obtain ⟨e, he⟩ := D.constTor_mem_range t
    refine ⟨D.constTor t * g, ⟨⟨e * a, ?_⟩, D.constTor t * n * (D.constTor t)⁻¹, ?_, ?_⟩, rfl⟩
    · refine loopQuotientPoint_ground_eq_iff.2 ?_
      have h1 := loopQuotientPoint_ground_eq_iff.1 ha
      convert h1 using 1
      rw [map_mul, he]
      group
    · exact (hN _).1 (D.torusLoops_loopUnipotent b ⟨_, rfl⟩ ((hN n).2 hn))
    · refine loopQuotientPoint_ground_eq_iff.2 ?_
      have h1 := mul_mem (D.constTor_mem_range t) (loopQuotientPoint_ground_eq_iff.1 hng)
      have h2 : D.constTor t * D.tpow (ofAdd η) = D.tpow (ofAdd η) * D.constTor t :=
        D.tor_comm _ _
      rw [hy] at h2
      convert h1 using 1
      have h4 : (P.loopPoint η)⁻¹ * D.constTor t = D.constTor t * (P.loopPoint η)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, h2, inv_mul_cancel_left]
      simp only [mul_inv_rev, inv_inv]
      calc (P.loopPoint η)⁻¹ * (D.constTor t * (n⁻¹ * (D.constTor t)⁻¹)) * (D.constTor t * g)
          = (P.loopPoint η)⁻¹ * D.constTor t * (n⁻¹ * g) := by group
        _ = D.constTor t * (P.loopPoint η)⁻¹ * (n⁻¹ * g) := by rw [h4]
        _ = _ := by group

end HopfAlgebra.BorelTorus
