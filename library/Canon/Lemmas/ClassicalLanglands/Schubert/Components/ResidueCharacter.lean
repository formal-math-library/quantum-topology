import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Components.Density
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Residue characters on the components of the intersections of two orbits

A residue character of `N(k((t)))` is a sum of non-zero multiples of the residues of the simple
coordinates. If it is constant on an irreducible component of `S_y ∩ Gr^l`, for dominant `y`, the
torus forces the simple coordinates on the component to be integral, so the component is dense in
`Gr^l` and `y = l`.

## Main results

* `HopfAlgebra.CellDatum.IsResidueCharacter`: residue characters.
* `HopfAlgebra.BorelTorus.eq_of_residueCharacter_eq`: they are not constant on components of
  `S_y ∩ Gr^l` unless `y = l`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries
open Multiplicative (ofAdd)

namespace LaurentSeries

variable {k : Type*} [Field k] [CharZero k]

/-- A series whose residue does not change when it is multiplied by the `n`-th powers of the units
of `k⟦t⟧` has no polar part. -/
theorem mem_degreeGE_zero_of_residue {r : LaurentSeries k} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ v : (PowerSeries k)ˣ,
      (ofPowerSeriesAlgHom k k ((v : PowerSeries k) ^ n) * r).coeff (-1) = r.coeff (-1)) :
    r ∈ degreeGE (k := k) 0 := by
  by_contra hr
  have hr0 : r ≠ 0 := fun h0 => hr (h0 ▸ zero_mem _)
  have hlt : r.order < 0 := by
    by_contra hge
    exact hr (degreeGE_anti (not_lt.1 hge) (mem_degreeGE_order r))
  have hne : r.coeff r.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 hr0
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - r.order by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h2 : IsUnit (PowerSeries.C (2 : k)) := (IsUnit.mk0 (2 : k) two_ne_zero).map _
    have h1 := h h2.unit
    have ho : r.order = -1 := by omega
    have hC : ofPowerSeriesAlgHom k k ((h2.unit : PowerSeries k) ^ n) =
        HahnSeries.single 0 ((2 : k) ^ n) := by
      rw [IsUnit.unit_spec, ← map_pow]
      exact HahnSeries.ofPowerSeries_C _
    rw [hC, HahnSeries.coeff_single_zero_mul, mul_left_eq_self₀] at h1
    rcases h1 with h1 | h1
    · exact hn (by
        have : (2 : ℕ) ^ n = 1 := by exact_mod_cast h1
        simpa using this)
    · exact hne (ho ▸ h1)
  · have h2 : IsUnit (1 + PowerSeries.X ^ m : PowerSeries k) :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hm0.ne'])
    obtain ⟨c, hc⟩ := Polynomial.powAddExpansion (1 : PowerSeries k) (PowerSeries.X ^ m) n
    have h1 := h h2.unit
    have hX : ofPowerSeriesAlgHom k k (PowerSeries.X ^ m) = HahnSeries.single (m : ℤ) 1 :=
      HahnSeries.ofPowerSeries_X_pow m
    rw [IsUnit.unit_spec, hc] at h1
    generalize (PowerSeries.X : PowerSeries k) ^ m = x at h1 hX
    rw [one_pow, one_pow, mul_one, map_add, map_add, map_one, map_mul,
      map_mul, map_pow, map_natCast, hX, add_mul, add_mul, one_mul, HahnSeries.coeff_add,
      HahnSeries.coeff_add, add_assoc, add_eq_left, mul_assoc, ← nsmul_eq_mul,
      HahnSeries.coeff_nsmul] at h1
    have h3 : (ofPowerSeriesAlgHom k k c * HahnSeries.single (m : ℤ) (1 : k) ^ 2 * r).coeff (-1) =
        0 := mul_mem_degreeGE (mul_mem_degreeGE (mem_degreeGE_zero_iff.2 ⟨c, rfl⟩)
          (pow_mem_degreeGE (single_mem_degreeGE (m : ℤ) (1 : k)) 2)) (mem_degreeGE_order r) _
          (by push_cast; omega)
    have h4 : (HahnSeries.single (m : ℤ) (1 : k) * r).coeff (-1) = r.coeff r.order := by
      have := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := r) (a := r.order) (b := (m : ℤ))
      rwa [one_mul, show r.order + m = -1 by omega] at this
    rw [h3, add_zero, Pi.smul_apply, h4, smul_eq_zero] at h1
    exact h1.elim hn hne

end LaurentSeries

namespace HopfAlgebra.CellDatum

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι Y : Type*}
  {X : Type u} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- A sum of non-zero multiples of the residues of the simple coordinates of `N(k((t)))`. -/
structure IsResidueCharacter (χ : LoopGroup k H k → k) : Prop where
  map_mul : ∀ u ∈ D.loopUnipotent b, ∀ v ∈ D.loopUnipotent b, χ (u * v) = χ u + χ v
  simple : ∀ j ∈ b.support, ∃ c : k, c ≠ 0 ∧
    ∀ r : LaurentSeries k, χ (D.x j r) = c * r.coeff (-1)
  rest : ∀ i, b.IsPos i → i ∉ b.support → ∀ r : LaurentSeries k, χ (D.x i r) = 0

variable {D b}

theorem IsResidueCharacter.map_one {χ : LoopGroup k H k → k} (hχ : D.IsResidueCharacter b χ) :
    χ 1 = 0 := by
  have := hχ.map_mul 1 (one_mem _) 1 (one_mem _)
  rwa [mul_one, left_eq_add] at this

/-- A torus point that is `1` on the simple roots other than `j` changes a character only through
the coordinate of `j`. -/
theorem IsResidueCharacter.tor_conj {χ : LoopGroup k H k → k} (hχ : D.IsResidueCharacter b χ)
    {j : ι} {τ : Multiplicative X →* LaurentSeries k}
    (hτ : ∀ i ∈ b.support, i ≠ j → τ (ofAdd (D.P.root i)) = 1) {w : LoopGroup k H k}
    (hw : w ∈ D.unipotentRest b j) : χ (D.tor τ * w * (D.tor τ)⁻¹) = χ w := by
  have hN : ∀ {w}, w ∈ D.unipotentRest b j → D.tor τ * w * (D.tor τ)⁻¹ ∈ D.loopUnipotent b :=
    fun hw => D.torusLoops_loopUnipotent b ⟨τ, rfl⟩ (D.unipotentRest_le b j hw)
  have hgen : ∀ i, b.IsPos i → i ≠ j → ∀ r : LaurentSeries k,
      χ (D.tor τ * D.x i r * (D.tor τ)⁻¹) = χ (D.x i r) := fun i hi hij r => by
    rw [D.tor_x]
    by_cases his : i ∈ b.support
    · rw [hτ i his hij, one_mul]
    · rw [hχ.rest i hi his, hχ.rest i hi his]
  induction hw using Subgroup.closure_induction'' with
  | mem g hg => obtain ⟨i, hi, hij, r, rfl⟩ := hg; exact hgen i hi hij r
  | inv_mem g hg => obtain ⟨i, hi, hij, r, rfl⟩ := hg; rw [D.x_inv]; exact hgen i hi hij _
  | one => simp
  | mul g g' hg hg' h h' =>
    rw [show D.tor τ * (g * g') * (D.tor τ)⁻¹ =
      D.tor τ * g * (D.tor τ)⁻¹ * (D.tor τ * g' * (D.tor τ)⁻¹) by group,
      hχ.map_mul _ (hN hg) _ (hN hg'), h, h',
      hχ.map_mul _ (D.unipotentRest_le b j hg) _ (D.unipotentRest_le b j hg')]

/-- The character `x ↦ v ^ l (x)` gives an integral point of the torus. -/
theorem tor_cocharacterPoint_mem_torusArcs (l : X →ₗ[ℤ] ℤ) (v : (PowerSeries k)ˣ) :
    D.tor (cocharacterPoint l (Units.map (ofPowerSeriesAlgHom k k : _ →* LaurentSeries k) v)) ∈
      D.torusArcs := by
  refine ⟨_, fun x => mem_degreeGE_zero_iff.2 ⟨cocharacterPoint l v x, ?_⟩, rfl⟩
  simp only [cocharacterPoint, MonoidHom.comp_apply, zpowersHom_apply, ← map_zpow,
    Units.coeHom_apply, Units.coe_map, MonoidHom.coe_coe]

variable [IsAlgClosed k] [CharZero k] [D.P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- On a component of `S_y ∩ Gr^l` on which the character is constant, the parameters along simple
roots are integral. -/
theorem IsResidueCharacter.exists_mem_simpleCoset {χ : LoopGroup k H k → k}
    (hχ : D.IsResidueCharacter b χ) {y l : Y}
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : Maximal (fun s => IsIrreducible s ∧ s ⊆
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y ∩ D.arcClasses l) Z)
    {c : k} (hc : ∀ u ∈ D.loopUnipotent b,
      loopQuotientPoint k H (CommAlgCat.of k k) (u * D.tpow (ofAdd y)) ∈ Z → χ u = c)
    {j : ι} (hj : j ∈ b.support) {z : (loopQuotient k H).obj (CommAlgCat.of k k)} (hz : z ∈ Z) :
    ∃ s ∈ degreeGE (k := k) 0, ∃ g ∈ D.simpleCoset b j y s,
      loopQuotientPoint k H (CommAlgCat.of k k) g = z := by
  obtain ⟨_, ⟨u, hu, a, ha, rfl⟩, rfl⟩ := (hZ.1.2 hz).1
  obtain ⟨w, hw, r, rfl⟩ := D.exists_mul_x_of_mem_loopUnipotent b hj hu
  refine ⟨r, ?_, _, ⟨w, hw, a, ha, rfl⟩, rfl⟩
  classical
  obtain ⟨n, l', hn, hl'⟩ := SatakeTheory.Parabolic.exists_form_of_linearIndependent
    (v := fun i : b.support => D.P.root i) b.linearIndepOn_root fun i => if i.1 = j then 1 else 0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  refine mem_degreeGE_zero_of_residue (n := m) (by omega) fun v => ?_
  set v' := Units.map (ofPowerSeriesAlgHom k k : _ →* LaurentSeries k) v with hv'
  set τ := cocharacterPoint l'.toIntLinearMap v' with hτ
  have ht : D.tor τ ∈ D.torusArcs := D.tor_cocharacterPoint_mem_torusArcs l'.toIntLinearMap v
  have hτi : ∀ i ∈ b.support, i ≠ j → τ (ofAdd (D.P.root i)) = 1 := fun i hi hij => by
    have := hl' ⟨i, hi⟩
    simp only [if_neg hij, mul_zero] at this
    simp [hτ, cocharacterPoint, this]
  have hτj : τ (ofAdd (D.P.root j)) = ofPowerSeriesAlgHom k k ((v : PowerSeries k) ^ m) := by
    have := hl' ⟨j, hj⟩
    simp only [if_true, mul_one] at this
    simp [hτ, hv', cocharacterPoint, this]
  have hw' := D.unipotentRest_le b j hw
  have hx := D.x_mem_loopUnipotent b (b.isPos_of_mem_support hj)
  have hconj : D.tor τ * (w * D.x j r) * (D.tor τ)⁻¹ =
      D.tor τ * w * (D.tor τ)⁻¹ * D.x j (τ (ofAdd (D.P.root j)) * r) := by
    rw [← D.tor_x]
    group
  have h1 := hc _ (D.torusLoops_loopUnipotent b ⟨τ, rfl⟩ (mul_mem hw' (hx r))) (by
    have h3 := D.loopSMul_torusArcs_mem b hZ ht hz
    rw [loopSMul_point_ground] at h3
    refine (congrArg (· ∈ Z) (loopQuotientPoint_ground_eq_iff.2 ?_)).mpr h3
    have h4 := D.tpow_torusArcs (-y) ht
    rw [ofAdd_neg, map_inv, inv_inv] at h4
    rw [show (D.tor τ * (w * D.x j r) * (D.tor τ)⁻¹ * D.tpow (ofAdd y))⁻¹ *
        (D.tor τ * (w * D.x j r * D.tpow (ofAdd y) * a)) =
        (D.tpow (ofAdd y))⁻¹ * D.tor τ * D.tpow (ofAdd y) * a by group, h4]
    exact mul_mem (D.torusArcs_le_range ht) ha)
  have h2 := hc (w * D.x j r) (mul_mem hw' (hx r)) (by
    refine (congrArg (· ∈ Z) (loopQuotientPoint_ground_eq_iff.2 ?_)).mpr hz
    rwa [inv_mul_cancel_left])
  rw [hconj, hχ.map_mul _ (D.torusLoops_loopUnipotent b ⟨τ, rfl⟩ hw') _ (hx _),
    hχ.tor_conj hτi hw, ← h2, hχ.map_mul _ hw' _ (hx _), add_right_inj, hτj] at h1
  obtain ⟨e, he, hje⟩ := hχ.simple j hj
  rw [hje, hje] at h1
  exact mul_left_cancel₀ he h1

end HopfAlgebra.CellDatum

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry LaurentSeries CellDatum
open Multiplicative (ofAdd)

attribute [local instance] zariskiTopologyPoints

/-- Irreducible components of a subspace are its maximal irreducible subsets. -/
theorem maximal_image_of_mem_irreducibleComponents {T : Type*} [TopologicalSpace T] {E : Set T}
    {Z : Set E} (hZ : Z ∈ irreducibleComponents E) :
    Maximal (fun s => IsIrreducible s ∧ s ⊆ E) (Subtype.val '' Z) := by
  refine ⟨⟨hZ.1.image _ continuous_subtype_val.continuousOn, Subtype.coe_image_subset _ _⟩,
    fun s hs h => ?_⟩
  have h1 : IsIrreducible (Subtype.val ⁻¹' s : Set E) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hs.1.1
      exact ⟨⟨x, hs.2 hx⟩, hx⟩
    · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
      obtain ⟨z, hz, hzU, hzV⟩ := hs.1.2 U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
      exact ⟨⟨z, hs.2 hz⟩, hz, hzU, hzV⟩
  intro x hx
  exact ⟨⟨x, hs.2 hx⟩, hZ.2 h1 (fun z hz => h ⟨z, hz, rfl⟩) hx, rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {F : RootDecomposition P.torus D.P}

/-- **A residue character is not constant on the components of `S_y ∩ Gr^l`** for dominant
`y ≠ l`. -/
theorem eq_of_residueCharacter_eq (hG : IsReductive k H)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hrad : P.radical = F.radicalIdeal b)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {χ : LoopGroup k H k → k}
    (hχ : D.IsResidueCharacter b χ) {y l : X →+ ℤ} (hy : P.IsDominant y) (hl : P.IsDominant l)
    {Z : Set ↥(P.semiInfiniteOrbit y ∩ P.arcOrbit l)} (hZ : Z ∈ irreducibleComponents _) {c : k}
    (hc : ∀ u ∈ D.loopUnipotent b, loopQuotientPoint k H (CommAlgCat.of k k)
      (u * P.loopPoint y) ∈ Subtype.val '' Z → χ u = c) : y = l := by
  have := hG.1
  have hZ' := maximal_image_of_mem_irreducibleComponents hZ
  have harc : P.arcOrbit l = D.arcClasses l := by
    ext z
    rw [arcOrbit, loopPoint_eq_tpow hev htor]
    exact ⟨fun ⟨g, hg⟩ => ⟨_, ⟨g, rfl⟩, hg⟩, fun ⟨_, ⟨g, rfl⟩, hg⟩ => ⟨g, hg⟩⟩
  have hsemi := semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad y
  have hlc := P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG y
  rw [loopPoint_eq_tpow hev htor] at hc
  have hmem : P.grassmannianPoint l ∈ closure (Subtype.val '' Z) := by
    refine D.arcClasses_subset_closure b ((isDominant_iff hev hpos).1 hy) (hsemi ▸ hlc)
      (l := l) ?_ (fun j hj z hz => hχ.exists_mem_simpleCoset (l := l) ?_ hc hj hz) ?_
    · rwa [← hsemi, ← harc]
    · rwa [← hsemi, ← harc]
    · rw [← harc]
      exact ⟨1, by simp [grassmannianPoint]⟩
  have hle : P.DominanceLE l y := by
    have h1 := closure_mono (hZ'.1.2.trans Set.inter_subset_left) hmem
    rw [P.closure_semiInfiniteOrbit_eq hG] at h1
    obtain ⟨m, hm, hlm⟩ := Set.mem_iUnion₂.1 h1
    obtain ⟨N, hN⟩ := P.exists_radicalLoops
    obtain rfl := P.eq_of_mem_semiInfiniteOrbit hG (l := l)
      ⟨1, (hN 1).1 (one_mem N), by simp [grassmannianPoint]⟩ hlm
    exact hm
  have hge : P.DominanceLE y l := by
    obtain ⟨z, hz⟩ := hZ'.1.1.1
    have h1 := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG y hl).1.1
      ⟨z, (hZ'.1.2 hz).1, subset_closure (hZ'.1.2 hz).2⟩
    rw [P.closure_arcOrbit_eq hG hl] at h1
    obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.1 h1
    obtain rfl := (P.existsUnique_mem_arcOrbit hG (P.grassmannianPoint y)).unique
      ⟨hy, 1, by simp [grassmannianPoint]⟩ ⟨hm.1, hym⟩
    exact hm.2
  exact (P.dominanceOrder hG).le_antisymm _ _ hge hle

end HopfAlgebra.BorelTorus
