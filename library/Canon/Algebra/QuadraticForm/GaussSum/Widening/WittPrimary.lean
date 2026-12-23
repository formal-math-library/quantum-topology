import Canon.Algebra.QuadraticForm.GaussSum.Widening.CheckStableEquivWittEquiv
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.PGroup

/-!
# The Witt group of metric groups is the direct sum of its primary parts

For a field `k`, the Witt group `WittGroup kˣ` of metric groups with values in `kˣ` has, for each
prime `p`, the subgroup `WittGroup.primary p` of the classes of metric `p`-groups.

* `GaussSumWitt.iSup_primary`: these subgroups generate the Witt group;
* `GaussSumWitt.iSupIndep_primary`: they are independent;
* `GaussSumWitt.isInternal_primary`: the Witt group is their internal direct sum;
* `GaussSumWitt.primary_inf_primary`: two of them, at distinct primes, meet in zero;
* `GaussSumWitt.mk_eq_zero_of_coprime`: a class represented by two metric groups of coprime
  orders is zero.

A metric group killed by `a * b`, with `a` and `b` coprime, is the orthogonal sum of its subgroups
killed by `a` and by `b` (`GaussSumWitt.nonempty_isometryEquiv_torsionPart_prod`), since the
polar form vanishes on elements of coprime orders; this gives generation.  Independence comes
from cancellation of hyperbolic summands: a Lagrangian subgroup of an orthogonal sum of two
metric groups of coprime orders is the product of its intersections with the summands.
-/

universe u v

namespace GaussSumWitt

open QuadraticMap

section Splitting

variable {M : Type v} [CommGroup M]

/-- The polar form of a quadratic map with values in a commutative group vanishes on a pair of
elements killed by coprime numbers. -/
theorem polar_eq_zero_of_coprime {G : Type u} [AddCommGroup G]
    (Q : QuadraticMap ℤ G (Additive M)) {a b : ℕ} (hab : a.Coprime b) {x y : G}
    (hx : (a : ℤ) • x = 0) (hy : (b : ℤ) • y = 0) : polar Q x y = 0 := by
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have h1 : (a : ℤ) • polar Q x y = 0 := by rw [← polar_smul_left, hx, polar_zero_left]
  have h2 : (b : ℤ) • polar Q x y = 0 := by rw [← polar_smul_right, hy, polar_zero_right]
  calc polar Q x y = (s * a + t * b) • polar Q x y := by rw [hst, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]

/-- In an abelian group killed by the product of two coprime numbers, the subgroups killed by
each of the numbers are complementary. -/
theorem isCompl_torsionBy {G : Type u} [AddCommGroup G] {a b : ℕ} (hab : a.Coprime b)
    (h : ∀ x : G, ((a * b : ℕ) : ℤ) • x = 0) :
    IsCompl (Submodule.torsionBy ℤ G (a : ℤ)) (Submodule.torsionBy ℤ G (b : ℤ)) := by
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hab
  refine ⟨Submodule.disjoint_def.mpr fun x hx hy => ?_, codisjoint_iff.mpr
    (eq_top_iff.mpr fun x _ => ?_)⟩
  · rw [Submodule.mem_torsionBy_iff] at hx hy
    calc x = (s * a + t * b) • x := by rw [hst, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, hx, hy, smul_zero, smul_zero, add_zero]
  · have hx : x = (t * b) • x + (s * a) • x := by
      rw [← add_smul, add_comm, hst, one_smul]
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [Submodule.mem_torsionBy_iff, smul_smul]
      have : (a : ℤ) * (t * b) = t * ((a * b : ℕ) : ℤ) := by push_cast; ring
      rw [this, mul_smul, h, smul_zero]
    · rw [Submodule.mem_torsionBy_iff, smul_smul]
      have : (b : ℤ) * (s * a) = s * ((a * b : ℕ) : ℤ) := by push_cast; ring
      rw [this, mul_smul, h, smul_zero]

/-- The polar form of the restriction of a quadratic map to a subgroup. -/
theorem polar_comp_subtype {G : Type u} [AddCommGroup G] (Q : QuadraticMap ℤ G (Additive M))
    (A : Submodule ℤ G) (x y : A) : polar (Q.comp A.subtype) x y = polar Q (x : G) (y : G) := by
  simp only [polar, comp_apply, map_add, Submodule.subtype_apply]

/-- An orthogonal direct summand of a metric group is a metric group: if `A` and `B` are
complementary subgroups with `b (x, y) = 1` for `x ∈ A`, `y ∈ B`, the polar form of the
restriction to `A` is again a bijection onto the homomorphisms. -/
theorem bijective_polarBilin_comp_subtype (G : MetricGroup.{u} M) {A B : Submodule ℤ G.carrier}
    (hAB : IsCompl A B) (horth : ∀ x ∈ A, ∀ y ∈ B, polar G.form x y = 0) :
    Function.Bijective (G.form.comp A.subtype).polarBilin := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun f => ?_⟩
  · have h0 : G.form.polarBilin (x : G.carrier) = 0 := by
      refine LinearMap.ext fun g => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
        (hAB.sup_eq_top ▸ Submodule.mem_top : g ∈ A ⊔ B)
      have h1 : polar G.form (x : G.carrier) a = 0 := by
        have := LinearMap.congr_fun hx ⟨a, ha⟩
        rwa [polarBilin_apply_apply, polar_comp_subtype] at this
      rw [polarBilin_apply_apply, polar_add_right, h1, horth x x.2 b hb, add_zero]
      rfl
    exact Subtype.ext (G.polarNondegenerate.1 (h0.trans (map_zero _).symm))
  · obtain ⟨g, hg⟩ := G.polarNondegenerate.2 (f ∘ₗ Submodule.projectionOnto A B hAB)
    refine ⟨Submodule.projectionOnto A B hAB g, LinearMap.ext fun a => ?_⟩
    have hsum : ((Submodule.projectionOnto A B hAB g : A) : G.carrier) +
        ((Submodule.projectionOnto B A hAB.symm g : B) : G.carrier) = g :=
      Submodule.projection_add_projection_eq_self hAB g
    have h1 : polar G.form ((Submodule.projectionOnto B A hAB.symm g : B) : G.carrier)
        (a : G.carrier) = 0 := by
      rw [polar_comm]
      exact horth a a.2 _ (Submodule.coe_mem _)
    have h2 : polar G.form g (a : G.carrier) = f a := by
      have := LinearMap.congr_fun hg (a : G.carrier)
      rwa [polarBilin_apply_apply, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left] at this
    rw [polarBilin_apply_apply, polar_comp_subtype, ← h2]
    conv_rhs => rw [← hsum, polar_add_left, h1, add_zero]

/-- The subgroup of a metric group killed by `a`, with the restricted form, when the group is
killed by `a * b` for coprime `a` and `b`: a metric group. -/
noncomputable def torsionPart (G : MetricGroup.{u} M) (a b : ℕ) (hab : a.Coprime b)
    (h : ∀ x : G.carrier, ((a * b : ℕ) : ℤ) • x = 0) : MetricGroup.{u} M where
  carrier := Submodule.torsionBy ℤ G.carrier (a : ℤ)
  form := G.form.comp (Submodule.torsionBy ℤ G.carrier (a : ℤ)).subtype
  polarNondegenerate := bijective_polarBilin_comp_subtype G (isCompl_torsionBy hab h)
    fun _ hx _ hy => polar_eq_zero_of_coprime G.form hab
      ((Submodule.mem_torsionBy_iff _ _).mp hx) ((Submodule.mem_torsionBy_iff _ _).mp hy)

/-- A metric group killed by `a * b`, for coprime `a` and `b`, is the orthogonal sum of its
subgroups killed by `a` and by `b`. -/
theorem nonempty_isometryEquiv_torsionPart_prod (G : MetricGroup.{u} M) (a b : ℕ)
    (hab : a.Coprime b) (h : ∀ x : G.carrier, ((a * b : ℕ) : ℤ) • x = 0)
    (h' : ∀ x : G.carrier, ((b * a : ℕ) : ℤ) • x = 0) :
    Nonempty (((torsionPart G a b hab h).prod (torsionPart G b a hab.symm h')).form.IsometryEquiv
      G.form) := by
  refine ⟨{ toLinearEquiv := Submodule.prodEquivOfIsCompl _ _ (isCompl_torsionBy hab h)
            map_app' := ?_ }⟩
  rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  have h0 : polar G.form y z = 0 :=
    polar_eq_zero_of_coprime G.form hab ((Submodule.mem_torsionBy_iff _ _).mp hy)
      ((Submodule.mem_torsionBy_iff _ _).mp hz)
  show G.form (y + z) = G.form y + G.form z
  rw [QuadraticMap.map_add G.form y z, h0, add_zero]

end Splitting

section Primary

variable {k : Type v} [Field k]

/-- Isometric metric groups have the same class in the Witt group. -/
theorem mk_eq_of_isometryEquiv {G H : MetricGroup.{u} kˣ} (e : G.form.IsometryEquiv H.form) :
    (Quotient.mk (MetricGroup.stableSetoid kˣ) G : WittGroup.{u} kˣ) =
      Quotient.mk (MetricGroup.stableSetoid kˣ) H :=
  Quotient.sound ⟨MetricGroup.trivial, MetricGroup.trivial, trivial_isHyperbolic,
    trivial_isHyperbolic, ⟨e.prod (QuadraticMap.IsometryEquiv.refl _)⟩⟩

/-- The class of a hyperbolic metric group in the Witt group is zero. -/
theorem mk_eq_zero_of_isHyperbolic {G : MetricGroup.{u} kˣ} (h : G.form.IsHyperbolic) :
    (Quotient.mk (MetricGroup.stableSetoid kˣ) G : WittGroup.{u} kˣ) =
      (0 : WittGroup.{u} kˣ) :=
  Quotient.sound ⟨MetricGroup.trivial, G, trivial_isHyperbolic, h,
    ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩⟩

/-- The order of the subgroup killed by a power of a prime `p` in a finite abelian group is a
power of `p`. -/
theorem exists_card_torsionBy_eq_pow {G : Type u} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    ∃ n : ℕ, Nat.card (Submodule.torsionBy ℤ G ((p ^ j : ℕ) : ℤ)) = p ^ n := by
  have := Fact.mk hp
  have h : IsPGroup p (Multiplicative (Submodule.torsionBy ℤ G ((p ^ j : ℕ) : ℤ))) := fun g =>
    ⟨j, by
      have h0 := (Submodule.mem_torsionBy_iff _ _).mp (Multiplicative.toAdd g).2
      rw [natCast_zsmul] at h0
      have h1 : (p ^ j) • Multiplicative.toAdd g = 0 := Subtype.ext h0
      rw [← ofAdd_toAdd g, ← ofAdd_nsmul, h1, ofAdd_zero]⟩
  exact (IsPGroup.iff_card (G := Multiplicative _)).mp h

/-- Every class of the Witt group of metric groups is a sum of classes of metric `p`-groups:
the subgroups `W_p`, over the primes `p`, generate the Witt group. -/
theorem mk_mem_iSup_primary (G : MetricGroup.{u} kˣ) :
    (Quotient.mk (MetricGroup.stableSetoid kˣ) G : WittGroup.{u} kˣ) ∈
      ⨆ p : Nat.Primes, WittGroup.primary.{u} (M := kˣ) (p : ℕ) := by
  suffices H : ∀ n : ℕ, ∀ G : MetricGroup.{u} kˣ, Nat.card G.carrier = n →
      (Quotient.mk (MetricGroup.stableSetoid kˣ) G : WittGroup.{u} kˣ) ∈
        ⨆ p : Nat.Primes, WittGroup.primary.{u} (M := kˣ) (p : ℕ) from H _ G rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro G hn
  by_cases h1 : n = 1
  · exact AddSubgroup.mem_iSup_of_mem (G := WittGroup.{u} kˣ)
      (⟨2, Nat.prime_two⟩ : Nat.Primes) ⟨G, ⟨0, by rw [hn, h1, pow_zero]⟩, rfl⟩
  have hn0 : n ≠ 0 := by rw [← hn]; exact Nat.card_pos.ne'
  have hpp : n.minFac.Prime := Nat.minFac_prime h1
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hab : (n.minFac ^ n.factorization n.minFac).Coprime
      (n / n.minFac ^ n.factorization n.minFac) := (Nat.coprime_ordCompl hpp hn0).pow_left _
  have hmul : n.minFac ^ n.factorization n.minFac * (n / n.minFac ^ n.factorization n.minFac) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n n.minFac
  have hkill : ∀ x : G.carrier, ((n.minFac ^ n.factorization n.minFac *
      (n / n.minFac ^ n.factorization n.minFac) : ℕ) : ℤ) • x = 0 := fun x => by
    rw [hmul, ← hn, natCast_zsmul]; exact card_nsmul_eq_zero'
  have hkill' : ∀ x : G.carrier, ((n / n.minFac ^ n.factorization n.minFac *
      n.minFac ^ n.factorization n.minFac : ℕ) : ℤ) • x = 0 := fun x => by
    rw [Nat.mul_comm]; exact hkill x
  obtain ⟨e⟩ := nonempty_isometryEquiv_torsionPart_prod G _ _ hab hkill hkill'
  rw [← mk_eq_of_isometryEquiv e]
  refine add_mem (s := ⨆ p : Nat.Primes, WittGroup.primary.{u} (M := kˣ) (p : ℕ))
    (a := Quotient.mk _ (torsionPart G _ _ hab hkill))
    (b := Quotient.mk _ (torsionPart G _ _ hab.symm hkill')) ?_ ?_
  · obtain ⟨j, hj⟩ := exists_card_torsionBy_eq_pow (G := G.carrier) hpp
      (n.factorization n.minFac)
    exact AddSubgroup.mem_iSup_of_mem (G := WittGroup.{u} kˣ) (⟨n.minFac, hpp⟩ : Nat.Primes)
      ⟨_, ⟨j, hj⟩, rfl⟩
  · refine ih _ ?_ _ rfl
    have hcard : Nat.card (Submodule.torsionBy ℤ G.carrier
          ((n.minFac ^ n.factorization n.minFac : ℕ) : ℤ)) *
        Nat.card (Submodule.torsionBy ℤ G.carrier
          ((n / n.minFac ^ n.factorization n.minFac : ℕ) : ℤ)) = n :=
      (Nat.card_prod _ _).symm.trans ((Nat.card_congr e.toLinearEquiv.toEquiv).trans hn)
    have := Fact.mk hpp
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := G.carrier) n.minFac
      (by rw [hn]; exact hpn)
    have hxA : x ∈ Submodule.torsionBy ℤ G.carrier
        ((n.minFac ^ n.factorization n.minFac : ℕ) : ℤ) := by
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      exact dvd_pow_self _ (Nat.Prime.factorization_pos_of_dvd hpp hn0 hpn).ne'
    have hx0 : x ≠ 0 := fun h0 => hpp.ne_one (by rw [← hx, h0, addOrderOf_zero])
    have hA : 1 < Nat.card (Submodule.torsionBy ℤ G.carrier
        ((n.minFac ^ n.factorization n.minFac : ℕ) : ℤ)) :=
      Finite.one_lt_card_iff_nontrivial.mpr
        ⟨⟨⟨x, hxA⟩, 0, fun h0 => hx0 (congrArg Subtype.val h0)⟩⟩
    calc Nat.card (torsionPart G _ _ hab.symm hkill').carrier
        < Nat.card (Submodule.torsionBy ℤ G.carrier
          ((n.minFac ^ n.factorization n.minFac : ℕ) : ℤ)) *
          Nat.card (Submodule.torsionBy ℤ G.carrier
          ((n / n.minFac ^ n.factorization n.minFac : ℕ) : ℤ)) := lt_mul_left Nat.card_pos hA
      _ = n := hcard

/-- The subgroups `W_p` of the Witt group of metric groups, over the primes `p`, generate it. -/
theorem iSup_primary :
    ⨆ p : Nat.Primes, WittGroup.primary.{u} (M := kˣ) (p : ℕ) = ⊤ :=
  eq_top_iff.mpr fun x _ => Quotient.inductionOn x mk_mem_iSup_primary

/-- If the orthogonal sum of two metric groups of coprime orders has a Lagrangian subgroup, so
has the first summand. -/
theorem isHyperbolic_of_isHyperbolic_prod_of_coprime (A B : MetricGroup.{u} kˣ)
    (hc : (Nat.card A.carrier).Coprime (Nat.card B.carrier))
    (h : (A.form.prod B.form).IsHyperbolic) : A.form.IsHyperbolic := by
  obtain ⟨Λ, hiso, hΛ⟩ := h
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have hfst : ∀ z ∈ Λ, (z.1, (0 : B.carrier)) ∈ Λ := fun z hz => by
    have hz' : (z.1, (0 : B.carrier)) = (t * (Nat.card B.carrier : ℤ)) • z := by
      refine Prod.ext ?_ ?_
      · show z.1 = (t * (Nat.card B.carrier : ℤ)) • z.1
        have h1 : (Nat.card A.carrier : ℤ) • z.1 = 0 := by
          rw [natCast_zsmul]; exact card_nsmul_eq_zero'
        have h2 : t * (Nat.card B.carrier : ℤ) = 1 - s * (Nat.card A.carrier : ℤ) := by
          rw [← hst]; ring
        rw [h2, sub_smul, one_smul, mul_smul, h1, smul_zero, sub_zero]
      · show (0 : B.carrier) = (t * (Nat.card B.carrier : ℤ)) • z.2
        rw [mul_smul, natCast_zsmul, card_nsmul_eq_zero', smul_zero]
    rw [hz']
    exact Λ.smul_mem _ hz
  have hisoA : ∀ x ∈ Λ.comap (LinearMap.inl ℤ A.carrier B.carrier), A.form x = 0 :=
    fun x hx => by
      have h0 := hiso (x, 0) hx
      rwa [prod_apply, QuadraticMap.map_zero, add_zero] at h0
  refine ⟨Λ.comap (LinearMap.inl ℤ A.carrier B.carrier), hisoA,
    le_antisymm ?_ (le_orthogonal_of_isotropic _ hisoA)⟩
  intro a ha
  have hmem : (a, (0 : B.carrier)) ∈ (A.form.prod B.form).orthogonal Λ := by
    intro z hz
    have h0 : A.form.polarBilin z.1 a = 0 := ha z.1 (hfst z hz)
    show (A.form.prod B.form).polarBilin z (a, 0) = 0
    rw [polarBilin_apply_apply, polar_prod, polar_zero_right, add_zero,
      ← polarBilin_apply_apply]
    exact h0
  rw [hΛ] at hmem
  exact hmem

/-- A class of the Witt group represented by two metric groups of coprime orders is zero. -/
theorem mk_eq_zero_of_coprime (A B : MetricGroup.{u} kˣ)
    (h : (Quotient.mk (MetricGroup.stableSetoid kˣ) A : WittGroup.{u} kˣ) =
      Quotient.mk (MetricGroup.stableSetoid kˣ) B)
    (hc : (Nat.card A.carrier).Coprime (Nat.card B.carrier)) :
    (Quotient.mk (MetricGroup.stableSetoid kˣ) A : WittGroup.{u} kˣ) =
      (0 : WittGroup.{u} kˣ) := by
  have hsub : ∀ a b : WittGroup.{u} kˣ, a = b → a + -b = 0 :=
    fun _ _ h => add_neg_eq_zero.mpr h
  have h1 : Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) (A.prod B.neg) =
      Quotient.mk (MetricGroup.stableSetoid.{u} kˣ) MetricGroup.trivial :=
    hsub (Quotient.mk _ A) (Quotient.mk _ B) h
  obtain ⟨K, L, hK, hL, ⟨e⟩⟩ := Quotient.exact h1
  have h2 := isHyperbolic_of_isometryEquiv e (isHyperbolic_prod trivial_isHyperbolic hL)
  have h3 := isHyperbolic_of_isHyperbolic_prod (A.prod B.neg) K hK h2
  exact mk_eq_zero_of_isHyperbolic (isHyperbolic_of_isHyperbolic_prod_of_coprime A B.neg hc h3)

/-- The classes of the Witt group represented by a metric group of order prime to `p`. -/
def coprimary (k : Type v) [Field k] (p : ℕ) : AddSubgroup (WittGroup.{u} kˣ) where
  carrier := {x | ∃ B : MetricGroup.{u} kˣ, (Nat.card B.carrier).Coprime p ∧
    Quotient.mk (MetricGroup.stableSetoid kˣ) B = x}
  zero_mem' := ⟨MetricGroup.trivial, by
    rw [show Nat.card (MetricGroup.trivial.{u} : MetricGroup kˣ).carrier = 1 from
      Nat.card_unique (α := PUnit)]
    exact Nat.coprime_one_left p, rfl⟩
  add_mem' := by
    rintro _ _ ⟨G, hG, rfl⟩ ⟨H, hH, rfl⟩
    refine ⟨G.prod H, ?_, rfl⟩
    rw [show Nat.card (G.prod H).carrier = Nat.card G.carrier * Nat.card H.carrier from
      Nat.card_prod _ _]
    exact Nat.Coprime.mul_left hG hH
  neg_mem' := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G.neg, hG, rfl⟩

/-- The subgroups `W_p` of the Witt group of metric groups, over the primes `p`, are
independent: a class of a metric `p`-group that is a sum of classes of metric `q`-groups for
primes `q ≠ p` is zero. -/
theorem iSupIndep_primary :
    iSupIndep fun p : Nat.Primes => WittGroup.primary.{u} (M := kˣ) (p : ℕ) := by
  intro p
  refine AddSubgroup.disjoint_def.mpr ?_
  rintro _ ⟨A, ⟨j, hA⟩, rfl⟩ hx
  have hle : ⨆ q : Nat.Primes, ⨆ (_ : q ≠ p), WittGroup.primary.{u} (M := kˣ) (q : ℕ) ≤
      coprimary.{u} k (p : ℕ) := by
    refine iSup₂_le fun q hq => ?_
    rintro _ ⟨B, ⟨n, hB⟩, rfl⟩
    refine ⟨B, ?_, rfl⟩
    rw [hB]
    exact Nat.Coprime.pow_left n ((Nat.coprime_primes q.2 p.2).mpr fun h => hq (Subtype.ext h))
  obtain ⟨B, hB, hAB⟩ := hle hx
  refine mk_eq_zero_of_coprime A B hAB.symm ?_
  rw [hA]
  exact (Nat.Coprime.pow_right j hB).symm

/-- The subgroups `W_p` and `W_q` of the Witt group of metric groups meet in zero, for distinct
primes `p` and `q`. -/
theorem primary_inf_primary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    WittGroup.primary.{u} (M := kˣ) p ⊓ WittGroup.primary q = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨⟨A, ⟨j, hA⟩, rfl⟩, ⟨B, ⟨n, hB⟩, hAB⟩⟩
  refine mk_eq_zero_of_coprime A B hAB.symm ?_
  rw [hA, hB]
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)

/-- The Witt group of metric groups is the internal direct sum of its subgroups `W_p`, over the
primes `p`. -/
theorem isInternal_primary :
    DirectSum.IsInternal fun p : Nat.Primes => WittGroup.primary.{u} (M := kˣ) (p : ℕ) := by
  have h : DirectSum.IsInternal fun p : Nat.Primes =>
      AddSubgroup.toIntSubmodule (WittGroup.primary.{u} (M := kˣ) (p : ℕ)) := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · exact (iSupIndep_map_orderIso_iff AddSubgroup.toIntSubmodule).mpr iSupIndep_primary
    · rw [← OrderIso.map_iSup, iSup_primary, OrderIso.map_top]
  exact h

end Primary

end GaussSumWitt
