import Canon.Lemmas.FurtherTheory.StolzTeichner.EtaleSite
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Deformations of elliptic curves over complete rings

Let `X` be an elliptic curve that is classified by an étale map to the moduli stack of elliptic
curves.  Then a map to `X` extends uniquely along every nilpotent thickening.  So for a deformation
`A` over a complete ring the ring of `X` maps to that of `A`.

## Main results

* `ComplementaryLemmas.EllipticModuli.existsUnique_lift_of_isNilpotent`: nilpotent thickenings.
* `ComplementaryLemmas.EllipticModuli.exists_ringHom_of_isAdicComplete`: deformations over complete rings.
* `ComplementaryLemmas.EllipticModuli.exists_comp_ring_eq`: maps of deformations respect these ring maps.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.EllipticCurve

namespace ComplementaryLemmas.EllipticModuli

open Total

/-- An elliptic curve with a map from `K` restricts to a nilpotent thickening of `K`. -/
theorem exists_truncation {B K : Total.{u}} (d : K ⟶ B) {I : Ideal B.R}
    (hI : RingHom.ker d.ring.hom = I) (n : ℕ) :
    ∃ (E : EllipticCurve (.of (B.R ⧸ I ^ (n + 1)))) (j : (⟨_, E⟩ : Total.{u}) ⟶ B)
      (l : K ⟶ ⟨_, E⟩), j.ring = CommRingCat.ofHom (Ideal.Quotient.mk _) ∧ l ≫ j = d ∧
        l.ring.hom.comp (Ideal.Quotient.mk _) = d.ring.hom ∧
          IsNilpotent (RingHom.ker l.ring.hom) := by
  obtain ⟨E, j, hj⟩ := exists_baseChange B (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))
  obtain ⟨l, ⟨hl, hlj⟩, -⟩ := existsUnique_hom j d (CommRingCat.ofHom (Ideal.Quotient.lift
    (I ^ (n + 1)) d.ring.hom fun s hs =>
      (hI ▸ Ideal.pow_le_self n.succ_ne_zero hs : s ∈ RingHom.ker _))) (by rw [hj]; rfl)
  have hlr : l.ring.hom.comp (Ideal.Quotient.mk (I ^ (n + 1))) = d.ring.hom := by
    rw [hl]
    rfl
  refine ⟨E, j, l, hj, hlj, hlr, n + 1, ?_⟩
  rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (RingHom.ker l.ring.hom),
    RingHom.comap_ker, hlr, hI, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]

variable {X : Total.{u}} (hX : IsEtaleClassified X)

include hX

/-- If a curve is classified by an étale map, then maps to it extend uniquely along nilpotent
thickenings. -/
theorem existsUnique_lift_of_isNilpotent {A B : Total.{u}} (q : B ⟶ A)
    (hq : Function.Surjective q.ring.hom) (hk : IsNilpotent (RingHom.ker q.ring.hom)) (g : B ⟶ X) :
    ∃! h : A ⟶ X, q ≫ h = g := by
  refine Ideal.IsNilpotent.induction_on (S := A.R) _ hk (P := fun S _ I =>
    ∀ (E : EllipticCurve (.of S)) (B : Total.{u}) (q : B ⟶ ⟨.of S, E⟩),
      Function.Surjective q.ring.hom → RingHom.ker q.ring.hom = I →
        ∀ g : B ⟶ X, ∃! h : _ ⟶ X, q ≫ h = g) ?_ ?_ A.E B q hq rfl g
  · intro S _ I hI E B q hq hqI g
    exact hX.2 q hq (hqI ▸ hI) g
  · intro S _ I J hIJ h₁ h₂ E B q hq hqJ g
    obtain ⟨E', i, hi⟩ := exists_baseChange ⟨.of S, E⟩ (CommRingCat.ofHom (Ideal.Quotient.mk I))
    obtain ⟨q', ⟨hq', hqi⟩, -⟩ := existsUnique_hom i q (CommRingCat.ofHom (Ideal.Quotient.lift I
      q.ring.hom fun a ha => (hqJ ▸ hIJ ha : a ∈ RingHom.ker q.ring.hom))) (by rw [hi]; rfl)
    have hr : q'.ring.hom.comp (Ideal.Quotient.mk I) = q.ring.hom := by
      rw [hq']
      rfl
    obtain ⟨g', hg', hu'⟩ := h₂ E' B q' (.of_comp (g := Ideal.Quotient.mk I) (by
      rw [← RingHom.coe_comp, hr]
      exact hq)) (by rw [← hqJ, ← hr, ← RingHom.comap_ker,
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]) g
    obtain ⟨h, hh, hu⟩ := h₁ E _ i (by rw [hi]; exact Ideal.Quotient.mk_surjective)
      (by rw [hi]; exact Ideal.mk_ker) g'
    refine ⟨h, ?_, fun l hl => hu _ (hu' _ ?_)⟩
    · change q ≫ h = g
      rw [← hqi, Category.assoc, hh, hg']
    · change q' ≫ i ≫ l = g
      rw [← Category.assoc, hqi, hl]

/-- Let `A` be an elliptic curve over a ring that is complete for the kernel of a surjective map to
the ring of `K`. Each map from `K` to a curve `X` that is classified by an étale map extends to the
nilpotent thickenings of `K` in `A`, and all these extensions are given by one ring map. -/
theorem exists_ringHom_of_isAdicComplete {A K : Total.{u}} (a : K ⟶ A)
    (ha : Function.Surjective a.ring.hom) {J : Ideal A.R} (hJ : RingHom.ker a.ring.hom = J)
    [IsAdicComplete J A.R] (x : K ⟶ X) :
    ∃ g : X.R ⟶ A.R, ∀ (Z : Total.{u}) (z : Z ⟶ A) (k : K ⟶ Z), k ≫ z = a →
      IsNilpotent (RingHom.ker k.ring.hom) → ∀ h : Z ⟶ X, k ≫ h = x → g ≫ z.ring = h.ring := by
  choose E i k hi hki hkr hkn using exists_truncation a hJ
  choose h hkh using fun n => (existsUnique_lift_of_isNilpotent hX (k n)
    (.of_comp (g := Ideal.Quotient.mk (J ^ (n + 1))) (by rw [← RingHom.coe_comp, hkr]; exact ha))
    (hkn n) x).exists
  have key (n : ℕ) (Z : Total.{u}) (z : Z ⟶ A) (l : K ⟶ Z) (hl : l ≫ z = a)
      (hln : IsNilpotent (RingHom.ker l.ring.hom)) (y : Z ⟶ X) (hy : l ≫ y = x)
      (hz : ∀ s ∈ J ^ (n + 1), z.ring.hom s = 0) (r : X.R) :
      Ideal.Quotient.lift _ z.ring.hom hz ((h n).ring.hom r) = y.ring.hom r := by
    have hlr : l.ring.hom.comp z.ring.hom = a.ring.hom := congrArg (fun f => f.ring.hom) hl
    obtain ⟨t, ⟨ht, hti⟩, -⟩ := existsUnique_hom (i n) z
      (CommRingCat.ofHom (Ideal.Quotient.lift _ z.ring.hom hz)) (by rw [hi]; rfl)
    have hlt : l ≫ t = k n := by
      refine (existsUnique_hom (i n) a (k n).ring (by rw [← hki n]; rfl)).unique ⟨?_, ?_⟩
        ⟨rfl, hki n⟩
      · refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext ?_)
        rw [hkr, ← hlr]
        change (l.ring.hom.comp t.ring.hom).comp _ = _
        rw [ht]
        rfl
      · rw [Category.assoc, hti, hl]
    have hth : t ≫ h n = y := (existsUnique_lift_of_isNilpotent hX l (.of_comp (g := z.ring.hom) (by
      rw [← RingHom.coe_comp, hlr]; exact ha)) hln x).unique (by rw [← Category.assoc, hlt, hkh]) hy
    rw [← hth, ← CommRingCat.hom_ofHom (Ideal.Quotient.lift _ z.ring.hom hz), ← ht]
    rfl
  have hfac {m n : ℕ} (hmn : m ≤ n) (r : X.R) :
      Ideal.Quotient.factorPow J (Nat.succ_le_succ hmn) ((h n).ring.hom r) = (h m).ring.hom r := by
    have hz : ∀ s ∈ J ^ (n + 1), (i m).ring.hom s = 0 := fun s hs => by
      rw [hi]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn) hs)
    rw [← key n _ (i m) (k m) (hki m) (hkn m) (h m) (hkh m) hz]
    refine congrArg (fun f : A.R ⧸ J ^ (n + 1) →+* A.R ⧸ J ^ (m + 1) => f ((h n).ring.hom r))
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_))
    exact (congrArg (fun f => CommRingCat.Hom.hom f s) (hi m)).symm
  let f (n : ℕ) : X.R →+* A.R ⧸ J ^ n :=
    (Ideal.Quotient.factorPow J n.le_succ).comp (h n).ring.hom
  have hf {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (f n) = f m := by
    ext r
    change Ideal.Quotient.factorPow J hmn (Ideal.Quotient.factorPow J n.le_succ _) =
      Ideal.Quotient.factorPow J m.le_succ ((h m).ring.hom r)
    rw [← hfac hmn]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((h n).ring.hom r)
    rw [← hs]
    rfl
  refine ⟨CommRingCat.ofHom (IsAdicComplete.liftRingHom J f hf), fun Z z l hl ⟨n, hn⟩ y hy =>
    CommRingCat.hom_ext (RingHom.ext fun r => ?_)⟩
  have hlr : l.ring.hom.comp z.ring.hom = a.ring.hom := congrArg (fun f => f.ring.hom) hl
  have hz : ∀ s ∈ J ^ (n + 1), z.ring.hom s = 0 := fun s hs => by
    have h₁ : J ≤ (RingHom.ker l.ring.hom).comap z.ring.hom := by rw [RingHom.comap_ker, hlr, hJ]
    have h₂ := Ideal.le_comap_pow z.ring.hom (n + 1) (Ideal.pow_right_mono h₁ (n + 1) hs)
    rw [pow_succ, hn, zero_mul] at h₂
    exact h₂
  rw [← key n Z z l hl ⟨n, hn⟩ y hy hz, ← hfac n.le_succ]
  exact congrArg (Ideal.Quotient.lift _ z.ring.hom hz)
    (IsAdicComplete.mk_liftRingHom J f hf (n + 1) r)

/-- Let `B ⟶ A` be a map of deformations of `K`, where `A` is complete and `B` is separated. If `B`
is pulled back from a curve `X` that is classified by an étale map, then the map from the ring of
`X` to that of `B` factors through the ring of `A`. -/
theorem exists_comp_ring_eq {A B K : Total.{u}} (d : K ⟶ B) (b : B ⟶ A) (c : B ⟶ X)
    (ha : Function.Surjective (d ≫ b).ring.hom)
    (hA : IsAdicComplete (RingHom.ker (d ≫ b).ring.hom) A.R)
    (hB : IsHausdorff (RingHom.ker d.ring.hom) B.R) : ∃ g : X.R ⟶ A.R, g ≫ b.ring = c.ring := by
  obtain ⟨g, hg⟩ := exists_ringHom_of_isAdicComplete hX (d ≫ b) ha rfl (d ≫ c)
  refine ⟨g, CommRingCat.hom_ext (RingHom.ext fun r => sub_eq_zero.1 (hB.haus _ fun n => ?_))⟩
  obtain ⟨E, j, l, hj, hlj, -, hln⟩ := exists_truncation d rfl n
  have h := congrArg (fun f => CommRingCat.Hom.hom f r) (hg _ (j ≫ b) l (by
    rw [← Category.assoc, hlj]) hln (j ≫ c) (by rw [← Category.assoc, hlj]))
  change j.ring.hom (b.ring.hom (g.hom r)) = j.ring.hom (c.ring.hom r) at h
  rw [hj] at h
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.1 h)

end ComplementaryLemmas.EllipticModuli
