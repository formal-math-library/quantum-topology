/-
The projection of Harish-Chandra for a graded Lie algebra exists.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.EnvelopingCyclic
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise

/-!
# The projection of Harish-Chandra: existence

Let an element `θ` of a Lie algebra `L` act on it with integral eigenvalues.  So `L` is the sum of
the part `N` of positive degree, the part `H` of degree zero and the part of negative degree.  An
element of the enveloping algebra that commutes with `θ` is the sum of an element of the enveloping
algebra of `H` and an element of the right ideal `N U(L)`.

## Main definitions

* `ComplementaryLemmas.HarishChandra.envelopingRange`: the enveloping algebra of a subalgebra in that of
  the Lie algebra.
* `ComplementaryLemmas.HarishChandra.positiveIdeal`: the right ideal `N U(L)`.

## Main results

* `ComplementaryLemmas.HarishChandra.envelopingRange_mul_envelopingRange`: if `L` is the sum of two
  subalgebras, then `U(L)` is the product of their enveloping algebras.
* `ComplementaryLemmas.HarishChandra.exists_sub_mem_positiveIdeal`: the projection exists.
-/

open LieModule Module LieAlgebra UniversalEnvelopingAlgebra
open FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {θ : L}

section Product

/-- The enveloping algebra of a subalgebra in that of the Lie algebra, as a subspace. -/
abbrev envelopingRange (u : LieSubalgebra K L) : Submodule K (UniversalEnvelopingAlgebra K L) :=
  (lift K ((ι K).comp u.incl)).range.toSubmodule

/-- The elements of a subalgebra are in its enveloping algebra. -/
theorem ι_mem_envelopingRange {u : LieSubalgebra K L} {x : L} (hx : x ∈ u) :
    ι K x ∈ envelopingRange u :=
  ⟨ι K ⟨x, hx⟩, lift_ι_apply K _ _⟩

/-- The enveloping algebra of a subalgebra is closed under products. -/
theorem mul_mem_envelopingRange {u : LieSubalgebra K L} {a c : UniversalEnvelopingAlgebra K L}
    (ha : a ∈ envelopingRange u) (hc : c ∈ envelopingRange u) : a * c ∈ envelopingRange u :=
  mul_mem (S := Subalgebra K (UniversalEnvelopingAlgebra K L)) ha hc

/-- The unit is in the enveloping algebra of a subalgebra. -/
theorem one_mem_envelopingRange (u : LieSubalgebra K L) : 1 ∈ envelopingRange u :=
  one_mem (lift K ((ι K).comp u.incl)).range

/-- A subspace with the unit that a subalgebra keeps contains its enveloping algebra. -/
theorem envelopingRange_le {u : LieSubalgebra K L}
    {S : Submodule K (UniversalEnvelopingAlgebra K L)} (h1 : 1 ∈ S)
    (h : ∀ x ∈ u, ∀ a ∈ S, ι K x * a ∈ S) : envelopingRange u ≤ S := by
  rintro _ ⟨w, rfl⟩
  change lift K ((ι K).comp u.incl) w ∈ S
  induction w using induction_left with
  | one => rwa [map_one]
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a ha => rw [map_smul]; exact S.smul_mem r ha
  | ι_mul y a ha => rw [map_mul, lift_ι_apply]; exact h y y.2 _ ha

/-- If a Lie algebra is the sum of two subalgebras, its enveloping algebra is the product of
theirs. -/
theorem envelopingRange_mul_envelopingRange {u p : LieSubalgebra K L}
    (hc : u.toSubmodule ⊔ p.toSubmodule = ⊤) : envelopingRange u * envelopingRange p = ⊤ := by
  set S := envelopingRange u * envelopingRange p
  have hu {x : L} (hx : x ∈ u) {a} (ha : a ∈ S) : ι K x * a ∈ S := by
    have h := Submodule.mul_mem_mul (ι_mem_envelopingRange hx) ha
    rwa [← mul_assoc, (Subalgebra.isIdempotentElem_toSubmodule _).eq] at h
  have key (w : UniversalEnvelopingAlgebra K u) (c) (hc' : c ∈ envelopingRange p) (z : L) :
      ι K z * (lift K ((ι K).comp u.incl) w * c) ∈ S := by
    induction w using induction_left generalizing z with
    | one =>
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hc ▸ Submodule.mem_top : z ∈ _)
      rw [map_one, one_mul, map_add, add_mul]
      exact add_mem (Submodule.mul_mem_mul (ι_mem_envelopingRange hx) hc') (one_mul (ι K y * c) ▸
        Submodule.mul_mem_mul (one_mem_envelopingRange u)
          (mul_mem_envelopingRange (ι_mem_envelopingRange hy) hc'))
    | add a b ha hb => rw [map_add, add_mul, mul_add]; exact add_mem (ha z) (hb z)
    | smul r a ha => rw [map_smul, smul_mul_assoc, mul_smul_comm]; exact S.smul_mem r (ha z)
    | ι_mul y a ha =>
      have h : ι K z * (lift K ((ι K).comp u.incl) (ι K y * a) * c) =
          ι K (y : L) * (ι K z * (lift K ((ι K).comp u.incl) a * c)) +
            ι K ⁅z, (y : L)⁆ * (lift K ((ι K).comp u.incl) a * c) := by
        rw [map_mul, lift_ι_apply, LieHom.map_lie, Ring.lie_def, LieHom.comp_apply,
          LieSubalgebra.coe_incl]
        noncomm_ring
      exact h ▸ add_mem (hu y.2 (ha z)) (ha _)
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  induction a using induction_left with
  | one => exact one_mul (1 : UniversalEnvelopingAlgebra K L) ▸
      Submodule.mul_mem_mul (one_mem_envelopingRange u) (one_mem_envelopingRange p)
  | add a b ha hb => exact add_mem ha hb
  | smul r a ha => exact S.smul_mem r ha
  | ι_mul z a ha =>
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem m hm c hc =>
      obtain ⟨w, rfl⟩ := hm
      exact key w c hc z
    | add a _ c _ ha hc => rw [mul_add]; exact add_mem ha hc

end Product

section Grading

/-- The parts of a grading increase with the set of integers. -/
theorem gradedPart_mono {S T : Set ℤ} (h : S ⊆ T) : gradedPart (K := K) θ S ≤ gradedPart θ T :=
  biSup_mono h

/-- The part of degree at least zero is the sum of the parts of degree zero and of positive
degree. -/
theorem gradedPart_nonneg :
    gradedPart (K := K) θ {n | 0 ≤ n} = gradedPart θ {0} ⊔ gradedPart θ {n | 0 < n} := by
  rw [show ({n | 0 ≤ n} : Set ℤ) = {0} ∪ {n | 0 < n} from
    Set.ext fun n ↦ by simp [le_iff_eq_or_lt, eq_comm]]
  exact iSup_union

/-- The elements of a Lie algebra keep their degree in its enveloping algebra. -/
theorem ι_mem_gradedPart {S : Set ℤ} {x : L} (hx : x ∈ gradedPart (K := K) θ S) :
    ι K x ∈ gradedPart (K := K) (ι K θ) S := by
  have h : gradedPart (K := K) θ S ≤ (gradedPart (ι K θ) S).comap (ι K).toLinearMap := by
    refine iSup₂_le fun n hn x hx ↦ Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ?_)
    rw [End.mem_eigenspace_iff, ad_apply] at hx ⊢
    exact ((ι K).map_lie θ x).symm.trans (by rw [hx, map_smul]; rfl)
  exact h hx

/-- Products in an associative algebra add the degrees. -/
theorem mul_mem_gradedPart {A : Type*} [Ring A] [Algebra K A] {t : A} {S T U : Set ℤ}
    (h : ∀ m ∈ S, ∀ n ∈ T, m + n ∈ U) {a c : A} (ha : a ∈ gradedPart (K := K) t S)
    (hc : c ∈ gradedPart (K := K) t T) : a * c ∈ gradedPart (K := K) t U := by
  have h : gradedPart (K := K) t S * gradedPart t T ≤ gradedPart t U := by
    simp only [gradedPart, Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup₂_le fun n hn ↦ iSup₂_le fun m hm ↦ Submodule.mul_le.2 fun a ha c hc ↦
      Submodule.mem_iSup_of_mem (m + n) (Submodule.mem_iSup_of_mem (h m hm n hn) ?_)
    rw [End.mem_eigenspace_iff, ad_apply, Ring.lie_def] at ha hc ⊢
    rw [Int.cast_add, add_smul]
    linear_combination (norm := noncomm_ring) ha * c + a * hc
  exact h (Submodule.mul_mem_mul ha hc)

/-- A vector in the sum of the eigenspaces of a set of integers without zero, whose image is in a
subspace that the operator keeps, is in this subspace. -/
theorem mem_of_apply_mem [CharZero K] {V : Type*} [AddCommGroup V] [Module K V] {D : End K V}
    {I : Submodule K V} (hI : I ≤ I.comap D) {S : Set ℤ} (hS : 0 ∉ S) {v : V}
    (hv : v ∈ ⨆ n ∈ S, D.eigenspace ((n : ℤ) : K)) (h : D v ∈ I) : v ∈ I := by
  let E : End K (V ⧸ I) := I.mapQ I D hI
  have h1 : (⨆ n ∈ S, D.eigenspace ((n : ℤ) : K)) ≤
      (⨆ n ∈ S, E.eigenspace ((n : ℤ) : K)).comap I.mkQ := by
    refine iSup₂_le fun n hn x hx ↦ Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ?_)
    rw [End.mem_eigenspace_iff] at hx ⊢
    exact congrArg I.mkQ hx
  have h2 : I.mkQ v ∈ ⨆ n ∈ ({0} : Set ℤ), E.eigenspace ((n : ℤ) : K) := by
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl ?_)
    rw [End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
    exact (Submodule.Quotient.mk_eq_zero I).2 h
  exact (Submodule.Quotient.mk_eq_zero I).1 (Submodule.disjoint_def.1
    (((End.eigenspaces_iSupIndep E).comp Int.cast_injective).disjoint_biSup_biSup
      (Set.disjoint_singleton_right.2 hS)) _ (h1 hv) h2)

end Grading

section Projection

/-- The right ideal that the part of positive degree generates in the enveloping algebra. -/
abbrev positiveIdeal (θ : L) : Submodule K (UniversalEnvelopingAlgebra K L) :=
  (gradedPart θ {n | 0 < n}).map (ι K).toLinearMap * ⊤

/-- The right ideal is closed under multiplication on the right. -/
theorem mul_mem_positiveIdeal {a : UniversalEnvelopingAlgebra K L}
    (ha : a ∈ positiveIdeal (K := K) θ) (c) : a * c ∈ positiveIdeal (K := K) θ := by
  have h := Submodule.mul_mem_mul ha (Submodule.mem_top (x := c))
  rwa [positiveIdeal, mul_assoc, ← Algebra.top_toSubmodule,
    (Subalgebra.isIdempotentElem_toSubmodule _).eq] at h

/-- The elements of degree at least zero keep the right ideal. -/
theorem ι_mul_mem_positiveIdeal {x : L} (hx : x ∈ gradedPart (K := K) θ {n | 0 ≤ n})
    {a : UniversalEnvelopingAlgebra K L} (ha : a ∈ positiveIdeal (K := K) θ) :
    ι K x * a ∈ positiveIdeal (K := K) θ := by
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem m hm c hc =>
    obtain ⟨y, hy, rfl⟩ := hm
    have h : ι K x * (ι K y * c) = ι K ⁅x, y⁆ * c + ι K y * (ι K x * c) := by
      rw [LieHom.map_lie, Ring.lie_def]
      noncomm_ring
    exact h ▸ add_mem (Submodule.mul_mem_mul (Submodule.mem_map_of_mem (lie_mem_gradedPart
      (fun m hm n hn ↦ add_pos_of_nonneg_of_pos (α := ℤ) hm hn) hx hy)) hc)
      (Submodule.mul_mem_mul (Submodule.mem_map_of_mem hy) Submodule.mem_top)
  | add a _ c _ ha hc => rw [mul_add]; exact add_mem ha hc

variable {H : LieSubalgebra K L}

/-- The enveloping algebra of a subalgebra of elements of degree at least zero keeps the right
ideal. -/
theorem lift_mul_mem_positiveIdeal (hH : H.toSubmodule ≤ gradedPart (K := K) θ {n | 0 ≤ n})
    (u : UniversalEnvelopingAlgebra K H) {a : UniversalEnvelopingAlgebra K L}
    (ha : a ∈ positiveIdeal (K := K) θ) :
    lift K ((ι K).comp H.incl) u * a ∈ positiveIdeal (K := K) θ := by
  induction u using induction_left with
  | one => rwa [map_one, one_mul]
  | add c d hc hd => rw [map_add, add_mul]; exact add_mem hc hd
  | smul r c hc => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ r hc
  | ι_mul h c hc =>
    rw [map_mul, lift_ι_apply, mul_assoc]
    exact ι_mul_mem_positiveIdeal (hH h.2) hc

/-- **The projection of Harish-Chandra exists.**  An element of the enveloping algebra that commutes
with `θ` differs from an element of the enveloping algebra of the part of degree zero by an element
of the right ideal that the part of positive degree generates. -/
theorem exists_sub_mem_positiveIdeal [CharZero K] (htop : gradedPart (K := K) θ Set.univ = ⊤)
    (hH : gradedPart (K := K) θ {0} = H.toSubmodule) {a : UniversalEnvelopingAlgebra K L}
    (ha : Commute (ι K θ) a) :
    ∃ u : UniversalEnvelopingAlgebra K H,
      a - lift K ((ι K).comp H.incl) u ∈ positiveIdeal (K := K) θ := by
  set I := positiveIdeal (K := K) θ
  set R := envelopingRange H
  set N := gradedPart (K := K) (ι K θ) {n | n < 0}
  have hR0 : R ≤ gradedPart (K := K) (ι K θ) {0} := by
    refine envelopingRange_le (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl ?_))
      fun x hx a ha ↦ mul_mem_gradedPart (by simp)
        (ι_mem_gradedPart (hH ▸ hx : x ∈ gradedPart (K := K) θ {0})) ha
    rw [End.mem_eigenspace_iff, ad_apply, Int.cast_zero, zero_smul]
    exact (Commute.one_right (ι K θ)).lie_eq
  have hP : envelopingRange (parabolic (K := K) θ) ≤ I ⊔ R := by
    refine envelopingRange_le (Submodule.mem_sup_right (one_mem_envelopingRange H))
      fun x hx a ha ↦ ?_
    obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (gradedPart_nonneg.le hx)
    rw [map_add, add_mul, mul_add, add_right_comm]
    exact Submodule.add_mem_sup
      (add_mem (ι_mul_mem_positiveIdeal (gradedPart_mono (fun n (hn : n = 0) ↦ hn.ge) hy) hc)
        (Submodule.mul_mem_mul (Submodule.mem_map_of_mem hz) Submodule.mem_top))
      (mul_mem_envelopingRange (ι_mem_envelopingRange (hH ▸ hy : y ∈ H.toSubmodule)) hr)
  have hQ : envelopingRange (oppositeRadical (K := K) θ) ≤ R ⊔ N := by
    refine envelopingRange_le (Submodule.mem_sup_left (one_mem_envelopingRange H))
      fun x hx a ha ↦ Submodule.mem_sup_right ?_
    obtain ⟨r, hr, n, hn, rfl⟩ := Submodule.mem_sup.1 ha
    rw [mul_add]
    exact add_mem (mul_mem_gradedPart (by simp) (ι_mem_gradedPart hx) (hR0 hr))
      (mul_mem_gradedPart (fun m hm n hn ↦ add_neg (α := ℤ) hm hn) (ι_mem_gradedPart hx) hn)
  have hsup : (parabolic (K := K) θ).toSubmodule ⊔ (oppositeRadical θ).toSubmodule = ⊤ := by
    refine Eq.trans ?_ htop
    rw [show (Set.univ : Set ℤ) = {n | 0 ≤ n} ∪ {n | n < 0} by ext n; simp [le_or_gt]]
    exact iSup_union.symm
  have hall : ⊤ ≤ I ⊔ (R ⊔ N) := by
    rw [← envelopingRange_mul_envelopingRange hsup]
    refine Submodule.mul_le.2 fun p hp q hq ↦ ?_
    obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 (hP hp)
    obtain ⟨s, hs, n, hn, rfl⟩ := Submodule.mem_sup.1 (hQ hq)
    rw [add_mul, mul_add r]
    exact Submodule.add_mem_sup (mul_mem_positiveIdeal hc _) (Submodule.add_mem_sup
      (mul_mem_envelopingRange hr hs) (mul_mem_gradedPart (by simp) (hR0 hr) hn))
  obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.1 (hall (Submodule.mem_top (x := a)))
  obtain ⟨_, ⟨u, rfl⟩, n, hn, rfl⟩ := Submodule.mem_sup.1 hb
  have hθ : θ ∈ gradedPart (K := K) θ {n | 0 ≤ n} := by
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (le_refl (0 : ℤ)) ?_)
    rw [End.mem_eigenspace_iff, ad_apply, lie_self, Int.cast_zero, zero_smul]
  have hI : I ≤ I.comap (ad K _ (ι K θ)) := fun c hc ↦
    sub_mem (ι_mul_mem_positiveIdeal hθ hc) (mul_mem_positiveIdeal hc _)
  have hu : ad K _ (ι K θ) (lift K ((ι K).comp H.incl) u) = 0 := by
    have h : lift K ((ι K).comp H.incl) u ∈ gradedPart (K := K) (ι K θ) {0} := hR0 ⟨u, rfl⟩
    rwa [gradedPart, iSup_singleton, End.mem_eigenspace_iff, Int.cast_zero, zero_smul] at h
  have hn' : n ∈ I := mem_of_apply_mem hI (S := {n | n < 0}) (lt_irrefl (0 : ℤ)) hn <| by
    have h : ad K _ (ι K θ) (c + (lift K ((ι K).comp H.incl) u + n)) = 0 := ha.lie_eq
    rw [map_add, map_add, hu, zero_add] at h
    exact eq_neg_of_add_eq_zero_right h ▸ neg_mem (hI hc)
  have h : c + (lift K ((ι K).comp H.incl) u + n) - lift K ((ι K).comp H.incl) u = c + n := by abel
  exact ⟨u, h ▸ add_mem hc hn'⟩

end Projection

end ComplementaryLemmas.HarishChandra
