/-
Weiss descent of complexes of series whose Čech complexes are exact index by index.
-/
import Canon.Lemmas.Algebra.Homology.CechTotal
import Canon.Lemmas.FieldTheory.SeriesDescent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Topology.Sets.Opens

/-!
# Criteria for Weiss descent

Let the elements of degree `q` on an open `U` be the series whose coefficient at `a` lies in
`T U q a`, with a differential that is finite index by index and degrees bounded above index by
index.  If for each Weiss cover and each index the augmented Čech complex of the coefficients is
exact, the precosheaf satisfies descent with coefficientwise sums.  Formal series satisfy descent
modulo terms of high degree if moreover the differential does not lower the degree of the terms.

## Main results

* `Cech.boundary_apply_eq_finsum`, `Cech.augmentation_eq_finsum`: the boundary and augmentation
  as the sums that define the Čech complex.
* `satisfiesSeriesDescent_of_exact`, `satisfiesWeissDescent_of_exact`: the criteria.
-/

open TopologicalSpace
open WeissDescent (CechFamily)

noncomputable section

universe u v w

namespace Cech

variable {ι V : Type*} [AddCommGroup V]

/-- The boundary at a tuple: the alternating sum of the values at the tuples with one more
entry. -/
theorem boundary_apply_eq_finsum {p : ℕ} (f : Chain ι V (p + 1)) (i : Fin (p + 1) → ι) :
    boundary ℤ p f i =
      ∑ r : Fin (p + 2), ∑ᶠ j : ι, ((r : ℕ) : ℤ).negOnePow • f (Fin.insertNth r j i) := by
  classical
  rw [boundary_apply f _ subset_rfl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter]
  have key : ∀ J : Fin (p + 2) → ι, J ∘ Fin.succAbove r = i → Fin.insertNth r (J r) i = J := by
    rintro J rfl
    exact Fin.insertNth_self_removeNth r J
  rw [finsum_eq_sum_of_support_subset _
    (s := (f.support.filter fun J => J ∘ Fin.succAbove r = i).image fun J => J r)]
  · rw [Finset.sum_image fun J hJ J' hJ' h => by
      rw [← key J (Finset.mem_filter.1 hJ).2, ← key J' (Finset.mem_filter.1 hJ').2, h]]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [key J (Finset.mem_filter.1 hJ).2, Units.smul_def, Int.negOnePow_def, zpow_natCast]
    simp
  · intro j hj
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Fin.insertNth r j i, Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 fun h => hj (by simp [h]), funext fun k => by simp⟩, by simp⟩)

/-- The augmentation is the sum of the values at the tuples of one entry. -/
theorem augmentation_eq_finsum (f : Chain ι V 0) :
    augmentation ℤ f = ∑ᶠ j : ι, f fun _ => j := by
  rw [show (∑ᶠ j : ι, f fun _ => j) = ∑ᶠ J : Fin 1 → ι, f J from
      finsum_comp_equiv (Equiv.funUnique (Fin 1) ι).symm (f := fun J => f J),
    finsum_eq_sum_of_support_subset _ (s := f.support) fun J hJ => Finsupp.mem_support_iff.2 hJ]
  simp [augmentation, Finsupp.sum]

end Cech

namespace SeriesDescent

variable {X : Type w} [TopologicalSpace X] {α : Type u} {P : α → Type v} [∀ a, AddCommGroup (P a)]
  {ι : Type w}

/-- The chains of a family of series that is finite for each index. -/
def toFamily (c : CechFamily (∀ a, P a) ι)
    (hc : ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 a ≠ 0}.Finite) (p : ℕ) :
    Cech.Family ι P p :=
  fun a => Finsupp.ofSupportFinite (fun J => c p J a)
    ((hc a).preimage (f := fun J => (⟨p, J⟩ : Σ p : ℕ, Fin (p + 1) → ι))
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)

@[simp]
theorem toFamily_apply (c : CechFamily (∀ a, P a) ι)
    (hc : ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 a ≠ 0}.Finite) (p : ℕ) (a : α)
    (J : Fin (p + 1) → ι) : toFamily c hc p a J = c p J a :=
  rfl

/-- The series of a family of chains. -/
def ofFamily (b : ∀ p, Cech.Family ι P p) : CechFamily (∀ a, P a) ι :=
  fun p J => Cech.series (b p) J

end SeriesDescent

open SeriesDescent in
/-- **A criterion for descent with coefficientwise sums.**  A precosheaf of complexes of series, cut
out index by index, with degrees bounded above and a differential that is finite for each index,
satisfies descent when for every Weiss cover and every index the augmented Čech complex of the
coefficients is exact. -/
theorem satisfiesSeriesDescent_of_exact {X : Type w} [TopologicalSpace X] {α : Type u}
    {P : α → Type v} [∀ a, AddCommGroup (P a)] {S : Opens X → ℤ → Set (∀ a, P a)}
    {d : (∀ a, P a) → ∀ a, P a} {T : Opens X → ℤ → ∀ a, AddSubgroup (P a)}
    {dep : α → Finset α} (hT : Cech.IsLocallyFiniteComplex T dep d)
    (hS : ∀ U q x, x ∈ S U q ↔ ∀ a, x a ∈ T U q a)
    (hexact : ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V → ∀ q a,
      (∀ (p : ℕ) (f : Cech.Chain ι (P a) (p + 1)), (∀ J, f J ∈ T (⨅ i, V (J i)) q a) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι (P a) (p + 2),
          (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι (P a) 0, (∀ J, f J ∈ T (⨅ i, V (J i)) q a) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι (P a) 1,
          (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ T U q a, ∃ g : Cech.Chain ι (P a) 0,
        (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.augmentation ℤ g = y) :
    SatisfiesSeriesDescent S d := by
  intro U ι V hV
  let reg : ∀ p : ℕ, (Fin (p + 1) → ι) → Opens X := fun _ J => ⨅ i, V (J i)
  have hreg : ∀ p (J : Fin (p + 2) → ι) r, reg (p + 1) J ≤ reg p (J ∘ Fin.succAbove r) :=
    fun p J r => le_iInf fun i => iInf_le (fun i => V (J i)) _
  have htop : ∀ J, reg 0 J ≤ U := fun J => (iInf_le _ 0).trans (hV.1 (J 0))
  have hx₁ := fun p q a => (hexact U ι V hV q a).1 p
  have hx₀ := fun q a => (hexact U ι V hV q a).2.1
  have hsurj := fun q a => (hexact U ι V hV q a).2.2
  have hσ : ∀ m : ℤ, ((m.negOnePow : ℤˣ) : ℤ) * (m.negOnePow : ℤˣ) = 1 := fun m => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hneg : ∀ m : ℤ, -(((m + 1).negOnePow : ℤˣ) : ℤ) = (m.negOnePow : ℤˣ) := fun m => by
    rw [Int.negOnePow_succ, Units.val_neg, neg_neg]
  -- the families of chains of a cochain
  have hC : ∀ {m c} (hc : IsCechCochain S V m c) (p : ℕ),
      Cech.IsFamilyOfDegree T reg (m + p) (toFamily c hc.2 p) :=
    fun hc p a J => (hS _ _ _).1 (hc.1 p J) a
  have hd : ∀ {m c} (hc : IsCechCochain S V m c) (p : ℕ) (J : Fin (p + 1) → ι) (a : α),
      cechDifferential d m c p J a = (Cech.mapFamily dep d (toFamily c hc.2 p) a +
        ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a)) J := by
    intro m c hc p J a
    rw [Finsupp.add_apply, Finsupp.smul_apply, Cech.mapFamily_apply hT (hC hc p),
      Cech.boundary_apply_eq_finsum, ← Units.smul_def]
    rfl
  have haug : ∀ {m c} (hc : IsCechCochain S V m c) (a : α),
      cechAugmentation c a = Cech.augmentation ℤ (toFamily c hc.2 0 a) :=
    fun hc a => (Cech.augmentation_eq_finsum (toFamily _ hc.2 0 a)).symm
  -- the cochain of a bounded family of chains
  have hB : ∀ (m : ℤ) (b : ∀ p, Cech.Family ι P p),
      (∀ p : ℕ, Cech.IsFamilyOfDegree T reg (m + p) (b p)) → IsCechCochain S V m (ofFamily b) := by
    refine fun m b hb => ⟨fun p J => (hS _ _ _).2 fun a => hb p a J, fun a => ?_⟩
    obtain ⟨N, hN⟩ := Cech.exists_forall_eq_zero hT m b hb a
    refine Set.Finite.subset ((Finset.range N).sigma fun p => (b p a).support).finite_toSet
      fun σ hσ' => Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_range.2 (not_le.1 fun h => ?_),
        Finsupp.mem_support_iff.2 hσ'⟩)
    exact hσ' (by simp [ofFamily, Cech.series, hN σ.1 h])
  have hBC : ∀ (b : ∀ p, Cech.Family ι P p)
      (h : ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | ofFamily b σ.1 σ.2 a ≠ 0}.Finite) (p : ℕ),
      toFamily (ofFamily b) h p = b p :=
    fun b h p => funext fun a => Finsupp.ext fun J => rfl
  have hd_sub : ∀ (ω : Opens X) (q : ℤ) (x y : ∀ a, P a), (∀ a, x a ∈ T ω q a) →
      (∀ a, y a ∈ T ω q a) → d (x - y) = d x - d y := fun ω q x y hx hy => by
    have h := hT.d_add ω q (x - y) y (fun a => sub_mem (hx a) (hy a)) hy
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have hdF : ∀ {m c} (hc : IsCechCochain S V m c),
      cechDifferential d m c = ofFamily fun p a => Cech.mapFamily dep d (toFamily c hc.2 p) a +
        ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a) :=
    fun hc => funext fun p => funext fun J => funext fun a => hd hc p J a
  have hdeg : ∀ {m c} (hc : IsCechCochain S V m c) (p : ℕ),
      Cech.IsFamilyOfDegree T reg (m + 1 + p) fun a => Cech.mapFamily dep d (toFamily c hc.2 p) a +
        ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a) := by
    intro m c hc p a J
    rw [Finsupp.add_apply, Finsupp.smul_apply]
    refine add_mem ?_ (zsmul_mem ?_ _)
    · rw [show m + 1 + (p : ℤ) = m + p + 1 by ring]
      exact (hC hc p).mapFamily hT a J
    · rw [show m + 1 + (p : ℤ) = m + (p + 1 : ℕ) by push_cast; ring]
      exact (Cech.boundary_mapFamily hT hreg (hC hc (p + 1)) a J).2 a
  have hsub : ∀ {m c c'}, IsCechCochain S V m c → IsCechCochain S V m c' →
      IsCechCochain S V m (c - c') := fun hc hc' => ⟨fun p J => (hS _ _ _).2 fun a =>
        sub_mem ((hS _ _ _).1 (hc.1 p J) a) ((hS _ _ _).1 (hc'.1 p J) a),
      fun a => ((hc.2 a).union (hc'.2 a)).subset fun σ hσ' => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hσ' (by simp [h.1, h.2])⟩
  have hCsub : ∀ {m c c'} (hc : IsCechCochain S V m c) (hc' : IsCechCochain S V m c') (p : ℕ)
      (a : α), toFamily (c - c') (hsub hc hc').2 p a =
        toFamily c hc.2 p a - toFamily c' hc'.2 p a :=
    fun hc hc' p a => Finsupp.ext fun J => by simp
  have hsource : IsComplexOn (fun m => {c | IsCechCochain S V m c})
      (fun m => cechDifferential d m) := by
    refine ⟨fun m => ⟨fun p J => (hS _ _ _).2 fun a => zero_mem _, fun a => by simp⟩,
      fun m c hc c' hc' => hsub hc hc', fun m c hc => ?_, fun m c hc c' hc' => ?_,
      fun m c hc => ?_⟩
    · show IsCechCochain S V (m + 1) (cechDifferential d m c)
      rw [hdF hc]
      exact hB _ _ (hdeg hc)
    · refine funext fun p => funext fun J => funext fun a => ?_
      show cechDifferential d m (c - c') p J a =
        cechDifferential d m c p J a - cechDifferential d m c' p J a
      rw [hd (hsub hc hc'), hd hc, hd hc']
      simp only [hCsub hc hc', map_sub, smul_sub, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, Cech.mapFamily_apply hT (hC (hsub hc hc') p),
        Cech.mapFamily_apply hT (hC hc p), Cech.mapFamily_apply hT (hC hc' p)]
      rw [show Cech.series (toFamily (c - c') (hsub hc hc').2 p) J =
          Cech.series (toFamily c hc.2 p) J - Cech.series (toFamily c' hc'.2 p) J from rfl,
        hd_sub (reg p J) (m + p) (Cech.series (toFamily c hc.2 p) J)
          (Cech.series (toFamily c' hc'.2 p) J) (fun a' => hC hc p a' J) fun a' => hC hc' p a' J,
        Pi.sub_apply]
      abel
    · refine funext fun p => funext fun J => funext fun a => ?_
      have hc1 : IsCechCochain S V (m + 1) (cechDifferential d m c) := by
        rw [hdF hc]
        exact hB _ _ (hdeg hc)
      have e : ∀ q, toFamily (cechDifferential d m c) hc1.2 q = fun a =>
          Cech.mapFamily dep d (toFamily c hc.2 q) a +
            ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ q (toFamily c hc.2 (q + 1) a) :=
        fun q => funext fun a => Finsupp.ext fun J => hd hc q J a
      rw [hd hc1, e, e, map_add, map_zsmul, Cech.boundary_boundary, smul_zero, add_zero,
        ← neg_neg (((m + 1).negOnePow : ℤˣ) : ℤ), hneg, Finsupp.add_apply, Finsupp.smul_apply,
        (Cech.boundary_mapFamily hT hreg (hC hc (p + 1)) a J).1,
        Cech.mapFamily_apply hT (hdeg hc p)]
      have hb := fun a' => (Cech.boundary_mapFamily hT hreg (hC hc (p + 1)) a' J).2 a'
      rw [show Cech.series (fun a => Cech.mapFamily dep d (toFamily c hc.2 p) a +
            ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a)) J =
          d (Cech.series (toFamily c hc.2 p) J) + ((m.negOnePow : ℤˣ) : ℤ) •
            fun a' => Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a') J from funext fun a' => by
              rw [Cech.series, Finsupp.add_apply, Finsupp.smul_apply,
                Cech.mapFamily_apply hT (hC hc p)]
              rfl,
        hT.d_add (reg p J) (m + (p + 1 : ℕ)) (d (Cech.series (toFamily c hc.2 p) J))
          (((m.negOnePow : ℤˣ) : ℤ) •
            fun a' => Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a') J) (fun a' => by
          rw [show m + ((p + 1 : ℕ) : ℤ) = m + p + 1 by push_cast; ring]
          exact hT.d_mem (reg p J) (m + p) (Cech.series (toFamily c hc.2 p) J)
            (fun a'' => hC hc p a'' J) a')
          (fun a' => zsmul_mem (hb a') _),
        hT.d_d (reg p J) (m + p) (Cech.series (toFamily c hc.2 p) J) (fun a'' => hC hc p a'' J),
        hT.d_zsmul (reg p J) (m + (p + 1 : ℕ)) _ hb]
      simp
  have htarget : IsComplexOn (S U) (fun _ => d) :=
    ⟨fun q => (hS U q _).2 fun a => zero_mem _,
      fun q x hx y hy => (hS U q _).2 fun a => sub_mem ((hS U q x).1 hx a) ((hS U q y).1 hy a),
      fun q x hx => (hS U _ _).2 (hT.d_mem U q x ((hS U q x).1 hx)),
      fun q x hx y hy => hd_sub U q x y ((hS U q x).1 hx) ((hS U q y).1 hy),
      fun q x hx => hT.d_d U q x ((hS U q x).1 hx)⟩
  refine ⟨hsource, htarget, fun m c hc => (hS U m _).2 fun a => ?_,
    fun m c hc c' hc' => funext fun a => ?_, fun m c hc => funext fun a => ?_,
    fun m x hx hdx => ?_, fun m c hc hdc y hy hcy => ?_⟩
  · refine finsum_induction _ (zero_mem (T U m a)) (fun _ _ => add_mem) fun j => ?_
    have hj := (hS _ _ _).1 (hc.1 0 fun _ => j) a
    rw [Nat.cast_zero, add_zero] at hj
    exact hT.mono (htop fun _ => j) m a hj
  · show cechAugmentation (c - c') a = cechAugmentation c a - cechAugmentation c' a
    rw [haug (hsub hc hc'), haug hc, haug hc', hCsub hc hc', map_sub]
  · calc cechAugmentation (cechDifferential d m c) a
        = ∑ᶠ j : ι, (Cech.mapFamily dep d (toFamily c hc.2 0) a +
            ((m.negOnePow : ℤˣ) : ℤ) • Cech.boundary ℤ 0 (toFamily c hc.2 1 a)) (fun _ => j) :=
          finsum_congr fun j => hd hc 0 _ a
      _ = d (fun a' => Cech.augmentation ℤ (toFamily c hc.2 0 a')) a := by
          rw [← Cech.augmentation_eq_finsum, map_add, map_zsmul, Cech.augmentation_boundary,
            smul_zero, add_zero,
            (Cech.augmentation_mapFamily hT htop (q := m) (by simpa using hC hc 0) a).1]
      _ = d (cechAugmentation c) a := by rw [funext fun a' => (haug hc a').symm]
  · obtain ⟨b, hb, hbc, hbx⟩ := Cech.exists_cone_primitive hT hreg htop hx₁ hx₀ hsurj (m + 1)
      _ (hσ (m + 1)) (fun _ => (0 : Cech.Family ι P _)) (fun p a J => by simp [zero_mem])
      (fun p a => by
        ext J
        rw [Finsupp.add_apply, Cech.mapFamily_apply hT
          (reg := reg) (q := m + 1) (fun a J => by simp [zero_mem]),
          show Cech.series (0 : Cech.Family ι P p) J = 0 from rfl, hT.d_zero U]
        simp)
      x (by simpa using (hS U m x).1 hx) fun a => by simp [hdx]
    simp only [add_sub_cancel_right] at hb
    have hc := hB m b hb
    refine ⟨ofFamily b, hc, funext fun p => funext fun J => funext fun a => ?_,
      0, (hS U _ _).2 fun a => zero_mem _, ?_⟩
    · rw [hd hc, hBC, hBC, ← hneg, hbc]
      rfl
    · rw [hT.d_zero U, sub_eq_zero]
      exact funext fun a => by rw [haug hc, hBC, hbx]
  · obtain ⟨b, hb, hbc, -⟩ := Cech.exists_cone_primitive hT hreg htop hx₁ hx₀ hsurj m
      _ (hσ m) (fun p => toFamily c hc.2 p) (hC hc)
      (fun p a => Finsupp.ext fun J => by rw [← hd hc, hdc]; rfl)
      y ((hS U _ _).1 hy) fun a => by rw [← haug hc, hcy]
    have hc' := hB (m - 1) b hb
    refine ⟨ofFamily b, hc', funext fun p => funext fun J => funext fun a => ?_⟩
    rw [hd hc', hBC, hBC, ← hneg (m - 1), sub_add_cancel, hbc]
    rfl

/-- The augmented Čech complex of zero groups is exact. -/
theorem Cech.exact_bot {ι V : Type*} [AddCommGroup V] :
    (∀ (p : ℕ) (f : Chain ι V (p + 1)), (∀ J, f J ∈ (⊥ : AddSubgroup V)) → boundary ℤ p f = 0 →
      ∃ g : Chain ι V (p + 2), (∀ J, g J ∈ (⊥ : AddSubgroup V)) ∧ boundary ℤ (p + 1) g = f) ∧
    (∀ f : Chain ι V 0, (∀ J, f J ∈ (⊥ : AddSubgroup V)) → augmentation ℤ f = 0 →
      ∃ g : Chain ι V 1, (∀ J, g J ∈ (⊥ : AddSubgroup V)) ∧ boundary ℤ 0 g = f) ∧
    ∀ y ∈ (⊥ : AddSubgroup V), ∃ g : Chain ι V 0,
      (∀ J, g J ∈ (⊥ : AddSubgroup V)) ∧ augmentation ℤ g = y :=
  ⟨fun _ _ hf _ => ⟨0, fun _ => rfl, by rw [map_zero]; exact (Finsupp.ext hf).symm⟩,
    fun _ hf _ => ⟨0, fun _ => rfl, by rw [map_zero]; exact (Finsupp.ext hf).symm⟩,
    fun _ hy => ⟨0, fun _ => rfl, by rw [map_zero]; exact hy.symm⟩⟩

open WeissDescent in
/-- **A criterion for Weiss descent of formal series.**  A precosheaf of complexes of formal series,
cut out degree by degree, with degrees bounded above and a differential that does not lower the
degree of the terms, satisfies descent when for every Weiss cover the augmented Čech complexes of
the coefficients are exact. -/
theorem satisfiesWeissDescent_of_exact {X : Type w} [TopologicalSpace X] {P : ℕ → Type v}
    [∀ j, AddCommGroup (P j)] {S : Opens X → ℤ → Set (∀ j, P j)} {d : (∀ j, P j) → ∀ j, P j}
    {T : Opens X → ℤ → ∀ j, AddSubgroup (P j)} {dep : ℕ → Finset ℕ}
    (hT : Cech.IsLocallyFiniteComplex T dep d) (hdep : ∀ j, ∀ i ∈ dep j, i ≤ j)
    (hS : ∀ U q x, x ∈ S U q ↔ ∀ j, x j ∈ T U q j)
    (hexact : ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V → ∀ q j,
      (∀ (p : ℕ) (f : Cech.Chain ι (P j) (p + 1)), (∀ J, f J ∈ T (⨅ i, V (J i)) q j) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι (P j) (p + 2),
          (∀ J, g J ∈ T (⨅ i, V (J i)) q j) ∧ Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι (P j) 0, (∀ J, f J ∈ T (⨅ i, V (J i)) q j) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι (P j) 1,
          (∀ J, g J ∈ T (⨅ i, V (J i)) q j) ∧ Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ T U q j, ∃ g : Cech.Chain ι (P j) 0,
        (∀ J, g J ∈ T (⨅ i, V (J i)) q j) ∧ Cech.augmentation ℤ g = y) :
    SatisfiesWeissDescent S d := by
  have hmem {U q} {x : ∀ j, P j} (k) (hx : ∀ j, x j ∈ T U q j) : ∀ j, truncate k x j ∈ T U q j :=
    fun j => by
      unfold truncate
      split_ifs
      exacts [hx j, zero_mem _]
  have hcongr {U q} {x : ∀ j, P j} (k) (hx : ∀ j, x j ∈ T U q j) :
      truncate k (d (truncate k x)) = truncate k (d x) := funext fun j => by
    unfold truncate
    split_ifs with hj
    · exact hT.d_congr U q _ _ (hmem k hx) hx j fun i hi => if_pos ((hdep j i hi).trans_lt hj)
    · rfl
  refine ⟨fun k => ?_, fun U q x => ⟨fun hx k => (hS U q _).2 (hmem k ((hS U q x).1 hx)), fun hx =>
    (hS U q x).2 fun j => by simpa [truncate] using (hS U q _).1 (hx (j + 1)) j⟩,
    fun U q x hx k => (hcongr k ((hS U q x).1 hx)).symm⟩
  -- the truncated series are cut out degree by degree as well
  have hle {U q j x} (hx : x ∈ if j < k then T U q j else ⊥) : x ∈ T U q j := by
    split_ifs at hx
    exacts [hx, (AddSubgroup.mem_bot.1 hx) ▸ zero_mem _]
  have hmem' {U q} {x : ∀ j, P j} (hx : ∀ j, x j ∈ T U q j) (j) :
      truncate k x j ∈ if j < k then T U q j else ⊥ := by
    unfold truncate
    split_ifs
    exacts [hx j, zero_mem _]
  have hS' (U q) (x : ∀ j, P j) :
      x ∈ truncate k '' S U q ↔ ∀ j, x j ∈ if j < k then T U q j else ⊥ := by
    refine ⟨?_, fun hx => ⟨x, (hS U q x).2 fun j => hle (hx j), funext fun j => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hmem' ((hS U q y).1 hy)
    · have := hx j
      unfold truncate
      split_ifs at this ⊢
      exacts [rfl, (AddSubgroup.mem_bot.1 this).symm]
  refine (SeriesDescent.isCosheaf_iff (s := Finset.range k) fun U q x hx j hj => ?_).2
    (satisfiesSeriesDescent_of_exact (T := fun U q j => if j < k then T U q j else ⊥) (dep := dep)
      { mono := fun h q j => ?_
        bound := fun j => ?_
        d_mem := fun U q x hx => hmem' (hT.d_mem U q x fun j => hle (hx j))
        d_add := fun U q x y hx hy => ?_
        d_congr := fun U q x y hx hy j h => ?_
        d_d := fun U q x hx => ?_ } hS' fun U ι V hV q j => ?_)
  · simpa [mt Finset.mem_range.2 hj] using (hS' U q x).1 hx j
  · split_ifs
    exacts [hT.mono h q j, le_rfl]
  · obtain ⟨N, hN⟩ := hT.bound j
    exact ⟨N, fun U q hq => by rw [hN U q hq, ite_self]⟩
  · rw [hT.d_add U q x y (fun j => hle (hx j)) fun j => hle (hy j)]
    funext j
    simp only [truncate, Pi.add_apply]
    split_ifs <;> simp
  · unfold truncate
    rw [hT.d_congr U q x y (fun j => hle (hx j)) (fun j => hle (hy j)) j h]
  · rw [hcongr k (hT.d_mem U q x fun j => hle (hx j)), hT.d_d U q x fun j => hle (hx j)]
    funext j
    simp [truncate]
  · by_cases hj : j < k
    · simpa only [if_pos hj] using hexact U ι V hV q j
    · simpa only [if_neg hj] using Cech.exact_bot
