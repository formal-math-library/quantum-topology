/-
The residue theorem on a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Change
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness

/-!
# The residue theorem

The bounded adeles are nearly stable under the field; their residue is the sum of the residues at
the places.  Together with the diagonal, which is stable, they have finite codimension in the
adeles, which are stable, and they meet the diagonal in the constants; so the sum is zero.

## Main results

* `CurveField.finite_setOf_placeResidue_ne_zero`, `CurveField.finsum_placeResidue_eq_zero`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The bounded adeles supported on a set of places. -/
def supportedBounded (T : Set (Place k K)) : Submodule k (Place k K → K) where
  carrier := {a | ∀ x, a x ∈ x.ring ∧ (x ∉ T → a x = 0)}
  add_mem' ha hb x := ⟨add_mem (ha x).1 (hb x).1, fun h => by
    rw [Pi.add_apply, (ha x).2 h, (hb x).2 h, add_zero]⟩
  zero_mem' x := ⟨zero_mem x.ring, fun _ => rfl⟩
  smul_mem' c a ha x := ⟨(regular x).smul_mem c (ha x).1, fun h => by
    rw [Pi.smul_apply, (ha x).2 h, smul_zero]⟩

/-- Membership in the bounded adeles supported on a set. -/
theorem mem_supportedBounded {T : Set (Place k K)} {a : Place k K → K} :
    a ∈ supportedBounded T ↔ ∀ x, a x ∈ x.ring ∧ (x ∉ T → a x = 0) :=
  Iff.rfl

variable [IsAlgClosed k] [IsCurveField k K]

open scoped Classical in
/-- The bounded adeles supported on a set of places are nearly stable under the field. -/
theorem isNearlyStable_supportedBounded (T : Set (Place k K)) :
    IsNearlyStable K (supportedBounded T) := fun r => by
  set A := supportedBounded T
  set P := (finite_setOf_notMem (k := k) r).toFinset.filter (· ∈ T)
  let ev : ∀ x : Place k K, A →ₗ[k] regular x := fun x =>
    ((LinearMap.proj x : (Place k K → K) →ₗ[k] K) ∘ₗ A.subtype).codRestrict (regular x)
      fun a => (a.2 x).1
  have hle : ∀ x ∈ P, regular x ≤ A.comap (LinearMap.single k (fun _ => K) x) :=
    fun x hx f hf y => by
      rcases eq_or_ne y x with rfl | hy
      · exact ⟨by simpa using hf, fun h => absurd (Finset.mem_filter.1 hx).2 h⟩
      · simp [hy, zero_mem y.ring]
  let ψ : {x // x ∈ P} → A →ₗ[k] (Place k K → K) ⧸ A := fun x =>
    (Submodule.mapQ (regular x.1) A (LinearMap.single k (fun _ => K) x.1) (hle x.1 x.2) ∘ₗ
      ((regular x.1).mkQ ∘ₗ mulOp K r ∘ₗ (regular x.1).subtype)) ∘ₗ ev x.1
  have hψ : ∀ s : Finset {x // x ∈ P}, (∑ x ∈ s, ψ x).HasFiniteRange := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (((isNearlyStable_regular x.1 r).comp_left _).comp_right _).add ih
  have heq : A.mkQ ∘ₗ mulOp _ r ∘ₗ A.subtype = ∑ x, ψ x := by
    refine LinearMap.ext fun a => ?_
    have hrhs : (∑ x, ψ x) a =
        A.mkQ (∑ x : {x // x ∈ P}, (Pi.single x.1 (r * a.1 x.1) : Place k K → K)) := by
      rw [map_sum, LinearMap.sum_apply]
      rfl
    rw [hrhs]
    refine (Submodule.Quotient.eq A).2 fun y => ?_
    have hsum : (∑ x : {x // x ∈ P}, (Pi.single x.1 (r * a.1 x.1) : Place k K → K)) y =
        if y ∈ P then r * a.1 y else 0 := by
      rw [Finset.sum_apply, Finset.sum_coe_sort P fun x => (Pi.single x (r * a.1 x) : _ → K) y]
      simp only [Pi.single_apply, Finset.sum_ite_eq]
    rw [Pi.sub_apply, hsum]
    split_ifs with hy
    · simp [zero_mem y.ring]
    · rw [sub_zero]
      change r * a.1 y ∈ y.ring ∧ (y ∉ T → r * a.1 y = 0)
      refine ⟨?_, fun h => by rw [(a.2 y).2 h, mul_zero]⟩
      by_cases hr : r ∈ y.ring
      · exact mul_mem hr (a.2 y).1
      · rw [(a.2 y).2 fun h => hy (Finset.mem_filter.2
          ⟨(finite_setOf_notMem r).mem_toFinset.2 hr, h⟩), mul_zero]
        exact zero_mem y.ring
  rw [heq]
  exact hψ _

open scoped Classical in
/-- The residue of the adeles on finitely many places is the sum of the residues. -/
theorem residue_supportedBounded (S : Finset (Place k K)) (f g : K) :
    residue (supportedBounded (S : Set (Place k K))) f g =
      ∑ x ∈ S, residue (regular x) f g := by
  induction S using Finset.induction with
  | empty =>
    have : supportedBounded ((∅ : Finset (Place k K)) : Set (Place k K)) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun a ha => funext fun x => (ha x).2 (by simp)
    rw [this, Finset.sum_empty, residue_eq_zero_of_finiteDimensional]
  | insert x S hx ih =>
    let e : K →ₗ[K] Place k K → K := LinearMap.single K (fun _ => K) x
    have hA := (isNearlyStable_regular x).map e
    have hsup : (regular x).map (e.restrictScalars k) ⊔
        supportedBounded (S : Set (Place k K)) = supportedBounded (insert x S : Finset _) := by
      refine le_antisymm (sup_le ?_ fun a ha y => ⟨(ha y).1, fun h => (ha y).2 fun h' =>
        h (Finset.mem_insert_of_mem h')⟩) fun a ha => ?_
      · rintro _ ⟨f, hf, rfl⟩ y
        rcases eq_or_ne y x with rfl | hy
        · exact ⟨by simpa [e] using hf, fun h => absurd (Finset.mem_insert_self y S) h⟩
        · simp [e, hy, zero_mem y.ring]
      · refine Submodule.mem_sup.2 ⟨_, ⟨a x, (ha x).1, rfl⟩, a - Pi.single x (a x), fun y => ?_, ?_⟩
        · rcases eq_or_ne y x with rfl | hy
          · simp [zero_mem y.ring]
          · simp only [Pi.sub_apply, Pi.single_eq_of_ne hy, sub_zero]
            exact ⟨(ha y).1, fun h => (ha y).2 fun h' =>
              h ((Finset.mem_insert.1 h').resolve_left hy)⟩
        · simp [e]
    have hdisj : Disjoint ((regular x).map (e.restrictScalars k))
        (supportedBounded (S : Set (Place k K))) := Submodule.disjoint_def.2 fun a ha ha' => by
      obtain ⟨f, -, rfl⟩ := ha
      have := (ha' x).2 hx
      simp only [e, LinearMap.coe_restrictScalars, LinearMap.coe_single, Pi.single_eq_same] at this
      simp [this]
    rw [(residue_add_of_disjoint hsup hdisj hA (isNearlyStable_supportedBounded _) f g).2,
      residue_map e (Pi.single_injective (M := fun _ => K) x) (isNearlyStable_regular x), ih, Finset.sum_insert hx]

open scoped Classical in
/-- The bounded adeles are nearly stable, with residue the sum of the residues at the poles. -/
theorem residue_boundedAdeles {S : Finset (Place k K)} {f g : K}
    (hoff : ∀ x ∉ S, f ∈ x.ring ∧ g ∈ x.ring) :
    IsNearlyStable K (boundedAdeles (regular : Place k K → Submodule k K)) ∧
      residue (boundedAdeles (regular : Place k K → Submodule k K)) f g =
        ∑ x ∈ S, residue (regular x) f g := by
  rw [← residue_supportedBounded]
  set A₀ := boundedAdeles (regular : Place k K → Submodule k K)
  have hA : IsNearlyStable K (supportedBounded (S : Set (Place k K))) :=
    isNearlyStable_supportedBounded _
  have hA' : IsNearlyStable K (supportedBounded ((S : Set (Place k K))ᶜ)) :=
    isNearlyStable_supportedBounded _
  have hsup : supportedBounded (S : Set (Place k K)) ⊔ supportedBounded ((S : Set (Place k K))ᶜ)
      = A₀ := by
    refine le_antisymm (sup_le (fun a ha => mem_boundedAdeles.2 fun x => (ha x).1)
      fun a ha => mem_boundedAdeles.2 fun x => (ha x).1) fun a ha => ?_
    have hmem := mem_boundedAdeles.1 ha
    refine Submodule.mem_sup.2 ⟨fun x => if x ∈ S then a x else 0, fun x => ?_,
      fun x => if x ∈ S then 0 else a x, fun x => ?_, funext fun x => ?_⟩
    · by_cases hx : x ∈ S <;> simp [hx, zero_mem x.ring, mem_regular.1 (hmem x)]
    · by_cases hx : x ∈ S <;> simp [hx, zero_mem x.ring, mem_regular.1 (hmem x)]
    · by_cases hx : x ∈ S <;> simp [hx]
  have hdisj : Disjoint (supportedBounded (S : Set (Place k K)))
      (supportedBounded ((S : Set (Place k K))ᶜ)) :=
    Submodule.disjoint_def.2 fun a ha ha' => funext fun x => by
      by_cases hx : x ∈ S
      · exact (ha' x).2 fun h => h hx
      · exact (ha x).2 hx
  obtain ⟨hA₀, h₀⟩ := residue_add_of_disjoint hsup hdisj hA hA' f g
  have hstab : ∀ r ∈ ({f, g} : Set K), ∀ a ∈ supportedBounded ((S : Set (Place k K))ᶜ),
      r • a ∈ supportedBounded ((S : Set (Place k K))ᶜ) := fun r hr a ha x => by
    refine ⟨?_, fun h => by rw [Pi.smul_apply, (ha x).2 h, smul_zero]⟩
    by_cases hx : x ∈ S
    · simp [(ha x).2 fun h => h hx, zero_mem x.ring]
    · exact mul_mem (by rcases hr with rfl | rfl; exacts [(hoff x hx).1, (hoff x hx).2]) (ha x).1
  rw [residue_eq_zero_of_stable (hstab f (Or.inl rfl)) (hstab g (Or.inr rfl)), add_zero] at h₀
  exact ⟨hA₀, h₀⟩

/-- **The residue on the bounded adeles is zero.** -/
theorem residue_boundedAdeles_eq_zero (f g : K) :
    residue (boundedAdeles (regular : Place k K → Submodule k K)) f g = 0 := by
  classical
  obtain ⟨hA₀, -⟩ := residue_boundedAdeles (f := f) (g := g)
    (S := ((finite_setOf_notMem (k := k) f).union (finite_setOf_notMem g)).toFinset)
    fun x hx => by simpa using hx
  set A₀ := boundedAdeles (regular : Place k K → Submodule k K)
  set D := (diag k K K).range
  have hD : ∀ r : K, ∀ a ∈ D, r • a ∈ D := fun r a ⟨v, hv⟩ => hv ▸ ⟨r • v, rfl⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((A₀ ⊓ D).comap D.subtype)
  set D' := C.map D.subtype
  have hD'D : D' ≤ D := Submodule.map_subtype_le D C
  have hint : FiniteDimensional k ((A₀ ⊓ D).comap D.subtype) := by
    have h1 : A₀ ⊓ D ≤ (k ∙ (diag k K K 1)) := fun a ⟨ha, ⟨v, hv⟩⟩ => by
      have hv0 : v ∈ H0 (regular : Place k K → Submodule k K) :=
        mem_H0.2 fun x => by simpa [← hv] using mem_boundedAdeles.1 ha x
      rw [H0_regular, Submodule.mem_span_singleton] at hv0
      obtain ⟨c, rfl⟩ := hv0
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [← hv, map_smul]⟩
    have := Submodule.finiteDimensional_of_le h1
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe inf_le_right).symm
  have : FiniteDimensional k (D ⧸ D'.comap D.subtype) := by
    rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype D)]
    exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl C _ hC.symm).symm
  have hDn : IsNearlyStable K D := isNearlyStable_of_stable hD
  have hD' : IsNearlyStable K D' := IsNearlyStable.of_le hD'D hDn
  have hresD' : residue D' f g = 0 := by
    rw [← (residue_eq_of_le hD'D hD' f g).2]
    exact residue_eq_zero_of_stable (hD f) (hD g)
  have hsup' : A₀ ⊔ D' = principalPart (regular : Place k K → Submodule k K) := by
    refine le_antisymm (sup_le_sup_left hD'D A₀) (sup_le le_sup_left ?_)
    calc D = (⊤ : Submodule k D).map D.subtype := by simp
      _ = ((A₀ ⊓ D).comap D.subtype).map D.subtype ⊔ D' := by
        rw [← hC.sup_eq_top, Submodule.map_sup]
      _ ≤ A₀ ⊔ D' :=
        sup_le_sup_right (le_trans (Submodule.map_comap_le _ _) inf_le_left) D'
  have hdisj' : Disjoint A₀ D' := Submodule.disjoint_def.2 fun a ha ha' => by
    obtain ⟨c, hc, rfl⟩ := ha'
    have := Submodule.disjoint_def.1 hC.disjoint c ⟨ha, c.2⟩ hc
    simp [this]
  obtain ⟨hP, hresP⟩ := residue_add_of_disjoint hsup' hdisj' hA₀ hD' f g
  have : FiniteDimensional k (adeles (regular : Place k K → Submodule k K) ⧸
      (principalPart regular).comap (adeles (regular : Place k K → Submodule k K)).subtype) :=
    finiteDimensional_H1_regular
  have hfin := (residue_eq_of_le (principalPart_le_adeles isLatticeFamily_regular) hP f g).2
  have hAd : ∀ r : K, ∀ a ∈ adeles (regular : Place k K → Submodule k K),
      r • a ∈ adeles (regular : Place k K → Submodule k K) := fun r a ha =>
    ((finite_setOf_notMem r).union ha).subset fun x hx => by
      by_contra h
      exact hx (mem_regular.2 (mul_mem (not_not.1 fun h' => h (Or.inl h'))
        (mem_regular.1 (not_not.1 fun h' => h (Or.inr h')))))
  rw [residue_eq_zero_of_stable (hAd f) (hAd g), hresP, hresD', add_zero] at hfin
  exact hfin.symm

/-- **The residue theorem for `f dg`.** -/
theorem finsum_residue_regular_eq_zero (f g : K) :
    ∑ᶠ x : Place k K, residue (regular x) f g = 0 := by
  set S := ((finite_setOf_notMem (k := k) f).union (finite_setOf_notMem g)).toFinset
  have hoff : ∀ x ∉ S, f ∈ x.ring ∧ g ∈ x.ring := fun x hx => by simpa [S] using hx
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx =>
    by_contra fun h => hx (residue_regular_eq_zero (hoff x h).1 (hoff x h).2),
    ← (residue_boundedAdeles hoff).2, residue_boundedAdeles_eq_zero]

variable [CharZero k]

/-- A differential has residue zero at almost every place. -/
theorem finite_setOf_placeResidue_ne_zero (ω : Ω[K⁄k]) :
    {x : Place k K | placeResidue x ω ≠ 0}.Finite := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1
    (span_D_eq_top ht ▸ Submodule.mem_top : ω ∈ Submodule.span K {D k K t})
  refine ((finite_setOf_notMem f).union (finite_setOf_notMem t)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (by rw [placeResidue_smul_D, residue_regular_eq_zero h.1 h.2])

/-- **The residues of a differential add up to zero.** -/
theorem finsum_placeResidue_eq_zero (ω : Ω[K⁄k]) :
    ∑ᶠ x : Place k K, placeResidue x ω = 0 := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1
    (span_D_eq_top ht ▸ Submodule.mem_top : ω ∈ Submodule.span K {D k K t})
  simp only [placeResidue_smul_D]
  exact finsum_residue_regular_eq_zero f t

end CurveField
