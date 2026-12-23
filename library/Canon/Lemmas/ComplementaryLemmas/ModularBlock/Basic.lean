import Canon.RepresentationTheory.Modular.Block
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup

/-!
# Groups with a single block

Let `K` be a field of characteristic `p` and `G` a finite group with a normal `p`-subgroup that
contains its centraliser.  Then `1` is the only block idempotent of `K[G]`.  For every finite group
for which this holds the Sylow `p`-subgroups are the defect groups of this block.

## Main results

* `ComplementaryLemmas.ModularBlock.isBlockIdempotent_one`
* `ComplementaryLemmas.ModularBlock.isDefectGroup_one`, `exists_eq_conj_smul`
-/

noncomputable section

open MonoidAlgebra

namespace ComplementaryLemmas.ModularBlock

variable {p : ℕ} [Fact p.Prime]

/-- If a `p`-group acts on a finite set without fixed points, then the sum of an invariant function
with values of order `p` is zero. -/
theorem sum_eq_zero {P X A : Type*} [Group P] [MulAction P X] [Fintype X] [AddCommMonoid A]
    (hP : IsPGroup p P) (hA : ∀ a : A, p • a = 0) (hX : ∀ x : X, ∃ g : P, g • x ≠ x) {f : X → A}
    (hf : ∀ (g : P) (x : X), f (g • x) = f x) : ∑ x, f x = 0 := by
  classical
  refine (Finset.sum_comp (fun a => a) f).trans (Finset.sum_eq_zero fun a _ => ?_)
  let S : SubMulAction P X := ⟨{x | f x = a}, fun g x hx => (hf g x).trans hx⟩
  have : IsEmpty (MulAction.fixedPoints P S) := ⟨fun x => by
    obtain ⟨g, hg⟩ := hX x.1.1
    exact hg (congrArg Subtype.val (x.2 g))⟩
  have h1 := hP.card_modEq_card_fixedPoints S
  rw [Nat.card_of_isEmpty (α := MulAction.fixedPoints P S)] at h1
  obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.1 h1
  have h2 : (Finset.univ.filter fun x => f x = a).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h2, hc, mul_comm, mul_nsmul, hA]

/-- In a ring of characteristic `p`, every element `e ≠ 0` has a multiple `a e ≠ 0` that is fixed
by a given finite `p`-group of units. -/
theorem exists_mul_ne_zero {A P : Type*} [Ring A] [CharP A p] [Group P] [Finite P]
    (hP : IsPGroup p P) (u : P →* A) {e : A} (he : e ≠ 0) :
    ∃ a : A, a * e ≠ 0 ∧ ∀ g, u g * (a * e) = a * e := by
  let : Algebra (ZMod p) A := ZMod.algebra A p
  let M : Submodule (ZMod p) A := Submodule.span (ZMod p) (Set.range fun g => u g * e)
  have hM : ∀ x ∈ M, ∃ a, x = a * e := fun x hx => by
    refine Submodule.span_induction ?_ ⟨0, (zero_mul e).symm⟩ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      exact ⟨u g, rfl⟩
    · rintro _ _ - - ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, (add_mul a b e).symm⟩
    · rintro c _ - ⟨a, rfl⟩
      exact ⟨c • a, (smul_mul_assoc c a e).symm⟩
  have hu : ∀ g, ∀ x ∈ M, u g * x ∈ M := fun g x hx => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp [mul_assoc]⟩
    · rw [mul_zero]
      exact M.zero_mem
    · rintro x y - - hx hy
      rw [mul_add]
      exact M.add_mem hx hy
    · rintro c x - hx
      rw [mul_smul_comm]
      exact M.smul_mem c hx
  have heM : e ∈ M := Submodule.subset_span ⟨1, by simp⟩
  let : MulAction P M :=
    { smul := fun g x => ⟨u g * x, hu g x x.2⟩
      one_smul := fun x => Subtype.ext (by
        show u 1 * (x : A) = x
        rw [map_one, one_mul])
      mul_smul := fun g h x => Subtype.ext (by
        show u (g * h) * (x : A) = u g * (u h * x)
        rw [map_mul, mul_assoc]) }
  have : Module.Finite (ZMod p) M := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite M := Module.finite_of_finite (ZMod p)
  have : Nontrivial M := ⟨⟨⟨e, heM⟩, 0, fun h => he (congrArg Subtype.val h)⟩⟩
  have hdvd : p ∣ Nat.card M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p)).ne'
  obtain ⟨x, hx, hx0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hdvd (a := 0)
    fun g => Subtype.ext (mul_zero (u g))
  obtain ⟨a, ha⟩ := hM x x.2
  refine ⟨a, ?_, fun g => ?_⟩
  · rw [← ha]
    exact fun h => hx0 (Subtype.ext h.symm)
  · rw [← ha]
    exact congrArg Subtype.val (hx g)

/-- A product in the group algebra of a finite group as a sum over the group. -/
theorem mul_eq_sum {G R : Type*} [Group G] [Fintype G] [CommRing R] (f w : MonoidAlgebra R G) :
    f * w = ∑ g : G, f.coeff g • (single g 1 * w) := by
  have h (g : G) : f.coeff g • (single g 1 * w) = single g (f.coeff g) * w := by
    rw [← smul_mul_assoc, smul_single, smul_eq_mul, mul_one]
  simp only [h, ← Finset.sum_mul]
  congr 1
  conv_lhs => rw [← sum_coeff_single f]
  exact Finsupp.sum_fintype _ _ fun _ => single_zero _

variable {G K : Type*} [Group G] [Finite G] [Field K] [CharP K p]

/-- A central element acts on the vectors fixed by a normal `p`-subgroup `P` that contains its
centraliser as the sum of its coefficients on `P`. -/
theorem mul_eq_smul {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    (hc : Subgroup.centralizer (P : Set G) ≤ P) {f w : MonoidAlgebra K G} (hf : IsMulCentral f)
    (hw : ∀ g ∈ P, single g 1 * w = w) : f * w = (∑ᶠ g : P, f.coeff g) • w := by
  classical
  have := Fintype.ofFinite G
  have h1 : ∀ x y : G, f.coeff (x * y * x⁻¹) = f.coeff y := fun x y => by
    have h := congrArg (fun z => z.coeff (x * y)) (hf.comm (single x (1 : K))).eq
    simpa [coeff_single_mul_apply, coeff_mul_single_apply] using h
  have h3 : ∀ y : G, ∀ g ∈ P, single (y * g) (1 : K) * w = single y 1 * w := fun y g hg => by
    rw [← one_mul (1 : K), ← single_mul_single, mul_assoc, one_mul, hw g hg]
  let : MulAction P {y : G // y ∉ P} :=
    { smul := fun g y => ⟨g * y * g⁻¹, fun h => y.2 (by
        have := Subgroup.Normal.conj_mem ‹P.Normal› _ h (g⁻¹ : G)
        simpa [mul_assoc] using this)⟩
      one_smul := fun y => Subtype.ext (by
        show ((1 : P) : G) * y * ((1 : P) : G)⁻¹ = y
        simp)
      mul_smul := fun g h y => Subtype.ext (by
        show ((g * h : P) : G) * y * ((g * h : P) : G)⁻¹ = g * (h * y * (h : G)⁻¹) * (g : G)⁻¹
        simp [mul_assoc]) }
  have h5 : ∑ y : {y : G // y ∉ P}, f.coeff y • (single (y : G) 1 * w) = 0 := by
    refine sum_eq_zero hP (fun a => ?_) (fun y => ?_) fun g y => ?_
    · rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
    · by_contra! h
      refine y.2 (hc (Subgroup.mem_centralizer_iff.2 fun g hg => ?_))
      exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (h ⟨g, hg⟩))
    · show f.coeff ((g : G) * y * (g : G)⁻¹) • (single ((g : G) * y * (g : G)⁻¹) 1 * w) = _
      rw [h1, show (g : G) * y * (g : G)⁻¹ = y * ((y : G)⁻¹ * g * y * (g : G)⁻¹) by group,
        h3 _ _ (P.mul_mem (by
          simpa using Subgroup.Normal.conj_mem ‹P.Normal› _ g.2 (y : G)⁻¹) (P.inv_mem g.2))]
  rw [mul_eq_sum, ← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ P), h5, add_zero,
    finsum_eq_sum_of_fintype, Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ => by rw [hw g g.2]

/-- **A single block**: if a finite group has a normal `p`-subgroup that contains its centraliser,
then its group algebra in characteristic `p` has a single block. -/
theorem isBlockIdempotent_one {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    (hc : Subgroup.centralizer (P : Set G) ≤ P) :
    IsBlockIdempotent (1 : MonoidAlgebra K G) where
  isIdempotentElem := .one
  isMulCentral := Set.one_mem_center
  ne_zero := one_ne_zero
  eq_zero_or_eq f hf hfc _ := by
    have : CharP (MonoidAlgebra K G) p := charP_of_injective_algebraMap
      (algebraMap K (MonoidAlgebra K G)).injective p
    have key : ∀ e : MonoidAlgebra K G, IsIdempotentElem e → IsMulCentral e → e ≠ 0 →
        ∑ᶠ g : P, e.coeff g = 1 := fun e he hec he0 => by
      obtain ⟨a, ha, hu⟩ := exists_mul_ne_zero hP ((of K G).comp P.subtype) he0
      have h1 := mul_eq_smul hP hc hec (w := a * e) fun g hg => hu ⟨g, hg⟩
      rw [← mul_assoc, (hec.comm a).eq, mul_assoc, he.eq] at h1
      have h2 : (1 - ∑ᶠ g : P, e.coeff g) • (a * e) = 0 := by
        rw [sub_smul, one_smul, ← h1, sub_self]
      exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right ha)).symm
    by_contra! h
    have h1 := key f hf hfc h.1
    have h2 := key (1 - f) hf.one_sub ((Subring.center _).sub_mem (Subring.center _).one_mem hfc)
      (sub_ne_zero.2 h.2.symm)
    have h3 : ∑ᶠ g : P, (1 : MonoidAlgebra K G).coeff g = 1 := by
      rw [finsum_eq_single _ 1 fun g hg => ?_]
      · simp [one_def]
      · have hg1 : (g : G) ≠ 1 := fun h => hg (Subtype.ext h)
        rw [one_def, coeff_single, Finsupp.single_eq_of_ne hg1]
    simp only [coeff_sub, Finsupp.sub_apply] at h2
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), h1, h3, sub_self] at h2
    exact zero_ne_one h2

/-- The group algebra of a finite `p`-group in characteristic `p` has a single block. -/
theorem isBlockIdempotent_one_of_isPGroup (hG : IsPGroup p G) :
    IsBlockIdempotent (1 : MonoidAlgebra K G) :=
  isBlockIdempotent_one (P := ⊤) (hG.to_subgroup ⊤) le_top

section DefectGroup

/-- The classes of `G × G` modulo the diagonal of `D`. -/
def diagonalQuotient {G : Type*} [Group G] (D : Subgroup G) :
    (G × G) ⧸ D.map ((MonoidHom.id G).prod (MonoidHom.id G)) ≃ G × (G ⧸ D) where
  toFun := Quotient.lift (fun gh : G × G => (gh.1 * gh.2⁻¹, (gh.2 : G ⧸ D))) fun a b hab => by
    obtain ⟨d, hd, h⟩ := QuotientGroup.leftRel_apply.1 hab
    obtain rfl : b = a * (d, d) := (eq_inv_mul_iff_mul_eq.1 h).symm
    exact Prod.ext (by simp [mul_assoc]) (QuotientGroup.eq.2 (by simpa using hd))
  invFun x := Quotient.lift (fun h : G => QuotientGroup.mk (x.1 * h, h)) (fun a b hab =>
    QuotientGroup.eq.2 ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, by simp [mul_assoc]⟩) x.2
  left_inv := by
    rintro ⟨a, b⟩
    show QuotientGroup.mk (a * b⁻¹ * b, b) = _
    rw [inv_mul_cancel_right]
    rfl
  right_inv := by
    rintro ⟨y, ⟨h⟩⟩
    show (y * h * h⁻¹, (h : G ⧸ D)) = _
    rw [mul_inv_cancel_right]
    rfl

variable {R : Type*} [CommRing R] (he : IsBlockIdempotent (1 : MonoidAlgebra R G))

omit [Finite G] in
/-- The action of `G × G` on the block. -/
theorem coeff_blockRep (gh : G × G)
    (x : LinearMap.range (LinearMap.mulLeft R (1 : MonoidAlgebra R G))) (y : G) :
    (blockRep he.isMulCentral gh x).1.coeff y = x.1.coeff (gh.1⁻¹ * y * gh.2) := by
  have h : (blockRep he.isMulCentral gh x).1 = single gh.1 1 * (x.1 * single gh.2⁻¹ 1) := rfl
  rw [h, coeff_single_mul_apply, coeff_mul_single_apply]
  simp

/-- The block is projective relative to the diagonal of a subgroup `D` of invertible index. -/
theorem isRelativelyProjective {D : Subgroup G} (hD : IsUnit (D.index : R)) :
    (blockRep he.isMulCentral).IsRelativelyProjective
      (D.map ((MonoidHom.id G).prod (MonoidHom.id G))) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨c, hc⟩ := hD.exists_right_inv
  let φ : Module.End R (LinearMap.range (LinearMap.mulLeft R (1 : MonoidAlgebra R G))) :=
    { toFun x := ⟨single 1 (c * x.1.coeff 1), ⟨_, one_mul _⟩⟩
      map_add' x y := Subtype.ext (by simp [mul_add, single_add])
      map_smul' r x := Subtype.ext (by simp [mul_left_comm]) }
  have hφ : ∀ x (y : G), (φ x).1.coeff y = if y = 1 then c * x.1.coeff 1 else 0 :=
    fun x y => by
      show (single 1 (c * x.1.coeff 1)).coeff y = _
      rw [coeff_single, Finsupp.single_apply]
      simp only [eq_comm]
  have key : ∀ (gh : G × G) x (y : G), ((blockRep he.isMulCentral gh ∘ₗ φ ∘ₗ
      blockRep he.isMulCentral gh⁻¹) x).1.coeff y =
        if gh.1 * gh.2⁻¹ = y then c * x.1.coeff y else 0 := fun gh x y => by
    have h : gh.1⁻¹ * y * gh.2 = 1 ↔ gh.1 * gh.2⁻¹ = y := by
      rw [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, eq_comm]
    rw [LinearMap.comp_apply, coeff_blockRep he, LinearMap.comp_apply, hφ, coeff_blockRep he]
    simp only [h]
    split_ifs with hy
    · simp [← hy]
    · rfl
  refine ⟨φ, ?_, ?_⟩
  · rintro _ ⟨d, -, rfl⟩
    refine LinearMap.ext fun x => Subtype.ext (coeff_inj.1 (Finsupp.ext fun y => ?_))
    have h : d⁻¹ * y * d = 1 ↔ y = 1 := by
      rw [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel]
    rw [LinearMap.comp_apply, coeff_blockRep he, LinearMap.comp_apply, hφ, hφ, coeff_blockRep he]
    simp [h]
  · have := Fintype.ofFinite (G ⧸ D)
    refine LinearMap.ext fun x => Subtype.ext (coeff_inj.1 (Finsupp.ext fun y => ?_))
    have h : ∀ q : (G × G) ⧸ D.map ((MonoidHom.id G).prod (MonoidHom.id G)),
        (Quotient.out q).1 * (Quotient.out q).2⁻¹ = (diagonalQuotient D q).1 := fun q => by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, coeff_sum,
      Finsupp.finsetSum_apply]
    simp only [key, h]
    rw [Fintype.sum_equiv (diagonalQuotient D) _
      (fun z => if z.1 = y then c * x.1.coeff y else 0) fun _ => rfl,
      Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * x.1.coeff y) hc).trans (one_mul _))

/-- A subgroup relative to which the block is projective contains, up to conjugation, the diagonal
of every `p`-subgroup, if the ring has a homomorphism to a field of characteristic `p`. -/
theorem exists_conj_mem (π : R →+* K) {P : Subgroup G} (hP : IsPGroup p P) {S : Subgroup (G × G)}
    (h : (blockRep he.isMulCentral).IsRelativelyProjective S) :
    ∃ a : G × G, ∀ g ∈ P, a⁻¹ * (g, g) * a ∈ S := by
  by_contra! hne
  obtain ⟨φ, hφ, h1⟩ := h
  have := Fintype.ofFinite ((G × G) ⧸ S)
  set ρ := blockRep he.isMulCentral with hρ
  let e : LinearMap.range (LinearMap.mulLeft R (1 : MonoidAlgebra R G)) := ⟨1, ⟨1, one_mul 1⟩⟩
  have hmul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x) := fun a b x => by
    rw [map_mul]
    rfl
  let F : (G × G) ⧸ S → K := Quotient.lift
      (fun a => π ((ρ a (φ (ρ a⁻¹ e))).1.coeff 1)) fun a b hab => by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ S, b = a * s :=
      ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, (mul_inv_cancel_left a b).symm⟩
    have h2 := LinearMap.congr_fun (hφ s hs) (ρ (a * s)⁻¹ e)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hmul, mul_inv_rev, mul_inv_cancel_left] at h2
    show _ = π ((ρ (a * s) (φ (ρ (a * s)⁻¹ e))).1.coeff 1)
    rw [hmul, mul_inv_rev, h2]
  have h2 : ∑ q, F q = 1 := by
    have h3 := congrArg (fun f => π ((f e).1.coeff 1)) h1
    simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Submodule.coe_sum, coeff_sum,
      Finsupp.finsetSum_apply, map_sum] at h3
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (h3.trans (by simp [e, one_def]))
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  refine one_ne_zero (h2.symm.trans (sum_eq_zero
    (hP.map ((MonoidHom.id G).prod (MonoidHom.id G))) (fun a => ?_) (fun q => ?_) fun g q => ?_))
  · rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · obtain ⟨a⟩ := q
    obtain ⟨g, hg, hgS⟩ := hne a
    refine ⟨⟨(g, g), g, hg, rfl⟩, fun hq => hgS ?_⟩
    simpa [mul_assoc] using QuotientGroup.eq.1 hq.symm
  · obtain ⟨a⟩ := q
    obtain ⟨_, d, -, rfl⟩ := g
    have h3 : ρ (d, d)⁻¹ e = e := Subtype.ext (by
      show single d⁻¹ (1 : R) * (1 * single d⁻¹⁻¹ 1) = 1
      rw [one_mul, single_mul_single, mul_one, mul_inv_cancel, one_def])
    show π ((ρ ((d, d) * a) (φ (ρ ((d, d) * a)⁻¹ e))).1.coeff 1) =
      π ((ρ a (φ (ρ a⁻¹ e))).1.coeff 1)
    rw [mul_inv_rev, hmul, hmul a⁻¹, coeff_blockRep he, h3, mul_one, inv_mul_cancel]

variable (π : R →+* K) [IsLocalHom π]

omit [Fact p.Prime] in
include π in
/-- A natural number prime to `p` is a unit. -/
theorem isUnit_natCast {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : R) :=
  isUnit_of_map_unit π _ (by
    rw [map_natCast]
    exact (Ne.isUnit fun h => hn ((CharP.cast_eq_zero_iff K p n).1 h)))

include π in
/-- The Sylow `p`-subgroups are defect groups of a single block. -/
theorem isDefectGroup_one {D : Subgroup G} (hD : IsPGroup p D) (hi : ¬ p ∣ D.index) :
    IsDefectGroup he D := by
  refine ⟨isRelativelyProjective he (isUnit_natCast π hi), fun S hS h => ?_⟩
  obtain ⟨a, ha⟩ := exists_conj_mem he π hD h
  refine Subgroup.eq_of_le_of_card_ge hS (Nat.card_le_card_of_injective
    (fun g => (⟨a⁻¹ * (g : G × G) * a, ?_⟩ : S)) fun g g' hg => Subtype.ext ?_)
  · obtain ⟨_, d, hd, rfl⟩ := g
    exact ha d hd
  · exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val hg))

open scoped Pointwise in
include π in
/-- **The defect groups of a single block** are the conjugates of a Sylow `p`-subgroup. -/
theorem exists_eq_conj_smul {P D : Subgroup G} (hP : IsPGroup p P) (hi : ¬ p ∣ P.index)
    (hD : IsDefectGroup he D) : ∃ a : G, D = MulAut.conj a • P := by
  obtain ⟨a, ha⟩ := exists_conj_mem he π hP hD.1
  have hinj : Function.Injective ((MonoidHom.id G).prod (MonoidHom.id G)) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨a.1⁻¹, (Subgroup.map_injective hinj (hD.2 _ (Subgroup.map_mono ?_)
    (isRelativelyProjective he (isUnit_natCast π fun h => hi ?_)))).symm⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨d, hd, h⟩ := ha g hg
    have h1 : d = a.1⁻¹ * g * a.1 := congrArg Prod.fst h
    simpa [← h1] using hd
  · rwa [← Subgroup.index_map_equiv P (MulAut.conj a.1⁻¹)]

end DefectGroup

end ComplementaryLemmas.ModularBlock
