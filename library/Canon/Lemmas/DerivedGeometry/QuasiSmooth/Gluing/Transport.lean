import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.ChartClasses
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.ClassLocality

/-!
# Transport of classes of degree two along maps of charts

Along a map of charts every class of degree two has exactly one related class, and the related
classes generate the classes of the target over its `H₀`.

* `DerivedGeometry.Prestack.IsChartMap.relatedClass_unique`: uniqueness;
* `DerivedGeometry.Prestack.IsChartMap.existsUnique_relatedClass`: existence and uniqueness;
* `DerivedGeometry.Prestack.IsChartMap.span_relatedClass_eq_top`: generation.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule
  MonoidalCategory CartesianMonoidalCategory SSet

namespace DerivedGeometry

/-- An element killed outside every prime by a power of some element is zero. -/
theorem eq_zero_of_forall_prime_exists_pow_smul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m : M} (h : ∀ p : Ideal R, p.IsPrime → ∃ b ∉ p, ∃ N : ℕ, b ^ N • m = 0) :
    m = 0 := by
  suffices hJ : (Ideal.torsionOf R M m) = ⊤ by
    have h1 : (1 : R) ∈ Ideal.torsionOf R M m := hJ ▸ Submodule.mem_top
    simpa using h1
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨b, hb, N, hN⟩ := h p hp.isPrime
  exact hb (hp.isPrime.mem_of_pow_mem N (hle hN))

variable {k : Type u} [CommRing k]

/-- Sums of related classes are related. -/
theorem isRelatedClass_sum {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    {f : A ⟶ B} {ι : Type*} (t : Finset ι) {c : ι → DegreeTwoClass A} {c' : ι → DegreeTwoClass B}
    (h : ∀ i ∈ t, IsRelatedClass f (c i) (c' i)) :
    IsRelatedClass f (∑ i ∈ t, c i) (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact isRelatedClass_zero f
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact isRelatedClass_add (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Multiples of related classes, in terms of the map on `H₀`. -/
theorem isRelatedClass_smul' {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    {f : A ⟶ B} {c : DegreeTwoClass A} {c' : DegreeTwoClass B} (h : A.zeroHomology)
    (hc : IsRelatedClass f c c') : IsRelatedClass f (h • c) (zeroHomologyMap f h • c') := by
  rw [← mapZeroHomology_eq_zeroHomologyMap]
  exact isRelatedClass_smul h hc

namespace Prestack

variable [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hqs : ∀ y : AffineChart Z, IsQuasiSmoothAlgebra y.algebra)
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
    ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
      IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
      ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))))

include hfin hqs hT hbasic in
/-- A class has at most one related class along a map of charts. -/
theorem IsChartMap.relatedClass_unique {y y' : AffineChart Z}
    {f : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f) {c : DegreeTwoClass y.algebra.1}
    {c₁ c₂ : DegreeTwoClass y'.algebra.1} (h₁ : IsRelatedClass f c c₁)
    (h₂ : IsRelatedClass f c c₂) : c₁ = c₂ := by
  refine sub_eq_zero.1 (eq_zero_of_forall_prime_exists_pow_smul
    (R := y'.algebra.1.zeroHomology) fun p hp => ?_)
  obtain ⟨a, z, i, r, ha, hi, hr, hiloc, hrloc, -⟩ :=
    hf.exists_refinement hfin hqs hT hbasic p
  obtain ⟨-, hfr⟩ := IsChartMap.congr_classes hfin hqs hT (hf.comp hr) hi
  obtain ⟨d, hd, -⟩ := hrloc.existsUnique_class (c₁ - c₂)
  have h0 : IsRelatedClass f (0 : DegreeTwoClass y.algebra.1) (c₁ - c₂) :=
    sub_self c ▸ isRelatedClass_sub h₁ h₂
  obtain rfl : d = 0 := (hiloc.existsUnique_class 0).unique
    ((hfr _ _).1 (isRelatedClass_comp_chart hfin hqs h0 hd)) (isRelatedClass_zero i)
  exact ⟨_, ha, hrloc.exists_pow_smul_eq_zero _ hd⟩

include hfin hqs hT hbasic in
/-- **Every class has exactly one related class along a map of charts.** -/
theorem IsChartMap.existsUnique_relatedClass {y y' : AffineChart Z}
    {f : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f) (c : DegreeTwoClass y.algebra.1) :
    ∃! c', IsRelatedClass f c c' := by
  classical
  suffices hex : ∃ c', IsRelatedClass f c c' by
    obtain ⟨c', hc'⟩ := hex
    exact ⟨c', hc', fun _ h => IsChartMap.relatedClass_unique hfin hqs hT hbasic hf h hc'⟩
  choose a z i r ha hi hr hiloc hrloc huniv using fun p : PrimeSpectrum y'.algebra.1.zeroHomology =>
    hf.exists_refinement hfin hqs hT hbasic p.asIdeal
  let b p := zeroHomologyMap f (a p)
  have hfr : ∀ p x, zeroHomologyMap (r p) (zeroHomologyMap f x) = zeroHomologyMap (i p) x :=
    fun p x => by
      rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp,
        (IsChartMap.congr_classes hfin hqs hT (hf.comp (hr p)) (hi p)).1]
  have hcomp : ∀ {A B C : CommDGAlgCat.{u} k} (g : A ⟶ B) (h : B ⟶ C) (x : A.zeroHomology),
      zeroHomologyMap (g ≫ h) x = zeroHomologyMap h (zeroHomologyMap g x) := fun g h x =>
    DFunLike.congr_fun (zeroHomologyMap_comp g h) x
  -- the local related classes, lifted to the target
  choose d hd using fun p => (hiloc p).existsUnique_class c
  choose N c₀ hc₀ using fun p => (hrloc p).exists_pow_smul_class (d p)
  -- finitely many of them suffice
  have hspan : Ideal.span (Set.range b) = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    exact ha ⟨p, hp.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := y'.algebra.1.zeroHomology)).1
    ((Ideal.eq_top_iff_one _).1 hspan)
  let t := l.support
  let N₀ := t.sup N
  let c₁ p := b p ^ (N₀ - N p) • c₀ p
  have hc₁ : ∀ p ∈ t, IsRelatedClass (r p) (c₁ p) (zeroHomologyMap (r p) (b p) ^ N₀ • d p) :=
    fun p hp => by
      have h := isRelatedClass_smul' (b p ^ (N₀ - N p)) (hc₀ p)
      rwa [map_pow, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hp)] at h
  -- they agree on overlaps
  have key : ∀ p ∈ t, ∀ q, ∀ e, IsRelatedClass (r q) (c₁ p) e → ∃ M : ℕ,
      zeroHomologyMap (r q) (b p) ^ M • e = zeroHomologyMap (r q) (b p) ^ (M + N₀) • d q := by
    intro p hp q e he
    obtain ⟨v, j, hj, hjloc, hjuniv⟩ :=
      exists_basicChart hfin hqs hT hbasic (z q) (zeroHomologyMap (i q) (a p))
    obtain ⟨v', j', hj', hjloc', hjuniv'⟩ :=
      exists_basicChart hfin hqs hT hbasic (z p) (zeroHomologyMap (i p) (a q))
    obtain ⟨s, hs⟩ := huniv p v _ ((hi q).comp hj) (by rw [hcomp]; exact hjloc.isUnit)
    have hs' := (IsChartMap.congr_classes hfin hqs hT ((hi p).comp hs) ((hi q).comp hj)).1
    obtain ⟨τ, hτ⟩ := hjuniv' v s hs (by
      rw [← hcomp, hs', hcomp]
      exact (hiloc q).isUnit.map _)
    obtain ⟨s₁, hs₁⟩ := huniv q v' _ ((hi p).comp hj') (by rw [hcomp]; exact hjloc'.isUnit)
    have hs₁' := (IsChartMap.congr_classes hfin hqs hT ((hi q).comp hs₁) ((hi p).comp hj')).1
    obtain ⟨υ, hυ⟩ := hjuniv v' s₁ hs₁ (by
      rw [← hcomp, hs₁', hcomp]
      exact (hiloc p).isUnit.map _)
    obtain ⟨-, -, hτex, -⟩ := IsChartMap.inverse_classes hfin hqs hT hτ hυ
    obtain ⟨e₁, he₁, -⟩ := hjloc'.existsUnique_class (d p)
    obtain ⟨e₂, he₂, -⟩ := hτex e₁
    obtain ⟨f₁, hf₁, -⟩ := hjloc.existsUnique_class (d q)
    obtain ⟨g₁, hg₁, -⟩ := hjloc.existsUnique_class e
    obtain rfl : e₂ = f₁ := IsChartMap.relatedClass_unique hfin hqs hT hbasic ((hi q).comp hj)
      (((IsChartMap.congr_classes hfin hqs hT (((hi p).comp hj').comp hτ) ((hi q).comp hj)).2
        _ _).1 (isRelatedClass_comp_chart hfin hqs
          (isRelatedClass_comp_chart hfin hqs (hd p).1 he₁) he₂))
      (isRelatedClass_comp_chart hfin hqs (hd q).1 hf₁)
    obtain ⟨hX, hrel⟩ :=
      IsChartMap.congr_classes hfin hqs hT (((hr p).comp hj').comp hτ) ((hr q).comp hj)
    have hg₁' : g₁ = zeroHomologyMap j (zeroHomologyMap (r q) (b p)) ^ N₀ • e₂ := by
      refine IsChartMap.relatedClass_unique hfin hqs hT hbasic ((hr q).comp hj)
        (isRelatedClass_comp_chart hfin hqs he hg₁) ((hrel _ _).1 ?_)
      have h := isRelatedClass_comp_chart hfin hqs
        (isRelatedClass_comp_chart hfin hqs (hc₁ p hp)
          (isRelatedClass_smul' (zeroHomologyMap (r p) (b p) ^ N₀) he₁))
        (isRelatedClass_smul' (zeroHomologyMap j' (zeroHomologyMap (r p) (b p) ^ N₀)) he₂)
      rw [← hcomp (r q) j, ← hX, hcomp, hcomp, ← map_pow, ← map_pow]
      exact h
    obtain ⟨M, hM⟩ := hjloc.exists_pow_smul_eq_zero
      (e - zeroHomologyMap (r q) (b p) ^ N₀ • d q) (by
        have h := isRelatedClass_sub hg₁
          (isRelatedClass_smul' (zeroHomologyMap (r q) (b p) ^ N₀) hf₁)
        rwa [map_pow, ← hg₁', sub_self] at h)
    refine ⟨M, ?_⟩
    rw [← hfr q (a p), smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hM
    exact hM
  choose! e he heuniq using fun p q => (hrloc q).existsUnique_class (c₁ p)
  choose! M hM using fun p hp q => key p hp q (e p q) (he p q)
  let M₀ := t.sup fun p => t.sup fun q => M p q
  have hM₀ : ∀ p ∈ t, ∀ q ∈ t, zeroHomologyMap (r q) (b p) ^ M₀ • e p q =
      zeroHomologyMap (r q) (b p) ^ (M₀ + N₀) • d q := fun p hp q hq => by
    obtain ⟨D, hD⟩ : ∃ D, M₀ = D + M p q := ⟨M₀ - M p q, (Nat.sub_add_cancel
      ((Finset.le_sup (f := fun q => M p q) hq).trans
        (Finset.le_sup (f := fun p => t.sup fun q => M p q) hp))).symm⟩
    rw [hD, pow_add, mul_smul, hM p hp q, smul_smul, ← pow_add, add_assoc]
  -- glue
  have hpow : Ideal.span ((fun p => b p ^ (M₀ + N₀)) '' (t : Set _)) = ⊤ := by
    have htop : Ideal.span (b '' (t : Set _)) = ⊤ := (Ideal.eq_top_iff_one _).2 <| by
      rw [← hl]
      exact Ideal.sum_mem _ fun p hp =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, hp, rfl⟩)
    rw [← Set.image_image (fun x => x ^ (M₀ + N₀)) b]
    exact Ideal.span_pow_eq_top _ htop _
  obtain ⟨h, hhs, hh⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1
    ((Ideal.eq_top_iff_one _).1 hpow)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset h
    (show h.support ⊆ t from hhs) (fun p r => r • b p ^ (M₀ + N₀))
    (fun p _ => zero_smul _ _)] at hh
  let c' := ∑ p ∈ t, (h p * b p ^ M₀) • c₁ p
  have hc' : ∀ q ∈ t, IsRelatedClass (r q) c' (d q) := fun q hq => by
    have hsum := isRelatedClass_sum t fun p (_ : p ∈ t) =>
      isRelatedClass_smul' (h p * b p ^ M₀) (he p q)
    convert hsum using 1
    calc d q = zeroHomologyMap (r q) (∑ p ∈ t, h p * b p ^ (M₀ + N₀)) • d q := by
          rw [show ∑ p ∈ t, h p * b p ^ (M₀ + N₀) = 1 from hh, map_one, one_smul]
      _ = _ := by
          rw [map_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [map_mul, map_mul, map_pow, map_pow, mul_smul, mul_smul, hM₀ p hp q hq]
  refine ⟨c', ?_⟩
  obtain ⟨hN, GA, n, x, hx, hexact, hf', -⟩ := exists_chart_data hfin hqs y
  obtain ⟨-, GB, -, -, -, hexactB, -, hcB⟩ := exists_chart_data hfin hqs y'
  refine isRelatedClass_of_local GA hx hexact hf' GB hexactB hcB f c c' fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ t, b q ∉ p := by
    by_contra hall
    push Not at hall
    refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← hl]
    exact Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (hall q hq)
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree (z q).algebra.2
  refine ⟨_, inferInstance, GC, r q, d q, b q, hqp, ?_, ?_, hc' q hq,
    ((IsChartMap.congr_classes hfin hqs hT (hf.comp (hr q)) (hi q)).2 _ _).2 (hd q).1⟩
  · rw [mapZeroHomology_eq_zeroHomologyMap]
    exact (hrloc q).exists_pow_mul_eq
  · rw [mapZeroHomology_eq_zeroHomologyMap]
    exact (hrloc q).exists_pow_mul_eq_zero

include hfin hqs hT hbasic in
/-- **The related classes generate.** Along a map of charts the related classes generate the
classes of the target. -/
theorem IsChartMap.span_relatedClass_eq_top {y y' : AffineChart Z}
    {f : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f) :
    Submodule.span y'.algebra.1.zeroHomology
      (Set.ofPred fun c' : DegreeTwoClass y'.algebra.1 => ∃ c, IsRelatedClass f c c') = ⊤ := by
  let S := Submodule.span y'.algebra.1.zeroHomology
    (Set.ofPred fun c' : DegreeTwoClass y'.algebra.1 => ∃ c, IsRelatedClass f c c')
  refine eq_top_iff.2 fun m _ => (Submodule.Quotient.mk_eq_zero S).1
    (eq_zero_of_forall_prime_exists_pow_smul (R := y'.algebra.1.zeroHomology) fun p hp => ?_)
  obtain ⟨a, z, i, r, ha, hi, hr, hiloc, hrloc, -⟩ :=
    hf.exists_refinement hfin hqs hT hbasic p
  obtain ⟨e, he, -⟩ := hrloc.existsUnique_class m
  obtain ⟨N, c, hc⟩ := hiloc.exists_pow_smul_class e
  obtain ⟨c₁, hc₁, -⟩ := IsChartMap.existsUnique_relatedClass hfin hqs hT hbasic hf c
  obtain ⟨e₁, he₁, -⟩ := hrloc.existsUnique_class c₁
  obtain ⟨hfr, hrel⟩ := IsChartMap.congr_classes hfin hqs hT (hf.comp hr) hi
  obtain rfl : e₁ = zeroHomologyMap i a ^ N • e := (hiloc.existsUnique_class c).unique
    ((hrel _ _).1 (isRelatedClass_comp_chart hfin hqs hc₁ he₁)) hc
  have h := isRelatedClass_sub (isRelatedClass_smul' (zeroHomologyMap f a ^ N) he) he₁
  rw [map_pow, show zeroHomologyMap r (zeroHomologyMap f a) = zeroHomologyMap i a by
    rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, hfr], sub_self] at h
  obtain ⟨M, hM⟩ := hrloc.exists_pow_smul_eq_zero _ h
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hM
  refine ⟨_, ha, M + N, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hM]
  exact S.smul_mem _ (Submodule.subset_span ⟨c, hc₁⟩)

end Prestack

end DerivedGeometry
