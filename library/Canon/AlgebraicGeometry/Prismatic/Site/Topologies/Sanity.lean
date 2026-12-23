import Canon.AlgebraicGeometry.Prismatic.Site.Topologies
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

open CategoryTheory Opposite

universe u

namespace DeltaStructure.TopologiesSanity

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mul_binomialCorrection' {R : Type*} [CommRing R] (x y : R) :
    (p : R) * binomialCorrection p x y = x ^ p + y ^ p - (x + y) ^ p := by
  rw [add_pow_prime_eq' hp.out x y, binomialCorrection]; ring

omit hp in
private theorem exists_delta_of_lift' {R : Type*} [CommRing R] (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : ∃ d : R → R, ∀ x, ψ x = x ^ p + p * d x :=
  ⟨fun x => (hψ x).choose, fun x => (hψ x).choose_spec⟩

/-- The δ-structure `δ(x) = (ψ(x) - x^p)/p` of a Frobenius lift on a `p`-torsionfree
ring. -/
noncomputable def ofLift {R : Type*} [CommRing R]
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : DeltaStructure p R :=
  have cancel : ∀ a b : R, (p : R) * a = p * b → a = b := fun a b h =>
    sub_eq_zero.1 (hR _ (by rw [mul_sub, h, sub_self]))
  have hs := (exists_delta_of_lift' p ψ hψ).choose_spec
  { delta := (exists_delta_of_lift' p ψ hψ).choose
    delta_zero := cancel _ _ (by
      have h := hs 0; rw [map_zero, zero_pow hp.out.ne_zero] at h; linear_combination -h)
    delta_one := cancel _ _ (by have h := hs 1; rw [map_one, one_pow] at h; linear_combination -h)
    delta_mul := fun x y => cancel _ _ (by
      have h := hs (x * y); rw [map_mul] at h
      linear_combination
        ψ y * hs x + (x ^ p + p * (exists_delta_of_lift' p ψ hψ).choose x) * hs y - h)
    delta_add := fun x y => cancel _ _ (by
      have h := hs (x + y); rw [map_add] at h
      linear_combination hs x + hs y - h - mul_binomialCorrection' p x y) }

theorem frobenius_ofLift {R : Type*} [CommRing R] (hR : ∀ r : R, (p : R) * r = 0 → r = 0)
    (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) (x : R) :
    (ofLift p hR ψ hψ).frobenius x = ψ x :=
  ((exists_delta_of_lift' p ψ hψ).choose_spec x).symm

theorem padic_not_isUnit_p : ¬ IsUnit (p : ℤ_[p]) := by
  have h : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  exact (IsLocalRing.mem_maximalIdeal _).1 h

theorem padic_torsionFree : ∀ r : ℤ_[p], (p : ℤ_[p]) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

theorem padic_lift (x : ℤ_[p]) : ∃ r, RingHom.id ℤ_[p] x = x ^ p + p * r := by
  have hmem : x - x ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ_p` with Frobenius `id`, `δ(x) = (x - x^p)/p`. -/
noncomputable def padicDelta : DeltaStructure p ℤ_[p] :=
  ofLift p (padic_torsionFree p) (RingHom.id ℤ_[p]) (padic_lift p)

end DeltaStructure.TopologiesSanity

open DeltaStructure DeltaStructure.TopologiesSanity

namespace PrismaticTopologiesSanity

/-- Classical `J`-adic completeness gives the derived completeness clause of a prism: for `f ∈ J`,
`(x_n) ↦ (x_n - f x_{n+1})` is bijective on `∏_ℕ A`. -/
theorem bijective_of_isAdicComplete {A : Type*} [CommRing A] (J : Ideal A) [IsAdicComplete J A]
    {f : A} (hf : f ∈ J) : Function.Bijective fun x : ℕ → A => fun n => x n - f * x (n + 1) := by
  have mem : ∀ (k : ℕ) (a : A), a ∈ (J ^ k • ⊤ : Submodule A A) ↔ a ∈ J ^ k := fun k a =>
    ⟨fun h => Submodule.smul_le.2 (fun r hr n _ => (J ^ k).mul_mem_right n hr) h,
      fun h => by
        simpa only [smul_eq_mul, Ideal.mul_top, mul_one] using
          Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : A)))⟩
  have haus : ∀ a : A, (∀ k, a ∈ J ^ k) → a = 0 := fun a h =>
    IsHausdorff.haus' (I := J) a fun k => SModEq.zero.2 ((mem k a).2 (h k))
  constructor
  · intro x y hxy
    have hz : ∀ n, x n - y n = f * (x (n + 1) - y (n + 1)) := fun n => by
      have h := congrFun hxy n; simp only at h; linear_combination h
    have key : ∀ k n, x n - y n ∈ J ^ k := by
      intro k; induction k with
      | zero => intro n; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
      | succ k ih => intro n; rw [hz n, pow_succ']; exact Ideal.mul_mem_mul hf (ih (n + 1))
    funext n; exact sub_eq_zero.1 (haus _ (fun k => key k n))
  · intro y
    let t : ℕ → ℕ → A := fun m =>
      Nat.rec (motive := fun _ => ℕ → A) (fun _ => 0) (fun _ g n => y n + f * g (n + 1)) m
    have t_succ : ∀ m n, t (m + 1) n = y n + f * t m (n + 1) := fun _ _ => rfl
    have cauchy : ∀ m d n, t (m + d) n - t m n ∈ J ^ m := by
      intro m d; induction m with
      | zero => intro n; simp only [pow_zero, Ideal.one_eq_top, zero_add, Submodule.mem_top]
      | succ m ih =>
        intro n
        rw [show m + 1 + d = (m + d) + 1 by omega, t_succ, t_succ,
          show y n + f * t (m + d) (n + 1) - (y n + f * t m (n + 1)) =
            f * (t (m + d) (n + 1) - t m (n + 1)) by ring, pow_succ']
        exact Ideal.mul_mem_mul hf (ih (n + 1))
    have lim : ∀ n, ∃ L : A, ∀ m, t m n ≡ L [SMOD (J ^ m • ⊤ : Submodule A A)] := fun n =>
      IsPrecomplete.prec' (I := J) (fun m => t m n) fun {m m'} h => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        refine SModEq.sub_mem.2 ((mem _ _).2 ?_)
        rw [← neg_sub]; exact neg_mem (cauchy m d n)
    choose z hz using lim
    refine ⟨z, funext fun n => sub_eq_zero.1 (haus _ fun k => ?_)⟩
    have ha : z n - t (k + 1) n ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz n (k + 1)))
      rw [← neg_sub] at h
      exact Ideal.pow_le_pow_right (Nat.le_succ k)
        (by simpa only [Nat.succ_eq_add_one, neg_sub] using neg_mem h)
    have hb : z (n + 1) - t k (n + 1) ∈ J ^ k := by
      have h := (mem _ _).1 (SModEq.sub_mem.1 (hz (n + 1) k))
      rw [← neg_sub] at h
      simpa only [neg_sub] using neg_mem h
    have e : z n - f * z (n + 1) - y n = (z n - t (k + 1) n) - f * (z (n + 1) - t k (n + 1)) := by
      rw [t_succ]; ring
    rw [e]; exact sub_mem ha (Ideal.mul_mem_left _ f hb)

/-- A principal ideal `(a)` generated by a non-zero-divisor is an invertible module. -/
theorem invertible_span_singleton {A : Type u} [CommRing A] (a : A)
    (ha : ∀ r : A, a * r = 0 → r = 0) : Module.Invertible A (Ideal.span {a}) := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton A A a) := by
    intro x y h
    have h' : x * a = y * a := by simpa only [LinearMap.toSpanSingleton_apply, smul_eq_mul] using h
    exact sub_eq_zero.1 (ha _ (by linear_combination h'))
  exact Module.Invertible.congr ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range A A a).symm))

/-- The identity map of a prism is flat (`A` is a projective `A`-module). -/
theorem isFlat_id {p : ℕ} (Q : Prism.{u} p) : Prism.Hom.IsFlat (𝟙 Q) := by
  intro N _ n
  refine @isZero_Tor'_succ_of_projective (ModuleCat.{u} Q.carrier) _ _ _ _ _ _ N ?_ n
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit Q.carrier)

/-- The prism `(ℤ_p, (p))`, Frobenius `id`. -/
noncomputable def padicPrism (p : ℕ) [Fact p.Prime] : Prism.{0} p where
  carrier := ℤ_[p]
  delta := padicDelta p
  ideal := Ideal.span {(p : ℤ_[p])}
  isPrism :=
    have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
      rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
    { invertible := invertible_span_singleton _ (padic_torsionFree p)
      derivedComplete := fun f hf => by
        have hf' : f ∈ Ideal.span {(p : ℤ_[p])} ⊔ Ideal.span {(p : ℤ_[p])} := hf
        rw [sup_idem] at hf'
        exact bijective_of_isAdicComplete _ hf'
      mem_sup_frobenius := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _) }

variable (p : ℕ)

/-- The zero δ-ring. -/
def zeroDelta : DeltaStructure p PUnit.{u + 1} where
  delta _ := 0
  delta_zero := rfl
  delta_one := rfl
  delta_mul _ _ := Subsingleton.elim _ _
  delta_add _ _ := Subsingleton.elim _ _

/-- The zero prism `(0, 0)`. -/
def zeroPrism : Prism.{u} p where
  carrier := PUnit.{u + 1}
  delta := zeroDelta p
  ideal := ⊤
  isPrism :=
    { invertible := Module.Invertible.congr (M := PUnit.{u + 1}) (LinearEquiv.ofSubsingleton _ _)
      derivedComplete := fun _ _ =>
        ⟨Function.injective_of_subsingleton _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
      mem_sup_frobenius := Ideal.mem_sup_left Submodule.mem_top }

instance : Subsingleton (zeroPrism.{u} p).carrier := inferInstanceAs (Subsingleton PUnit)

instance : Subsingleton ((zeroPrism.{u} p).carrier ⧸ (zeroPrism.{u} p).ideal) :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl⟩

instance : Subsingleton ((Prism.reduction p).obj (zeroPrism.{u} p)) :=
  inferInstanceAs (Subsingleton ((zeroPrism.{u} p).carrier ⧸ (zeroPrism.{u} p).ideal))

theorem isBounded_zeroPrism : (zeroPrism.{u} p).IsBounded :=
  ⟨0, fun _ _ => Subsingleton.elim _ _⟩

/-- The zero prism as a bounded prism. -/
def boundedZero : ObjectProperty.FullSubcategory (Prism.IsBounded : ObjectProperty (Prism.{u} p)) :=
  ⟨zeroPrism.{u} p, isBounded_zeroPrism p⟩

/-- The map of prisms `Q → 0`. -/
def toZero (Q : Prism.{u} p) : Prism.Hom Q (zeroPrism.{u} p) where
  toRingHom :=
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_delta' _ := rfl
  map_ideal := le_top

section Site

variable {p} (P : Prism.{u} p) (R : Under ((Prism.reduction p).obj P))

/-- The zero prism over `(A, I)`, an object of `(∗/A)_∆`. -/
def zeroUnder : Prism.BoundedUnder P :=
  StructuredArrow.mk (Y := boundedZero p) (toZero p P)

/-- The zero object `(0, η)` of `(X/A)_∆`; `η : R → 0` is unique. -/
def zeroElement : (PrismaticSite.points P R).Elements :=
  ⟨zeroUnder P, Under.homMk (CommRingCat.ofHom
    ((Ideal.Quotient.mk _).comp (algebraMap R.right PUnit.{u + 1})))
    (by ext; exact @Subsingleton.elim ((Prism.reduction p).obj (zeroPrism.{u} p)) _ _ _)⟩

end Site

/-- The reduction mod `(p, I)` of the identity of a prism is bijective. -/
theorem bijective_red_id {p : ℕ} (Q : Prism.{u} p) :
    Function.Bijective (Ideal.quotientMap (Q.adicIdeal.map (𝟙 Q : Q ⟶ Q).toRingHom)
      (𝟙 Q : Q ⟶ Q).toRingHom Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' fun x hx => ?_,
    Ideal.quotientMap_surjective Function.surjective_id⟩
  change x ∈ Q.adicIdeal.map (RingHom.id _) at hx
  rwa [Ideal.map_id] at hx

/-- `(p, I) = (p)` is a proper ideal of `ℤ_p`. -/
theorem padic_adicIdeal_ne_top [Fact p.Prime] : (padicPrism p).adicIdeal ≠ ⊤ := by
  intro h
  have hle : Ideal.span {(p : ℤ_[p])} ⊔ Ideal.span {(p : ℤ_[p])} ≤
      IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [sup_idem, PadicInt.maximalIdeal_eq_span_p]
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top (top_le_iff.1 (h.symm.le.trans hle))

instance [Fact p.Prime] : Nontrivial ((padicPrism p).carrier ⧸ (padicPrism p).adicIdeal) :=
  Ideal.Quotient.nontrivial_iff.2 (padic_adicIdeal_ne_top p)

/-- A non-zero ring has a prime ideal. -/
theorem nonempty_primeSpectrum (A : Type*) [CommRing A] [Nontrivial A] :
    Nonempty (PrimeSpectrum A) :=
  let ⟨M, hM⟩ := Ideal.exists_maximal A
  ⟨⟨M, hM.isPrime⟩⟩

end PrismaticTopologiesSanity

open PrismaticTopologiesSanity

variable {p : ℕ}

/-- Characterisation: the sieve generated by a family satisfying `cov` covers.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.generate_mem_familyGeneratedTopology {C : Type*} [Category C]
    (F : C ⥤ Prism.{u} p)
    (cov : ∀ ⦃B : Prism.{u} p⦄ ⦃ι : Type u⦄ ⦃D : ι → Prism.{u} p⦄, (∀ i, B ⟶ D i) → Prop)
    {X : Cᵒᵖ} {ι : Type u} (Y : ι → Cᵒᵖ) (f : ∀ i, Y i ⟶ X) (h : cov fun i => F.map (f i).unop) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ Prism.familyGeneratedTopology F cov X :=
  (GrothendieckTopology.mem_sInf _ _).2 fun _ hK => hK Y f h

/-- Characterisation: the family-generated topology is the smallest topology in which the sieves
of the `cov`-families cover (a single member of a family need not cover).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.familyGeneratedTopology_le {C : Type*} [Category C] (F : C ⥤ Prism.{u} p)
    (cov : ∀ ⦃B : Prism.{u} p⦄ ⦃ι : Type u⦄ ⦃D : ι → Prism.{u} p⦄, (∀ i, B ⟶ D i) → Prop)
    (K : GrothendieckTopology Cᵒᵖ)
    (hK : ∀ ⦃X : Cᵒᵖ⦄ ⦃ι : Type u⦄ (Y : ι → Cᵒᵖ) (f : ∀ i, Y i ⟶ X),
      cov (fun i => F.map (f i).unop) → Sieve.generate (Presieve.ofArrows Y f) ∈ K X) :
    Prism.familyGeneratedTopology F cov ≤ K :=
  sInf_le hK

/-- Agreement: the family-generated topology is Mathlib's `Precoverage.toGrothendieck` of the
precoverage whose covering presieves at `X` are the `Presieve.ofArrows Y f` with
`cov (fun i => F.map (f i).unop)`.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.familyGeneratedTopology_eq_toGrothendieck {C : Type*} [Category C]
    (F : C ⥤ Prism.{u} p)
    (cov : ∀ ⦃B : Prism.{u} p⦄ ⦃ι : Type u⦄ ⦃D : ι → Prism.{u} p⦄, (∀ i, B ⟶ D i) → Prop) :
    Prism.familyGeneratedTopology F cov = Precoverage.toGrothendieck
      { coverings := fun X => {S | ∃ (ι : Type u) (Y : ι → Cᵒᵖ) (f : ∀ i, Y i ⟶ X),
          S = Presieve.ofArrows Y f ∧ cov fun i => F.map (f i).unop} } := by
  rw [Precoverage.toGrothendieck_eq_sInf]
  refine congrArg sInf (Set.ext fun K => ⟨fun hK X S hS => ?_, fun hK X ι Y f h => ?_⟩)
  · obtain ⟨ι, Y, f, rfl, h⟩ := hS
    exact hK Y f h
  · exact hK _ ⟨ι, Y, f, rfl, h⟩

/-- Degenerate: the one-member family `(id : B → B)` is a Zariski cover (`g = 1`).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.zariskiCover_id (Q : Prism.{u} p) :
    Prism.zariskiCover fun _ : PUnit.{u + 1} => 𝟙 Q := by
  refine ⟨fun _ => 1, by rw [Set.range_const, Ideal.span_singleton_one], fun _ =>
    ⟨isFlat_id Q, ?_⟩⟩
  let := (Ideal.quotientMap (Q.adicIdeal.map (𝟙 Q : Q ⟶ Q).toRingHom) (𝟙 Q : Q ⟶ Q).toRingHom
    Ideal.le_comap_map).toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one (bijective_red_id Q)

/-- Degenerate: the empty family is a Zariski cover of a zero prism (`Spf 0 = ∅` is covered by
nothing).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.zariskiCover_of_subsingleton {B : Prism.{u} p} (hB : Subsingleton B.carrier)
    {D : PEmpty.{u + 1} → Prism.{u} p} (f : ∀ i, B ⟶ D i) : Prism.zariskiCover f := by
  refine ⟨PEmpty.elim, ?_, fun i => i.elim⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Subsingleton.elim a 0, map_zero]
  exact zero_mem _

/-- Non-instance: the empty family is not a Zariski cover of `(ℤ_p, (p))` (`ℤ_p/(p) = 𝔽_p ≠ 0`).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.not_zariskiCover_empty_padic [Fact p.Prime] {D : PEmpty.{1} → Prism.{0} p}
    (f : ∀ i, padicPrism p ⟶ D i) : ¬ Prism.zariskiCover f := by
  rintro ⟨g, hg, -⟩
  rw [Set.range_eq_empty, Ideal.span_empty] at hg
  have h1 : (1 : (padicPrism p).carrier ⧸ (padicPrism p).adicIdeal) ∈ (⊥ : Ideal _) := by
    rw [hg]; exact Submodule.mem_top
  exact one_ne_zero (Ideal.mem_bot.1 h1)

/-- Characterisation: a Zariski cover is a Nisnevich cover (a point of `Spec B/(p, I)` where `g_i`
is invertible is a rational point of `Spec (B/(p, I))[1/g_i]`).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.zariskiCover.nisnevichCover {B : Prism.{u} p} {ι : Type u} {D : ι → Prism.{u} p}
    {f : ∀ i, B ⟶ D i} (hZ : Prism.zariskiCover f) : Prism.nisnevichCover f := by
  obtain ⟨g, hg, h⟩ := hZ
  refine ⟨fun i => ⟨(h i).1, ?_⟩, fun q => ?_⟩
  · let := (Ideal.quotientMap (B.adicIdeal.map (f i).toRingHom) (f i).toRingHom
      Ideal.le_comap_map).toAlgebra
    have := (h i).2
    exact Algebra.Etale.of_isLocalizationAway (g i)
  · obtain ⟨i, hi⟩ : ∃ i, algebraMap _ q.asIdeal.ResidueField (g i) ≠ 0 := by
      by_contra! H
      have h1 : Ideal.span (Set.range g) ≤ RingHom.ker (algebraMap _ q.asIdeal.ResidueField) :=
        Ideal.span_le.2 (Set.range_subset_iff.2 fun i => RingHom.mem_ker.2 (H i))
      rw [hg] at h1
      exact RingHom.ker_ne_top _ (top_le_iff.1 h1)
    let := (Ideal.quotientMap (B.adicIdeal.map (f i).toRingHom) (f i).toRingHom
      Ideal.le_comap_map).toAlgebra
    have := (h i).2
    exact ⟨i, IsLocalization.Away.lift (g i) hi.isUnit, IsLocalization.Away.lift_comp _ _⟩

/-- Non-instance: the empty family is not a Nisnevich cover of a prism with `B/(p, I) ≠ 0`.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.not_nisnevichCover_empty {B : Prism.{u} p} [Nontrivial (B.carrier ⧸ B.adicIdeal)]
    {D : PEmpty.{u + 1} → Prism.{u} p} (f : ∀ i, B ⟶ D i) : ¬ Prism.nisnevichCover f := by
  rintro ⟨-, h⟩
  obtain ⟨q⟩ := nonempty_primeSpectrum (B.carrier ⧸ B.adicIdeal)
  obtain ⟨i, -⟩ := h q
  exact i.elim

/-- Characterisation: a Nisnevich cover is an étale covering family (the kernel of the rational
point `C_i/(p, I) → κ(q)` is a prime over `q`).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.nisnevichCover.etaleFamilyCover {B : Prism.{u} p} {ι : Type u}
    {D : ι → Prism.{u} p} {f : ∀ i, B ⟶ D i} (h : Prism.nisnevichCover f) :
    Prism.etaleFamilyCover f := by
  refine ⟨h.1, fun q => ?_⟩
  obtain ⟨i, ψ, hψ⟩ := h.2 q
  refine ⟨i, ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩, PrimeSpectrum.ext ?_⟩
  rw [PrimeSpectrum.comap_asIdeal, RingHom.comap_ker, hψ, Ideal.ker_algebraMap_residueField]

/-- Characterisation: in a Nisnevich cover every point `q` of `Spec B/(p, I)` has a preimage `q'`
in some `Spec C_i/(p, I)` with trivial residue field extension, `κ(q) → κ(q')` bijective (this
fails for étale covering families, whose points lift only to geometric points).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.nisnevichCover.exists_bijective_residueFieldMap {B : Prism.{u} p} {ι : Type u}
    {D : ι → Prism.{u} p} {f : ∀ i, B ⟶ D i} (h : Prism.nisnevichCover f)
    (q : PrimeSpectrum (B.carrier ⧸ B.adicIdeal)) :
    ∃ i, ∃ q' : PrimeSpectrum ((D i).carrier ⧸ B.adicIdeal.map (f i).toRingHom),
      ∃ h : q.asIdeal = q'.asIdeal.comap (Ideal.quotientMap
          (B.adicIdeal.map (f i).toRingHom) (f i).toRingHom Ideal.le_comap_map),
        Function.Bijective (Ideal.ResidueField.map q.asIdeal q'.asIdeal
          (Ideal.quotientMap (B.adicIdeal.map (f i).toRingHom) (f i).toRingHom
            Ideal.le_comap_map) h) := by
  obtain ⟨i, ψ, hψ⟩ := h.2 q
  have hq : q.asIdeal = (RingHom.ker ψ).comap (Ideal.quotientMap
      (B.adicIdeal.map (f i).toRingHom) (f i).toRingHom Ideal.le_comap_map) := by
    rw [RingHom.comap_ker, hψ, Ideal.ker_algebraMap_residueField]
  have := RingHom.ker_isPrime ψ
  refine ⟨i, ⟨RingHom.ker ψ, inferInstance⟩, hq, ?_⟩
  let σ := Ideal.ResidueField.lift (RingHom.ker ψ) ψ le_rfl fun x hx =>
    isUnit_iff_ne_zero.2 fun h0 => hx (RingHom.mem_ker.2 h0)
  have hσ : σ.comp (Ideal.ResidueField.map q.asIdeal (RingHom.ker ψ) _ hq) = RingHom.id _ := by
    refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap, RingHom.id_apply]
    exact (Ideal.ResidueField.lift_algebraMap _ _ _ _ _).trans (congrArg (· x) hψ)
  exact ⟨RingHom.injective _, fun y => ⟨σ y, σ.injective (congrArg (· (σ y)) hσ)⟩⟩

/-- Agreement: a single étale cover of `Site` (`Prism.etaleCover`, faithfully flat) is a
one-member étale covering family.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.etaleCover.etaleFamilyCover {B D : Prism.{u} p} {f : B ⟶ D}
    (h : Prism.etaleCover f) : Prism.etaleFamilyCover fun _ : PUnit.{u + 1} => f :=
  ⟨fun _ => ⟨h.1.1, h.2⟩, fun q =>
    ⟨PUnit.unit, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 h.1.2).2 q⟩⟩

/-- Non-instance: the empty family is not an étale covering family of a prism with
`B/(p, I) ≠ 0` (joint surjectivity fails).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.not_etaleFamilyCover_empty {B : Prism.{u} p}
    [Nontrivial (B.carrier ⧸ B.adicIdeal)] {D : PEmpty.{u + 1} → Prism.{u} p}
    (f : ∀ i, B ⟶ D i) : ¬ Prism.etaleFamilyCover f := by
  rintro ⟨-, h⟩
  obtain ⟨q⟩ := nonempty_primeSpectrum (B.carrier ⧸ B.adicIdeal)
  obtain ⟨i, -⟩ := h q
  exact i.elim

/-- Non-instance: the empty family is not an étale covering family of `(ℤ_p, (p))`.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem Prism.not_etaleFamilyCover_empty_padic [Fact p.Prime] {D : PEmpty.{1} → Prism.{0} p}
    (f : ∀ i, padicPrism p ⟶ D i) : ¬ Prism.etaleFamilyCover f :=
  Prism.not_etaleFamilyCover_empty f

section Site

variable (P : Prism.{u} p) (R : Under ((Prism.reduction p).obj P))

/-- Degenerate: the empty sieve covers the empty formal scheme `Spf 0` (the zero object of
`(X/A)_∆`) in the Zariski topology.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.bot_mem_zariskiTopology :
    (⊥ : Sieve (op (zeroElement P R))) ∈
      PrismaticSite.zariskiTopology P R (op (zeroElement P R)) := by
  refine (PrismaticSite.zariskiTopology P R).superset_covering ?_
    (Prism.generate_mem_familyGeneratedTopology (PrismaticSite.toPrism P R) Prism.zariskiCover
      (X := op (zeroElement P R)) (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim)
      (Prism.zariskiCover_of_subsingleton (B := (PrismaticSite.toPrism P R).obj (zeroElement P R))
        (inferInstanceAs (Subsingleton PUnit)) _))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact i.elim

/-- Characterisation: `Zar ≤ Nis`, every Zariski covering sieve is a Nisnevich covering sieve.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.zariskiTopology_le_nisnevichTopology :
    PrismaticSite.zariskiTopology P R ≤ PrismaticSite.nisnevichTopology P R := by
  unfold PrismaticSite.zariskiTopology PrismaticSite.nisnevichTopology
    Prism.familyGeneratedTopology
  exact sInf_le_sInf fun K hK X ι Y f hf => hK Y f hf.nisnevichCover

/-- Characterisation: `Nis ≤ ét`, every Nisnevich covering sieve is an étale covering sieve.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.nisnevichTopology_le_etaleTopology :
    PrismaticSite.nisnevichTopology P R ≤ PrismaticSite.etaleTopology P R := by
  unfold PrismaticSite.nisnevichTopology PrismaticSite.etaleTopology
    Prism.familyGeneratedTopology
  exact sInf_le_sInf fun K hK X ι Y f hf => hK Y f hf.etaleFamilyCover

/-- Degenerate: the empty sieve covers `Spf 0` in the Nisnevich topology.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.bot_mem_nisnevichTopology :
    (⊥ : Sieve (op (zeroElement P R))) ∈
      PrismaticSite.nisnevichTopology P R (op (zeroElement P R)) :=
  PrismaticSite.zariskiTopology_le_nisnevichTopology P R _
    (PrismaticSite.bot_mem_zariskiTopology P R)

/-- Characterisation: the étale topology is the smallest topology in which the sieves of
étale covering families cover (not those of merely faithfully flat families).
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.etaleTopology_le (K : GrothendieckTopology (PrismaticSite P R))
    (hK : ∀ ⦃X : PrismaticSite P R⦄ ⦃ι : Type u⦄ (Y : ι → PrismaticSite P R) (f : ∀ i, Y i ⟶ X),
      Prism.etaleFamilyCover (fun i => (PrismaticSite.toPrism P R).map (f i).unop) →
        Sieve.generate (Presieve.ofArrows Y f) ∈ K X) :
    PrismaticSite.etaleTopology P R ≤ K :=
  sInf_le hK

/-- Characterisation: `Shv(ét) → Shv(Nis)` is the direct image along the identity: the underlying
presheaf of a sheaf is unchanged.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.etaleToNisnevich_comp_sheafToPresheaf (A : Type*) [Category A] :
    PrismaticSite.etaleToNisnevich P R A ⋙ sheafToPresheaf _ A = sheafToPresheaf _ A :=
  rfl

/-- Characterisation: `Shv(ét) → Shv(Nis)` is fully faithful.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.etaleToNisnevich_full (A : Type*) [Category A] :
    (PrismaticSite.etaleToNisnevich P R A).Full ∧
      (PrismaticSite.etaleToNisnevich P R A).Faithful := by
  unfold PrismaticSite.etaleToNisnevich
  exact ⟨inferInstance, inferInstance⟩

/-- Characterisation: the composite `Shv(ét) → Shv(Nis) → Shv(Zar)` is the direct image along the
identity.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.nisnevichToZariski_comp_sheafToPresheaf (A : Type*) [Category A] :
    PrismaticSite.etaleToNisnevich P R A ⋙ PrismaticSite.nisnevichToZariski P R A ⋙
      sheafToPresheaf _ A = sheafToPresheaf _ A :=
  rfl

/-- Characterisation: `Shv(Nis) → Shv(Zar)` is fully faithful.
Catalogue: nt-con-zariski-and-nisnevich-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.nisnevichToZariski_full (A : Type*) [Category A] :
    (PrismaticSite.nisnevichToZariski P R A).Full ∧
      (PrismaticSite.nisnevichToZariski P R A).Faithful := by
  unfold PrismaticSite.nisnevichToZariski
  exact ⟨inferInstance, inferInstance⟩

end Site

