import Canon.AlgebraicGeometry.Prismatic.Site
import Canon.Lemmas.ComplementaryLemmas.GeometricPoints
import Canon.Lemmas.ComplementaryLemmas.ProductFamily
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.RingHoms

section

open CategoryTheory Opposite ChangeOfRings

universe u

namespace DeltaStructure.SiteSanity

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

end DeltaStructure.SiteSanity

open DeltaStructure DeltaStructure.SiteSanity

namespace PrismaticSiteSanity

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

/-- `C ⊗_B B → C`, the adjoint of `g : B → C` under extension of scalars, is an isomorphism. -/
theorem isIso_extendScalars_self {B C : Type u} [CommRing B] [CommRing C] (g : B →+* C)
    (ψ : ModuleCat.of B B ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of C C))
    (hψ : ∀ b, ψ b = g b) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm ψ) := by
  set φ := ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm ψ
  let t : C → B → (ModuleCat.extendScalars g).obj (ModuleCat.of B B) := fun c b => c ⊗ₜ[B,g] b
  have h1 : ∀ b : B, φ (t 1 b) = g b := fun b => by
    have := hψ b
    rw [← Equiv.apply_symm_apply ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _) ψ] at this
    exact this
  have h2 : ∀ (c : C) (b : B), φ (t c b) = c * g b := fun c b => by
    have e : t c b = c • t 1 b := by
      show c ⊗ₜ[B,g] b = (c * 1) ⊗ₜ[B,g] b; rw [mul_one]
    rw [e, map_smul, h1]; rfl
  have hl' : ∀ (c : C) (b : B), t (φ (t c b)) 1 = t c b := fun c b => by
    rw [h2]
    let _ : Module B C := Module.compHom C g
    show (c * g b) ⊗ₜ[B] (1 : B) = c ⊗ₜ[B] b
    rw [mul_comm, show g b * c = b • c from rfl, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have hadd : ∀ c c' : C, t (c + c') 1 = t c 1 + t c' 1 := fun _ _ => TensorProduct.add_tmul _ _ _
  have hl : ∀ x, t (φ x) 1 = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => erw [map_zero]; exact TensorProduct.zero_tmul _ _
    | tmul c b => exact hl' c b
    | add x y hx hy => erw [map_add, hadd, hx, hy]; rfl
  refine (ConcreteCategory.isIso_iff_bijective φ).2 ⟨fun x y h => ?_, fun c => ⟨t c 1, ?_⟩⟩
  · rw [← hl x, ← hl y, h]
  · rw [h2, map_one, mul_one]

/-- The identity map of a prism is flat (`A` is a projective `A`-module). -/
theorem isFlat_id {p : ℕ} (Q : Prism.{u} p) : Prism.Hom.IsFlat (𝟙 Q) := by
  intro N _ n
  refine @isZero_Tor'_succ_of_projective (ModuleCat.{u} Q.carrier) _ _ _ _ _ _ N ?_ n
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit Q.carrier)

end PrismaticSiteSanity

open PrismaticSiteSanity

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

theorem hom_zero_ext {Q : Prism.{u} p} (f g : Q ⟶ zeroPrism.{u} p) : f = g := by
  obtain ⟨⟨f, hf⟩, hf'⟩ := f
  obtain ⟨⟨g, hg⟩, hg'⟩ := g
  obtain rfl : f = g := RingHom.ext fun _ => Subsingleton.elim _ _
  rfl

theorem under_hom_ext {X : CommRingCat.{u}} {S T : Under X} (h : Subsingleton T.right)
    (f g : S ⟶ T) : f = g := by
  ext x; exact Subsingleton.elim _ _

/-- Characterisation: a prism `(C, IC)` over `(A, I)` is its own prismatic envelope.
Catalogue: nt-con-prismatic-envelope. -/
theorem Prism.isPrismaticEnvelope_self {P C : Prism.{u} p} (c : P ⟶ C) :
    Prism.IsPrismaticEnvelope P ((Prism.forgetToDeltaPair p).map c) c (𝟙 C.toDeltaPair) :=
  ⟨Category.comp_id _, fun _ _ v hv =>
    ⟨v, ⟨hv, Category.id_comp _⟩, fun _ hg => (Category.id_comp _).symm.trans hg.2⟩⟩

/-- Characterisation: prismatic envelopes are unique up to a unique isomorphism under `(B, J)`.
Catalogue: nt-con-prismatic-envelope. -/
theorem Prism.IsPrismaticEnvelope.nonempty_iso {P : Prism.{u} p} {B : DeltaPair.{u} p}
    {a : P.toDeltaPair ⟶ B} {C C' : Prism.{u} p} {c : P ⟶ C} {c' : P ⟶ C'}
    {u : B ⟶ C.toDeltaPair} {u' : B ⟶ C'.toDeltaPair} (h : Prism.IsPrismaticEnvelope P a c u)
    (h' : Prism.IsPrismaticEnvelope P a c' u') :
    ∃ e : C ≅ C', c ≫ e.hom = c' ∧ u ≫ (Prism.forgetToDeltaPair p).map e.hom = u' := by
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := h.2 C' c' u' h'.1
  obtain ⟨g', ⟨hg1', hg2'⟩, -⟩ := h'.2 C c u h.1
  obtain ⟨g₀, -, hu⟩ := h.2 C c u h.1
  obtain ⟨g₀', -, hu'⟩ := h'.2 C' c' u' h'.1
  have hid : ∀ (E : Prism.{u} p) (w : B ⟶ E.toDeltaPair),
      w ≫ (Prism.forgetToDeltaPair p).map (𝟙 E) = w := fun E w =>
    (congrArg (w ≫ ·) ((Prism.forgetToDeltaPair p).map_id E)).trans (Category.comp_id w)
  have hcomp : ∀ {E E' E'' : Prism.{u} p} (w : B ⟶ E.toDeltaPair) (k : E ⟶ E') (k' : E' ⟶ E''),
      w ≫ (Prism.forgetToDeltaPair p).map (k ≫ k') =
        (w ≫ (Prism.forgetToDeltaPair p).map k) ≫ (Prism.forgetToDeltaPair p).map k' :=
    fun w k k' => (congrArg (w ≫ ·) ((Prism.forgetToDeltaPair p).map_comp k k')).trans
      (Category.assoc _ _ _).symm
  refine ⟨⟨g, g', ?_, ?_⟩, hg1, hg2⟩
  · exact (hu _ ⟨by rw [← Category.assoc, hg1, hg1'], by rw [hcomp, hg2]; exact hg2'⟩).trans
      (hu _ ⟨Category.comp_id _, hid C u⟩).symm
  · exact (hu' _ ⟨by rw [← Category.assoc, hg1', hg1], by rw [hcomp, hg2']; exact hg2⟩).trans
      (hu' _ ⟨Category.comp_id _, hid C' u'⟩).symm

/-- Non-instance: for `R ≠ 0`, `R → 0` is not a perfectoid cover, though `0` is perfectoid and
`R → 0` is flat: it is not faithfully flat.
Catalogue: nt-con-existence-of-perfectoid-covers-of-complete-regular-local-rin. -/
theorem RingHom.not_isPerfectoidCover_toPUnit [Fact p.Prime] {R : Type u} [CommRing R]
    [Nontrivial R] : ¬ (algebraMap R PUnit.{u + 1}).IsPerfectoidCover p := by
  rintro ⟨h, -⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have h' : Module.FaithfullyFlat R PUnit.{u + 1} := (RingHom.faithfullyFlat_algebraMap_iff).1 h
  exact h'.submodule_ne_top hm (Subsingleton.elim _ _)

/-- Non-instance: `id : ℤ → ℤ` is faithfully flat but not a perfectoid cover: `ℤ` is not
perfectoid (no `π` with `π^p ∣ p` makes `ℤ` `π`-adically complete).
Catalogue: nt-con-existence-of-perfectoid-covers-of-complete-regular-local-rin. -/
theorem RingHom.not_isPerfectoidCover_id_int [hp : Fact p.Prime] :
    ¬ (RingHom.id ℤ).IsPerfectoidCover p := by
  rintro ⟨-, ⟨π, hc, hdiv⟩, -⟩
  have hp0 : 0 < p := hp.out.pos
  have hd : π.natAbs ^ p ∣ p := by
    have := Int.natAbs_dvd_natAbs.2 hdiv
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  rcases Nat.lt_or_ge π.natAbs 2 with hlt | hge
  · interval_cases h : π.natAbs
    · rw [zero_pow hp.out.ne_zero, zero_dvd_iff] at hd; omega
    · have hu : IsUnit π := Int.isUnit_iff_natAbs_eq.2 h
      rw [Ideal.span_singleton_eq_top.2 hu] at hc
      have := hc.subsingleton
      exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  · have h1 : 2 ^ p ≤ π.natAbs ^ p := Nat.pow_le_pow_left hge p
    have h2 := Nat.le_of_dvd hp0 hd
    have h3 := Nat.lt_two_pow_self (n := p)
    omega

/-- Degenerate: the identity of a ring is a `p`-completely étale cover (`R` is free over itself,
and `R/p → R/p` is an isomorphism).
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem RingHom.isPCompletelyEtaleCover_id (R : Type u) [CommRing R] :
    (RingHom.id R).IsPCompletelyEtaleCover p := by
  have hb : Function.Bijective (Ideal.quotientMap ((Ideal.span {(p : R)}).map (RingHom.id R))
      (RingHom.id R) Ideal.le_comap_map) := by
    refine ⟨Ideal.quotientMap_injective' fun x hx => ?_,
      Ideal.quotientMap_surjective Function.surjective_id⟩
    rwa [Ideal.map_id] at hx
  refine ⟨⟨fun N _ n => ?_, RingHom.Etale.of_bijective hb⟩, RingHom.FaithfullyFlat.of_bijective hb⟩
  refine @isZero_Tor'_succ_of_projective (ModuleCat.{u} R) _ _ _ _ _ _ N ?_ n
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit R)

/-- Non-instance: if `p` is not a unit of `R`, then `R → 0` is not a `p`-completely étale cover:
`R/p → 0` is not faithfully flat.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem RingHom.not_isPCompletelyEtaleCover_toPUnit {R : Type u} [CommRing R]
    (hp : ¬ IsUnit (p : R)) : ¬ (algebraMap R PUnit.{u + 1}).IsPCompletelyEtaleCover p := by
  rintro ⟨-, h⟩
  have : Nontrivial (R ⧸ Ideal.span {(p : R)}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rwa [ne_eq, Ideal.span_singleton_eq_top])
  exact zero_ne_one (h.injective (Subsingleton.elim _ _))

/-- Non-instance: `ℤ → 0` is not a `p`-completely étale cover (`p` prime).
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem RingHom.not_isPCompletelyEtaleCover_toPUnit_int [hp : Fact p.Prime] :
    ¬ (algebraMap ℤ PUnit.{1}).IsPCompletelyEtaleCover p :=
  RingHom.not_isPCompletelyEtaleCover_toPUnit p (by
    rw [Int.isUnit_iff]; have := hp.out.two_le; omega)

/-- Degenerate: the zero prism is perfect.
Catalogue: nt-def-perfect-prismatic-site-2. -/
theorem Prism.isPerfect_zero : (zeroPrism.{u} p).IsPerfect :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩

/-- `(ℤ_p, (p)) = (W(𝔽_p), (p))` is a perfect prism (its Frobenius is `id`), although
`ℤ_p` is not an `𝔽_p`-algebra.
Catalogue: nt-def-perfect-prismatic-site-2. -/
theorem Prism.isPerfect_padic [Fact p.Prime] : (padicPrism p).IsPerfect := by
  have h : (padicPrism p).delta.frobenius = id :=
    funext fun x => (frobenius_ofLift p (padic_torsionFree p) _ (padic_lift p) x)
  rw [Prism.IsPerfect, h]; exact Function.bijective_id

/-- Characterisation: one map whose reduction is faithfully flat covers the whole spectrum.
Catalogue: nt-def-prismatic-site-2. -/
theorem ComplementaryLemmas.coversModulo_of_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {f : R →+* S}
    (h : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FaithfullyFlat) :
    ComplementaryLemmas.CoversModulo I fun _ : PUnit.{u + 1} => f := fun q =>
  ⟨PUnit.unit, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 h).2 q⟩

/-- Characterisation: an étale map covers alone iff it is faithfully flat.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.coversModulo_iff_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {f : R →+* S} (h : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Etale) :
    (ComplementaryLemmas.CoversModulo I fun _ : PUnit.{u + 1} => f) ↔
      (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FaithfullyFlat :=
  ⟨fun hc => RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨(RingHom.Etale.iff_flat_and_formallyUnramified.1 h).1, fun q => (hc q).choose_spec⟩,
    ComplementaryLemmas.coversModulo_of_faithfullyFlat⟩

/-- Agreement: the étale covering families with one member are the étale covers of prisms.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.etaleFamilyCover_pUnit_iff {B D : Prism.{u} p} {f : B ⟶ D} :
    (Prism.etaleFamilyCover fun _ : PUnit.{u + 1} => f) ↔ Prism.etaleCover f :=
  ⟨fun h => ⟨⟨(h.1 ⟨⟩).1, (coversModulo_iff_faithfullyFlat (h.1 ⟨⟩).2).1 h.2⟩, (h.1 ⟨⟩).2⟩,
    fun h => ⟨fun _ => ⟨h.1.1, h.2⟩, coversModulo_of_faithfullyFlat h.1.2⟩⟩

/-- Agreement: the `p`-completely étale covering families with one member are the `p`-completely
étale covers.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.isPCompletelyEtaleFamily_pUnit_iff {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} :
    (IsPCompletelyEtaleFamily p fun _ : PUnit.{u + 1} => f) ↔ f.IsPCompletelyEtaleCover p :=
  ⟨fun h => ⟨h.1 ⟨⟩, (coversModulo_iff_faithfullyFlat (h.1 ⟨⟩).2).1 h.2⟩,
    fun h => ⟨fun _ => h.1, coversModulo_of_faithfullyFlat h.2⟩⟩

/-- Characterisation: the pieces of a finite disjoint union, `B = ∏ C_i`, form an étale covering
family of prisms; none of them need cover alone.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.etaleFamilyCover_of_bijective_pi {B : Prism.{u} p} {ι : Type u} [Finite ι]
    {D : ι → Prism.{u} p} (f : ∀ i, B ⟶ D i)
    (hf : Function.Bijective fun b i => (f i).toRingHom b) : Prism.etaleFamilyCover f := by
  refine ⟨fun i => ⟨fun N _ n => ?_, ComplementaryLemmas.etale_quotientMap_of_bijective_pi hf _ i⟩,
    ComplementaryLemmas.exists_mem_range_comap_of_bijective_pi hf _⟩
  let _ := (f i).toRingHom.toAlgebra
  have : Module.Projective B.carrier (D i).carrier := ComplementaryLemmas.projective_of_bijective_pi hf i
  exact isZero_Tor'_succ_of_projective (C := ModuleCat.{u} B.carrier)
    (ModuleCat.of B.carrier (D i).carrier) N n

/-- Characterisation: the pieces of a finite disjoint union, `R = ∏ S_i`, form a `p`-completely
étale covering family.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.isPCompletelyEtaleFamily_of_bijective_pi {R : Type u} [CommRing R]
    {ι : Type u} [Finite ι] {S : ι → Type u} [∀ i, CommRing (S i)] (f : ∀ i, R →+* S i)
    (hf : Function.Bijective fun b i => f i b) : ComplementaryLemmas.IsPCompletelyEtaleFamily p f := by
  refine ⟨fun i => ⟨fun N _ n => ?_, ComplementaryLemmas.etale_quotientMap_of_bijective_pi hf _ i⟩,
    ComplementaryLemmas.exists_mem_range_comap_of_bijective_pi hf _⟩
  let _ := (f i).toAlgebra
  have : Module.Projective R (S i) := ComplementaryLemmas.projective_of_bijective_pi hf i
  exact isZero_Tor'_succ_of_projective (C := ModuleCat.{u} R) (ModuleCat.of R (S i)) N n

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

/-- Degenerate: every object of `(X/A)_∆` receives exactly one map from the empty formal scheme, the
zero prism.
Catalogue: nt-def-prismatic-site-2. -/
theorem PrismaticSite.nonempty_isTerminal_zero :
    Nonempty (Limits.IsTerminal (zeroElement P R)) := by
  refine ⟨Limits.IsTerminal.ofUniqueHom (fun x => ⟨StructuredArrow.homMk
    (ObjectProperty.homMk (toZero p x.1.right.obj)) (hom_zero_ext p _ _),
      under_hom_ext (inferInstanceAs (Subsingleton ((Prism.reduction p).obj (zeroPrism p)))) _ _⟩)
    fun x m => ?_⟩
  apply Subtype.ext
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  exact hom_zero_ext p _ _

/-- Characterisation: the prism of every object of `(X/A)_∆` is bounded.
Catalogue: nt-def-prismatic-site-2. -/
theorem PrismaticSite.isBounded_toPrism (x : PrismaticSite P R) :
    ((PrismaticSite.toPrism P R).obj x.unop).IsBounded :=
  x.unop.1.right.property

/-- `X = Spf(A/I)`, i.e. `A/I` under itself. -/
abbrev base : Under ((Prism.reduction p).obj P) := Under.mk (𝟙 _)

/-- `(A, I)` itself with `η = id`, an object of `(Spf(A/I)/A)_∆` when `(A, I)` is
bounded. -/
def baseElement (hP : P.IsBounded) : (PrismaticSite.points P (base P)).Elements :=
  ⟨StructuredArrow.mk (Y := (⟨P, hP⟩ : ObjectProperty.FullSubcategory Prism.IsBounded)) (𝟙 P),
    Under.homMk (𝟙 _) (by
      simp only [PrismaticSite.toUnder, ObjectProperty.ι_obj, StructuredArrow.mk_right,
        StructuredArrow.mk_hom_eq_self, Under.mk_right, Under.mk_hom, Category.comp_id,
        CategoryTheory.Functor.map_id])⟩

/-- For `X = Spf(A/I)` and `(A, I)` bounded, `(A, I)` maps to every object of the site
(`h_X` is the point: `η` is forced to be the structure map `A/I → B/IB`); this uses that points are
maps UNDER `A/I`.
Catalogue: nt-con-the-prismatic-topos-as-a-slice-topos. -/
theorem PrismaticSite.nonempty_hom_baseElement (hP : P.IsBounded)
    (x : (PrismaticSite.points P (base P)).Elements) : Nonempty (baseElement P hP ⟶ x) := by
  refine ⟨⟨StructuredArrow.homMk (ObjectProperty.homMk x.1.hom) (by
    simp only [ObjectProperty.ι_obj, baseElement, Under.mk_right, StructuredArrow.mk_right,
      StructuredArrow.mk_hom_eq_self, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      Category.id_comp]),
    Under.UnderMorphism.ext ?_⟩⟩
  exact (Category.id_comp _).trans ((Under.w x.2).symm.trans (Category.id_comp _))

/-- Characterisation: `B → B/IB` is a natural map `O_∆ → O̅_∆` of presheaves of rings.
Catalogue: nt-def-prismatic-site-2. -/
theorem PrismaticSite.nonempty_structurePresheaf_to_reduced :
    Nonempty (PrismaticSite.structurePresheaf P R ⋙ Under.forget _ ⟶
      PrismaticSite.reducedStructurePresheaf P R ⋙ Under.forget _) :=
  ⟨{ app X := CommRingCat.ofHom
      (Ideal.Quotient.mk ((PrismaticSite.toPrism P R).obj X.unop.unop).ideal)
     naturality _ _ _ := by ext; rfl }⟩

/-- Characterisation: the sieves of the finite flat families cover in the flat topology.
Catalogue: nt-def-prismatic-site-2. -/
theorem ComplementaryLemmas.generate_ofArrows_mem_flatTopology {X : PrismaticSite P R} {ι : Type u}
    (Y : ι → PrismaticSite P R) (f : ∀ i, Y i ⟶ X)
    (hf : flatFamilyCover fun i => (PrismaticSite.toPrism P R).map (f i).unop) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.flatTopology P R X :=
  (GrothendieckTopology.mem_sInf _ _).2 fun _ hK => hK Y f hf

/-- Characterisation: the flat topology is the smallest in which finite flat families cover.
Catalogue: nt-def-prismatic-site-2. -/
theorem PrismaticSite.flatTopology_le (K : GrothendieckTopology (PrismaticSite P R))
    (hK : ∀ ⦃X : PrismaticSite P R⦄ ⦃ι : Type u⦄ (Y : ι → PrismaticSite P R) (f : ∀ i, Y i ⟶ X),
      ComplementaryLemmas.flatFamilyCover (fun i => (PrismaticSite.toPrism P R).map (f i).unop) →
        Sieve.generate (Presieve.ofArrows Y f) ∈ K X) :
    PrismaticSite.flatTopology P R ≤ K :=
  sInf_le hK

/-- Characterisation: the covers that the source names: a faithfully flat map of prisms generates a
flat covering sieve.
Catalogue: nt-def-prismatic-site-2. -/
theorem PrismaticSite.generate_mem_flatTopology {X Y : PrismaticSite P R} (f : Y ⟶ X)
    (hf : ((PrismaticSite.toPrism P R).map f.unop).IsFaithfullyFlat) :
    Sieve.generate (Presieve.singleton f) ∈ PrismaticSite.flatTopology P R X := by
  rw [← Presieve.ofArrows_pUnit.{u}]
  exact ComplementaryLemmas.generate_ofArrows_mem_flatTopology P R _ _
    ⟨inferInstance, fun _ => hf.1, ComplementaryLemmas.coversModulo_of_faithfullyFlat hf.2⟩

/-- Characterisation: an étale cover of prisms is étale modulo `(p, I)` (not on the nose).
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem Prism.etaleCover_etale {Q Q' : Prism.{u} p} (f : Q ⟶ Q') (h : Prism.etaleCover f) :
    (Ideal.quotientMap (Q.adicIdeal.map f.toRingHom) f.toRingHom Ideal.le_comap_map).Etale :=
  h.2

/-- Degenerate: the identity of a prism is an étale cover (flat, and an isomorphism mod `(p, I)`).
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem Prism.etaleCover_id (Q : Prism.{u} p) : Prism.etaleCover (𝟙 Q) := by
  have hb : Function.Bijective (Ideal.quotientMap (Q.adicIdeal.map (𝟙 Q : Q ⟶ Q).toRingHom)
      (𝟙 Q : Q ⟶ Q).toRingHom Ideal.le_comap_map) := by
    refine ⟨Ideal.quotientMap_injective' fun x hx => ?_,
      Ideal.quotientMap_surjective Function.surjective_id⟩
    change x ∈ Q.adicIdeal.map (RingHom.id _) at hx
    rwa [Ideal.map_id] at hx
  exact ⟨⟨isFlat_id Q, RingHom.FaithfullyFlat.of_bijective hb⟩, RingHom.Etale.of_bijective hb⟩

/-- Characterisation: the sieves of the étale covering families cover in the étale topology.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.generate_ofArrows_mem_etaleTopology {X : PrismaticSite P R} {ι : Type u}
    (Y : ι → PrismaticSite P R) (f : ∀ i, Y i ⟶ X)
    (hf : Prism.etaleFamilyCover fun i => (PrismaticSite.toPrism P R).map (f i).unop) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.etaleTopology P R X :=
  (GrothendieckTopology.mem_sInf _ _).2 fun _ hK => hK Y f hf

/-- Characterisation: a single étale cover of prisms generates an étale covering sieve.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.generate_mem_etaleTopology {X Y : PrismaticSite P R} (f : Y ⟶ X)
    (hf : Prism.etaleCover ((PrismaticSite.toPrism P R).map f.unop)) :
    Sieve.generate (Presieve.singleton f) ∈ PrismaticSite.etaleTopology P R X := by
  rw [← Presieve.ofArrows_pUnit.{u}]
  exact ComplementaryLemmas.generate_ofArrows_mem_etaleTopology P R _ _
    (ComplementaryLemmas.etaleFamilyCover_pUnit_iff p |>.2 hf)

/-- Characterisation: in the étale topology a finite disjoint union is covered by its pieces.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.pieces_mem_etaleTopology {X : PrismaticSite P R} {ι : Type u} [Finite ι]
    (Y : ι → PrismaticSite P R) (f : ∀ i, Y i ⟶ X)
    (hf : Function.Bijective fun b i =>
      ((PrismaticSite.toPrism P R).map (f i).unop).toRingHom b) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.etaleTopology P R X :=
  ComplementaryLemmas.generate_ofArrows_mem_etaleTopology P R Y f
    (ComplementaryLemmas.etaleFamilyCover_of_bijective_pi p _ hf)

/-- Degenerate: the empty formal scheme, an object whose prism is zero, is covered by no map at all.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem ComplementaryLemmas.bot_mem_etaleTopology (X : PrismaticSite P R)
    (hX : Subsingleton ((PrismaticSite.toPrism P R).obj X.unop).carrier) :
    (⊥ : Sieve X) ∈ PrismaticSite.etaleTopology P R X := by
  refine (PrismaticSite.etaleTopology P R).superset_covering ?_
    (ComplementaryLemmas.pieces_mem_etaleTopology P R (ι := PEmpty.{u + 1}) (fun i => i.elim)
      (fun i => i.elim) ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, funext fun i => i.elim⟩⟩)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact i.elim

/-- Degenerate: the same for the flat topology.
Catalogue: nt-def-prismatic-site-2. -/
theorem ComplementaryLemmas.bot_mem_flatTopology (X : PrismaticSite P R)
    (hX : Subsingleton ((PrismaticSite.toPrism P R).obj X.unop).carrier) :
    (⊥ : Sieve X) ∈ PrismaticSite.flatTopology P R X :=
  PrismaticSite.etaleTopology_le_flatTopology P R _ (ComplementaryLemmas.bot_mem_etaleTopology P R X hX)

/-- Characterisation: the direct image `Shv((X/A)_∆) → Shv((X/A)_{∆,et})` is fully faithful.
Catalogue: nt-con-comparison-of-topologies-on-the-prismatic-site. -/
theorem PrismaticSite.flatToEtale_full (A : Type*) [Category A] :
    (PrismaticSite.flatToEtale P R A).Full ∧ (PrismaticSite.flatToEtale P R A).Faithful :=
  ⟨inferInstanceAs (ObjectProperty.ιOfLE _).Full,
    inferInstanceAs (ObjectProperty.ιOfLE _).Faithful⟩

/-- Characterisation: `μ` is natural in `X`: along `g : R' → R` (a map `Spf R → Spf R'`),
`(X/A)_∆ → (Y/A)_∆` followed by `μ_Y` is `μ_X` followed by restriction of `R`-algebras to `R'`.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.map_comp_toFormalSchemes {R' : Under ((Prism.reduction p).obj P)}
    (g : R' ⟶ R) :
    PrismaticSite.map P R g ⋙ PrismaticSite.toFormalSchemes P R' =
      PrismaticSite.toFormalSchemes P R ⋙ (Under.map g.right).op :=
  rfl

/-- Degenerate: `μ` of the zero object of `(X/A)_∆` is the zero `R`-algebra (`Spf 0 = ∅ → X`).
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.subsingleton_toFormalSchemes_zero :
    Subsingleton ((PrismaticSite.toFormalSchemes P R).obj (op (zeroElement P R))).unop.right :=
  inferInstanceAs (Subsingleton ((Prism.reduction p).obj (zeroPrism.{u} p)))

/-- Characterisation: the sieves of the `p`-completely étale covering families cover in `fSch/X`.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.generate_ofArrows_mem_formalEtaleTopology {X : (Under R.right)ᵒᵖ} {ι : Type u}
    (Y : ι → (Under R.right)ᵒᵖ) (f : ∀ i, Y i ⟶ X)
    (hf : IsPCompletelyEtaleFamily p fun i => (f i).unop.right.hom) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.formalEtaleTopology P R X :=
  (GrothendieckTopology.mem_sInf _ _).2 fun _ hK => hK Y f hf

/-- Characterisation: a `p`-completely étale cover `S → S'` of `R`-algebras generates an étale
covering sieve of `fSch/X`.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.generate_mem_formalEtaleTopology {X Y : (Under R.right)ᵒᵖ} (f : Y ⟶ X)
    (hf : f.unop.right.hom.IsPCompletelyEtaleCover p) :
    Sieve.generate (Presieve.singleton f) ∈ PrismaticSite.formalEtaleTopology P R X := by
  rw [← Presieve.ofArrows_pUnit.{u}]
  exact ComplementaryLemmas.generate_ofArrows_mem_formalEtaleTopology P R _ _
    ⟨fun _ => hf.1, ComplementaryLemmas.coversModulo_of_faithfullyFlat hf.2⟩

/-- Characterisation: the étale topology of `fSch/X` is the smallest in which the `p`-completely
étale families cover.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.formalEtaleTopology_le (K : GrothendieckTopology (Under R.right)ᵒᵖ)
    (hK : ∀ ⦃X : (Under R.right)ᵒᵖ⦄ ⦃ι : Type u⦄ (Y : ι → (Under R.right)ᵒᵖ) (f : ∀ i, Y i ⟶ X),
      ComplementaryLemmas.IsPCompletelyEtaleFamily p (fun i => (f i).unop.right.hom) →
        Sieve.generate (Presieve.ofArrows Y f) ∈ K X) :
    PrismaticSite.formalEtaleTopology P R ≤ K :=
  sInf_le hK

/-- Characterisation: in `fSch/X` a finite disjoint union is covered by its pieces.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.pieces_mem_formalEtaleTopology {X : (Under R.right)ᵒᵖ} {ι : Type u} [Finite ι]
    (Y : ι → (Under R.right)ᵒᵖ) (f : ∀ i, Y i ⟶ X)
    (hf : Function.Bijective fun b i => (f i).unop.right.hom b) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.formalEtaleTopology P R X :=
  ComplementaryLemmas.generate_ofArrows_mem_formalEtaleTopology P R Y f
    (ComplementaryLemmas.isPCompletelyEtaleFamily_of_bijective_pi p _ hf)

/-- Degenerate: the empty formal scheme over `X` is covered by no map at all.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.bot_mem_formalEtaleTopology (X : (Under R.right)ᵒᵖ)
    (hX : Subsingleton X.unop.right) :
    (⊥ : Sieve X) ∈ PrismaticSite.formalEtaleTopology P R X := by
  refine (PrismaticSite.formalEtaleTopology P R).superset_covering ?_
    (ComplementaryLemmas.pieces_mem_formalEtaleTopology P R (ι := PEmpty.{u + 1}) (fun i => i.elim)
      (fun i => i.elim) ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun _ => ⟨0, funext fun i => i.elim⟩⟩)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact i.elim

/-- The topology in which a sieve covers if it contains every map from the object `Z`. -/
def ComplementaryLemmas.pointTopology {C : Type*} [Category C] (Z : C) : GrothendieckTopology C where
  sieves X := {S | ∀ z : Z ⟶ X, S z}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ g hS z := hS (z ≫ g)
  transitive' X S hS T hT z := by
    simpa only [Sieve.pullback_apply, Category.id_comp] using hT (hS z) (𝟙 Z)

/-- A point of `Spf S` with values in an algebraically closed field of characteristic `p` lifts to a
member of every `p`-completely étale covering family. -/
theorem ComplementaryLemmas.formalEtaleTopology_le_pointTopology (Z : Under R.right) (k : Type u) [Field k]
    [IsAlgClosed k] (e : Z.right ≅ CommRingCat.of k) (hp : (p : k) = 0) :
    PrismaticSite.formalEtaleTopology P R ≤ pointTopology (op Z) := by
  refine PrismaticSite.formalEtaleTopology_le P R _ fun X ι Y f hf z => ?_
  have h0 : ∀ a ∈ Ideal.span {(p : X.unop.right)}, (z.unop.right ≫ e.hom).hom a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hp, zero_mul]
  let φ : X.unop.right ⧸ Ideal.span {(p : X.unop.right)} →+* k := Ideal.Quotient.lift _ _ h0
  obtain ⟨i, hi⟩ := hf.2 ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  obtain ⟨w, hw⟩ := exists_lift_of_mem_range_comap (RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 (hf.1 i).2).2.2) φ hi
  have hv : (f i).unop.right ≫ CommRingCat.ofHom (w.comp (Ideal.Quotient.mk _)) ≫ e.inv =
      z.unop.right := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    ext x
    exact congrArg (· (Ideal.Quotient.mk _ x)) hw
  let v : (Y i).unop ⟶ Z :=
    Under.homMk (CommRingCat.ofHom (w.comp (Ideal.Quotient.mk _)) ≫ e.inv) (by
      rw [← Under.w (f i).unop, Category.assoc, hv, Under.w])
  exact ⟨_, v.op, f i, Presieve.ofArrows.mk i, Quiver.Hom.unop_inj (Under.UnderMorphism.ext hv)⟩

/-- Non-instance: no formal scheme over `X` with points is covered by the empty family.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.bot_notMem_formalEtaleTopology (X : (Under R.right)ᵒᵖ)
    (hX : ¬ IsUnit (p : X.unop.right)) :
    (⊥ : Sieve X) ∉ PrismaticSite.formalEtaleTopology P R X := fun h => by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal _ ((Ideal.span_singleton_eq_top (x := _)).not.2 hX)
  let _ := Ideal.Quotient.field m
  let k := AlgebraicClosure (X.unop.right ⧸ m)
  let φ : X.unop.right →+* k := (algebraMap _ k).comp (Ideal.Quotient.mk m)
  have hp : (p : k) = 0 := by
    rw [← map_natCast φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
      (hpm (Ideal.mem_span_singleton_self _)), map_zero]
  exact ComplementaryLemmas.formalEtaleTopology_le_pointTopology P R
    (Under.mk (X.unop.hom ≫ CommRingCat.ofHom φ)) k (Iso.refl _) hp _ h
    (Under.homMk (CommRingCat.ofHom φ) rfl).op

/-- Two disjoint copies of `X`, over `X`. -/
def ComplementaryLemmas.twoCopies : (Under R.right)ᵒᵖ :=
  op (Under.mk (CommRingCat.ofHom (RingHom.pi fun _ : ULift.{u} Bool => RingHom.id R.right)))

/-- The two copies of `X` in `twoCopies`. -/
def ComplementaryLemmas.copy (i : ULift.{u} Bool) : op (Under.mk (𝟙 R.right)) ⟶ twoCopies P R :=
  (Under.homMk (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} Bool => R.right) i)) rfl).op

/-- Two disjoint copies of `X` are covered by the two copies together. -/
theorem ComplementaryLemmas.copies_mem_formalEtaleTopology :
    Sieve.generate (Presieve.ofArrows _ (copy P R)) ∈
      PrismaticSite.formalEtaleTopology P R (twoCopies P R) :=
  ComplementaryLemmas.pieces_mem_formalEtaleTopology P R _ _ Function.bijective_id

/-- If `p` is no unit, one copy of `X` alone does not cover the two disjoint copies: a point
of the other copy is left out. -/
theorem ComplementaryLemmas.copy_notMem_formalEtaleTopology (hR : ¬ IsUnit (p : R.right)) :
    Sieve.generate (Presieve.singleton (copy P R ⟨false⟩)) ∉
      PrismaticSite.formalEtaleTopology P R (twoCopies P R) := fun h => by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal _ ((Ideal.span_singleton_eq_top (x := _)).not.2 hR)
  let _ := Ideal.Quotient.field m
  let k := AlgebraicClosure (R.right ⧸ m)
  let φ : R.right →+* k := (algebraMap _ k).comp (Ideal.Quotient.mk m)
  have hp : (p : k) = 0 := by
    rw [← map_natCast φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
      (hpm (Ideal.mem_span_singleton_self _)), map_zero]
  obtain ⟨W, g, f, ⟨⟩, hg⟩ := ComplementaryLemmas.formalEtaleTopology_le_pointTopology P R
    (Under.mk (CommRingCat.ofHom φ)) k (Iso.refl _) hp _ h
    ((copy P R ⟨true⟩).unop ≫ Under.homMk (CommRingCat.ofHom φ) rfl).op
  have h1 : φ ((Pi.single ⟨true⟩ 1 : ULift.{u} Bool → R.right) ⟨true⟩) =
      g.unop.right.hom ((Pi.single ⟨true⟩ 1 : ULift.{u} Bool → R.right) ⟨false⟩) :=
    congrArg (fun t : op (Under.mk (CommRingCat.ofHom φ)) ⟶ twoCopies P R =>
      t.unop.right.hom (Pi.single ⟨true⟩ 1 : ULift.{u} Bool → R.right)) hg.symm
  rw [Pi.single_eq_same, map_one, Pi.single_eq_of_ne (by simp), map_zero] at h1
  exact one_ne_zero h1

/-- Characterisation: the sieves of the `p`-completely étale covering families cover in `X_ét`.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.generate_ofArrows_mem_smallEtaleTopology {X : PrismaticSite.SmallEtale P R}
    {ι : Type u} (Y : ι → PrismaticSite.SmallEtale P R) (f : ∀ i, Y i ⟶ X)
    (hf : IsPCompletelyEtaleFamily p
      fun i => ((ObjectProperty.ι _).map (f i).unop).right.hom) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.smallEtaleTopology P R X :=
  (GrothendieckTopology.mem_sInf _ _).2 fun _ hK => hK Y f hf

/-- Characterisation: a `p`-completely étale cover in `X_ét` generates a covering sieve.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.generate_mem_smallEtaleTopology {X Y : PrismaticSite.SmallEtale P R}
    (f : Y ⟶ X) (hf : ((ObjectProperty.ι _).map f.unop).right.hom.IsPCompletelyEtaleCover p) :
    Sieve.generate (Presieve.singleton f) ∈ PrismaticSite.smallEtaleTopology P R X := by
  rw [← Presieve.ofArrows_pUnit.{u}]
  exact ComplementaryLemmas.generate_ofArrows_mem_smallEtaleTopology P R _ _
    ⟨fun _ => hf.1, ComplementaryLemmas.coversModulo_of_faithfullyFlat hf.2⟩

/-- Characterisation: in `X_ét` a finite disjoint union is covered by its pieces.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.pieces_mem_smallEtaleTopology {X : PrismaticSite.SmallEtale P R} {ι : Type u}
    [Finite ι] (Y : ι → PrismaticSite.SmallEtale P R) (f : ∀ i, Y i ⟶ X)
    (hf : Function.Bijective fun b i => ((ObjectProperty.ι _).map (f i).unop).right.hom b) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ PrismaticSite.smallEtaleTopology P R X :=
  ComplementaryLemmas.generate_ofArrows_mem_smallEtaleTopology P R Y f
    (ComplementaryLemmas.isPCompletelyEtaleFamily_of_bijective_pi p _ hf)

/-- Degenerate: the empty formal scheme in `X_ét` is covered by no map at all.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem ComplementaryLemmas.bot_mem_smallEtaleTopology (X : PrismaticSite.SmallEtale P R)
    (hX : Subsingleton X.unop.obj.right) :
    (⊥ : Sieve X) ∈ PrismaticSite.smallEtaleTopology P R X := by
  refine (PrismaticSite.smallEtaleTopology P R).superset_covering ?_
    (ComplementaryLemmas.pieces_mem_smallEtaleTopology P R (ι := PEmpty.{u + 1}) (fun i => i.elim)
      (fun i => i.elim) ⟨fun _ _ _ => Subsingleton.elim (α := X.unop.obj.right) _ _,
        fun _ => ⟨(0 : X.unop.obj.right), funext fun i => i.elim⟩⟩)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact i.elim

/-- Characterisation: an object `Spf S` of `X_ét` in which `p` is a unit is empty (`S = 0`): for
`s ∈ S`, `(p^{-n} s)_n` is killed by `(x_n) ↦ (x_n - p x_{n+1})`, so derived `p`-completeness
forces `s = 0`.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.smallEtale_subsingleton_of_isUnit (X : PrismaticSite.SmallEtale P R)
    (h : IsUnit (p : X.unop.obj.right)) : Subsingleton X.unop.obj.right := by
  obtain ⟨u, hu⟩ := h
  refine subsingleton_of_forall_eq 0 fun s => ?_
  have hx := X.unop.property.2.1 (a₁ := fun n => (↑u⁻¹ : X.unop.obj.right) ^ n * s)
    (a₂ := fun _ => 0) (funext fun n => by
      linear_combination (-((↑u⁻¹ : X.unop.obj.right) ^ n * s)) * Units.mul_inv u +
        ((↑u⁻¹ : X.unop.obj.right) ^ (n + 1) * s) * hu)
  simpa only [pow_zero, one_mul] using congrFun hx 0

/-- Degenerate: `X → X` itself (`R` under `R`) is an object of `X_ét` when `R` is derived
`p`-complete: `id` is `p`-completely étale.
Catalogue: nt-con-relating-prismatic-sheaves-to-tale-sheaves. -/
theorem PrismaticSite.smallEtale_self
    (h : Function.Bijective fun x : ℕ → R.right => fun n => x n - (p : R.right) * x (n + 1)) :
    ∃ X : PrismaticSite.SmallEtale P R, X.unop.obj = Under.mk (𝟙 R.right) :=
  ⟨op ⟨Under.mk (𝟙 R.right), (RingHom.isPCompletelyEtaleCover_id p R.right).1, h⟩, rfl⟩

/-- Characterisation: along the identity of `X`, `(X/A)_∆ → (X/A)_∆` is the identity on objects.
Catalogue: nt-con-the-prismatic-topos-as-a-slice-topos. -/
theorem PrismaticSite.map_id_obj (x : PrismaticSite P R) :
    (PrismaticSite.map P R (𝟙 R)).obj x = x := by
  obtain ⟨⟨Q, η⟩⟩ := x
  simp only [PrismaticSite.map, op_id, CategoryTheory.Functor.map_id,
    Functor.whiskerLeft_id', PrismaticSite.points, Functor.comp_obj, Functor.flip_obj_obj,
    yoneda_obj_obj, Functor.op_obj]
  rfl

/-- Characterisation: `O_∆` is a crystal: `C ⊗_B B → C` is an isomorphism for every map of the
site, and `B` is derived `(p, I)`-complete.
Catalogue: nt-def-prismatic-crystal. -/
theorem PrismaticSite.isCrystal_unit : PrismaticSite.IsCrystal P R (PresheafOfModules.unit
    (PrismaticSite.structurePresheaf P R ⋙ Under.forget _ ⋙ forget₂ CommRingCat RingCat)) := by
  refine ⟨fun X a ha => ((PrismaticSite.toPrism P R).obj X.unop.unop).isPrism.derivedComplete a ha,
    fun X Y f N _ => ?_⟩
  have := isIso_extendScalars_self ((PrismaticSite.structurePresheaf P R).map f).right.hom
    ((PresheafOfModules.unit (PrismaticSite.structurePresheaf P R ⋙ Under.forget _ ⋙
      forget₂ CommRingCat RingCat)).map f) fun _ => rfl
  exact ⟨fun g g' h => (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ this) g g').1 h,
    fun h => ⟨@inv _ _ _ _ _ this ≫ h, @IsIso.hom_inv_id_assoc _ _ _ _ _ this _ h⟩⟩

/-- The zero presheaf of `O_∆`-modules. -/
noncomputable def PrismaticSite.zeroModule : PresheafOfModules.{u}
    (PrismaticSite.structurePresheaf P R ⋙ Under.forget _ ⋙ forget₂ CommRingCat RingCat) where
  obj _ := ModuleCat.of _ PUnit.{u + 1}
  map _ := 0
  map_id _ := by ext; exact Subsingleton.elim (α := PUnit) _ _
  map_comp _ _ := by ext; exact Subsingleton.elim (α := PUnit) _ _

/-- Degenerate: the zero presheaf of `O_∆`-modules is a crystal.
Catalogue: nt-def-prismatic-crystal. -/
theorem PrismaticSite.isCrystal_zero :
    PrismaticSite.IsCrystal P R (PrismaticSite.zeroModule P R) := by
  have _ : ∀ X, Subsingleton ((PrismaticSite.zeroModule P R).obj X) := fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  refine ⟨fun X a _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩,
    fun X Y f N _ => ⟨fun g g' _ => ?_, fun h => ⟨ModuleCat.ofHom
      (R := (PrismaticSite.structurePresheaf P R ⋙ Under.forget _ ⋙ forget₂ _ RingCat).obj Y)
      (X := PUnit) 0, ?_⟩⟩⟩
  · ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]
  · ext t
    obtain rfl : t = 0 := Subsingleton.elim _ _
    erw [TensorProduct.tmul_zero, map_zero, map_zero]

/-- Characterisation: objects of the perfect prismatic site have perfect prisms.
Catalogue: nt-def-perfect-prismatic-site-2. -/
theorem PrismaticSite.Perfect.isPerfect (x : PrismaticSite.Perfect P R) :
    ((PrismaticSite.toPrism P R).obj x.unop.obj).IsPerfect :=
  x.unop.property

/-- Degenerate: the zero object lies in the perfect prismatic site.
Catalogue: nt-def-perfect-prismatic-site-2. -/
theorem PrismaticSite.Perfect.nonempty : Nonempty (PrismaticSite.Perfect P R) :=
  ⟨op ⟨zeroElement P R, Prism.isPerfect_zero p⟩⟩

/-- Characterisation: an object of `(X/A)_∆` gives one of `(X)_∆` by forgetting the base, and the
prisms of `(X)_∆` are bounded.
Catalogue: nt-def-absolute-prismatic-site-2. -/
theorem AbsolutePrismaticSite.isBounded_of_prismaticSite (x : PrismaticSite P R) :
    ∃ y : AbsolutePrismaticSite p R.right, y.unop.1.obj = x.unop.1.right.obj ∧
      y.unop.1.obj.IsBounded :=
  ⟨op ⟨x.unop.1.right, x.unop.2.right⟩, rfl, x.unop.1.right.property⟩

/-- Forgetting the base, `(X/A)_∆ → (X)_∆`, `(B, η) ↦ (B, η.right)`. -/
def PrismaticSite.forgetBase : PrismaticSite P R ⥤ AbsolutePrismaticSite p R.right :=
  Functor.op
    { obj x := ⟨x.1.right, x.2.right⟩
      map f := ⟨f.1.right, congrArg (·.right) f.2⟩ }

/-- Characterisation: forgetting the base commutes with the projections of `(X/A)_∆` and `(X)_∆`
to prisms: `(B, η) ↦ (B, η.right) ↦ B` is `(B, η) ↦ B`.
Catalogue: nt-def-absolute-prismatic-site-2. -/
theorem PrismaticSite.forgetBase_comp_proj :
    PrismaticSite.forgetBase P R ⋙ (CategoryOfElements.π _ ⋙ ObjectProperty.ι _).op =
      (PrismaticSite.toPrism P R).op :=
  rfl

/-- Characterisation: forgetting the base is faithful: a map of `(X/A)_∆` is determined by its
prism map (maps under `A` form a subset of maps of prisms).
Catalogue: nt-def-absolute-prismatic-site-2. -/
theorem PrismaticSite.forgetBase_faithful : (PrismaticSite.forgetBase P R).Faithful :=
  ⟨fun {_ _} _ _ h => Quiver.Hom.unop_inj (Subtype.ext
    (StructuredArrow.hom_ext _ _ (congrArg (fun k => k.unop.1) h)))⟩

end Site

variable {p} in
/-- The zero prism with its unique `η : R → 0`, an element for `(X)_∆`. -/
def absZeroElement (R : CommRingCat.{u}) : (ObjectProperty.ι (Prism.IsBounded :
    ObjectProperty (Prism.{u} p)) ⋙ Prism.reduction p ⋙ coyoneda.obj (op R)).Elements :=
  ⟨boundedZero p, CommRingCat.ofHom ((Ideal.Quotient.mk _).comp (algebraMap R PUnit.{u + 1}))⟩

/-- Degenerate: the zero prism with its unique `η`, is a final object of the category of elements
of `(B, J) ↦ Hom(R, B/J)` (an initial object of `(X)_∆`).
Catalogue: nt-def-absolute-prismatic-site-2. -/
theorem AbsolutePrismaticSite.nonempty_isTerminal_zero (R : CommRingCat.{u}) :
    Nonempty (Limits.IsTerminal (absZeroElement (p := p) R)) :=
  ⟨Limits.IsTerminal.ofUniqueHom (fun x => ⟨ObjectProperty.homMk (toZero p x.1.obj), by
      apply CommRingCat.hom_ext; ext
      exact @Subsingleton.elim ((Prism.reduction p).obj (zeroPrism.{u} p)) _ _ _⟩)
    fun _ _ => Subtype.ext (ObjectProperty.hom_ext _ (hom_zero_ext p _ _))⟩

end
