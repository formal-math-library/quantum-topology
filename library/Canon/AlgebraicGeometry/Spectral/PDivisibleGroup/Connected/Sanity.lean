import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Connected
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic.Sanity
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic.Sanity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

universe u

open CategoryTheory Opposite

namespace EInfinityRingSpace.PDivisibleConnectedSanity

open ComplementaryLemmas EInfinityRingSpace.PDivisibleGroupSanity

/-- A zero ring has no prime ideals. -/
theorem isEmpty_primeSpectrum {S : Type*} [CommRing S] [Subsingleton S] :
    IsEmpty (PrimeSpectrum S) :=
  ⟨fun x => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (Subsingleton.elim (0 : S) 1 ▸ x.asIdeal.zero_mem))⟩

/-- `Spec` of a map of zero rings is bijective (both spectra are empty). -/
theorem bijective_comap_of_subsingleton {S T : Type*} [CommRing S] [CommRing T] [Subsingleton S]
    [Subsingleton T] (f : S →+* T) : Function.Bijective (PrimeSpectrum.comap f) :=
  ⟨fun a => (isEmpty_primeSpectrum.false a).elim, fun b => (isEmpty_primeSpectrum.false b).elim⟩

/-- The formal additive group `Ĝa : B ↦ Nil(B)` on commutative `k`-algebras. -/
def gaHat (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of ↥(nilradical (B : Type u))
  map f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, mem_nilradical.2 ((mem_nilradical.1 x.2).map f.hom)⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

section TruncPoly

open Polynomial

/-- The truncated polynomial algebra `k[x]/(x^(n+2))`. -/
abbrev TruncPoly (k : Type u) [Field k] (n : ℕ) : Type u :=
  AdjoinRoot (X ^ (n + 2) : k[X])

/-- `x^m = 0` in `k[x]/(x^(n+2))` for `m ≥ n + 2`. -/
theorem root_pow_eq_zero (k : Type u) [Field k] (n : ℕ) {m : ℕ} (hm : n + 2 ≤ m) :
    AdjoinRoot.root (X ^ (n + 2) : k[X]) ^ m = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow X hm

/-- `x^(n+1) ≠ 0` in `k[x]/(x^(n+2))`. -/
theorem root_pow_ne_zero (k : Type u) [Field k] (n : ℕ) :
    AdjoinRoot.root (X ^ (n + 2) : k[X]) ^ (n + 1) ≠ 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have := natDegree_le_of_dvd h (pow_ne_zero _ X_ne_zero)
  simp at this

variable {R : Type u} [CommRing R] {k : Type u} [Field k] [Algebra R k]

variable (R) in
/-- The `R`-algebra map `k[x]/(x^(n+2)) → k[x]/(x^(n+2))`, `x ↦ x^(n+1)`. -/
noncomputable def truncShift (n : ℕ) : TruncPoly k n →ₐ[R] TruncPoly k n :=
  AdjoinRoot.liftAlgHom _ (IsScalarTower.toAlgHom R k _) (AdjoinRoot.root _ ^ (n + 1)) (by
    rw [eval₂_X_pow, ← pow_mul]
    exact root_pow_eq_zero k n (by nlinarith))

variable (R) in
/-- The `R`-algebra map `k[x]/(x^(n+2)) → k[x]/(x^(n+2))`, `x ↦ 0`. -/
noncomputable def truncZero (n : ℕ) : TruncPoly k n →ₐ[R] TruncPoly k n :=
  AdjoinRoot.liftAlgHom _ (IsScalarTower.toAlgHom R k _) 0 (by
    rw [eval₂_X_pow, zero_pow (by omega)])

/-- If `f^n ≠ 0` and `f^(n+1) = 0`, then `1, f, …, f^n` are linearly independent. -/
theorem linearIndependent_pow {B : Type u} [CommRing B] [Algebra k B] (f : B) (n : ℕ)
    (h1 : f ^ n ≠ 0) (h2 : f ^ (n + 1) = 0) :
    LinearIndependent k (fun i : Fin (n + 1) => f ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ (m : ℕ) (i : Fin (n + 1)), (i : ℕ) = m → g i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hmul := congrArg (· * f ^ (n - m)) hg
      simp only [zero_mul, Finset.sum_mul] at hmul
      rw [Finset.sum_eq_single i] at hmul
      · rw [smul_mul_assoc, ← pow_add, hi, show m + (n - m) = n by omega] at hmul
        exact (smul_eq_zero.1 hmul).resolve_right h1
      · intro j _ hji
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · rw [ih j (hi ▸ hlt) j rfl, zero_smul, zero_mul]
        · rw [smul_mul_assoc, ← pow_add, pow_eq_zero_of_le (by omega) h2, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
  exact fun i => key i i rfl

/-- An `R`-algebra map `c : C → k[x]/(x^(r+2))` from an algebra `C` spanned by `r`
elements cannot separate `x ↦ x^(r+1)` from `x ↦ 0`. An element of `c(C)` on which they differ
has `x`-adic valuation `1` after subtracting its constant term, so its powers `1, f, …, f^(r+1)`
would be `r + 2` linearly independent elements of the `k`-span of `r` elements. -/
theorem comp_truncShift_eq {C : Type u} [CommRing C] [Algebra R C]
    (hk : Function.Surjective (algebraMap R k)) {r : ℕ} (s : Fin r → C)
    (hs : Submodule.span R (Set.range s) = ⊤) (c : C →ₐ[R] TruncPoly k r) :
    (truncShift R r).comp c = (truncZero R r).comp c := by
  classical
  by_contra hne
  obtain ⟨g, hg⟩ := not_forall.1 fun h => hne (AlgHom.ext h)
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (c g)
  obtain ⟨a, ha⟩ := hk (q.coeff 0)
  obtain ⟨q', hq'⟩ := X_dvd_sub_C (p := q)
  obtain ⟨q'', hq''⟩ := X_dvd_sub_C (p := q')
  set ρ := AdjoinRoot.root (X ^ (r + 2) : k[X])
  set u := AdjoinRoot.mk (X ^ (r + 2) : k[X]) q'
  set w := AdjoinRoot.mk (X ^ (r + 2) : k[X]) q''
  have hu : u = AdjoinRoot.of _ (q'.coeff 0) + ρ * w := by
    change _ = AdjoinRoot.mk _ (Polynomial.C (q'.coeff 0)) +
      AdjoinRoot.mk _ X * AdjoinRoot.mk _ q''
    rw [← map_mul, ← map_add, ← hq'', add_sub_cancel]
  have hsρ : truncShift R r ρ = ρ ^ (r + 1) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hzρ : truncZero R r ρ = 0 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hsof : truncShift R r (AdjoinRoot.of _ (q'.coeff 0)) = AdjoinRoot.of _ (q'.coeff 0) :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hf : c (g - algebraMap R C a) = ρ * u := by
    rw [map_sub, AlgHom.commutes, ← hq, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, ha,
      ← AdjoinRoot.mk_C, ← map_sub, hq', map_mul, AdjoinRoot.mk_X]
  have hcg : c g = ρ * u + algebraMap R _ a := by
    rw [← hf, map_sub, AlgHom.commutes, sub_add_cancel]
  have hρ : ρ ^ (r + 1) * ρ ^ (r + 1) = 0 := by
    rw [← pow_add]
    exact root_pow_eq_zero k r (by omega)
  have hdiff : truncShift R r (c g) - truncZero R r (c g) =
      AdjoinRoot.of _ (q'.coeff 0) * ρ ^ (r + 1) := by
    rw [hcg, map_add, map_add, AlgHom.commutes, AlgHom.commutes, add_sub_add_right_eq_sub,
      map_mul, map_mul, hu, map_add, map_mul, hsρ, hzρ, hsof, zero_mul, sub_zero]
    linear_combination truncShift R r w * hρ
  have ht : q'.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, sub_eq_zero] at hdiff
    exact hg hdiff
  have hunit : IsUnit u := by
    rw [hu]
    refine IsNilpotent.isUnit_add_left_of_commute ⟨r + 2, ?_⟩
      ((isUnit_iff_ne_zero.2 ht).map (AdjoinRoot.of _)) (Commute.all _ _)
    rw [mul_pow, root_pow_eq_zero k r le_rfl, zero_mul]
  generalize g - algebraMap R C a = z at hf
  have hf1 : c z ^ (r + 1) ≠ 0 := by
    rw [hf, mul_pow]
    intro h
    exact root_pow_ne_zero k r ((hunit.pow _).mul_left_eq_zero.1 h)
  have hf2 : c z ^ (r + 1 + 1) = 0 := by
    rw [hf, mul_pow, root_pow_eq_zero k r le_rfl, zero_mul]
  have himage : ∀ z, c z ∈ Submodule.span k (Set.range (c ∘ s)) := by
    intro z
    have hz : z ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x _ hx =>
      rw [map_smul, ← algebraMap_smul k b]
      exact Submodule.smul_mem _ _ hx
  have hspan : Set.range (fun i : Fin (r + 1 + 1) => c z ^ (i : ℕ)) ⊆
      Submodule.span k (Set.range (c ∘ s)) := by
    rintro _ ⟨i, rfl⟩
    change c z ^ (i : ℕ) ∈ _
    rw [← map_pow]
    exact himage _
  have hcard := linearIndependent_le_span' _ (linearIndependent_pow (c z) (r + 1) hf1 hf2)
    (Set.range (c ∘ s)) hspan
  have hle : Fintype.card (Set.range (c ∘ s)) ≤ r :=
    (Fintype.card_range_le _).trans (Fintype.card_fin r).le
  rw [Cardinal.mk_fin] at hcard
  have := (Nat.cast_le.1 hcard).trans hle
  omega

end TruncPoly

variable {k : Type u} [CommRing k]

/-- Non-instance: the empty family does not cover a nonzero algebra (`B → ∏ ∅ = 0` is not
faithfully flat).
Catalogue: ht-def-the-finite-flat-topology-on-calg-a. -/
theorem bot_not_mem_finiteFlatPrecoverage (A : CommAlgCat.{u} k) [Nontrivial A] :
    (⊥ : Presieve (op A)) ∉ CommAlgCat.finiteFlatPrecoverage k (op A) := by
  rintro ⟨n, B, φ, hS, -, -, hff⟩
  have : IsEmpty (Fin n) := ⟨fun i => by
    have h := Presieve.ofArrows.mk (Y := fun i => op (B i)) (f := fun i => (φ i).op) i
    rw [← hS] at h
    exact h⟩
  exact zero_ne_one (hff.injective (Subsingleton.elim _ _))

/-- Degenerate case: the empty family covers the zero algebra (`Spec 0 = ∅`).
Catalogue: ht-def-the-finite-flat-topology-on-calg-a. -/
theorem generate_bot_mem_finiteFlatTopology (A : CommAlgCat.{u} k) [Subsingleton A] :
    Sieve.generate (⊥ : Presieve (op A)) ∈ CommAlgCat.finiteFlatTopology k (op A) := by
  refine Precoverage.generate_mem_toGrothendieck ⟨0, fun i => i.elim0, fun i => i.elim0,
    le_antisymm bot_le (by rintro _ _ ⟨i⟩; exact i.elim0), ?_⟩
  have hb : Function.Bijective
      (RingHom.pi fun i : Fin 0 => (i.elim0 : A ⟶ (i.elim0 : CommAlgCat.{u} k)).hom.toRingHom) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨.of_surjective _ hb.2, .of_bijective hb, .of_bijective hb⟩

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring} {p : ℕ}
  [Fact p.Prime]

/-- A p-divisible group with no nonzero `p`-torsion is zero (its values are `p`-nilpotent).
-/
theorem eq_zero_of_pTorsion_eq_zero (G : PDivisibleGroupCat R₀ p)
    (h : ∀ (A : CommAlgCat.{u} R₀.ring) (y : G.obj.obj A), p • y = 0 → y = 0)
    (A : CommAlgCat.{u} R₀.ring) (x : G.obj.obj A) : x = 0 := by
  obtain ⟨n, hn⟩ := G.property.1 A x
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih => exact h A x (ih (p • x) (by rwa [smul_smul, ← pow_succ]))

/-- `G[p]` of a p-divisible group is corepresented by some `π₀R`-algebra. -/
theorem exists_corep (G : PDivisibleGroupCat R₀ p) : ∃ B : CommAlgCat.{u} R₀.ring,
    Nonempty (torsion R₀ G.obj (ULift.{u} (ZMod p)) ⋙ forget AddCommGrpCat ≅
      coyoneda.obj (op B)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨B, -, -, e⟩ := G.property.2.1 (ULift.{u} (ZMod p)) fun m => ⟨1, AddEquiv.ulift.injective
    (by rw [map_nsmul, map_zero, pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  exact ⟨B, e⟩

/-- Non-instance: multiplication by `p` is a monomorphism only of the zero p-divisible group.
Catalogue: ht-def-monomorphism-of-p-divisible-groups. -/
theorem eq_zero_of_isMonomorphism_mul (G : PDivisibleGroupCat R₀ p) (f : G ⟶ G)
    (hf : ∀ A x, (f.hom.app A).hom x = p • x) (hm : PDivisibleGroupCat.IsMonomorphism R₀ p f)
    (A : CommAlgCat.{u} R₀.ring) (x : G.obj.obj A) : x = 0 :=
  eq_zero_of_pTorsion_eq_zero G (fun A y hy => hm A y hy ((hf A y).trans hy)) A x

/-- Characterisation: a monomorphism is injective on all of `G(A)`, not only on `G[p](A)`.
Catalogue: ht-def-monomorphism-of-p-divisible-groups. -/
theorem injective_of_isMonomorphism {G G' : PDivisibleGroupCat R₀ p} (f : G ⟶ G')
    (hm : PDivisibleGroupCat.IsMonomorphism R₀ p f) (A : CommAlgCat.{u} R₀.ring) :
    Function.Injective (f.hom.app A).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := G.property.1 A x
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    exact hm A x (ih (p • x) (by rw [map_nsmul, hx, smul_zero]) (by rwa [smul_smul, ← pow_succ]))
      hx

/-- Test (EC2 Warning 2.4.5): multiplication by `p` is a strict epimorphism only of the zero
p-divisible group, although `p` is locally surjective on `G` (condition (3) of p-divisibility).
Catalogue: ht-def-strict-epimorphism-of-p-divisible-groups. -/
theorem eq_zero_of_isStrictEpimorphism_mul (G : PDivisibleGroupCat R₀ p) (f : G ⟶ G)
    (hf : ∀ A x, (f.hom.app A).hom x = p • x)
    (he : PDivisibleGroupCat.IsStrictEpimorphism R₀ p f) (A : CommAlgCat.{u} R₀.ring)
    (x : G.obj.obj A) : x = 0 := by
  obtain ⟨C, ⟨e⟩⟩ := exists_corep G
  refine eq_zero_of_pTorsion_eq_zero G (fun A y hy => ?_) A x
  obtain ⟨B, g, ⟨-, -, hg⟩, z, hz, hzy⟩ := he A y hy
  have h0 : (G.obj.map g).hom y = 0 := by rw [← hzy, hf, hz]
  obtain ⟨φ, hφ⟩ := (Set.ext_iff.1 (torsion_zmod_eval R₀ G.obj p A).2 y).2 hy
  change (show ULift.{u} (ZMod p) →+ G.obj.obj A from φ) (ULift.up 1) = y at hφ
  have hmap : (torsion R₀ G.obj (ULift.{u} (ZMod p))).map g φ =
      (torsion R₀ G.obj (ULift.{u} (ZMod p))).map g 0 := by
    apply (torsion_zmod_eval R₀ G.obj p B).1
    change (G.obj.map g).hom ((show ULift.{u} (ZMod p) →+ G.obj.obj A from φ) (ULift.up 1)) =
      (G.obj.map g).hom ((0 : ULift.{u} (ZMod p) →+ G.obj.obj A) (ULift.up 1))
    rw [hφ, h0, AddMonoidHom.zero_apply, map_zero]
  have key : ∀ χ, e.hom.app B ((torsion R₀ G.obj (ULift.{u} (ZMod p))).map g χ) =
      e.hom.app A χ ≫ g := fun χ => (NatTrans.naturality_apply e.hom g χ).trans rfl
  have hC : e.hom.app A φ = e.hom.app A 0 := by
    have h2 := (key φ).symm.trans ((congrArg (e.hom.app B) hmap).trans (key 0))
    refine CommAlgCat.hom_ext (AlgHom.ext fun c => hg.injective ?_)
    exact congrArg (fun h : C ⟶ B => h.hom c) h2
  have hφ0 : φ = 0 := (e.app A).toEquiv.injective hC
  rw [← hφ, hφ0]
  rfl

/-- Characterisation, easiest instance: a map onto `G'[p](A)` for every `A` is a strict epimorphism
(the identity cover suffices).
Catalogue: ht-def-strict-epimorphism-of-p-divisible-groups. -/
theorem isStrictEpimorphism_of_surjective {G G' : PDivisibleGroupCat R₀ p} (f : G ⟶ G')
    (hs : ∀ (A : CommAlgCat.{u} R₀.ring) (y : G'.obj.obj A), p • y = 0 →
      ∃ x, p • x = 0 ∧ (f.hom.app A).hom x = y) :
    PDivisibleGroupCat.IsStrictEpimorphism R₀ p f := fun A y hy => by
  obtain ⟨x, hx, rfl⟩ := hs A y hy
  have hb : Function.Bijective (𝟙 A : A ⟶ A).hom.toRingHom := ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
  exact ⟨A, 𝟙 A, ⟨.of_surjective _ hb.2, .of_bijective hb, .of_bijective hb⟩, x, hx, by simp⟩

/-- Degenerate case: over the zero ring every p-divisible group is connected (`Spec 0 = ∅`).
Catalogue: ht-def-connected-p-divisible-group. -/
theorem isConnected_of_subsingleton [Subsingleton R₀.ring] (G : PDivisibleGroupCat R₀ p) :
    PDivisibleGroupCat.IsConnected R₀ p G := by
  obtain ⟨B, e⟩ := exists_corep G
  have : Subsingleton B := subsingleton_of_zero_eq_one (by
    rw [← map_zero (algebraMap R₀.ring B), ← map_one (algebraMap R₀.ring B),
      Subsingleton.elim (0 : R₀.ring) 1])
  exact ⟨B, e, bijective_comap_of_subsingleton _⟩

/-- Non-instance: if `G[p]` is corepresented by `π₀R × π₀R` (two copies of `Spec π₀R`, e.g. the
constant `ℤ/2`), `G` is not connected, although `Spec → Spec π₀R` is onto.
Catalogue: ht-def-connected-p-divisible-group. -/
theorem not_isConnected_of_corep_prod [Nontrivial R₀.ring] (G : PDivisibleGroupCat R₀ p)
    (e₀ : torsion R₀ G.obj (ULift.{u} (ZMod p)) ⋙ forget AddCommGrpCat ≅
      coyoneda.obj (op (CommAlgCat.of R₀.ring (R₀.ring × R₀.ring)))) :
    ¬ PDivisibleGroupCat.IsConnected R₀ p G := by
  rintro ⟨B, ⟨e⟩, hB⟩
  let i : CommAlgCat.of R₀.ring (R₀.ring × R₀.ring) ≅ B :=
    (Coyoneda.fullyFaithful.preimageIso (e.symm ≪≫ e₀)).unop
  have hs : Function.Surjective (i.inv.hom : B →+* R₀.ring × R₀.ring) := fun x =>
    ⟨i.hom.hom x, by change (i.hom ≫ i.inv).hom x = x; simp⟩
  have hinj : Function.Injective
      (PrimeSpectrum.comap (algebraMap R₀.ring (R₀.ring × R₀.ring))) := by
    rw [← i.inv.hom.comp_algebraMap, PrimeSpectrum.comap_comp]
    exact hB.1.comp (PrimeSpectrum.comap_injective_of_surjective _ hs)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R₀.ring
  have := hM.isPrime
  have hq := hinj (a₁ := ⟨M.prod ⊤, Ideal.isPrime_ideal_prod_top⟩)
    (a₂ := ⟨(⊤ : Ideal R₀.ring).prod M, Ideal.isPrime_ideal_prod_top'⟩)
    (by ext x; simp [Ideal.mem_prod])
  have h10 : ((1, 0) : R₀.ring × R₀.ring) ∈ (⊤ : Ideal R₀.ring).prod M := by
    simp [Ideal.mem_prod]
  have hq' : M.prod (⊤ : Ideal R₀.ring) = (⊤ : Ideal R₀.ring).prod M :=
    congrArg PrimeSpectrum.asIdeal hq
  rw [← hq'] at h10
  exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [Ideal.mem_prod] using h10))

/-- Degenerate case: if `(1)` is an ideal of definition (`π₀A/I = 0`), every p-divisible group
is formally connected.
Catalogue: ht-def-formally-connected-p-divisible-group. -/
theorem isFormallyConnected_of_top (A : AdicEInfinityRing P)
    (hA : IsIdealOfDefinition (⊤ : Ideal A.pi0.ring)) (G : PDivisibleGroupCat A.pi0 p) :
    PDivisibleGroupCat.IsFormallyConnected p A G := by
  obtain ⟨B, e⟩ := exists_corep G
  have : Subsingleton (A.pi0.ring ⧸ (⊤ : Ideal A.pi0.ring)) := Ideal.Quotient.subsingleton_iff.2 rfl
  have : Subsingleton (B ⧸ (⊤ : Ideal A.pi0.ring).map (algebraMap A.pi0.ring B)) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.map_top _)
  exact ⟨⊤, hA, B, e, bijective_comap_of_subsingleton _⟩

/-- Agreement: a connected p-divisible group over an adic `E∞`-ring is formally connected.
Catalogue: ht-def-formally-connected-p-divisible-group. -/
theorem isFormallyConnected_of_isConnected (A : AdicEInfinityRing P)
    (G : PDivisibleGroupCat A.pi0 p) (hG : PDivisibleGroupCat.IsConnected A.pi0 p G) :
    PDivisibleGroupCat.IsFormallyConnected p A G := by
  obtain ⟨B, e, hB⟩ := hG
  obtain ⟨I, hI⟩ := A.isAdicTopology
  refine ⟨I, hI, B, e, ?_⟩
  have hsq : ∀ Q : PrimeSpectrum (B ⧸ I.map (algebraMap A.pi0.ring B)),
      PrimeSpectrum.comap (Ideal.Quotient.mk I) (PrimeSpectrum.comap (Ideal.quotientMap
        (I.map (algebraMap A.pi0.ring B)) (algebraMap A.pi0.ring B) Ideal.le_comap_map) Q) =
      PrimeSpectrum.comap (algebraMap A.pi0.ring B)
        (PrimeSpectrum.comap (Ideal.Quotient.mk (I.map (algebraMap A.pi0.ring B))) Q) := fun Q =>
    PrimeSpectrum.ext (Ideal.ext fun x => by simp)
  have hI' := PrimeSpectrum.comap_injective_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have hJ := PrimeSpectrum.comap_injective_of_surjective _
    (Ideal.Quotient.mk_surjective (I := I.map (algebraMap A.pi0.ring B)))
  refine ⟨fun Q₁ Q₂ h => hJ (hB.1 ?_), fun P' => ?_⟩
  · rw [← hsq, ← hsq, h]
  · obtain ⟨Q', hQ'⟩ := hB.2 (PrimeSpectrum.comap (Ideal.Quotient.mk I) P')
    have hle : I.map (algebraMap A.pi0.ring B) ≤ Q'.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have : x ∈ (PrimeSpectrum.comap (algebraMap A.pi0.ring B) Q').asIdeal := by
        rw [hQ']
        simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact this
    have hQ : Q' ∈ Set.range
        (PrimeSpectrum.comap (Ideal.Quotient.mk (I.map (algebraMap A.pi0.ring B)))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact hle
    obtain ⟨Q, rfl⟩ := hQ
    exact ⟨Q, hI' (by rw [hsq, hQ'])⟩

section MuPInf

open Polynomial

variable (R₀ p)

/-- A map with a retraction that is an isomorphism up to nilpotents is a bijection on
spectra. -/
theorem bijective_comap_of_retraction {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (ε : T →+* S) (hε : ∀ s, ε (f s) = s) (hn : ∀ t, IsNilpotent (t - f (ε t))) :
    Function.Bijective (PrimeSpectrum.comap f) := by
  have hmem : ∀ (Q : PrimeSpectrum T) (t : T), t ∈ Q.asIdeal ↔ f (ε t) ∈ Q.asIdeal := fun Q t => by
    have h := nilradical_le_prime Q.asIdeal (mem_nilradical.2 (hn t))
    exact ⟨fun ht => by simpa using Q.asIdeal.sub_mem ht h, fun ht => by
      simpa using Q.asIdeal.add_mem h ht⟩
  refine ⟨fun Q Q' h => PrimeSpectrum.ext (Ideal.ext fun t => ?_), fun Q =>
    ⟨PrimeSpectrum.comap ε Q, PrimeSpectrum.ext (Ideal.ext fun s => ?_)⟩⟩
  · rw [hmem Q, hmem Q']
    exact Ideal.ext_iff.1 (congrArg PrimeSpectrum.asIdeal h) (ε t)
  · change ε (f s) ∈ Q.asIdeal ↔ _
    rw [hε]

open AddMonoidAlgebra in
/-- In the group algebra of `ℤ/p` an element and its augmentation differ by a nilpotent
element modulo an ideal that contains a power of `p`. -/
theorem isNilpotent_mk_sub_augmentation {J : Ideal k[ULift.{u} (ZMod p)]} {n : ℕ}
    (hn : (p : k[ULift.{u} (ZMod p)]) ^ n ∈ J) (b : k[ULift.{u} (ZMod p)]) :
    IsNilpotent (Ideal.Quotient.mk J
      (b - algebraMap k _ (AddMonoidAlgebra.lift k k (ULift.{u} (ZMod p)) 1 b))) := by
  have hp : IsNilpotent (p : k[ULift.{u} (ZMod p)] ⧸ J) := ⟨n, by
    rw [← map_natCast (Ideal.Quotient.mk J), ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hn⟩
  induction b using AddMonoidAlgebra.induction_on with
  | of m =>
    let g := Ideal.Quotient.mk J (AddMonoidAlgebra.single m 1)
    have hg : g ^ p = 1 := by
      rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]
      have : p • m = 0 := AddEquiv.ulift.injective (by
        rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      rw [this]
      exact map_one _
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) 1 (g - 1)
    have h : IsNilpotent ((g - 1) ^ p) := by
      rw [add_sub_cancel, hg, one_pow] at hr
      have : (g - 1) ^ p = p * -(1 * (g - 1) * r) := by linear_combination -hr
      rw [this]
      exact (Commute.all _ _).isNilpotent_mul_right hp
    have e : Ideal.Quotient.mk J (AddMonoidAlgebra.of k (ULift.{u} (ZMod p))
        (Multiplicative.ofAdd m) - algebraMap k _ (AddMonoidAlgebra.lift k k (ULift.{u} (ZMod p)) 1
          (AddMonoidAlgebra.of k (ULift.{u} (ZMod p)) (Multiplicative.ofAdd m)))) = g - 1 := by
      rw [map_sub, AddMonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, map_one]
      rfl
    rw [e]
    exact (IsNilpotent.pow_iff_pos (Fact.out : p.Prime).ne_zero).1 h
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (Commute.all _ _).isNilpotent_add hx hy
  | smul r x hx =>
    rw [map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def, ← smul_sub, Algebra.smul_def, map_mul]
    exact (Commute.all _ _).isNilpotent_mul_left hx

/-- Example: where `p` is topologically nilpotent, `μ_{p^∞}` is formally connected.
Catalogue: ht-def-formally-connected-p-divisible-group. -/
theorem isFormallyConnected_muPInf (A : AdicEInfinityRing P)
    (hp : IsTopologicallyNilpotent (p : A.pi0.ring)) :
    PDivisibleGroupCat.IsFormallyConnected p A ⟨_, isPDivisibleGroup_muPInf A.pi0 p⟩ := by
  obtain ⟨I, hI⟩ := A.isAdicTopology
  have hM : ∀ m : ULift.{u} (ZMod p), ∃ n : ℕ, p ^ n • m = 0 := fun m => ⟨1,
    AddEquiv.ulift.injective (by
      rw [map_nsmul, map_zero, pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  refine ⟨I, hI, CommAlgCat.of A.pi0.ring (AddMonoidAlgebra A.pi0.ring (ULift.{u} (ZMod p))),
    ⟨torsionMuPInfIso A.pi0 p _ hM⟩, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : A.pi0.ring) ^ n ∈ I := by
    unfold IsTopologicallyNilpotent at hp
    rw [hI.2.hasBasis_nhds_zero.tendsto_right_iff] at hp
    obtain ⟨n, hn⟩ := (hp 1 trivial).exists
    exact ⟨n, by simpa using hn⟩
  let ε := AddMonoidAlgebra.lift A.pi0.ring A.pi0.ring (ULift.{u} (ZMod p)) 1
  have hJ : I.map (algebraMap A.pi0.ring (AddMonoidAlgebra A.pi0.ring (ULift.{u} (ZMod p)))) ≤
      I.comap ε.toRingHom := Ideal.map_le_iff_le_comap.2 fun x hx => by
    change ε (algebraMap _ _ x) ∈ I
    rw [AlgHom.commutes]
    exact hx
  refine bijective_comap_of_retraction _ (Ideal.quotientMap I ε.toRingHom hJ) (fun s => ?_)
    fun t => ?_
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    exact congrArg _ (ε.commutes s)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_sub]
    refine isNilpotent_mk_sub_augmentation p (n := n) ?_ b
    have h := Ideal.mem_map_of_mem
      (algebraMap A.pi0.ring (AddMonoidAlgebra A.pi0.ring (ULift.{u} (ZMod p)))) hn
    rwa [map_pow, map_natCast] at h

open ComplementaryLemmas.ModuleFunctor

/-- Example (conditional): over a complete `A` with `p` topologically nilpotent in `π₀A`, if `π₀A`
is `(p)`-complete, a formal group which is `Ĝ_m` on ordinary algebras is a p-divisible formal group:
the identity component of `μ_{p^∞}`.
Catalogue: ht-def-p-divisible-formal-group. -/
theorem isPDivisibleFormalGroup_gmHat (A : AdicEInfinityRing P) (hA : A.IsComplete)
    (hp : IsTopologicallyNilpotent (p : A.pi0.ring))
    (hR : ∃ M : A.ring.RingSpaceHomotopyModule,
      M.IsSelf ∧ M.IsComplete A.pi0 (Ideal.span {(p : A.pi0.ring)}))
    {H : FormalGroupCat A.pi0} (e : discrete A.pi0 H.obj ≅ gmHat A.pi0.ring) :
    IsPDivisibleFormalGroup p A H :=
  ⟨hA, hp, ⟨_, isPDivisibleGroup_muPInf A.pi0 p⟩, isFormallyConnected_muPInf p A hp,
    isIdentityComponent_muPInf_gmHat p hR _ e⟩

/-- The ring of `p`-adic integers with its `p`-adic topology. -/
noncomputable abbrev padicInt (P : Operad.EInfinityPair.{0}) (p : ℕ) [Fact p.Prime] :
    AdicEInfinityRing P :=
  AdicSanity.adicIdeal P ℤ_[p] (Ideal.span {(p : ℤ_[p])}) (Submodule.fg_span_singleton _)

/-- Example (conditional): a formal group which is `Ĝ_m` on ordinary algebras is a p-divisible
formal group over the `p`-adic integers, where `p` is topologically nilpotent and not nilpotent.
Catalogue: ht-def-p-divisible-formal-group. -/
theorem isPDivisibleFormalGroup_gmHat_padicInt {P : Operad.EInfinityPair.{0}}
    (hA : (padicInt P p).IsComplete)
    (hR : ∃ M : (padicInt P p).ring.RingSpaceHomotopyModule,
      M.IsSelf ∧ M.IsComplete (padicInt P p).pi0 (Ideal.span {(p : (padicInt P p).pi0.ring)}))
    {H : FormalGroupCat (padicInt P p).pi0} (e : discrete (padicInt P p).pi0 H.obj ≅ gmHat ℤ_[p]) :
    ¬ IsNilpotent (p : (padicInt P p).pi0.ring) ∧
      IsPDivisibleFormalGroup p (padicInt P p) H :=
  ⟨fun h => (Nat.cast_ne_zero (R := ℤ_[p])).2 (Fact.out : p.Prime).ne_zero
      (IsNilpotent.eq_zero (R := ℤ_[p]) h),
    isPDivisibleFormalGroup_gmHat p _ hA (AdicSanity.isTopologicallyNilpotent_of_mem
      (I := (Ideal.span {(p : ℤ_[p])} : Ideal (padicInt P p).pi0.ring))
      ⟨Submodule.fg_span_singleton _, rfl⟩ (Ideal.mem_span_singleton_self (p : ℤ_[p]))) hR e⟩

end MuPInf

open ComplementaryLemmas.ModuleFunctor in
/-- Positive instance (conditional): over a complete `A` with `p` topologically nilpotent in `π₀A`,
if `π₀A` is `(p)`-complete, a formal group that vanishes on ordinary algebras is a p-divisible
formal group, witnessed by the zero p-divisible group `G = 0` (connected: `G[p] = Spec π₀A`).
Catalogue: ht-def-p-divisible-formal-group. -/
theorem isPDivisibleFormalGroup_zero (A : AdicEInfinityRing P) (hA : A.IsComplete)
    (hp : IsTopologicallyNilpotent (p : A.pi0.ring))
    (hR : ∃ M : A.ring.RingSpaceHomotopyModule,
      M.IsSelf ∧ M.IsComplete A.pi0 (Ideal.span {(p : A.pi0.ring)}))
    {H : FormalGroupCat A.pi0}
    (e : discrete A.pi0 H.obj ≅ (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) :
    IsPDivisibleFormalGroup p A H := by
  refine ⟨hA, hp, ⟨_, isPDivisibleGroup_zero A.pi0 p⟩,
    isFormallyConnected_of_isConnected A _ ?_, (isIdentityComponent_zero_iff e).2 hR⟩
  have hB : ∀ (A' : CommAlgCat.{u} A.pi0.ring) (g h : CommAlgCat.of A.pi0.ring A.pi0.ring ⟶ A'),
      g = h := fun A' g h =>
    CommAlgCat.hom_ext (Subsingleton.elim (α := A.pi0.ring →ₐ[A.pi0.ring] A') _ _)
  refine ⟨CommAlgCat.of A.pi0.ring A.pi0.ring, ⟨NatIso.ofComponents (fun A' =>
    Equiv.toIso ⟨fun _ => CommAlgCat.ofHom (Algebra.ofId A.pi0.ring A'),
      fun _ => (0 : ULift.{u} (ZMod p) →+ PUnit.{u + 1}),
      fun φ => AddMonoidHom.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _,
      fun g => hB A' _ _⟩) (fun f => ConcreteCategory.hom_ext _ _ fun _ => hB _ _ _)⟩, ?_⟩
  rw [Algebra.algebraMap_self, PrimeSpectrum.comap_id]
  exact Function.bijective_id

open ComplementaryLemmas.ModuleFunctor in
/-- Characterisation: a p-divisible formal group `Ĝ ≃ G°` takes `p`-power torsion values on
`p`-nilpotent algebras, since `Ĝ(A) ⊆ G(A)` there. Compare EC2 Example 2.3.16: `[p]` is not zero on
a nonzero p-divisible group.
Catalogue: ht-def-p-divisible-formal-group. -/
theorem exists_pow_nsmul_eq_zero_of_isPDivisibleFormalGroup (A : AdicEInfinityRing P)
    (H : FormalGroupCat A.pi0) (hH : IsPDivisibleFormalGroup p A H)
    (B : (pNilpotentAlgebras A.pi0 p).FullSubcategory) (x : (discrete A.pi0 H.obj).obj B.obj) :
    ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨-, -, G, -, -, ι, hι⟩ := hH
  obtain ⟨n, hn⟩ := G.property.1 B.obj ((ι.app B).hom x)
  exact ⟨n, (hι B).1 (by rw [map_nsmul, hn, map_zero])⟩

open ComplementaryLemmas.ModuleFunctor in
/-- Test (EC2 Example 2.3.16): over `A` with `π₀A` a nonzero `F_p`-algebra, no formal group `Ĝ`
with `Ĝ ≅ Ĝa = (B ↦ Nil(B))` is a p-divisible formal group. The identity-component map
`ι : Ĝ → G` lands in `G[p]` (`[p] = 0` on `Nil(B)`), which is corepresented by a finitely
generated `π₀A`-module `C`, and `Nil(–)` does not embed there: on `B = k[x]/(x^(r+2))` (`k` a
residue field of `π₀A`, `r` generators of `C`), `x ↦ x^(r+1)` and `x ↦ 0` agree on the image of
every `C → B` but not on `x`. No rigidity theorem is used.
Catalogue: ht-def-p-divisible-formal-group. -/
theorem not_isPDivisibleFormalGroup_of_iso_gaHat (A : AdicEInfinityRing P)
    [CharP A.pi0.ring p] [Nontrivial A.pi0.ring] (H : FormalGroupCat A.pi0)
    (e : discrete A.pi0 H.obj ≅ gaHat A.pi0.ring) : ¬ IsPDivisibleFormalGroup p A H := by
  classical
  rintro ⟨-, -, G, -, -, ι, hι⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨C, hC, -, ⟨E⟩⟩ := G.property.2.1 (ULift.{u} (ZMod p)) fun m => ⟨1,
    AddEquiv.ulift.injective
      (by rw [map_nsmul, map_zero, pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  obtain ⟨r, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hC.fg_top
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A.pi0.ring
  let := Ideal.Quotient.field m
  let B : CommAlgCat.{u} A.pi0.ring := CommAlgCat.of A.pi0.ring (TruncPoly (A.pi0.ring ⧸ m) r)
  have hpB : (p : B) = 0 := by
    rw [← map_natCast (algebraMap A.pi0.ring B), CharP.cast_eq_zero, map_zero]
  let Bn : (pNilpotentAlgebras A.pi0 p).FullSubcategory := ⟨B, ⟨1, by rw [pow_one, hpB]⟩⟩
  let ρ : (gaHat A.pi0.ring).obj B :=
    ⟨AdjoinRoot.root _, mem_nilradical.2 ⟨r + 2, root_pow_eq_zero _ r le_rfl⟩⟩
  let y := (ι.app Bn).hom ((e.inv.app B).hom ρ)
  have hy : p • y = 0 := by
    have hρ : p • ρ = 0 := Subtype.ext (by
      change p • (AdjoinRoot.root _ : B) = 0
      rw [nsmul_eq_mul, hpB, zero_mul])
    change p • (ι.app Bn).hom ((e.inv.app B).hom ρ) = 0
    rw [← map_nsmul, ← map_nsmul, hρ, map_zero, map_zero]
  obtain ⟨φ, hφ⟩ := (Set.ext_iff.1 (torsion_zmod_eval A.pi0 G.obj p B).2 y).2 hy
  change (show ULift.{u} (ZMod p) →+ G.obj.obj B from φ) (ULift.up 1) = y at hφ
  have key : ∀ α : B ⟶ B, E.hom.app B ((torsion A.pi0 G.obj (ULift.{u} (ZMod p))).map α φ) =
      E.hom.app B φ ≫ α := fun α => (NatTrans.naturality_apply E.hom α φ).trans rfl
  have hval : ∀ α : B ⟶ B, (show ULift.{u} (ZMod p) →+ G.obj.obj B from
      (torsion A.pi0 G.obj (ULift.{u} (ZMod p))).map α φ) (ULift.up 1) =
      (ι.app Bn).hom ((e.inv.app B).hom ((gaHat A.pi0.ring).map α ρ)) := by
    intro α
    change (G.obj.map α).hom ((show ULift.{u} (ZMod p) →+ G.obj.obj B from φ) (ULift.up 1)) = _
    rw [hφ]
    exact (NatTrans.naturality_apply ι (ObjectProperty.homMk α : Bn ⟶ Bn) _).symm.trans
      (congrArg (ι.app Bn).hom (NatTrans.naturality_apply e.inv α ρ).symm)
  let ψ : B ⟶ B := CommAlgCat.ofHom (truncShift A.pi0.ring r)
  let φ₀ : B ⟶ B := CommAlgCat.ofHom (truncZero A.pi0.ring r)
  have hc : E.hom.app B φ ≫ ψ = E.hom.app B φ ≫ φ₀ := CommAlgCat.hom_ext
    (comp_truncShift_eq Ideal.Quotient.mk_surjective s hs (E.hom.app B φ).hom)
  have h1 : (torsion A.pi0 G.obj (ULift.{u} (ZMod p))).map ψ φ =
      (torsion A.pi0 G.obj (ULift.{u} (ZMod p))).map φ₀ φ :=
    (E.app B).toEquiv.injective ((key ψ).trans (hc.trans (key φ₀).symm))
  have h2 := (hval ψ).symm.trans ((congrArg (fun χ : (torsion A.pi0 G.obj
    (ULift.{u} (ZMod p))).obj B => (show ULift.{u} (ZMod p) →+ G.obj.obj B from χ)
      (ULift.up 1)) h1).trans (hval φ₀))
  have h3 := congrArg (fun z => ((e.hom.app B).hom z).1) ((hι Bn).1 h2)
  simp only [Iso.inv_hom_id_app_apply] at h3
  apply root_pow_ne_zero (A.pi0.ring ⧸ m) r
  change truncShift A.pi0.ring r (AdjoinRoot.root _) = truncZero A.pi0.ring r (AdjoinRoot.root _)
    at h3
  simpa [truncShift, truncZero] using h3

omit [Fact p.Prime] in
/-- Characterisation: the p-divisible group `colim_k Ĝ[p^k]` of a formal group is `p`-nilpotent
(condition (1) of p-divisibility).
Catalogue: ht-con-the-p-divisible-group-associated-to-a-formal-group-with-fini. -/
theorem exists_pow_nsmul_eq_zero_pDivisibleGroup (H : FormalGroupCat R₀)
    (A : CommAlgCat.{u} R₀.ring) (x : (FormalGroupCat.pDivisibleGroup R₀ p H).obj A) :
    ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.1 x.2
  exact ⟨n, Subtype.ext hn⟩

open ComplementaryLemmas.ModuleFunctor in
omit [Fact p.Prime] in
/-- Characterisation, clause (iii) in its easiest instance: where `Ĝ(A)` is `p`-power torsion (e.g.
`A` truncated and `p`-nilpotent), `G(A) → Ĝ(A)` is onto. Every `x` of `p`-power order is a point of
`G = colim_k Ĝ[p^k]`, not only those of order `p`.
Catalogue: ht-con-the-p-divisible-group-associated-to-a-formal-group-with-fini. -/
theorem exists_pDivisibleGroup_val_eq (H : FormalGroupCat R₀) (A : CommAlgCat.{u} R₀.ring)
    (hA : ∀ x : (discrete R₀ H.obj).obj A, ∃ n : ℕ, p ^ n • x = 0) (y : (discrete R₀ H.obj).obj A) :
    ∃ x : (FormalGroupCat.pDivisibleGroup R₀ p H).obj A, x.1 = y :=
  ⟨⟨y, AddCommGroup.mem_primaryComponent.2 (hA y)⟩, rfl⟩

end EInfinityRingSpace.PDivisibleConnectedSanity
