import Canon.AlgebraicGeometry.Spectral.FpqcSheaf
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

universe u

open CategoryTheory Opposite TensorProduct

namespace CommAlgCat.FpqcSheafSanity

/-- The zero `R`-algebra, `Spec 0 = ∅`. -/
abbrev zero (R : Type u) [CommRing R] : CommAlgCat.{u} R := CommAlgCat.of R PUnit.{u + 1}

/-- `ℤ` as a `ℤ`-algebra. -/
abbrev intAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- `ℤ/2` as a `ℤ`-algebra. -/
abbrev zmodTwo : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 2)

/-- The quotient map `ℤ → ℤ/2`. -/
abbrev toZModTwo : intAlg ⟶ zmodTwo := CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2))

/-- The empty sieve covers `Spec 0` in the fpqc topology (the empty family is jointly surjective
onto the empty spectrum).
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem bot_mem_fpqcTopology_zero (R : Type u) [CommRing R] :
    (⊥ : Sieve (op (zero R))) ∈ fpqcTopology R (op (zero R)) := by
  rw [← Sieve.generate_bot]
  refine Precoverage.generate_mem_toGrothendieck
    ⟨fun _ _ h => False.elim h, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun p => ?_⟩
  exact absurd ((Ideal.eq_top_iff_one _).2
    (show (1 : PUnit.{u + 1}) ∈ p.asIdeal from p.asIdeal.zero_mem)) p.isPrime.ne_top

/-- Every object of `Shv_fpqc(A; Set)` takes the zero algebra to a point (at most one element).
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem subsingleton_obj_zero {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}
    (A₀ : A.Pi0Ring) (F : EInfinityRingSpace.FpqcSheaf A₀ (Type u)) :
    Subsingleton (F.obj.obj (zero A₀.ring)) := by
  have t := Sheaf.isTerminalOfBotCover
    (⟨unopUnop _ ⋙ F.obj, F.property⟩ : Sheaf (fpqcTopology A₀.ring) (Type u))
    (op (zero A₀.ring)) (bot_mem_fpqcTopology_zero A₀.ring)
  exact @Unique.instSubsingleton _ (Limits.Types.isTerminalEquivUnique _ t)

/-- The constant functor with value a two-element set is not an fpqc sheaf.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem not_isFpqcSheaf_const_bool (R : Type u) [CommRing R] :
    ¬ IsFpqcSheaf ((Functor.const (CommAlgCat.{u} R)).obj (ULift.{u} Bool)) := by
  intro h
  have t := Sheaf.isTerminalOfBotCover
    (⟨_, h⟩ : Sheaf (fpqcTopology R) (Type u)) (op (zero R)) (bot_mem_fpqcTopology_zero R)
  have := @Subsingleton.elim (ULift.{u} Bool)
    (@Unique.instSubsingleton _ (Limits.Types.isTerminalEquivUnique _ t)) ⟨true⟩ ⟨false⟩
  simp at this

/-- A faithfully flat map `A → B` generates an fpqc-covering sieve on `Spec A`.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem generate_singleton_mem_fpqcTopology (R : Type u) [CommRing R] {A B : CommAlgCat.{u} R}
    (f : A ⟶ B) (hf : f.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton f.op) ∈ fpqcTopology R (op A) := by
  obtain ⟨hflat, hsurj⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective (f := _)).1 hf
  refine Precoverage.generate_mem_toGrothendieck ⟨?_, 1, fun _ => op B, fun _ => f.op,
    fun _ => Presieve.singleton_self _, fun p => ?_⟩
  · rintro _ _ ⟨⟩
    exact hflat
  · obtain ⟨q, hq⟩ := hsurj p
    exact ⟨0, q, hq⟩

/-- No fpqc-covering presieve of `Spec ℤ` contains `Spec 𝔽₂ → Spec ℤ`: `ℤ/2` is not flat over `ℤ`
(although `{ℤ → ℤ[1/2], ℤ → ℤ/2}` is jointly surjective).
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem toZModTwo_not_mem_fpqcPrecoverage (S : Presieve (op intAlg)) (hS : S toZModTwo.op) :
    S ∉ fpqcPrecoverage ℤ (op intAlg) := by
  intro h
  have hflat : Module.Flat ℤ (ZMod 2) := RingHom.flat_algebraMap_iff.1 (h.1 _ hS)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod 2)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  have h10 : (1 : ZMod 2) = 0 :=
    hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0 by rw [two_smul, smul_zero]; decide)
  exact absurd h10 (by decide)

/-- The empty presieve does not cover `Spec ℤ`: fpqc covers are jointly surjective.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem bot_not_mem_fpqcPrecoverage_int :
    (⊥ : Presieve (op intAlg)) ∉ fpqcPrecoverage ℤ (op intAlg) := by
  rintro ⟨-, n, Y, f, hS, hsurj⟩
  obtain ⟨i, -, -⟩ := hsurj (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)
  exact hS i

open AlgebraicGeometry in
/-- `fpqcPrecoverage R` is Mathlib's fpqc precoverage on schemes (`Scheme.fpqcPrecoverage`,
quasi-compact jointly surjective families of flat morphisms) pulled back along
`Spec : (CommAlgCat R)ᵒᵖ ⥤ Scheme`.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem fpqcPrecoverage_eq_comap (R : Type u) [CommRing R] :
    fpqcPrecoverage R = Scheme.fpqcPrecoverage.comap
      ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙ Scheme.Spec) := by
  set F := (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙ Scheme.Spec
  ext X S
  let E : PreZeroHypercover (F.obj X) :=
    { I₀ := {x : Σ Z, Z ⟶ X // S x.2}, X := fun i => F.obj i.1.1, f := fun i => F.map i.1.2 }
  have hE : S.map F = E.presieve₀ := by
    apply le_antisymm
    · rintro _ _ ⟨h⟩
      exact Presieve.ofArrows.mk (⟨⟨_, _⟩, h⟩ : E.I₀)
    · rintro _ _ ⟨i⟩
      exact Presieve.map.of i.2
  rw [Precoverage.mem_comap_iff, hE]
  refine Iff.trans ?_ (and_congr Scheme.presieve₀_mem_qcPrecoverage_iff
    (Scheme.presieve₀_mem_precoverage_iff (P := @Flat) E)).symm
  constructor
  · rintro ⟨hflat, n, Y, f, hS, hsurj⟩
    have hsurjE : ∀ x : F.obj X, ∃ i, x ∈ Set.range (E.f i) := fun x => by
      obtain ⟨k, q, hq⟩ := hsurj x
      exact ⟨⟨⟨_, f k⟩, hS k⟩, q, hq⟩
    refine ⟨?_, hsurjE, fun i => Flat.SpecMap_iff.2 (hflat _ i.2)⟩
    let V : Scheme.Cover.{0} (Scheme.precoverage ⊤) (F.obj X) :=
      { I₀ := Fin n, X := fun k => F.obj (Y k), f := fun k => F.map (f k),
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun x => by obtain ⟨k, q, hq⟩ := hsurj x; exact ⟨k, q, hq⟩,
            fun _ => trivial⟩ }
    have (k : Fin n) : QuasiCompact (V.f k) := by
      change QuasiCompact (Spec.map _); infer_instance
    have : QuasiCompactCover V.toPreZeroHypercover := .of_finite
    exact .of_hom (𝒱 := V.toPreZeroHypercover)
      { s₀ := fun k => ⟨⟨_, f k⟩, hS k⟩, h₀ := fun _ => 𝟙 _ }
  · rintro ⟨hqc, hsurj, hflat⟩
    refine ⟨fun Y f hf => Flat.SpecMap_iff.1 (hflat ⟨⟨_, f⟩, hf⟩), ?_⟩
    have : CompactSpace (F.obj X) := by
      change CompactSpace (Spec _); infer_instance
    obtain ⟨n, a, V, -, hV⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact E
      (U := ⊤) isCompact_univ
    refine ⟨n, fun k => (a k).1.1, fun k => (a k).1.2, fun k => (a k).2, fun p => ?_⟩
    have hp : (p : F.obj X) ∈ ⋃ k, E.f (a k) '' (V k) := by
      rw [hV]; trivial
    obtain ⟨k, q, -, hq⟩ := Set.mem_iUnion.1 hp
    exact ⟨k, q, hq⟩

/-- `B ⊗_A C` is nonzero when `C` is flat over `A` and some prime of `B` lies over a point
of the image of `Spec C → Spec A`. -/
theorem nontrivial_tensorProduct_of_flat {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Module.Flat A C] (p : PrimeSpectrum B)
    (hp : PrimeSpectrum.comap (algebraMap A B) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap A C))) :
    Nontrivial (B ⊗[A] C) := by
  set r := PrimeSpectrum.comap (algebraMap A B) p
  have h1 : Nontrivial (r.asIdeal.ResidueField ⊗[A] C) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap r).2 hp
  let ι : r.asIdeal.ResidueField →ₐ[A] p.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ _ _ (Algebra.ofId _ _) rfl
  have h2 : Function.Injective (ι.toLinearMap.rTensor C) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ ι.toRingHom.injective
  have h3 : Nontrivial (p.asIdeal.ResidueField ⊗[A] C) := h2.nontrivial
  exact RingHom.domain_nontrivial
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B p.asIdeal.ResidueField)
      (AlgHom.id A C)).toRingHom

/-- Helper for the localisation family: each prime of `ℤ_(P)` lies over a prime contained in `P`. -/
theorem comap_le_of_ofArrows_localization {Z : (CommAlgCat.{0} ℤ)ᵒᵖ}
    {g : Z ⟶ op (CommAlgCat.of ℤ ℤ)}
    (hg : Presieve.ofArrows (fun P : PrimeSpectrum ℤ =>
      op (CommAlgCat.of ℤ (Localization.AtPrime P.asIdeal)))
      (fun P => (CommAlgCat.ofHom (Algebra.ofId ℤ (Localization.AtPrime P.asIdeal))).op) g) :
    ∃ P : PrimeSpectrum ℤ, ∀ q : PrimeSpectrum Z.unop,
      (PrimeSpectrum.comap g.unop.hom.toRingHom q).asIdeal ≤ P.asIdeal := by
  obtain ⟨P, rfl, rfl⟩ := Presieve.ofArrows_surj _ _ hg
  refine ⟨P, fun q x hx => ?_⟩
  by_contra hxP
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime P.asIdeal) x) :=
    IsLocalization.map_units _ (⟨x, hxP⟩ : P.asIdeal.primeCompl)
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, eq_intCast] at hx
  rw [eq_intCast] at hu
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)

/-- The localisations `{ℤ → ℤ_(p)}` over all primes `p` form a flat, jointly surjective family that
is not an fpqc cover of `Spec ℤ`: no finitely many of them are jointly surjective (the finiteness,
⸢qc⸣, clause).
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem ofArrows_localization_not_mem_fpqcPrecoverage :
    Presieve.ofArrows (fun P : PrimeSpectrum ℤ =>
      op (CommAlgCat.of ℤ (Localization.AtPrime P.asIdeal)))
      (fun P => (CommAlgCat.ofHom (Algebra.ofId ℤ (Localization.AtPrime P.asIdeal))).op) ∉
      fpqcPrecoverage ℤ (op (CommAlgCat.of ℤ ℤ)) := by
  rintro ⟨-, n, Y, f, hS, hsurj⟩
  choose P hP using fun k => comap_le_of_ofArrows_localization (hS k)
  have hsub (k : Fin n) : {ℓ : ℕ | ℓ.Prime ∧ (ℓ : ℤ) ∈ (P k).asIdeal}.Subsingleton := by
    rintro ℓ ⟨hℓ, hℓP⟩ ℓ' ⟨hℓ', hℓ'P⟩
    by_contra hne
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hℓ hℓ').2 hne)
    exact (P k).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ Ideal.add_mem _
      (Ideal.mul_mem_left _ a hℓP) (Ideal.mul_mem_left _ b hℓ'P)))
  have hfin : {ℓ : ℕ | ℓ.Prime ∧ ∃ k, (ℓ : ℤ) ∈ (P k).asIdeal}.Finite :=
    (Set.finite_iUnion fun k => (hsub k).finite).subset fun ℓ ⟨hℓ, k, hk⟩ =>
      Set.mem_iUnion.2 ⟨k, hℓ, hk⟩
  obtain ⟨ℓ, hℓ, hℓP⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
  have hprime : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).2
      (Int.prime_iff_natAbs_prime.2 (by simpa using hℓ))
  obtain ⟨k, q, hq⟩ := hsurj ⟨_, hprime⟩
  have := hP k q
  rw [hq] at this
  exact hℓP ⟨hℓ, k, this (Ideal.subset_span rfl)⟩

/-- An algebra receiving a map from the zero algebra is zero. -/
theorem subsingleton_of_hom_zero {R : Type u} [CommRing R] {B : CommAlgCat.{u} R}
    (φ : zero R ⟶ B) : Subsingleton B :=
  subsingleton_of_zero_eq_one (by rw [← map_zero φ.hom, ← map_one φ.hom])

/-- There is at most one map out of the zero algebra. -/
instance {R : Type u} [CommRing R] (B : CommAlgCat.{u} R) : Subsingleton (zero R ⟶ B) :=
  ⟨fun φ ψ => by
    have := subsingleton_of_hom_zero φ
    ext x
    exact Subsingleton.elim _ _⟩

/-- The map `0 → B` into a zero algebra `B`. -/
def homZeroOfSubsingleton {R : Type u} [CommRing R] (B : CommAlgCat.{u} R) [Subsingleton B] :
    zero R ⟶ B :=
  CommAlgCat.ofHom
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }

/-- The functor of points of the empty scheme, `A ↦ Hom(0, A)` (inhabited only at `A = 0`), is an
fpqc sheaf; it is not terminal-valued, so the fpqc topology is not the indiscrete one.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem isFpqcSheaf_coyoneda_zero (R : Type u) [CommRing R] :
    IsFpqcSheaf (coyoneda.obj (op (zero R))) := by
  rw [IsFpqcSheaf, isSheaf_iff_isSheaf_of_type, Precoverage.isSheaf_toGrothendieck_iff]
  intro X Y f S hS x hx
  have hP (W : (CommAlgCat.{u} R)ᵒᵖ) :
      Subsingleton ((unopUnop _ ⋙ coyoneda.obj (op (zero R))).obj (op W)) :=
    inferInstanceAs (Subsingleton (zero R ⟶ W.unop))
  suffices hY : Subsingleton Y.unop by
    refine ⟨homZeroOfSubsingleton Y.unop, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _⟩
  by_contra hY
  rw [not_subsingleton_iff_nontrivial] at hY
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Y.unop
  obtain ⟨hflat, n, Z, g, hSg, hsurj⟩ := hS
  obtain ⟨k, q, hq⟩ := hsurj (PrimeSpectrum.comap f.unop.hom.toRingHom ⟨m, hm.isPrime⟩)
  let A := X.unop
  let B := Y.unop
  let C := (Z k).unop
  let : Algebra A B := f.unop.hom.toRingHom.toAlgebra
  let : Algebra A C := (g k).unop.hom.toRingHom.toAlgebra
  have : Module.Flat A C := hflat _ (hSg k)
  have : SMulCommClass A R B := ⟨fun a r b => by
    simp only [Algebra.smul_def]; ring⟩
  have hW : Nontrivial (B ⊗[A] C) := nontrivial_tensorProduct_of_flat ⟨m, hm.isPrime⟩ ⟨q, hq⟩
  let W : CommAlgCat.{u} R := CommAlgCat.of R (B ⊗[A] C)
  let u : B ⟶ W := CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := R))
  let v : C ⟶ W := CommAlgCat.ofHom
    { (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom with
      commutes' := fun r => by
        change (1 : B) ⊗ₜ[A] algebraMap R C r = algebraMap R B r ⊗ₜ[A] (1 : C)
        rw [← (g k).unop.hom.commutes r, ← f.unop.hom.commutes r]
        exact (Algebra.TensorProduct.algebraMap_apply' (A := B) _).symm.trans
          (Algebra.TensorProduct.algebraMap_apply (S := A) _) }
  have huv : u.op ≫ f = v.op ≫ g k := by
    apply Quiver.Hom.unop_inj
    ext a
    change f.unop.hom a ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] (g k).unop.hom a
    exact (Algebra.TensorProduct.algebraMap_apply (S := A) _).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' (A := B) _)
  have hu : ((Sieve.generate S).pullback f).arrows u.op :=
    ⟨_, v.op, g k, hSg k, huv.symm⟩
  have := subsingleton_of_hom_zero (x u.op hu : zero R ⟶ W)
  exact not_subsingleton (B ⊗[A] C) this

/-- The empty sieve does not cover `Spec ℤ` in the fpqc topology.
Catalogue: ht-not-shv-fpqc-a-c. -/
theorem bot_not_mem_fpqcTopology_int :
    (⊥ : Sieve (op intAlg)) ∉ fpqcTopology ℤ (op intAlg) := by
  intro h
  have t := Sheaf.isTerminalOfBotCover
    (⟨_, isFpqcSheaf_coyoneda_zero ℤ⟩ : Sheaf (fpqcTopology ℤ) (Type)) (op intAlg) h
  have φ : zero ℤ ⟶ intAlg := (Limits.Types.isTerminalEquivUnique _ t).default
  have := subsingleton_of_hom_zero φ
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end CommAlgCat.FpqcSheafSanity
