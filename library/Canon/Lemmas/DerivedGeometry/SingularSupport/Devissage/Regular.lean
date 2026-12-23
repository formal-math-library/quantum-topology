import Canon.Lemmas.DerivedGeometry.SingularSupport.Devissage.Telescope
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Finitely generated modules lie in a dévissage class with enough regular quotients

Let `P` be a dévissage class of modules over a Noetherian ring `R`. Suppose that every prime `p`
contains an ideal `I` such that `R ⧸ I` is in `P` and finitely generated `R ⧸ I`-modules have
finite projective dimension at `p`. Then `P` contains every finitely generated module.

For a quotient `W / G` one takes for `I` the ideal of the smallest invariant closed subset through
`p`: it is regular at `p`, since its regular locus is invariant, open and dense. This is how
equivariant coherent sheaves are seen to generate the ind-coherent sheaves on `W`.

## Main results

* `CategoryTheory.ObjectProperty.IsDevissageClass.exists_localization_away`: finite projective
  dimension at a prime puts a localisation away from an element in the class.
* `CategoryTheory.ObjectProperty.IsDevissageClass.prop_of_finite`: the dévissage.
-/

universe u

open DirectSum

namespace CategoryTheory.ObjectProperty.IsDevissageClass

section Localization

variable {A : Type u} [CommRing A] {P : ObjectProperty (ModuleCat.{u} A)}
  (hP : P.IsDevissageClass)

include hP in
/-- A finite free module lies in a dévissage class containing the ring. -/
theorem fin_free (hA : P (ModuleCat.of A A)) (r : ℕ) : P (ModuleCat.of A (Fin r → A)) := by
  induction r with
  | zero => exact hP.of_subsingleton _
  | succ r ih =>
    refine hP.of_linearEquiv (Fin.consLinearEquiv A fun _ : Fin (r + 1) => A) ?_
    exact hP.of_exact₂ (LinearMap.inl A A (Fin r → A)) (LinearMap.snd A A (Fin r → A))
      LinearMap.inl_injective LinearMap.snd_surjective Function.Exact.inl_snd hA ih

include hP in
/-- A finitely generated module of finite projective dimension at a prime `p` has a localisation
away from an element outside `p` in a dévissage class containing the ring. -/
theorem exists_localization_away [IsNoetherianRing A] (hA : P (ModuleCat.of A A)) (p : Ideal A)
    [p.IsPrime] (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : HasProjectiveDimensionLT
      (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) (n + 1)) :
    ∃ f ∉ p, P (ModuleCat.of A (LocalizedModule.Away f M)) := by
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  induction n generalizing M with
  | zero =>
    have hproj : Module.Projective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
      (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hM)
    have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
      Module.free_of_flat_of_isLocalRing
    let b := Module.Free.chooseBasis (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
    obtain ⟨f, hf, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
      p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) (Localization.AtPrime p) b
    refine ⟨f, hf, ?_⟩
    let e₀ := Fintype.equivFin
      (Module.Free.ChooseBasisIndex (Localization.AtPrime p) (LocalizedModule p.primeCompl M))
    let e := ((b'.reindex e₀).equivFun.restrictScalars A).symm
    refine hP.of_linearEquiv e ?_
    exact hP.of_isLocalizedModule f
      (LinearMap.pi fun i => Algebra.linearMap A (Localization.Away f) ∘ₗ LinearMap.proj i)
      (hP.fin_free hA _)
  | succ n ih =>
    obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' A M
    have hex := LinearMap.exact_subtype_ker_map π
    let j : π.ker →ₗ[A] (Fin r → A) := π.ker.subtype
    let L := fun (X : Type u) [AddCommGroup X] [Module A X] =>
      LocalizedModule.mkLinearMap p.primeCompl X
    have hK : HasProjectiveDimensionLT (ModuleCat.of (Localization.AtPrime p)
        (LocalizedModule p.primeCompl π.ker)) (n + 1) := by
      let j' : LocalizedModule p.primeCompl π.ker →ₗ[Localization.AtPrime p]
          LocalizedModule p.primeCompl (Fin r → A) := LocalizedModule.map p.primeCompl j
      let π' : LocalizedModule p.primeCompl (Fin r → A) →ₗ[Localization.AtPrime p]
          LocalizedModule p.primeCompl M := LocalizedModule.map p.primeCompl π
      have hex' : Function.Exact j' π' := LocalizedModule.map_exact p.primeCompl j π hex
      have hj' : Function.Injective j' :=
        LocalizedModule.map_injective p.primeCompl j π.ker.injective_subtype
      have hπ' : Function.Surjective π' := LocalizedModule.map_surjective p.primeCompl π hπ
      let S : ShortComplex (ModuleCat.{u} (Localization.AtPrime p)) :=
        ShortComplex.mk (ModuleCat.ofHom (X := LocalizedModule p.primeCompl π.ker) j')
          (ModuleCat.ofHom π')
          (ModuleCat.hom_ext hex'.linearMap_comp_eq_zero)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex' hj' hπ'
      refine (hS.hasProjectiveDimensionLT_X₃_iff n ?_).1 hM
      have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl (Fin r → A)) :=
        Module.free_of_isLocalizedModule p.primeCompl (L (Fin r → A))
      exact (IsProjective.iff_projective _).1 Module.Projective.of_free
    have : Module.Finite A π.ker := .of_fg (IsNoetherian.noetherian _)
    obtain ⟨f, hf, hPf⟩ := ih π.ker hK (Module.finitePresentation_of_finite A π.ker)
    refine ⟨f, hf, ?_⟩
    exact hP.of_exact₃ ((LocalizedModule.map (.powers f) j).restrictScalars A)
      ((LocalizedModule.map (.powers f) π).restrictScalars A)
      (LocalizedModule.map_injective _ j π.ker.injective_subtype)
      (LocalizedModule.map_surjective _ π hπ) (LocalizedModule.map_exact _ j π hex) hPf
      (hP.of_isLocalizedModule f (LocalizedModule.mkLinearMap (.powers f) (Fin r → A))
        (hP.fin_free hA r))

end Localization

variable {A R : Type u} [CommRing A] [CommRing R] {P : ObjectProperty (ModuleCat.{u} R)}
  (hP : P.IsDevissageClass)

include hP in
/-- Restriction of scalars pulls a dévissage class back to a dévissage class. -/
theorem inverseImage_restrictScalars (φ : R →+* A) :
    (P.inverseImage (ModuleCat.restrictScalars φ)).IsDevissageClass where
  of_subsingleton M h := @hP.of_subsingleton ((ModuleCat.restrictScalars φ).obj M) h
  of_iso e h := hP.of_iso ((ModuleCat.restrictScalars φ).mapIso e) h
  obj₁ {S} hS := hP.of_exact₁ (A := (ModuleCat.restrictScalars φ).obj S.X₁)
    (B := (ModuleCat.restrictScalars φ).obj S.X₂) (C := (ModuleCat.restrictScalars φ).obj S.X₃)
    ((ModuleCat.restrictScalars φ).map S.f).hom
    ((ModuleCat.restrictScalars φ).map S.g).hom hS.moduleCat_injective_f hS.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
  obj₂ {S} hS := hP.of_exact₂ (A := (ModuleCat.restrictScalars φ).obj S.X₁)
    (B := (ModuleCat.restrictScalars φ).obj S.X₂) (C := (ModuleCat.restrictScalars φ).obj S.X₃)
    ((ModuleCat.restrictScalars φ).map S.f).hom
    ((ModuleCat.restrictScalars φ).map S.g).hom hS.moduleCat_injective_f hS.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
  obj₃ {S} hS := hP.of_exact₃ (A := (ModuleCat.restrictScalars φ).obj S.X₁)
    (B := (ModuleCat.restrictScalars φ).obj S.X₂) (C := (ModuleCat.restrictScalars φ).obj S.X₃)
    ((ModuleCat.restrictScalars φ).map S.f).hom
    ((ModuleCat.restrictScalars φ).map S.g).hom hS.moduleCat_injective_f hS.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
  directSum X hX := by
    refine hP.of_linearEquiv (N := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A (⨁ n, X n)))
      (M := ⨁ n, (ModuleCat.restrictScalars φ).obj (X n))
      { AddEquiv.refl _ with map_smul' := fun r v => ?_ } (hP.directSum _ hX)
    exact DFinsupp.ext fun i => rfl

include hP in
/-- A dévissage class over a Noetherian ring, such that each prime `p` contains an ideal `I` with
`R ⧸ I` in the class and of finite homological dimension at `p` for finitely generated modules,
contains all finitely generated modules. -/
theorem prop_of_finite [IsNoetherianRing R]
    (h : ∀ p : Ideal R, p.IsPrime → ∃ I ≤ p, P (ModuleCat.of R (R ⧸ I)) ∧
      ∀ [(p.map (Ideal.Quotient.mk I)).IsPrime], ∀ (M : Type u) [AddCommGroup M]
        [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M],
        ∃ n, HasProjectiveDimensionLT
          (ModuleCat.of (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
            (LocalizedModule (p.map (Ideal.Quotient.mk I)).primeCompl M)) n)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : P (ModuleCat.of R M) := by
  have key : ∀ p : Ideal R, ∀ _ : p.IsPrime, P (ModuleCat.of R (R ⧸ p)) := by
    intro p
    induction p using (wellFounded_gt (α := Ideal R)).induction with
    | h p ih =>
    intro hp
    obtain ⟨I, hIp, hPI, hdim⟩ := h p hp
    let q := Ideal.Quotient.mk I
    have : (p.map q).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    let Q := P.inverseImage (ModuleCat.restrictScalars q)
    have hQ : Q.IsDevissageClass := hP.inverseImage_restrictScalars q
    -- modules over `R ⧸ I` in the class, seen over `R`
    have tower : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module (R ⧸ I) N]
        [IsScalarTower R (R ⧸ I) N],
        Q (ModuleCat.of (R ⧸ I) N) ↔ P (ModuleCat.of R N) := by
      intro N _ _ _ _
      have he : (ModuleCat.restrictScalars q).obj (ModuleCat.of (R ⧸ I) N) = ModuleCat.of R N := by
        have hm : Module.compHom N q = ‹Module R N› :=
          Module.ext' _ _ fun r x => algebraMap_smul (R ⧸ I) r x
        exact congrArg (fun m => @ModuleCat.of R _ N _ m) hm
      change P _ ↔ _
      rw [he]
    have hker : Module.IsTorsionBySet R (R ⧸ p) I := fun x r => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (hIp r.2))
    let : Module (R ⧸ I) (R ⧸ p) := hker.module
    have : IsScalarTower R (R ⧸ I) (R ⧸ p) := hker.isScalarTower
    have : Module.Finite (R ⧸ I) (R ⧸ p) := Module.Finite.of_restrictScalars_finite R _ _
    obtain ⟨n, hn⟩ := hdim (R ⧸ p)
    obtain ⟨f', hf', hPf⟩ := hQ.exists_localization_away ((tower (R ⧸ I)).2 hPI) (p.map q) n
      (R ⧸ p) (hasProjectiveDimensionLT_of_ge _ n (n + 1) n.le_succ)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f'
    have hf : f ∉ p := fun hfp => hf' (Ideal.mem_map_of_mem q hfp)
    let N := LocalizedModule.Away (q f) (R ⧸ p)
    let l : (R ⧸ p) →ₗ[R] N :=
      (LocalizedModule.mkLinearMap (.powers (q f)) (R ⧸ p)).restrictScalars R
    have : IsLocalizedModule (.powers (algebraMap R (R ⧸ I) f))
        (LocalizedModule.mkLinearMap (.powers (q f)) (R ⧸ p)) :=
      localizedModuleIsLocalizedModule _
    have : IsLocalizedModule (.powers f) l := IsLocalizedModule.restrictScalars_powers f
      (LocalizedModule.mkLinearMap (.powers (q f)) (R ⧸ p))
    have hN : P (ModuleCat.of R N) := (tower N).1 hPf
    have hl : Function.Injective l := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) l).1 hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp.mem_or_mem
        (Ideal.Quotient.eq_zero_iff_mem.1 hk)).resolve_left fun h => hf (hp.mem_of_pow_mem k h))
    refine hP.of_exact₁ l l.range.mkQ hl (Submodule.mkQ_surjective _)
      l.exact_map_mkQ_range hN ?_
    -- the cokernel is the union of modules killed by `p` and a power of `f`
    have hsupp : ∀ (X : Type u) [AddCommGroup X] [Module R X] [Module.Finite R X],
        (∀ r ∈ p, ∀ x : X, r • x = 0) → (∃ k : ℕ, ∀ x : X, f ^ k • x = 0) →
        P (ModuleCat.of R X) := by
      intro X _ _ hX
      induction hX using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
      | subsingleton X => exact fun _ _ => hP.of_subsingleton _
      | quotient X p' e =>
        rintro hr ⟨k, hk⟩
        refine hP.of_linearEquiv e.symm (ih p'.asIdeal ?_ p'.isPrime)
        have hle : ∀ r, (∀ x : X, r • x = 0) → r ∈ p'.asIdeal := fun r hr => by
          have h1 := congrArg e (hr (e.symm (Ideal.Quotient.mk _ 1)))
          rw [map_smul, map_zero, LinearEquiv.apply_symm_apply] at h1
          simpa using Ideal.Quotient.eq_zero_iff_mem.1 h1
        exact lt_of_le_of_ne (fun r hrp => hle r (hr r hrp)) fun hpp =>
          hf (hp.mem_of_pow_mem k (hpp ▸ hle _ hk))
      | exact X₁ X₂ X₃ φ ψ hφ hψ hφψ h₁ h₃ =>
        rintro hr ⟨k, hk⟩
        refine hP.of_exact₂ φ ψ hφ hψ hφψ
          (h₁ (fun r hr' x => hφ (by rw [map_smul, hr r hr', map_zero]))
            ⟨k, fun x => hφ (by rw [map_smul, hk, map_zero])⟩) (h₃ (fun r hr' y => ?_) ⟨k, fun y => ?_⟩)
        · obtain ⟨x, rfl⟩ := hψ y
          rw [← map_smul, hr r hr', map_zero]
        · obtain ⟨x, rfl⟩ := hψ y
          rw [← map_smul, hk, map_zero]
    let μ : ℕ → Submonoid.powers f := fun n => ⟨f ^ n, n, rfl⟩
    let K : ℕ → Submodule R (R ⧸ p) := fun n => LinearMap.range (f ^ n • LinearMap.id)
    let div : ℕ → (R ⧸ p) →ₗ[R] N ⧸ l.range := fun n => l.range.mkQ ∘ₗ
      { toFun := fun x => IsLocalizedModule.mk' l x (μ n)
        map_add' := fun x y => IsLocalizedModule.mk'_add l x y (μ n)
        map_smul' := fun r x => IsLocalizedModule.mk'_smul l r x (μ n) }
    have hdiv : ∀ n x, div (n + 1) (f • x) = div n x := fun n x => congrArg l.range.mkQ (by
      change IsLocalizedModule.mk' l (f • x) (μ (n + 1)) = IsLocalizedModule.mk' l x (μ n)
      rw [show μ (n + 1) = (⟨f, 1, pow_one f⟩ : Submonoid.powers f) * μ n from
        Subtype.ext (pow_succ' f n)]
      exact IsLocalizedModule.mk'_cancel_left (f := l) x (⟨f, 1, pow_one f⟩ : Submonoid.powers f)
        (μ n))
    let ι : ∀ n, ((R ⧸ p) ⧸ K n) →ₗ[R] N ⧸ l.range := fun n => (K n).liftQ (div n) (by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change l.range.mkQ (IsLocalizedModule.mk' l (f ^ n • z) (μ n)) = 0
      rw [show f ^ n • z = μ n • z from rfl, IsLocalizedModule.mk'_cancel]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩)
    let s : ∀ n, ((R ⧸ p) ⧸ K n) →ₗ[R] (R ⧸ p) ⧸ K (n + 1) := fun n =>
      (K n).mapQ (K (n + 1)) (f • LinearMap.id) (by
        rintro _ ⟨z, rfl⟩
        exact ⟨z, by simp [pow_succ', mul_smul, smul_comm f]⟩)
    have hpush : ∀ k n (y : R ⧸ p),
        sequencePush s k n ((K n).mkQ y) = (K (n + k)).mkQ (f ^ k • y) := by
      intro k n y
      induction k with
      | zero => simp [sequencePush]
      | succ k ihk =>
        change s (n + k) (sequencePush s k n ((K n).mkQ y)) = _
        rw [ihk, Submodule.mkQ_apply, Submodule.mapQ_apply]
        simp [pow_succ', mul_smul, smul_comm f]
    refine hP.of_sequence s ι (fun n => Submodule.linearMap_qext _ (LinearMap.ext (hdiv n)))
      (fun z => ?_) (fun n x hx => ?_) (fun n => hsupp _ ?_ ⟨n, ?_⟩)
    · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (.powers f) l z
      exact ⟨n, (K n).mkQ x, congrArg l.range.mkQ (IsLocalizedModule.mk'_eq_iff.2 hx.symm)⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero l.range).1 hx
      have hz' : l y = l (f ^ n • z) := by
        rw [map_smul]
        exact IsLocalizedModule.mk'_eq_iff.1 hz.symm
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalizedModule.exists_of_eq (S := .powers f) (f := l) hz'
      refine ⟨k, (hpush k n y).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨z, ?_⟩)⟩
      change f ^ (n + k) • z = f ^ k • y
      rw [pow_add, mul_comm, mul_smul]
      exact hk.symm
    · intro r hr x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul]
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [show r • Ideal.Quotient.mk p x = (0 : R ⧸ p) from
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hr), map_zero]
    · intro x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  induction ‹Module.Finite R M› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => exact hP.of_subsingleton _
  | quotient N p e => exact hP.of_linearEquiv e.symm (key p.asIdeal p.isPrime)
  | exact N₁ N₂ N₃ φ ψ hφ hψ hφψ h₁ h₃ => exact hP.of_exact₂ φ ψ hφ hψ hφψ h₁ h₃

end CategoryTheory.ObjectProperty.IsDevissageClass
