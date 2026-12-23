import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Complexes with vanishing fibres at every prime

A complex of flat modules over a Noetherian ring is exact as soon as its fibres at all prime
ideals are (Neeman, *The chromatic tower for D(R)*, Lemma 2.12).  This is what makes pullback
along a map that is surjective on points conservative on quasi-coherent sheaves.

The proof is by Noetherian induction: for an ideal `I` that is not prime the complex tensored
with `R ⧸ I` is an extension of two smaller ones, and for a prime `p` every element outside `p`
acts invertibly on the homology of the complex tensored with `R ⧸ p`, which is thus the homology
of the fibre at `p`.

## Main results

* `DerivedGeometry.exact_lTensor_quotient_of_forall_residueField`: the complex tensored with any
  quotient of the ring is exact.
* `DerivedGeometry.exact_of_forall_residueField`: the complex itself is exact.
* `DerivedGeometry.exact_of_forall_exists_field`: it is enough that at every prime the complex is
  exact at some point with values in a field, as given by a map that is surjective on points.
-/

universe u

open TensorProduct

namespace DerivedGeometry

variable {R : Type u} [CommRing R] {M : ℤ → Type u} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] (d : ∀ i, M i →ₗ[R] M (i + 1))

/-- If the tensor products of a complex of flat modules with the two ends of an extension are
exact, then so is that with the middle. -/
theorem exact_lTensor_of_extension (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) [∀ i, Module.Flat R (M i)]
    {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃] {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (h₁ : ∀ i, Function.Exact ((d i).lTensor N₁) ((d (i + 1)).lTensor N₁))
    (h₃ : ∀ i, Function.Exact ((d i).lTensor N₃) ((d (i + 1)).lTensor N₃)) (i : ℤ) :
    Function.Exact ((d i).lTensor N₂) ((d (i + 1)).lTensor N₂) := by
  have hz : (d (i + 1)).lTensor N₂ ∘ₗ (d i).lTensor N₂ = 0 := by
    rw [← LinearMap.lTensor_comp, hd i, LinearMap.lTensor_zero]
  have hc : ∀ {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (φ : A →ₗ[R] B) (j : ℤ) (x : A ⊗[R] M j),
      (d j).lTensor B (φ.rTensor (M j) x) = φ.rTensor (M (j + 1)) ((d j).lTensor A x) :=
    fun φ j x => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (h₃ i (g.rTensor _ x)).1 (by rw [hc, hx, map_zero])
    obtain ⟨w', rfl⟩ := LinearMap.rTensor_surjective (M i) hg w
    obtain ⟨y, hy⟩ := (rTensor_exact (M (i + 1)) hfg hg (x - (d i).lTensor N₂ w')).1 (by
      rw [map_sub, ← hc, hw, sub_self])
    have hy' : (d (i + 1)).lTensor N₁ y = 0 := by
      refine Module.Flat.rTensor_preserves_injective_linearMap f hf ?_
      rw [map_zero, ← hc, hy, map_sub, hx, ← LinearMap.comp_apply, hz, LinearMap.zero_apply,
        sub_zero]
    obtain ⟨z, hz⟩ := (h₁ i y).1 hy'
    refine ⟨w' + f.rTensor _ z, ?_⟩
    rw [map_add, hc, hz, hy]
    abel
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun hz w

/-- A complex of flat modules whose tensor product with `R ⧸ p` becomes exact in the fibre at the
prime `p` and modulo every element outside `p` is exact after tensoring with `R ⧸ p`. -/
theorem exact_lTensor_quotient_of_prime (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    [∀ i, Module.Flat R (M i)] (p : Ideal R) [p.IsPrime]
    (hres : ∀ i, Function.Exact ((d i).lTensor p.ResidueField)
      ((d (i + 1)).lTensor p.ResidueField))
    (hbig : ∀ J, p < J → ∀ i, Function.Exact ((d i).lTensor (R ⧸ J)) ((d (i + 1)).lTensor (R ⧸ J)))
    (i : ℤ) : Function.Exact ((d i).lTensor (R ⧸ p)) ((d (i + 1)).lTensor (R ⧸ p)) := by
  have hz : ∀ j, (d (j + 1)).lTensor (R ⧸ p) ∘ₗ (d j).lTensor (R ⧸ p) = 0 := fun j => by
    rw [← LinearMap.lTensor_comp, hd j, LinearMap.lTensor_zero]
  -- an element outside `p` is injective on homology
  have hcancel : ∀ (j : ℤ) (r : R), r ∉ p → ∀ x : (R ⧸ p) ⊗[R] M (j + 1 + 1),
      (d (j + 1 + 1)).lTensor (R ⧸ p) x = 0 →
      r • x ∈ LinearMap.range ((d (j + 1)).lTensor (R ⧸ p)) →
      x ∈ LinearMap.range ((d (j + 1)).lTensor (R ⧸ p)) := by
    intro j r hr x _ ⟨w, hw⟩
    let m : (R ⧸ p) →ₗ[R] (R ⧸ p) := LinearMap.lsmul R (R ⧸ p) r
    let J := p ⊔ Ideal.span {r}
    let g : (R ⧸ p) →ₗ[R] (R ⧸ J) := Submodule.factor (show p ≤ J from le_sup_left)
    have hg : Function.Surjective g := Submodule.factor_surjective _
    have hm : Function.Injective m := by
      intro a b h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk p (r * a) = Ideal.Quotient.mk p (r * b) at h
      rw [Ideal.Quotient.eq, ← mul_sub] at h
      exact Ideal.Quotient.eq.2 ((Ideal.IsPrime.mem_or_mem ‹_› h).resolve_left hr)
    have hmg : Function.Exact m g := by
      intro a
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk J a = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
      constructor
      · rintro ⟨b, hb, c, hc, rfl⟩
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hc
        refine ⟨Ideal.Quotient.mk p t, ?_⟩
        change Ideal.Quotient.mk p (r * t) = _
        rw [Ideal.Quotient.eq, show r * t - (b + t * r) = -b by ring]
        exact p.neg_mem hb
      · rintro ⟨t, ht⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
        change Ideal.Quotient.mk p (r * t) = _ at ht
        rw [Ideal.Quotient.eq] at ht
        exact ⟨a - r * t, by simpa using p.neg_mem ht, r * t,
          Ideal.mem_span_singleton'.2 ⟨t, mul_comm t r⟩, by ring⟩
    have hlt : p < J := lt_of_le_of_ne le_sup_left fun h =>
      hr (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
    have hsmul : ∀ {l : ℤ} (y : (R ⧸ p) ⊗[R] M l), m.rTensor (M l) y = r • y := by
      intro l y
      induction y with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => rw [map_add, ha, hb, smul_add]
    have hcomm : ∀ (l : ℤ) (y : (R ⧸ p) ⊗[R] M l),
        (d l).lTensor (R ⧸ J) (g.rTensor _ y) = g.rTensor _ ((d l).lTensor (R ⧸ p) y) := by
      intro l y
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    have hgr : ∀ (l : ℤ) (y : (R ⧸ p) ⊗[R] M l), g.rTensor (M l) (r • y) = 0 := fun l y => by
      rw [← hsmul, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        hmg.linearMap_comp_eq_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
    obtain ⟨v, hv⟩ := (hbig J hlt j (g.rTensor _ w)).1 (by rw [hcomm, hw, hgr])
    obtain ⟨v', rfl⟩ := LinearMap.rTensor_surjective (M j) hg v
    obtain ⟨w', hw'⟩ := (rTensor_exact (M (j + 1)) hmg hg (w - (d j).lTensor _ v')).1 (by
      rw [map_sub, ← hcomm, hv, sub_self])
    refine ⟨w', Module.Flat.rTensor_preserves_injective_linearMap m hm ?_⟩
    rw [hsmul, hsmul, ← map_smul, ← hsmul, hw', map_sub, hw, ← LinearMap.comp_apply, hz,
      LinearMap.zero_apply, sub_zero]
  -- the fibre is the localisation
  let ι : (R ⧸ p) →ₗ[R] p.ResidueField :=
    (Algebra.linearMap (R ⧸ p) p.ResidueField).restrictScalars R
  have hι : ∀ (l : ℤ) (y : (R ⧸ p) ⊗[R] M l),
      (d l).lTensor p.ResidueField (ι.rTensor _ y) = ι.rTensor _ ((d l).lTensor (R ⧸ p) y) := by
    intro l y
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hker : ∀ y : (R ⧸ p) ⊗[R] M (i + 1), ι.rTensor _ y = 0 → y = 0 := fun y hy => by
    refine Module.Flat.rTensor_preserves_injective_linearMap ι ?_ (hy.trans (map_zero _).symm)
    exact IsFractionRing.injective (R ⧸ p) p.ResidueField
  have hdenom : ∀ (l : ℤ) (y : p.ResidueField ⊗[R] M l),
      ∃ (r : R) (z : (R ⧸ p) ⊗[R] M l), r ∉ p ∧ ι.rTensor _ z = r • y := by
    intro l y
    induction y with
    | zero => exact ⟨1, 0, p.primeCompl.one_mem, by simp⟩
    | tmul a b =>
      obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ p)) a
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (s : R ⧸ p)
      refine ⟨r, x ⊗ₜ b, fun h => ?_, ?_⟩
      · exact nonZeroDivisors.coe_ne_zero s (hr ▸ Ideal.Quotient.eq_zero_iff_mem.2 h)
      · rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
        congr 1
        change algebraMap (R ⧸ p) p.ResidueField x = r • a
        rw [← hs, ← hr, Algebra.smul_def, mul_comm]
        rfl
    | add a b ha hb =>
      obtain ⟨r, z, hr, hz⟩ := ha
      obtain ⟨r', z', hr', hz'⟩ := hb
      refine ⟨r * r', r' • z + r • z', (p.primeCompl.mul_mem hr hr'), ?_⟩
      rw [map_add, map_smul, map_smul, hz, hz', smul_smul, smul_smul, smul_add, mul_comm r']
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hres i (ι.rTensor _ x)).1 (by rw [hι, hx, map_zero])
    obtain ⟨r, z, hr, hzy⟩ := hdenom i y
    have hrx : r • x ∈ LinearMap.range ((d i).lTensor (R ⧸ p)) := ⟨z, by
      refine sub_eq_zero.1 (hker _ ?_)
      rw [map_sub, ← hι, hzy, map_smul, map_smul, hy, sub_self]⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hcancel j r hr x hx hrx
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (hz i) w

/-- A complex of flat modules over a Noetherian ring whose fibres at all primes are exact stays
exact after tensoring with any quotient of the ring. -/
theorem exact_lTensor_quotient_of_forall_residueField [IsNoetherianRing R]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) [∀ i, Module.Flat R (M i)]
    (h : ∀ (p : Ideal R) [p.IsPrime] (i : ℤ), Function.Exact ((d i).lTensor p.ResidueField)
      ((d (i + 1)).lTensor p.ResidueField)) (I : Ideal R) (i : ℤ) :
    Function.Exact ((d i).lTensor (R ⧸ I)) ((d (i + 1)).lTensor (R ⧸ I)) := by
  induction I using WellFoundedGT.induction generalizing i with
  | ind I ih =>
    by_cases hI : I.IsPrime
    · exact exact_lTensor_quotient_of_prime d hd I (h I) ih i
    by_cases hT : I = ⊤
    · subst hT
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.2 rfl
      exact fun x => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨a, ha, b, hb, hab⟩ := (Ideal.not_isPrime_iff.1 hI).resolve_left hT
    let J := I.colon {a}
    let K := I ⊔ Ideal.span {a}
    let f : (R ⧸ J) →ₗ[R] (R ⧸ I) := Submodule.mapQ J I (LinearMap.lsmul R R a) fun r hr => by
      change a * r ∈ I
      have hr' := Submodule.mem_colon.1 hr a rfl
      rwa [smul_eq_mul, mul_comm] at hr'
    let g : (R ⧸ I) →ₗ[R] (R ⧸ K) := Submodule.factor (show I ≤ K from le_sup_left)
    have hJ : I < J := by
      refine lt_of_le_of_ne (fun r hr => Submodule.mem_colon.2 ?_) fun h => hb (h ▸ ?_)
      · rintro x rfl
        exact I.mul_mem_right _ hr
      · refine Submodule.mem_colon.2 ?_
        rintro x rfl
        rwa [smul_eq_mul, mul_comm]
    have hK : I < K := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self a))
    refine exact_lTensor_of_extension d hd (f := f) (g := g) ?_ ?_ (Submodule.factor_surjective _)
      (ih J hJ) (ih K hK) i
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (a * x) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.mem_colon.2 ?_)
      rintro y rfl
      rwa [smul_eq_mul, mul_comm]
    · intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk K x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
      constructor
      · rintro ⟨u, hu, c, hc, rfl⟩
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hc
        refine ⟨Ideal.Quotient.mk J t, ?_⟩
        change Ideal.Quotient.mk I (a * t) = _
        rw [Ideal.Quotient.eq, show a * t - (u + t * a) = -u by ring]
        exact I.neg_mem hu
      · rintro ⟨t, ht⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
        change Ideal.Quotient.mk I (a * t) = _ at ht
        rw [Ideal.Quotient.eq] at ht
        exact ⟨x - a * t, by simpa using I.neg_mem ht, a * t,
          Ideal.mem_span_singleton'.2 ⟨t, mul_comm t a⟩, by ring⟩

/-- A complex of flat modules over a Noetherian ring whose fibres at all primes are exact is
exact. -/
theorem exact_of_forall_residueField [IsNoetherianRing R]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) [∀ i, Module.Flat R (M i)]
    (h : ∀ (p : Ideal R) [p.IsPrime] (i : ℤ), Function.Exact ((d i).lTensor p.ResidueField)
      ((d (i + 1)).lTensor p.ResidueField)) (i : ℤ) :
    Function.Exact (d i) (d (i + 1)) := by
  have h0 := exact_lTensor_quotient_of_forall_residueField d hd h ⊥ i
  let e : (R ⧸ (⊥ : Ideal R)) ≃ₗ[R] R := Submodule.quotEquivOfEqBot ⊥ rfl
  let E : ∀ j, ((R ⧸ (⊥ : Ideal R)) ⊗[R] M j) ≃ₗ[R] M j := fun j =>
    TensorProduct.congr e (LinearEquiv.refl R _) ≪≫ₗ TensorProduct.lid R _
  have hE : ∀ j, d j ∘ₗ (E j).toLinearMap =
      (E (j + 1)).toLinearMap ∘ₗ (d j).lTensor (R ⧸ (⊥ : Ideal R)) := by
    intro j
    refine TensorProduct.ext' fun r m => ?_
    simp [E]
  exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := E i) (e₂ := E (i + 1))
    (e₃ := E (i + 1 + 1)) (hE i) (hE (i + 1)) h0

/-- A complex of flat modules over a Noetherian ring is exact as soon as every prime is the kernel
of a map to a field over which the complex is exact: pullback along a map that is surjective on
points is conservative. -/
theorem exact_of_forall_exists_field [IsNoetherianRing R]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) [∀ i, Module.Flat R (M i)]
    (h : ∀ (p : Ideal R) [p.IsPrime], ∃ (L : Type u) (_ : Field L) (_ : Algebra R L),
      RingHom.ker (algebraMap R L) = p ∧
        ∀ i, Function.Exact ((d i).lTensor L) ((d (i + 1)).lTensor L))
    (i : ℤ) : Function.Exact (d i) (d (i + 1)) := by
  refine exact_of_forall_residueField d hd (fun p hp j => ?_) i
  obtain ⟨L, _, _, hker, hL⟩ := h p
  let φ := Ideal.ResidueField.liftₐ p (Algebra.ofId R L) (fun x hx => by
      have : x ∈ RingHom.ker (algebraMap R L) := hker.symm ▸ hx
      exact this) (fun x hx => by
      have : algebraMap R L x ≠ 0 := fun h0 => hx (hker ▸ (h0 : x ∈ RingHom.ker (algebraMap R L)))
      exact isUnit_iff_ne_zero.2 this)
  let := φ.toRingHom.toAlgebra
  have : Module.Free p.ResidueField L := Module.Free.of_divisionRing _ _
  have : IsScalarTower R p.ResidueField L := IsScalarTower.of_algebraMap_eq fun x =>
    (φ.commutes x).symm
  have hl := (Module.FaithfullyFlat.lTensor_exact_iff_exact p.ResidueField L
    ((TensorProduct.AlgebraTensorModule.lTensor p.ResidueField p.ResidueField) (d j))
    ((TensorProduct.AlgebraTensorModule.lTensor p.ResidueField p.ResidueField) (d (j + 1)))).1
  refine hl ?_
  let E : ∀ l, L ⊗[p.ResidueField] (p.ResidueField ⊗[R] M l) ≃ₗ[R] L ⊗[R] M l := fun l =>
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.ResidueField p.ResidueField L
      (M l)).restrictScalars R
  have hE : ∀ l, (d l).lTensor L ∘ₗ (E l).toLinearMap = (E (l + 1)).toLinearMap ∘ₗ
      (((TensorProduct.AlgebraTensorModule.lTensor p.ResidueField p.ResidueField) (d l)).lTensor
        L).restrictScalars R := by
    intro l
    refine LinearMap.ext fun x => ?_
    induction x with
    | zero => simp
    | tmul a y =>
      induction y with
      | zero => simp
      | tmul b m => simp [E]
      | add y z hy hz => simp_all [TensorProduct.tmul_add]
    | add x y hx hy => simp_all
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hL j (E _ x)).1 (by
      rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, hE, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, hx, map_zero])
    refine ⟨(E j).symm y, (E _).injective ?_⟩
    have := LinearMap.congr_fun (hE j) ((E j).symm y)
    simpa [hy] using this.symm
  · rintro ⟨y, rfl⟩
    refine (E _).injective ?_
    have h₁ := LinearMap.congr_fun (hE (j + 1))
      (((TensorProduct.AlgebraTensorModule.lTensor p.ResidueField p.ResidueField) (d j)).lTensor L y)
    have h₂ := LinearMap.congr_fun (hE j) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrictScalars_apply] at h₁ h₂
    rw [← h₁, ← h₂, map_zero]
    exact (hL j _).2 ⟨_, rfl⟩

end DerivedGeometry
