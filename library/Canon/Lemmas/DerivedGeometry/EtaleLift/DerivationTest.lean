import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Derivation tests, and the map on `H₀`

Let `φ : R ⟶ B` be a map of connective commutative dg algebras and `ε : B → H₀(B)` the
augmentation.  A test of degree `j` is a derivation `D` of degree `j` into an `H₀(B)`-module that
vanishes on `R` and on boundaries; it is null when it is `h ∘ d` for a derivation `h` of degree
`j - 1` that vanishes on `R`.  The tests in degree one see the square-zero extensions of `H₀(B)`,
those in degree zero its derivations.

## Main definitions

* `CommDGAlgCat.IsDerivationInto φ ε h n`: a derivation of degree `n` over the augmentation.
* `CommDGAlgCat.NullTests φ ε j`: every test of degree `j` is null.

## Main results

* `CommDGAlgCat.formallySmooth_mapZeroHomology`: if the tests of degree one are null and the
  part of degree zero of `B` is formally smooth over that of `R`, then `H₀(B)` is formally smooth
  over `H₀(R)`.
* `CommDGAlgCat.formallyUnramified_mapZeroHomology`: if the tests of degree zero are null,
  `H₀(B)` is formally unramified over `H₀(R)`.
* `CommDGAlgCat.formallyEtale_mapZeroHomology`: with both, it is formally étale.
-/

universe u

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {R B : CommDGAlgCat.{u} k}

/-- A linear map concentrated in degree `n` that vanishes on the image of `φ` and satisfies the
Leibniz rule over an augmentation `ε`. -/
structure IsDerivationInto (φ : R ⟶ B) {T : Type u} [CommRing T] [Algebra k T]
    (ε : B.obj.carrier →ₐ[k] T) {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
    (h : B.obj.carrier →ₗ[k] N) (n : ℤ) : Prop where
  /-- It is concentrated in degree `n`. -/
  eq_zero_of_ne : ∀ m, m ≠ n → ∀ x ∈ B.obj.deg m, h x = 0
  /-- It vanishes on the source. -/
  map_image : ∀ r, h (φ.hom.toAlgHom r) = 0
  /-- It satisfies the Leibniz rule over the augmentation. -/
  leibniz : ∀ a b, h (a * b) = ε a • h b + ε b • h a

/-- Every derivation of degree `j` that kills the boundaries is `h ∘ d` for a derivation `h` of
degree `j - 1`. -/
def NullTests (φ : R ⟶ B) {T : Type u} [CommRing T] [Algebra k T] (ε : B.obj.carrier →ₐ[k] T)
    (j : ℤ) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [IsScalarTower k T N],
    ∀ D : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε D j → (∀ x, D (B.obj.d x) = 0) →
      ∃ h : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h (j - 1) ∧ ∀ x, D x = h (B.obj.d x)

variable {φ : R ⟶ B} {ε : B.obj.carrier →ₐ[k] B.zeroHomology}

/-- A derivation over an augmentation kills the unit. -/
theorem IsDerivationInto.map_one {N : Type u} [AddCommGroup N] [Module k N]
    [Module B.zeroHomology N] {h : B.obj.carrier →ₗ[k] N} {n : ℤ}
    (hh : IsDerivationInto φ ε h n) : h 1 = 0 := by
  have h₁ := hh.leibniz 1 1
  rw [one_mul, _root_.map_one ε, one_smul] at h₁
  exact left_eq_add.1 h₁

/-- If the tests of degree one are null and the degree-zero part is formally smooth, then so is
`H₀`. -/
theorem formallySmooth_mapZeroHomology (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hε : ∀ z : B.zeroCycles, ε z.1 = B.toZeroHomology z)
    (hε' : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0)
    (hsm : (zeroCyclesMap φ).toRingHom.FormallySmooth) (h₁ : NullTests φ ε 1) :
    (mapZeroHomology φ).toRingHom.FormallySmooth := by
  algebraize [(zeroCyclesMap φ).toRingHom, (mapZeroHomology φ).toRingHom]
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI g => ?_
  -- The base rings act on `C` and on `C ⧸ I` through `H₀(R)`.
  let : Algebra R.zeroCycles C :=
    ((algebraMap R.zeroHomology C).comp R.toZeroHomology.toRingHom).toAlgebra
  let : Algebra k C :=
    ((algebraMap R.zeroHomology C).comp (algebraMap k R.zeroHomology)).toAlgebra
  let π : B.zeroCycles →ₐ[R.zeroCycles] C ⧸ I :=
    { toRingHom := g.toRingHom.comp B.toZeroHomology.toRingHom
      commutes' := fun r => g.commutes (R.toZeroHomology r) }
  obtain ⟨g₀, hg₀⟩ := Algebra.FormallySmooth.comp_surjective R.zeroCycles B.zeroCycles I hI π
  have hlift : ∀ z, Ideal.Quotient.mk I (g₀ z) = g (B.toZeroHomology z) := fun z =>
    AlgHom.congr_fun hg₀ z
  have hII : ∀ x ∈ I, ∀ y ∈ I, x * y = (0 : C) := fun x hx y hy => by
    rw [← Ideal.mem_bot, ← hI, pow_two]
    exact Ideal.mul_mem_mul hx hy
  have hgk : ∀ c : k, g₀ (algebraMap k B.zeroCycles c) = algebraMap k C c := fun c => by
    have hc : algebraMap k B.zeroCycles c = algebraMap R.zeroCycles B.zeroCycles
        (algebraMap k R.zeroCycles c) := ((zeroCyclesMap φ).commutes c).symm
    rw [hc, g₀.commutes]
    exact congrArg (algebraMap R.zeroHomology C) (R.toZeroHomology.commutes c)
  -- `I` is a module over `H₀(B)` through `g`.
  have htors : Module.IsTorsionBySet C I (I : Set C) := fun x a =>
    Subtype.ext (hII _ a.2 _ x.2)
  let : Module (C ⧸ I) I := htors.module
  let : Module B.zeroHomology I := Module.compHom I g.toRingHom
  have hsmul : ∀ (z : B.zeroCycles) (i : I),
      ((B.toZeroHomology z • i : I) : C) = g₀ z * i := fun z i => by
    show (((g (B.toZeroHomology z)) • i : I) : C) = g₀ z * i
    rw [← hlift]
    rfl
  have : IsScalarTower k B.zeroHomology I := IsScalarTower.of_algebraMap_smul fun c i => by
    refine Subtype.ext ?_
    rw [show algebraMap k B.zeroHomology c = B.toZeroHomology (algebraMap k B.zeroCycles c) from
      (B.toZeroHomology.commutes c).symm, hsmul, hgk]
    exact (Algebra.smul_def c (i : C)).symm
  -- The test: the lift evaluated on boundaries.
  let bd : B.obj.carrier → B.zeroCycles := fun x =>
    ⟨B.obj.d (decompose B.obj.deg x 1 : B.obj.carrier),
      B.obj.d_mem (n := 1) (SetLike.coe_mem _), B.obj.d_d _⟩
  have hbd : ∀ x, g₀ (bd x) ∈ I := fun x => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hlift]
    rw [show B.toZeroHomology (bd x) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
      ⟨(decompose B.obj.deg x 1 : B.obj.carrier), SetLike.coe_mem _, rfl⟩]
    exact map_zero g
  let D : B.obj.carrier →ₗ[k] I :=
    { toFun := fun x => ⟨g₀ (bd x), hbd x⟩
      map_add' := fun x y => Subtype.ext <| by
        show g₀ (bd (x + y)) = g₀ (bd x) + g₀ (bd y)
        rw [← map_add]
        exact congrArg g₀ (Subtype.ext (by simp [bd, decompose_add]))
      map_smul' := fun c x => Subtype.ext <| by
        show g₀ (bd (c • x)) = c • g₀ (bd x)
        rw [Algebra.smul_def c (g₀ (bd x)), ← hgk, ← map_mul, ← Algebra.smul_def]
        exact congrArg g₀ (Subtype.ext (by simp [bd, DirectSum.smul_apply])) }
  have hD₀ : ∀ {m : ℤ}, m ≠ 1 → ∀ x ∈ B.obj.deg m, D x = 0 := fun {m} hm x hx => by
    refine Subtype.ext ?_
    show g₀ (bd x) = 0
    rw [← map_zero g₀]
    exact congrArg g₀ (Subtype.ext (by simp [bd, decompose_of_mem_ne _ hx hm]))
  have hmul : ∀ {i j : ℤ} (a b : B.obj.carrier), a ∈ B.obj.deg i → b ∈ B.obj.deg j →
      D (a * b) = ε a • D b + ε b • D a := by
    intro i j a b ha hb
    rcases lt_or_ge i 0 with hi | hi
    · simp [hB i hi a ha]
    rcases lt_or_ge j 0 with hj | hj
    · simp [hB j hj b hb]
    have hab : a * b ∈ B.obj.deg (i + j) := SetLike.mul_mem_graded ha hb
    by_cases hij : i + j = 1
    · rw [hij] at hab
      rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hda : B.obj.d a = 0 := hB _ (by omega) _ (B.obj.d_mem ha)
        rw [hε' 1 one_ne_zero b hb, zero_smul, add_zero, hε ⟨a, ha, hda⟩]
        refine Subtype.ext ((congrArg g₀ (Subtype.ext ?_ :
          bd (a * b) = ⟨a, ha, hda⟩ * bd b)).trans ((map_mul g₀ _ _).trans (hsmul _ (D b)).symm))
        show B.obj.d (decompose B.obj.deg (a * b) 1 : B.obj.carrier) =
          a * B.obj.d (decompose B.obj.deg b 1 : B.obj.carrier)
        rw [decompose_of_mem_same _ hab, decompose_of_mem_same _ hb, B.obj.d_mul b ha, hda]
        simp
      · have hdb : B.obj.d b = 0 := hB _ (by omega) _ (B.obj.d_mem hb)
        rw [hε' 1 one_ne_zero a ha, zero_smul, zero_add, hε ⟨b, hb, hdb⟩]
        refine Subtype.ext ((congrArg g₀ ((Subtype.ext ?_ :
          bd (a * b) = bd a * ⟨b, hb, hdb⟩).trans (mul_comm _ _))).trans
            ((map_mul g₀ _ _).trans (hsmul _ (D a)).symm))
        show B.obj.d (decompose B.obj.deg (a * b) 1 : B.obj.carrier) =
          B.obj.d (decompose B.obj.deg a 1 : B.obj.carrier) * b
        rw [decompose_of_mem_same _ hab, decompose_of_mem_same _ ha, B.obj.d_mul b ha, hdb]
        simp
    · rw [hD₀ hij _ hab]
      rcases eq_or_ne j 1 with rfl | hj'
      · rw [hε' i (by omega) a ha, hε' 1 one_ne_zero b hb, zero_smul, zero_smul, add_zero]
      · rw [hD₀ hj' b hb, smul_zero, zero_add]
        rcases eq_or_ne i 1 with rfl | hi'
        · rw [hε' j (by omega) b hb, zero_smul]
        · rw [hD₀ hi' a ha, smul_zero]
  have hD : IsDerivationInto φ ε D 1 := by
    refine ⟨fun m hm x hx => hD₀ hm x hx, fun r => Subtype.ext ?_, fun a b => ?_⟩
    · let z : R.zeroCycles := ⟨R.obj.d (decompose R.obj.deg r 1 : R.obj.carrier),
        R.obj.d_mem (n := 1) (SetLike.coe_mem _), R.obj.d_d _⟩
      have hz : bd (φ.hom.toAlgHom r) = algebraMap R.zeroCycles B.zeroCycles z :=
        Subtype.ext <| show B.obj.d _ = φ.hom.toAlgHom (R.obj.d _) by
          rw [φ.hom.map_d, map_decompose]
      show g₀ (bd (φ.hom.toAlgHom r)) = 0
      rw [hz, g₀.commutes]
      show algebraMap R.zeroHomology C (R.toZeroHomology z) = 0
      rw [show R.toZeroHomology z = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        ⟨(decompose R.obj.deg r 1 : R.obj.carrier), SetLike.coe_mem _, rfl⟩, map_zero]
    · induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => simp
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
      | @homogeneous i a =>
        induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
        | zero => simp
        | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
        | @homogeneous j b => exact hmul _ _ a.2 b.2
  have hDd : ∀ x, D (B.obj.d x) = 0 := fun x => by
    refine Subtype.ext ?_
    show g₀ (bd (B.obj.d x)) = 0
    rw [← map_zero g₀]
    refine congrArg g₀ (Subtype.ext ?_)
    show B.obj.d (decompose B.obj.deg (B.obj.d x) 1 : B.obj.carrier) = 0
    rw [d_decompose, B.obj.d_d, decompose_zero]
    simp
  obtain ⟨h, hh, hDh⟩ := h₁ I D hD hDd
  -- Correct the lift by the derivation.
  have h_mul : ∀ a b : B.zeroCycles,
      (h (a.1 * b.1) : C) = g₀ a * h b.1 + g₀ b * h a.1 := fun a b => by
    rw [hh.leibniz, hε, hε, Submodule.coe_add, hsmul, hsmul]
  let g₁ : B.zeroCycles →+* C :=
    { toFun := fun z => g₀ z - h z.1
      map_one' := by
        show g₀ 1 - h 1 = 1
        rw [map_one, hh.map_one, Submodule.coe_zero, sub_zero]
      map_mul' := fun a b => by
        show g₀ (a * b) - h (a.1 * b.1) = _
        rw [h_mul, map_mul]
        linear_combination -(hII (h a.1 : C) (h a.1).2 (h b.1) (h b.1).2)
      map_zero' := by
        show g₀ 0 - h 0 = 0
        rw [map_zero, map_zero, Submodule.coe_zero, sub_zero]
      map_add' := fun a b => by
        show g₀ (a + b) - h (a.1 + b.1) = (g₀ a - h a.1) + (g₀ b - h b.1)
        rw [map_add, map_add, Submodule.coe_add]
        abel }
  have hker : ∀ z ∈ B.zeroBoundaries, g₁ z = 0 := fun z ⟨y, hy, hyz⟩ => by
    show g₀ z - h z.1 = 0
    rw [← hyz, ← hDh y, sub_eq_zero]
    refine congrArg g₀ (Subtype.ext ?_)
    show z.1 = B.obj.d (decompose B.obj.deg y 1 : B.obj.carrier)
    rw [decompose_of_mem_same _ hy, hyz]
  let g₂ : B.zeroHomology →+* C := Ideal.Quotient.lift B.zeroBoundaries g₁ hker
  refine ⟨{ toRingHom := g₂, commutes' := fun r => ?_ }, AlgHom.ext fun x => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    show g₀ (zeroCyclesMap φ r) - h (φ.hom.toAlgHom r.1) = algebraMap R.zeroHomology C _
    rw [hh.map_image, Submodule.coe_zero, sub_zero]
    exact g₀.commutes r
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.mk I (g₀ z - h z.1) = g (B.toZeroHomology z)
    rw [map_sub, hlift, Ideal.Quotient.eq_zero_iff_mem.2 (h z.1).2, sub_zero]

/-- If the tests of degree zero are null, then `H₀(B)` is formally unramified over `H₀(R)`. -/
theorem formallyUnramified_mapZeroHomology
    (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (hε : ∀ z : B.zeroCycles, ε z.1 = B.toZeroHomology z)
    (hε' : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (h₀ : NullTests φ ε 0) :
    (mapZeroHomology φ).toRingHom.FormallyUnramified := by
  algebraize [(mapZeroHomology φ).toRingHom]
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun C _ _ I hI g g' hgg' => ?_
  let : Algebra k C :=
    ((algebraMap R.zeroHomology C).comp (algebraMap k R.zeroHomology)).toAlgebra
  have hgk : ∀ (f : B.zeroHomology →ₐ[R.zeroHomology] C) (c : k),
      f (algebraMap k B.zeroHomology c) = algebraMap k C c := fun f c =>
    (congrArg f ((mapZeroHomology φ).commutes c).symm).trans (f.commutes _)
  have hII : ∀ x ∈ I, ∀ y ∈ I, x * y = (0 : C) := fun x hx y hy => by
    rw [← Ideal.mem_bot, ← hI, pow_two]
    exact Ideal.mul_mem_mul hx hy
  let : Module B.zeroHomology I := Module.compHom I g.toRingHom
  have hsmul : ∀ (a : B.zeroHomology) (i : I), ((a • i : I) : C) = g a * i := fun a i => rfl
  have : IsScalarTower k B.zeroHomology I := IsScalarTower.of_algebraMap_smul fun c i => by
    refine Subtype.ext ?_
    rw [hsmul, hgk]
    exact (Algebra.smul_def c (i : C)).symm
  have hmem : ∀ a, g a - g' a ∈ I := fun a =>
    (Ideal.Quotient.eq).1 (AlgHom.congr_fun hgg' a)
  let D : B.obj.carrier →ₗ[k] I :=
    { toFun := fun x => ⟨g (ε x) - g' (ε x), hmem _⟩
      map_add' := fun x y => Subtype.ext <| by
        show g (ε (x + y)) - g' (ε (x + y)) = (g (ε x) - g' (ε x)) + (g (ε y) - g' (ε y))
        simp only [map_add]
        abel
      map_smul' := fun c x => Subtype.ext <| by
        show g (ε (c • x)) - g' (ε (c • x)) = c • (g (ε x) - g' (ε x))
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hgk, mul_sub] }
  have hDε : ∀ a, ε a = 0 → D a = 0 := fun a ha => Subtype.ext <| by
    show g (ε a) - g' (ε a) = 0
    rw [ha, map_zero, map_zero, sub_zero]
  have hD : IsDerivationInto φ ε D 0 := by
    refine ⟨fun m hm x hx => hDε _ (hε' m hm x hx), fun r => ?_, fun a b => Subtype.ext ?_⟩
    · induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | @homogeneous i r =>
        rcases eq_or_ne i 0 with rfl | hi
        · let z : R.zeroCycles := ⟨r.1, r.2, hR _ (by omega) _ (R.obj.d_mem r.2)⟩
          have hr : ε (φ.hom.toAlgHom r.1) =
              algebraMap R.zeroHomology B.zeroHomology (R.toZeroHomology z) :=
            hε (zeroCyclesMap φ z)
          refine Subtype.ext ?_
          show g (ε (φ.hom.toAlgHom r.1)) - g' (ε (φ.hom.toAlgHom r.1)) = 0
          rw [hr, g.commutes, g'.commutes, sub_self]
        · exact hDε _ (hε' i hi _ (φ.hom.map_mem r.2))
    · show g (ε (a * b)) - g' (ε (a * b)) =
        g (ε a) * (g (ε b) - g' (ε b)) + g (ε b) * (g (ε a) - g' (ε a))
      simp only [map_mul]
      linear_combination
        -(hII _ (hmem (ε a)) _ (hmem (ε b)))
  have hDd : ∀ x, D (B.obj.d x) = 0 := fun x => by
    induction x using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | @homogeneous i x =>
      rcases eq_or_ne i 1 with rfl | hi
      · refine hDε _ ?_
        let z : B.zeroCycles := ⟨B.obj.d x.1, B.obj.d_mem (n := 1) x.2, B.obj.d_d _⟩
        exact (hε z).trans (Ideal.Quotient.eq_zero_iff_mem.2 ⟨x.1, x.2, rfl⟩)
      · exact hDε _ (hε' _ (by omega) _ (B.obj.d_mem x.2))
  obtain ⟨h, hh, hDh⟩ := h₀ I D hD hDd
  refine AlgHom.ext fun a => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hz : (D z.1 : C) = 0 := by
    rw [hDh z.1, z.2.2, map_zero]
    rfl
  rw [← sub_eq_zero]
  exact (congrArg (fun w => g w - g' w) (hε z).symm).trans hz

/-- If the tests of degree zero and one are null and the degree-zero part is formally smooth,
then `H₀(B)` is formally étale over `H₀(R)`. -/
theorem formallyEtale_mapZeroHomology (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (hε : ∀ z : B.zeroCycles, ε z.1 = B.toZeroHomology z)
    (hε' : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0)
    (hsm : (zeroCyclesMap φ).toRingHom.FormallySmooth) (h₀ : NullTests φ ε 0)
    (h₁ : NullTests φ ε 1) : (mapZeroHomology φ).toRingHom.FormallyEtale := by
  let _ := (mapZeroHomology φ).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified R.zeroHomology B.zeroHomology :=
    formallyUnramified_mapZeroHomology hR hε hε' h₀
  have : Algebra.FormallySmooth R.zeroHomology B.zeroHomology :=
    formallySmooth_mapZeroHomology hB hε hε' hsm h₁
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end CommDGAlgCat
