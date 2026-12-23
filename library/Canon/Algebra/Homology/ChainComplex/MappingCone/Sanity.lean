import Canon.Algebra.Homology.ChainComplex.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

universe u v

open CategoryTheory Limits ZeroObject HomologicalComplex

namespace MappingConeSanity

/-- `ℤ` is not a zero object of `ℤ`-modules. -/
theorem not_isZero_moduleCat_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h => by
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ))
    (h.eq_of_src (𝟙 _) 0)
  simp at h1

/-- The degree-`j` object of `ℤ` placed in degree `j` is not zero. -/
theorem not_isZero_single_X_self {ι : Type} [DecidableEq ι] (c : ComplexShape ι) (j : ι) :
    ¬ IsZero (((single (ModuleCat.{0} ℤ) c j).obj (ModuleCat.of ℤ ℤ)).X j) := fun h =>
  not_isZero_moduleCat_int (h.of_iso (singleObjXSelf c j _).symm)

/-- `ℤ` placed in degree `j` is not exact at `j`: its homology there is `ℤ`. -/
theorem not_exactAt_single_self {ι : Type} [DecidableEq ι] (c : ComplexShape ι) (j : ι) :
    ¬ ((single (ModuleCat.{0} ℤ) c j).obj (ModuleCat.of ℤ ℤ)).ExactAt j := fun h => by
  rw [exactAt_iff_isZero_homology] at h
  exact not_isZero_moduleCat_int (h.of_iso (singleObjHomologySelfIso c j _).symm)

/-- `ℤ` in degree `0`, as a `ℤ`-graded chain complex. -/
noncomputable abbrev intAtZero : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `ℤ` in degree `0`, as a chain complex `⋯ → 0 → 0 → ℤ`. -/
noncomputable abbrev intAtZeroNat : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- The short complex `0 → 0 → ℤ[0]` with zero maps: exact in the middle, `g` not epi. -/
noncomputable abbrev zeroZeroInt : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℤ) :=
  ShortComplex.mk (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶ 0) (0 : 0 ⟶ intAtZero) comp_zero

/-- Non-instance: `0 → 0 → ℤ[0]` is exact in the middle but is not an object of the category of
short exact sequences (the last map is not onto).
Catalogue: ht-def-category-of-chain-complexes. -/
theorem shortExactSequence_obj_ne
    (T : ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)) : T.obj ≠ zeroZeroInt := by
  intro hT
  have h : zeroZeroInt.ShortExact := by rw [← hT]; exact T.property
  have : Epi zeroZeroInt.g := h.epi_g
  have e : 𝟙 intAtZero = 0 := (cancel_epi zeroZeroInt.g).1 (by simp [zeroZeroInt])
  have e0 := congrArg (fun f : intAtZero ⟶ intAtZero => f.f 0) e
  simp only [id_f, zero_f] at e0
  exact not_isZero_single_X_self (ComplexShape.down ℤ) 0 ((IsZero.iff_id_eq_zero _).2 e0)

/-- Nondegenerate instance: the split sequence `ℤ[0] → ℤ[0] ⊞ ℤ[0] → ℤ[0]` is a short exact
sequence of chain complexes. The statement says only that the category has an object;
the split sequence is the witness given in the proof and is not named in the statement.
Catalogue: ht-def-category-of-chain-complexes. -/
theorem nonempty_shortExactSequence :
    Nonempty (ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)) :=
  ⟨⟨ShortComplex.mk (biprod.inl : intAtZero ⟶ intAtZero ⊞ intAtZero) biprod.snd (by simp),
    (ShortComplex.Splitting.ofHasBinaryBiproduct intAtZero intAtZero).shortExact⟩⟩

/-- `ℤ` in degree `0` is acyclic in Davis–Kirk's sense (`H_i = 0` for `i > 0`), although
`H₀ = ℤ ≠ 0`, so it is not acyclic in Mathlib's sense.
Catalogue: ht-def-acyclic-chain-complex. -/
theorem isAcyclic_single₀_int : intAtZeroNat.IsAcyclic ∧ ¬ intAtZeroNat.Acyclic :=
  ⟨fun _ hi => exactAt_single_obj _ _ _ _ (Nat.pos_iff_ne_zero.1 hi),
    fun h => not_exactAt_single_self (ComplexShape.down ℕ) 0 (h 0)⟩

/-- Non-instance: `ℤ` in degree `1` (so `H₁ = ℤ`) is not acyclic.
Catalogue: ht-def-acyclic-chain-complex. -/
theorem not_isAcyclic_single_one :
    ¬ ChainComplex.IsAcyclic
      ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).obj (ModuleCat.of ℤ ℤ)) :=
  fun h => not_exactAt_single_self (ComplexShape.down ℕ) 1 (h 1 Nat.one_pos)

/-- Characterisation: the complex of a projective resolution is acyclic in the sense of
Davis–Kirk, Definition 2.21 (p. 38).
Catalogue: ht-def-acyclic-chain-complex. -/
theorem isAcyclic_projectiveResolution {A : Type u} [Category.{v} A] [Abelian A] {Z : A}
    (P : ProjectiveResolution Z) : P.complex.IsAcyclic := fun i hi => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact P.complex_exactAt_succ n

/-- Agreement: Mathlib's `homotopyCofiber f` has Davis–Kirk's differential on the summand
`C_{n-1}` of `C(f)_n = C_{n-1} ⊕ C'_n`: `∂(a, 0) = (-∂a, f a)`.
Catalogue: ht-def-algebraic-mapping-cone. -/
theorem homotopyCofiber_inlX_d {V : Type u} [Category.{v} V] [Preadditive V]
    [HasBinaryBiproducts V] {C C' : ChainComplex V ℤ} (f : C ⟶ C') (n : ℤ) :
    homotopyCofiber.inlX f (n - 1) n (by simp) ≫ (homotopyCofiber f).d n (n - 1) =
      -C.d (n - 1) (n - 2) ≫
          homotopyCofiber.inlX f (n - 2) (n - 1) (by simp only [ComplexShape.down_Rel]; omega) +
        f.f (n - 1) ≫ homotopyCofiber.inrX f (n - 1) :=
  homotopyCofiber.inlX_d f n (n - 1) (n - 2) _ _

/-- The cone on `ℤ[0]` is not zero in degree `1`, where it is `C₀ ⊕ C₁ = ℤ`.
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem not_isZero_cone_X_one : ¬ IsZero (intAtZeroNat.cone.X 1) := by
  intro h
  have h' := h.of_iso (homotopyCofiber.XIsoBiprod (𝟙 intAtZeroNat) 1 0 (by simp)).symm
  rw [biprod_isZero_iff] at h'
  exact not_isZero_single_X_self (ComplexShape.down ℕ) 0 h'.1

/-- Agreement: the differential of `Cone(C)` on the summand `C_{n-1}` is Davis–Kirk's
`∂(a, 0) = (-∂a, a)`, Mathlib's `homotopyCofiber` formula for `f = 𝟙`.
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem cone_inlX_d {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
    (K : ChainComplex V ℤ) (n : ℤ) :
    homotopyCofiber.inlX (𝟙 K) (n - 1) n (by simp) ≫ K.cone.d n (n - 1) =
      -K.d (n - 1) (n - 2) ≫
          homotopyCofiber.inlX (𝟙 K) (n - 2) (n - 1) (by simp only [ComplexShape.down_Rel]; omega) +
        homotopyCofiber.inrX (𝟙 K) (n - 1) :=
  (homotopyCofiber.inlX_d (𝟙 K) n (n - 1) (n - 2) _ _).trans (by rw [id_f, Category.id_comp])

/-- Characterisation: the identity of `Cone(C)` is null-homotopic, by `(a, b) ↦ (b, 0)`, for any
complex shape in which every degree receives a differential.
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem nonempty_homotopy_id_cone {V : Type u} [Category.{v} V] [Preadditive V]
    [HasBinaryBiproducts V] {ι : Type*} {c : ComplexShape ι} [DecidableRel c.Rel]
    (hc : ∀ j, ∃ i, c.Rel i j) (K : HomologicalComplex V c) :
    Nonempty (Homotopy (𝟙 K.cone) 0) :=
  ⟨{ hom := fun i j => if hij : c.Rel j i then
        homotopyCofiber.sndX (𝟙 K) i ≫ homotopyCofiber.inlX (𝟙 K) i j hij else 0
     zero := fun _ _ hij => dif_neg hij
     comm := fun i => by
      obtain ⟨i', hi'⟩ := hc i
      rw [prevD_eq _ hi']
      by_cases hi : c.Rel i (c.next i)
      · rw [dNext_eq _ hi]
        simp only [dif_pos hi, dif_pos hi', id_f, zero_f, add_zero, homotopyCofiber_d]
        apply homotopyCofiber.ext_from_X (𝟙 K) (c.next i) i hi
        · by_cases hj : c.Rel (c.next i) (c.next (c.next i))
          · simp [homotopyCofiber.inlX_d_assoc (𝟙 K) i (c.next i) _ hi hj]
          · simp [homotopyCofiber.inlX_d'_assoc (𝟙 K) i (c.next i) hi hj]
        · simp [homotopyCofiber.inlX_d (𝟙 K) i' i (c.next i) hi' hi]
      · rw [dNext_eq_zero _ _ hi]
        simp only [dif_pos hi', id_f, zero_f, add_zero, zero_add, homotopyCofiber_d]
        apply homotopyCofiber.ext_from_X' (𝟙 K) i hi
        simp [homotopyCofiber.inlX_d' (𝟙 K) i' i hi' hi] }⟩

/-- `Cone(C)` is acyclic; over an abelian category its homology
vanishes in every degree (in particular in every positive degree).
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem isAcyclic_cone {A : Type u} [Category.{v} A] [Abelian A] (K : ChainComplex A ℕ) :
    K.cone.Acyclic ∧ ChainComplex.IsAcyclic K.cone := by
  obtain ⟨h⟩ := nonempty_homotopy_id_cone (fun j => ⟨j + 1, by simp⟩) K
  have hK : K.cone.Acyclic := fun n => by
    rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero, ← homologyMap_id,
      h.homologyMap_eq, homologyMap_zero]
  exact ⟨hK, fun i _ => hK i⟩

/-- Agreement: the augmentation `P → M` of a projective resolution is a
quasi-isomorphism in Mathlib's sense.
Catalogue: ht-def-quasi-isomorphism. -/
theorem quasiIso_projectiveResolution_π {A : Type u} [Category.{v} A] [Abelian A] {Z : A}
    (P : ProjectiveResolution Z) : QuasiIso P.π :=
  inferInstance

/-- Non-instance, test object written out: `0 → 0 → ℤ[0]` (exact in the middle, last map not
onto) is not an object of the category of short exact sequences. Fails if short exactness is
weakened to exactness in the middle.
Catalogue: ht-def-category-of-chain-complexes. -/
theorem shortExactSequence_obj_ne_zero_zero_int
    (T : ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)) :
    T.obj ≠ ShortComplex.mk (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶ 0)
      (0 : 0 ⟶ (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ))
      comp_zero :=
  shortExactSequence_obj_ne T

/-- Non-instance: `ℤ[0] → 0 → 0` (exact in the middle, last map onto,
first map not one-to-one) is not an object of the category of short exact sequences. Fails if
the first map is no longer asked to be one-to-one.
Catalogue: ht-def-category-of-chain-complexes. -/
theorem shortExactSequence_obj_ne_int_zero_zero
    (T : ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)) :
    T.obj ≠ ShortComplex.mk
      (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶ 0)
      (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶ 0) comp_zero := by
  intro hT
  have h : ShortComplex.ShortExact (ShortComplex.mk
      (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶ 0)
      (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶ 0) comp_zero) := by
    rw [← hT]; exact T.property
  have : Mono (0 : intAtZero ⟶ 0) := h.mono_f
  have e : 𝟙 intAtZero = 0 := (cancel_mono (0 : intAtZero ⟶ 0)).1 (by simp)
  have e0 := congrArg (fun f : intAtZero ⟶ intAtZero => f.f 0) e
  simp only [id_f, zero_f] at e0
  exact not_isZero_single_X_self (ComplexShape.down ℤ) 0 ((IsZero.iff_id_eq_zero _).2 e0)

/-- Non-instance, test object written out: `0 → ℤ[0] → 0` (first map one-to-one, last map onto,
not exact in the middle, where the homology is `ℤ`) is not an object of the category of short
exact sequences. This rules out a definition that does not ask for exactness in the middle.
Catalogue: ht-def-category-of-chain-complexes. -/
theorem shortExactSequence_obj_ne_zero_int_zero
    (T : ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)) :
    T.obj ≠ ShortComplex.mk
      (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶
        (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ))
      (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶ 0)
      comp_zero := by
  intro hT
  have h : ShortComplex.ShortExact (ShortComplex.mk
      (0 : (0 : ChainComplex (ModuleCat.{0} ℤ) ℤ) ⟶
        (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ))
      (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶ 0)
      comp_zero) := by
    rw [← hT]; exact T.property
  have hZ : IsZero intAtZero := h.exact.isZero_of_both_zeros rfl rfl
  exact not_isZero_single_X_self (ComplexShape.down ℤ) 0
    ((eval (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map_isZero hZ)

/-- Test, test object written out: `⋯ → 0 → 0 → ℤ` is acyclic in Davis–Kirk's sense although
`H₀ = ℤ`. Fails if exactness is also asked in degree `0`.
Catalogue: ht-def-acyclic-chain-complex. -/
theorem isAcyclic_single₀_moduleCat_int :
    ChainComplex.IsAcyclic ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)) :=
  isAcyclic_single₀_int.1

/-- Test, test object written out: the cone on `⋯ → 0 → ℤ` is `C₀ ⊕ C₁ = ℤ ≠ 0` in degree `1`.
Fails if the shifted summand `C_{n-1}` is dropped.
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem not_isZero_cone_single₀_X_one :
    ¬ IsZero ((HomologicalComplex.cone
      ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))).X 1) :=
  not_isZero_cone_X_one

/-- Test, test object written out: for `C = ℤ[0]` the differential `Cone(C)_1 → Cone(C)_0`
sends the summand `C₀` by the identity, `∂(a, 0) = a`. Fails for the cone of the zero map
(`∂(a, 0) = 0`) and for the cone of `-𝟙` (`∂(a, 0) = -a`).
Catalogue: ht-def-algebraic-cone-on-a-chain-complex. -/
theorem cone_single₀_inlX_d_one_zero :
    homotopyCofiber.inlX
          (𝟙 ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))) 0 1 (by simp) ≫
        (HomologicalComplex.cone
          ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))).d 1 0 =
      homotopyCofiber.inrX
        (𝟙 ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))) 0 :=
  (homotopyCofiber.inlX_d' _ 1 0 (by simp) (by simp)).trans (by rw [id_f, Category.id_comp])

end MappingConeSanity
