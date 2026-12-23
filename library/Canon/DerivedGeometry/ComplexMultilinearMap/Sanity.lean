/-
Tests for multilinear maps of complexes of sheaves of modules.
-/
import Canon.DerivedGeometry.ComplexMultilinearMap
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Associativity
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.ChainMaps
import Canon.Lemmas.DerivedGeometry.MultilinearMapExamples.Periodic

/-!
# Tests for multilinear maps of complexes

* Multilinear maps in one variable along a morphism are the maps of complexes to the direct image,
  bilinear maps over the identity are those out of the tensor product of complexes, and for K-flat
  complexes multilinear maps are the maps out of one K-flat complex.
* The product of functions, pulled back along a morphism, is a multilinear map in any number of
  variables, between constant complexes of copies of the structure sheaves.
* With a differential on the second variable there is a bilinear map, and it must take the Koszul
  sign: its value on degrees `(1, -1)` is minus that on `(1, 0)`.
* Composition is unital and associative; exchanging two variables of degrees `p` and `q` gives the
  sign `(-1) ^ (p q)`.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.ComplexMultilinearMapSanity

universe u

open CategoryTheory Opposite GradedSection

variable {X Y : Scheme.{u}}

/-- A section of the constant complex as a function. -/
def coeff {U : X.Opens} (x : GradedSection (constantComplex X) U) : Γ(X, U) :=
  x.2

theorem coeff_update {ι : Type} [DecidableEq ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (a : ι)
    (z : GradedSection (constantComplex X) U) :
    (fun b => coeff (Function.update x a z b)) =
      Function.update (fun b => coeff (x b)) a (coeff z) :=
  funext fun b => Function.apply_update (fun _ => coeff) x a z b

/-- The product of the coefficients, pulled back along `f`, in the sum of the degrees and zero
elsewhere. -/
def productValue (f : Y ⟶ X) {ι : Type} [Fintype ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (n : ℤ) : Γ(Y, f ⁻¹ᵁ U) :=
  if ∑ a, (x a).1 = n then f.app U (∏ a, coeff (x a)) else 0

theorem productValue_update (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (a : ι) (m : ℤ) (v : Γ(X, U)) (n : ℤ) :
    productValue f (Function.update x a ⟨m, v⟩) n =
      if m + ∑ b ∈ Finset.univ \ {a}, (x b).1 = n then
        f.app U (v * ∏ b ∈ Finset.univ \ {a}, coeff (x b)) else 0 := by
  have h := funext fun b => Function.apply_update
    (fun _ (y : GradedSection (constantComplex X) U) => y.1) x a ⟨m, v⟩ b
  unfold productValue
  rw [h, Finset.sum_update_of_mem (Finset.mem_univ a), coeff_update,
    Finset.prod_update_of_mem (Finset.mem_univ a)]
  rfl

theorem productValue_add (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (a : ι) (m : ℤ) (v w : Γ(X, U)) (n : ℤ) :
    productValue f (Function.update x a ⟨m, v + w⟩) n =
      productValue f (Function.update x a ⟨m, v⟩) n +
        productValue f (Function.update x a ⟨m, w⟩) n := by
  simp only [productValue_update]
  split_ifs
  · rw [add_mul, map_add]
  · rw [add_zero]

theorem productValue_smul (f : Y ⟶ X) {ι : Type} [Fintype ι] [DecidableEq ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (a : ι) (m : ℤ) (r v : Γ(X, U)) (n : ℤ) :
    productValue f (Function.update x a ⟨m, r * v⟩) n =
      f.app U r * productValue f (Function.update x a ⟨m, v⟩) n := by
  simp only [productValue_update]
  split_ifs
  · rw [mul_assoc, map_mul]
  · rw [mul_zero]

theorem sign_smul_productValue (f : Y ⟶ X) {ι : Type} [Fintype ι] {U : X.Opens}
    (x : ι → GradedSection (constantComplex X) U) (n k : ℤ) (h : productValue f x n = 0) :
    k.negOnePow • productValue f x n = 0 := by
  rw [h, smul_zero]

/-- The product, as a multilinear map along `f`. -/
def product (f : Y ⟶ X) (ι : Type) [Fintype ι] [LinearOrder ι] :
    ComplexMultilinearMap f (fun _ : ι => constantComplex X) (constantComplex Y) where
  app U x n := productValue f x n
  app_eq_zero _ _ _ h := if_neg h
  map_add U x a m v w n := productValue_add f x a m v w n
  map_smul U x a m r v n := productValue_smul f x a m r v n
  naturality {U V} i x n := by
    show Y.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op (productValue f x n) =
      if ∑ a, (x a).1 = n then f.app U (∏ a, X.presheaf.map i.op (coeff (x a)))
      else (0 : Γ(Y, f ⁻¹ᵁ U))
    unfold productValue
    split_ifs with h
    · refine (congrArg (fun g => g.hom (∏ a, coeff (x a))) (f.naturality i.op)).symm.trans ?_
      exact congrArg (f.app U) (map_prod (X.presheaf.map i.op).hom (fun a => coeff (x a)) _)
    · exact map_zero _
  leibniz U x n := by
    rw [constantComplex_d]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    have h : productValue f (Function.update x a (x a).differential) (n + 1) = 0 := by
      have hd : (x a).differential = ⟨(x a).1 + 1, (0 : Γ(X, U))⟩ := Sigma.ext rfl (heq_of_eq
        (show ((constantComplex X).d (x a).1 ((x a).1 + 1)).app U (x a).2 = 0 by
          rw [constantComplex_d]; rfl))
      rw [hd, productValue_update, zero_mul, map_zero, ite_self]
    exact sign_smul_productValue f _ _ _ h

/-- The product takes the value `1` on units of degree zero. -/
theorem product_one (f : Y ⟶ X) (ι : Type) [Fintype ι] [LinearOrder ι] (U : X.Opens) :
    (product f ι).app U (fun _ => ⟨0, (1 : Γ(X, U))⟩) 0 = (1 : Γ(Y, f ⁻¹ᵁ U)) := by
  show (if ∑ _a : ι, (0 : ℤ) = 0 then f.app U (∏ _a : ι, (1 : Γ(X, U))) else 0) = _
  rw [if_pos (Finset.sum_eq_zero fun _ _ => rfl), Finset.prod_const_one, map_one]

/-- A value of a bilinear map on the first variable, as a function. -/
def first {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U) : Γ(X, U) :=
  (x 0).2

/-- A value of a bilinear map on the second variable, as a function. -/
def second {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U) : Γ(X, U) :=
  (x 1).2

/-- The value of the signed product: zero for an even first degree, otherwise the product with
the sign of the second degree. -/
def signedValue {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U) (n : ℤ) :
    Γ(X, U) :=
  if (x 0).1 + (x 1).1 = n ∧ Odd (x 0).1 then (x 1).1.negOnePow • (first x * second x) else 0

theorem signedValue_update_zero {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (v : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 0 ⟨m, v⟩) n =
      if m + (x 1).1 = n ∧ Odd m then (x 1).1.negOnePow • (v * second x) else 0 :=
  rfl

theorem signedValue_update_one {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (v : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 1 ⟨m, v⟩) n =
      if (x 0).1 + m = n ∧ Odd (x 0).1 then m.negOnePow • (first x * v) else 0 :=
  rfl

theorem signedValue_add_zero {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (v w : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 0 ⟨m, v + w⟩) n =
      signedValue (Function.update x 0 ⟨m, v⟩) n + signedValue (Function.update x 0 ⟨m, w⟩) n := by
  simp only [signedValue_update_zero]
  split_ifs
  · rw [add_mul, smul_add]
  · rw [add_zero]

theorem signedValue_add_one {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (v w : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 1 ⟨m, v + w⟩) n =
      signedValue (Function.update x 1 ⟨m, v⟩) n + signedValue (Function.update x 1 ⟨m, w⟩) n := by
  simp only [signedValue_update_one]
  split_ifs
  · rw [mul_add, smul_add]
  · rw [add_zero]

theorem signedValue_smul_zero {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (r v : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 0 ⟨m, r * v⟩) n =
      r * signedValue (Function.update x 0 ⟨m, v⟩) n := by
  simp only [signedValue_update_zero]
  split_ifs
  · rw [mul_assoc, mul_smul_comm]
  · rw [mul_zero]

theorem signedValue_smul_one {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (m : ℤ) (r v : Γ(X, U)) (n : ℤ) :
    signedValue (Function.update x 1 ⟨m, r * v⟩) n =
      r * signedValue (Function.update x 1 ⟨m, v⟩) n := by
  simp only [signedValue_update_one]
  split_ifs
  · rw [mul_left_comm, mul_smul_comm]
  · rw [mul_zero]

theorem alternatingComplex_d_apply {U : X.Opens} (s n : ℤ) (v : Γ(X, U)) :
    (((alternatingComplex X s).d n (n + 1)).app U v : Γ(X, U)) =
      if Even (n + s) then v else 0 := by
  by_cases h : Even (n + s)
  · rw [alternatingComplex_d_even X h, if_pos h]
    rfl
  · rw [alternatingComplex_d_odd X h, if_neg h]
    rfl

theorem differential_zero {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U) :
    (x 0).differential = ⟨(x 0).1 + 1, (0 : Γ(X, U))⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  show ((constantComplex X).d (x 0).1 ((x 0).1 + 1)).app U (x 0).2 = 0
  rw [constantComplex_d]
  rfl

theorem differential_one {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U) :
    (x 1).differential = ⟨(x 1).1 + 1, (if Even ((x 1).1 + 1) then second x else 0 : Γ(X, U))⟩ :=
  Sigma.ext rfl (heq_of_eq (alternatingComplex_d_apply 1 (x 1).1 (second x)))

/-- The Leibniz rule of the signed product. -/
theorem signedValue_leibniz {U : X.Opens} (x : ∀ a, GradedSection (constantAlternating X a) U)
    (n : ℤ) :
    (if Even n then signedValue x n else 0) =
      (0 : ℤ).negOnePow • signedValue (Function.update x 0 (x 0).differential) (n + 1) +
        (x 0).1.negOnePow • signedValue (Function.update x 1 (x 1).differential) (n + 1) := by
  rw [differential_zero, differential_one, signedValue_update_zero, signedValue_update_one,
    zero_mul, smul_zero, ite_self, smul_zero, zero_add]
  by_cases h : (x 0).1 + (x 1).1 = n ∧ Odd (x 0).1
  · obtain ⟨hn, hp⟩ := h
    rw [if_pos (show (x 0).1 + ((x 1).1 + 1) = n + 1 ∧ Odd (x 0).1 from ⟨by omega, hp⟩),
      show signedValue x n = (x 1).1.negOnePow • (first x * second x) from if_pos ⟨hn, hp⟩]
    have hq' : Even ((x 1).1 + 1) ↔ Even n := by
      rw [← hn, Int.even_add_one, Int.even_add]
      simp [Int.not_even_iff_odd.2 hp]
    by_cases he : Even n
    · rw [if_pos he, if_pos (hq'.2 he), smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff]
      obtain ⟨k, hk⟩ := hp
      exact ⟨-k - 1, by omega⟩
    · rw [if_neg he, if_neg (fun h => he (hq'.1 h)), mul_zero, smul_zero, smul_zero]
  · rw [show signedValue x n = 0 from if_neg h, ite_self, if_neg fun h' => h ⟨by omega, h'.2⟩,
      smul_zero]

/-- The signed product into the alternating complex. -/
def signedProduct (X : Scheme.{u}) :
    ComplexMultilinearMap (𝟙 X) (constantAlternating X) (alternatingComplex X 0) where
  app U x n := signedValue x n
  app_eq_zero U x n h := by
    rw [Fin.sum_univ_two] at h
    exact if_neg fun h' => h h'.1
  map_add U x a m v w n := by
    fin_cases a
    · exact signedValue_add_zero x m v w n
    · exact signedValue_add_one x m v w n
  map_smul U x a m r v n := by
    fin_cases a
    · exact signedValue_smul_zero x m r v n
    · exact signedValue_smul_one x m r v n
  naturality {U V} i x n := by
    show X.presheaf.map i.op (signedValue x n) =
      if (x 0).1 + (x 1).1 = n ∧ Odd (x 0).1 then
        (x 1).1.negOnePow • (X.presheaf.map i.op (first x) * X.presheaf.map i.op (second x))
      else (0 : Γ(X, U))
    unfold signedValue
    split_ifs
    · rw [Units.smul_def, map_zsmul, map_mul, ← Units.smul_def]
    · exact map_zero _
  leibniz U x n := by
    rw [Fin.sum_univ_two]
    have e0 : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
    have e1 : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
    rw [e0, e1, Finset.sum_empty, Finset.sum_singleton]
    refine (alternatingComplex_d_apply 0 n (signedValue x n)).trans ?_
    rw [add_zero]
    exact signedValue_leibniz x n

/-- There is a bilinear map into the alternating complex whose values on the degrees `(1, 0)` and
`(1, -1)` are `1` and `-1`. -/
theorem exists_signed (X : Scheme.{u}) :
    ∃ φ : ComplexMultilinearMap (𝟙 X) (constantAlternating X) (alternatingComplex X 0),
      φ.app ⊤ (Fin.cons (α := fun a => GradedSection (constantAlternating X a) ⊤)
        ⟨1, (1 : Γ(X, ⊤))⟩ (Fin.cons ⟨0, (1 : Γ(X, ⊤))⟩ fun i => i.elim0)) 1 =
          (1 : Γ(X, ⊤)) ∧
        φ.app ⊤ (Fin.cons (α := fun a => GradedSection (constantAlternating X a) ⊤)
        ⟨1, (1 : Γ(X, ⊤))⟩ (Fin.cons ⟨-1, (1 : Γ(X, ⊤))⟩ fun i => i.elim0)) 0 =
          (-1 : Γ(X, ⊤)) := by
  refine ⟨signedProduct X, ?_, ?_⟩
  · show (if (1 : ℤ) + 0 = 1 ∧ Odd (1 : ℤ) then
      (0 : ℤ).negOnePow • ((1 : Γ(X, ⊤)) * 1) else 0) = 1
    rw [if_pos ⟨rfl, odd_one⟩, Int.negOnePow_zero, one_smul, mul_one]
  · show (if (1 : ℤ) + -1 = 0 ∧ Odd (1 : ℤ) then
      (-1 : ℤ).negOnePow • ((1 : Γ(X, ⊤)) * 1) else 0) = -1
    rw [if_pos ⟨rfl, odd_one⟩, Int.negOnePow_odd _ (by decide), Units.neg_smul, one_smul, mul_one]

/-- Multilinear maps in one variable along `f` are the maps of complexes to the direct image, with
the same values on sections. -/
theorem exists_unary_equiv (f : Y ⟶ X) (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    ∃ e : ComplexMultilinearMap f (fun _ : Fin 1 => K) L ≃
        (K ⟶ ((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L),
      ∀ φ n (U : X.Opens) (s : Γ(K.X n, U)),
        (((e φ).f n).app U s : Γ(L.X n, f ⁻¹ᵁ U)) = φ.app U (fun _ => ⟨n, s⟩) n :=
  ⟨ComplexMultilinearMap.unaryEquiv f K L, ComplexMultilinearMap.unaryEquiv_app f K L⟩

/-- Bilinear maps over the identity are the maps of complexes out of the tensor product, with the
same values on tensors of sections. -/
theorem exists_binary_equiv (K : Fin 2 → CochainComplex X.Modules ℤ)
    (L : CochainComplex X.Modules ℤ) :
    ∃ e : ComplexMultilinearMap (𝟙 X) K L ≃ (Modules.tensorComplex (K 0) (K 1) ⟶ L),
      ∀ φ U x n, ((e φ).f n).app U (ComplexMultilinearMap.tensorValue (x 0) (x 1) n) =
        φ.app U x n :=
  have h := ComplexMultilinearMap.isUniversal_toTensor K
  ⟨h.homEquiv, h.homEquiv_app⟩

/-- For finitely many K-flat complexes the multilinear maps along `f` are the maps out of a K-flat
complex, the derived tensor product of the inverse images. -/
theorem exists_universal (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → CochainComplex X.Modules ℤ) (hK : ∀ a, isKFlatQuasicoherent X (K a)) :
    ∃ (T : CochainComplex Y.Modules ℤ) (u : ComplexMultilinearMap f K T),
      isKFlatQuasicoherent Y T ∧ ∀ L, ∃ e : ComplexMultilinearMap f K L ≃ (T ⟶ L),
        ∀ φ U x n, ((e φ).f n).app (f ⁻¹ᵁ U) (u.app U x n) = φ.app U x n := by
  obtain ⟨T, u, hT, hu⟩ := ComplexMultilinearMap.exists_isUniversal f K hK
  exact ⟨T, u, hT, fun L => ⟨hu.homEquiv, hu.homEquiv_app⟩⟩

/-- A multilinear map vanishes when one variable is zero. -/
theorem app_update_zero {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
    (φ : ComplexMultilinearMap f K L) (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι)
    (m n : ℤ) : φ.app U (Function.update x a ⟨m, 0⟩) n = 0 :=
  (φ.applyAt U x a m n).map_zero

/-- The identity map of one variable gives back a section in its degree. -/
theorem ofUnique_apply (K : Fin 1 → CochainComplex X.Modules ℤ) (U : X.Opens) (m : ℤ)
    (v : Γ((K 0).X m, U)) :
    (ComplexMultilinearMap.ofUnique K).app U (fun a => Fin.fin_one_eq_zero a ▸ ⟨m, v⟩) m = v :=
  component_self ⟨m, v⟩

theorem out_identity {K : CochainComplex X.Modules ℤ} {U : X.Opens} (m k : ℤ) (v : Γ(K.X m, U))
    (h : k = m) :
    (⟨k, GradedSection.component (⟨m, v⟩ : GradedSection K U) k⟩ : GradedSection K U) = ⟨m, v⟩ := by
  subst h
  rw [GradedSection.component_self ⟨k, v⟩]

/-- The composite of the product with the two variables exchanged changes sign on two sections of
degrees `p` and `q` by `(-1) ^ (p q)`: only when both are odd. -/
theorem comp_exchange (f : Y ⟶ X) (p q : ℤ) :
    ((ComplexMultilinearMap.comp (f := 𝟙 X) (g := f) (K := fun _ : Fin 2 => constantComplex X)
        (M := fun _ : Fin 2 => constantComplex X) (σ := fun _ : Fin 2 => Fin 1)
        ((Equiv.sigmaUnique (Fin 2) fun _ => Fin 1).trans Fin.revPerm)
        (fun _ => Subsingleton.strictMono _)
        (fun _ => ComplexMultilinearMap.ofUnique fun _ => constantComplex X)
        (product f (Fin 2))).app ⊤ ![⟨p, (1 : Γ(X, ⊤))⟩, ⟨q, (1 : Γ(X, ⊤))⟩] (p + q)) =
      (p * q).negOnePow • (1 : Γ(Y, f ⁻¹ᵁ ⊤)) := by
  let x : Fin 2 → GradedSection (constantComplex X) ⊤ :=
    ![⟨p, (1 : Γ(X, ⊤))⟩, ⟨q, (1 : Γ(X, ⊤))⟩]
  show (ComplexMultilinearMap.koszulExponent (fun i : Fin 2 => i.rev) fun i => (x i).1).negOnePow •
    productValue f (fun i : Fin 2 => (⟨∑ _a : Fin 1, (x i.rev).1,
      (x i.rev).component (∑ _a : Fin 1, (x i.rev).1)⟩ : GradedSection (constantComplex X) ⊤))
        (p + q) = _
  have hk : ComplexMultilinearMap.koszulExponent (fun i : Fin 2 => i.rev) (fun i => (x i).1) =
      p * q := by
    simp [ComplexMultilinearMap.koszulExponent, Fin.sum_univ_two, x, mul_comm]
  have hy : (fun i : Fin 2 => (⟨∑ _a : Fin 1, (x i.rev).1,
      (x i.rev).component (∑ _a : Fin 1, (x i.rev).1)⟩ : GradedSection (constantComplex X) ⊤)) =
        fun i => x i.rev := funext fun i =>
    out_identity (K := constantComplex X) (x i.rev).1 _ (x i.rev).2 (Fin.sum_univ_one _)
  rw [hy, hk]
  refine congrArg ((p * q).negOnePow • ·) ?_
  show (if ∑ i : Fin 2, (x i.rev).1 = p + q then f.app ⊤ (∏ i : Fin 2, coeff (x i.rev)) else 0) = _
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  refine (if_pos (add_comm q p)).trans ?_
  exact (congrArg (f.app ⊤) (one_mul (1 : Γ(X, ⊤)))).trans (map_one _)

/-- Composing with identities in the variables changes nothing. -/
theorem comp_identities {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
    (φ : ComplexMultilinearMap f K L) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (ComplexMultilinearMap.comp (f := 𝟙 X) (σ := fun _ : ι => Fin 1)
      (Equiv.sigmaUnique ι fun _ => Fin 1) (fun _ => Subsingleton.strictMono _)
      (fun i => ComplexMultilinearMap.ofUnique fun _ => K i) φ).app U x n = φ.app U x n :=
  φ.comp_ofUnique U x n

section Associativity

variable {V Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : V ⟶ Z}
  {ι κ μ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [LinearOrder μ] {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)] {τ : μ → Type}
  [∀ k, Fintype (τ k)] [∀ k, LinearOrder (τ k)] {K : ι → CochainComplex X.Modules ℤ}
  {M : κ → CochainComplex Y.Modules ℤ} {N : μ → CochainComplex Z.Modules ℤ}
  {P : CochainComplex V.Modules ℤ}

/-- Composition is associative: with variables in blocks, and the blocks in bigger ones, composing
within the big blocks first gives the same map. -/
theorem comp_assoc (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (e' : (Σ k, τ k) ≃ κ) (he' : ∀ k, StrictMono fun b => e' ⟨k, b⟩)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ∀ k, ComplexMultilinearMap g (fun b : τ k => M (e' ⟨k, b⟩)) (N k))
    (χ : ComplexMultilinearMap h N P) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (ComplexMultilinearMap.comp (Equiv.sigmaFiberEquiv fun i => (e'.symm (e.symm i).1).1)
      (fun _ _ _ h => h)
      (fun k => ComplexMultilinearMap.comp
        (K := fun i : {i : ι // (e'.symm (e.symm i).1).1 = k} => K i.1)
        (ComplexMultilinearMap.blockEquiv e e' k) (fun b _ _ h => he (e' ⟨k, b⟩) h)
        (fun b => φ (e' ⟨k, b⟩)) (ψ k)) χ).app U x n =
      (ComplexMultilinearMap.comp e he φ (ComplexMultilinearMap.comp e' he' ψ χ)).app U x n :=
  ComplexMultilinearMap.comp_comp e e' he he' φ ψ χ U x n

end Associativity

end AlgebraicGeometry.Scheme.ComplexMultilinearMapSanity

end
