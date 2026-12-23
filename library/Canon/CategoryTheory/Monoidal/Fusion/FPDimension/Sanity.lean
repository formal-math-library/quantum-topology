/-
Tests for the fusion coefficients of the classes of simple objects.
-/
import Canon.CategoryTheory.Abelian.FusionCoefficient.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.FPDimension
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.RepS3.Dimension
import Canon.Lemmas.TensorCat.JordanHolderLink
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.TensorCat.FiniteFPdim.Sanity

/-!
# Tests for `jordanHolderFusionCoeff`

* `N^l_{ij}` is the number of factors isomorphic to `X_l` in every Jordan–Hölder series of
  `X_i ⊗ X_j`; the default `0` for a tensor product without series.
* Link with `CategoryTheory.Abelian.fusionCoeff`, the fusion coefficients of a family of objects,
  for the family of the chosen representatives of the classes of simple objects.
* Values: tensor products that are simple, products with the unit object.
* The Frobenius–Perron dimension of a simple graded vector space, which is `1`.
* The Frobenius–Perron dimension of the category: it is `TensorCat.finiteFPdim`, it is computed
  by every system of simple objects and every choice of projective covers, it is `∑ FPdim(X)²`
  for multifusion categories, `|G|` for graded vector spaces and for representations of a finite
  group in good characteristic, and `2` for the representations of the group of order two in
  characteristic two, where `∑ FPdim(X)²` is `1`.
* Examples: graded vector spaces of a finite group, where `N^f_{gh} = 1` for `f = g h` and `0`
  otherwise, so that for the symmetric group on three letters the coefficients tell the two
  factors apart, and the constituent from the factors; finite-dimensional vector spaces.
-/

namespace CategoryTheory.MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Two classes of simple objects are equal when their chosen representatives are
isomorphic. -/
theorem simpleClass_eq_iff (m l : SimpleClass C) : m = l ↔ Nonempty (m.1.out ≅ l.1.out) :=
  ⟨fun h => h ▸ ⟨Iso.refl _⟩, fun h => Subtype.ext (_root_.Quotient.out_equiv_out.1 h)⟩

/-- The class of a simple object, with a representative isomorphic to it. -/
theorem exists_simpleClass_out_iso (S : C) [Simple S] :
    ∃ c : SimpleClass C, Nonempty (c.1.out ≅ S) :=
  ⟨⟨_root_.Quotient.mk _ S,
      Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) S).some⟩,
    _root_.Quotient.mk_out (s := isIsomorphicSetoid C) S⟩

/-- Link. Read in `ℕ`, the multiplicity `[X : L]` is the multiplicity of `L` in a chosen
Jordan–Hölder series of `X`, and `0` when `X` has no series. -/
theorem jordanHolderMultiplicity_eq_compositionMultiplicity (X L : C) :
    jordanHolderMultiplicity X L = Abelian.compositionMultiplicity X L :=
  toNat_compositionMultiplicity X L

variable [MonoidalCategory C]

/-- Link. The coefficients of the classes of simple objects are the fusion coefficients
`N_{jk}^i` of the family of their chosen representatives; the constituent, the upper index, is
the last argument here and the first there. -/
theorem jordanHolderFusionCoeff_eq_fusionCoeff (i j l : SimpleClass C) :
    jordanHolderFusionCoeff i j l =
      Abelian.fusionCoeff (fun c : SimpleClass C => c.1.out) l i j :=
  jordanHolderMultiplicity_eq_compositionMultiplicity _ _

/-- Property (the notion of the source). `N^l_{ij}` is the number of factors isomorphic to
`X_l` in every Jordan–Hölder series of `X_i ⊗ X_j`: the number does not depend on the series. -/
theorem jordanHolderFusionCoeff_eq_multiplicity (i j l : SimpleClass C)
    (s : JordanHolderSeries (i.1.out ⊗ j.1.out)) :
    jordanHolderFusionCoeff i j l = s.multiplicity l.1.out := by
  rw [jordanHolderFusionCoeff_eq_fusionCoeff, Abelian.fusionCoeff,
    Abelian.compositionMultiplicity_eq s.isJordanHolderSeries,
    s.multiplicity_eq_seriesMultiplicity]

/-- Value (the stated default). `N^l_{ij} = 0` when `X_i ⊗ X_j` has no Jordan–Hölder series. -/
theorem jordanHolderFusionCoeff_eq_zero_of_isEmpty (i j l : SimpleClass C)
    (h : IsEmpty (JordanHolderSeries (i.1.out ⊗ j.1.out))) : jordanHolderFusionCoeff i j l = 0 := by
  rw [jordanHolderFusionCoeff, jordanHolderMultiplicity,
    compositionMultiplicity_eq_top (not_nonempty_iff.2 h), ENat.toNat_top]

open Classical in
/-- Value. When `X_i ⊗ X_j` is isomorphic to the simple object `X_m`, the coefficient `N^l_{ij}`
is `1` for `l = m` and `0` for every other class. -/
theorem jordanHolderFusionCoeff_of_iso (i j l m : SimpleClass C)
    (e : i.1.out ⊗ j.1.out ≅ m.1.out) :
    jordanHolderFusionCoeff i j l = if m = l then 1 else 0 := by
  have : Simple m.1.out := m.2
  rw [jordanHolderFusionCoeff_eq_fusionCoeff,
    Abelian.fusionCoeff_of_iso_simple (fun c : SimpleClass C => c.1.out) l i j e]
  exact if_congr (simpleClass_eq_iff m l).symm rfl rfl

open Classical in
/-- Value. Products with the unit object on the left: `N^l_{1j} = δ_{jl}`. -/
theorem jordanHolderFusionCoeff_unit_left [Simple (𝟙_ C)] (j l : SimpleClass C) :
    jordanHolderFusionCoeff SimpleClass.unit j l = if j = l then 1 else 0 :=
  jordanHolderFusionCoeff_of_iso _ j l j
    (whiskerRightIso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)).some _ ≪≫ λ_ _)

open Classical in
/-- Value. Products with the unit object on the right: `N^l_{i1} = δ_{il}`. -/
theorem jordanHolderFusionCoeff_unit_right [Simple (𝟙_ C)] (i l : SimpleClass C) :
    jordanHolderFusionCoeff i SimpleClass.unit l = if i = l then 1 else 0 :=
  jordanHolderFusionCoeff_of_iso i _ l i
    (whiskerLeftIso _ (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)).some ≪≫ ρ_ _)

/-- Property. In a braided category the coefficients are symmetric in the two factors:
`N^l_{ij} = N^l_{ji}`. -/
theorem jordanHolderFusionCoeff_comm [BraidedCategory C] (i j l : SimpleClass C) :
    jordanHolderFusionCoeff i j l = jordanHolderFusionCoeff j i l := by
  rw [jordanHolderFusionCoeff_eq_fusionCoeff, jordanHolderFusionCoeff_eq_fusionCoeff,
    Abelian.fusionCoeff_comm]

end General

/-! ### Graded vector spaces of a finite group -/

section VecG

open TensorCat

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The graded vector spaces of a finite group form an abelian category. -/
local instance vecGAbelian : Abelian (VecG k ω) := IsLocallyFinite.toAbelian k (VecG k ω)

/-- Example. The coefficients of the graded vector spaces `Vec_G^ω` of a finite group: for
classes with representatives isomorphic to `δ_g`, `δ_h` and `δ_f`, the coefficient is `1` when
`f = g h` and `0` otherwise. -/
theorem jordanHolderFusionCoeff_vecG [DecidableEq G] (i j l : SimpleClass (VecG k ω)) (f g h : G)
    (hi : Nonempty (i.1.out ≅ VecG.single k ω g)) (hj : Nonempty (j.1.out ≅ VecG.single k ω h))
    (hl : Nonempty (l.1.out ≅ VecG.single k ω f)) :
    jordanHolderFusionCoeff i j l = if f = g * h then 1 else 0 := by
  obtain ⟨ei⟩ := hi
  obtain ⟨ej⟩ := hj
  obtain ⟨el⟩ := hl
  rw [jordanHolderFusionCoeff_eq_fusionCoeff, Abelian.fusionCoeff,
    Abelian.compositionMultiplicity_congr (tensorIso ei ej) el]
  exact Abelian.fusionCoeff_vecG k ω f g h

/-- Example. For the symmetric group on three letters and the transpositions `a = (0 1)`,
`b = (1 2)`: `N^{ab}_{a,b} = 1` and `N^{ab}_{b,a} = 0`. The two factors are not
interchangeable. -/
theorem jordanHolderFusionCoeff_vecG_perm_three_swap
    (i j l : SimpleClass (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)))
    (hi : Nonempty (i.1.out ≅ VecG.single ℚ 1 (Equiv.swap 0 1)))
    (hj : Nonempty (j.1.out ≅ VecG.single ℚ 1 (Equiv.swap 1 2)))
    (hl : Nonempty (l.1.out ≅ VecG.single ℚ 1 (Equiv.swap 0 1 * Equiv.swap 1 2))) :
    jordanHolderFusionCoeff i j l = 1 ∧ jordanHolderFusionCoeff j i l = 0 := by
  constructor
  · rw [jordanHolderFusionCoeff_vecG ℚ 1 i j l _ _ _ hi hj hl, if_pos rfl]
  · rw [jordanHolderFusionCoeff_vecG ℚ 1 j i l _ _ _ hj hi hl, if_neg (by decide)]

/-- Example. For the symmetric group on three letters and the cycle `c = (0 1) (1 2)`:
`N^{c²}_{c,c} = 1` and `N^{c}_{c,c²} = 0`. The constituent is the last index, and it is not
interchangeable with a factor. -/
theorem jordanHolderFusionCoeff_vecG_perm_three_cycle
    (i l : SimpleClass (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)))
    (hi : Nonempty (i.1.out ≅ VecG.single ℚ 1 (Equiv.swap 0 1 * Equiv.swap 1 2)))
    (hl : Nonempty (l.1.out ≅ VecG.single ℚ 1
      (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2)))) :
    jordanHolderFusionCoeff i i l = 1 ∧ jordanHolderFusionCoeff i l i = 0 := by
  constructor
  · rw [jordanHolderFusionCoeff_vecG ℚ 1 i i l _ _ _ hi hi hl, if_pos rfl]
  · rw [jordanHolderFusionCoeff_vecG ℚ 1 i l i _ _ _ hi hl hi, if_neg (by decide)]

/-- Example. The classes of the two examples exist: the graded vector spaces of the symmetric
group on three letters have classes `i`, `j`, `l` of simple objects with `N^l_{ij} = 1` and
`N^l_{ji} = 0`. -/
theorem exists_jordanHolderFusionCoeff_vecG_perm_three :
    ∃ i j l : SimpleClass (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)),
      jordanHolderFusionCoeff i j l = 1 ∧ jordanHolderFusionCoeff j i l = 0 := by
  obtain ⟨i, hi⟩ := exists_simpleClass_out_iso
    (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 0 1))
  obtain ⟨j, hj⟩ := exists_simpleClass_out_iso
    (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 1 2))
  obtain ⟨l, hl⟩ := exists_simpleClass_out_iso
    (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)
      (Equiv.swap 0 1 * Equiv.swap 1 2))
  exact ⟨i, j, l, jordanHolderFusionCoeff_vecG_perm_three_swap i j l hi hj hl⟩

/-- The classes of the one-dimensional objects. -/
noncomputable def lineClass (g : G) : SimpleClass (VecG k ω) :=
  (exists_simpleClass_out_iso (VecG.single k ω g)).choose

/-- The representative of the class of `δ_g` is isomorphic to `δ_g`. -/
theorem nonempty_lineClass_iso (g : G) :
    Nonempty ((lineClass k ω g).1.out ≅ VecG.single k ω g) :=
  (exists_simpleClass_out_iso (VecG.single k ω g)).choose_spec

/-- The classes of simple objects are those of the one-dimensional objects, each
once. -/
theorem bijective_lineClass : Function.Bijective (lineClass k ω) := by
  constructor
  · intro g h e
    obtain ⟨a⟩ := nonempty_lineClass_iso k ω g
    obtain ⟨b⟩ := nonempty_lineClass_iso k ω h
    exact VecG.single_iso_iff.1 ⟨a.symm ≪≫ eqToIso (by rw [e]) ≪≫ b⟩
  · intro c
    have : Simple c.1.out := c.2
    obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple c.1.out
    exact ⟨c.1.out.deg i, (simpleClass_eq_iff _ c).2
      ⟨(nonempty_lineClass_iso k ω _).some ≪≫ asIso (VecG.incl c.1.out i)⟩⟩

/-- Example. In `Vec_G^ω` every simple object has Frobenius–Perron dimension `1`. -/
theorem frobeniusPerronDimSimple_vecG (i : SimpleClass (VecG k ω)) :
    frobeniusPerronDimSimple i = 1 := by
  classical
  have := Fintype.ofFinite G
  let e : G ≃ SimpleClass (VecG k ω) := Equiv.ofBijective _ (bijective_lineClass k ω)
  let : Fintype (SimpleClass (VecG k ω)) := Fintype.ofEquiv G e
  have : Nonempty (SimpleClass (VecG k ω)) := ⟨i⟩
  obtain ⟨g, rfl⟩ := e.surjective i
  refine RepS3.perronRoot_eq_of_pos_eigenvector _ (fun _ _ => Nat.cast_nonneg _) (fun _ => (1 : ℝ))
    (fun _ => one_pos) 1 fun l => ?_
  obtain ⟨f, rfl⟩ := e.surjective l
  rw [← e.sum_comp]
  have hv : ∀ h : G, jordanHolderFusionCoeff (e g) (e h) (e f) = if g * h = f then 1 else 0 :=
    fun h => (jordanHolderFusionCoeff_vecG k ω _ _ _ f g h (nonempty_lineClass_iso k ω g)
      (nonempty_lineClass_iso k ω h) (nonempty_lineClass_iso k ω f)).trans
      (if_congr eq_comm rfl rfl)
  simp only [hv, mul_one]
  rw [Finset.sum_eq_single (g⁻¹ * f)]
  · simp
  · intro h _ hh
    rw [if_neg fun hgh => hh (by rw [← hgh, inv_mul_cancel_left]), Nat.cast_zero]
  · simp

/-- Example. The Frobenius–Perron dimension of `Vec_G^ω` is the number of elements of `G`. -/
theorem frobeniusPerronDimRegular_vecG [IsAlgClosed k] :
    frobeniusPerronDimRegular (VecG k ω) = Nat.card G := by
  rw [frobeniusPerronDimRegular, FiniteFPdimSanity.finiteFPdim_eq_FPdimCat k, VecG.FPdimCat_eq]

end VecG

/-! ### The Frobenius–Perron dimension of a finite tensor category -/

section Regular

open TensorCat

/-- Link. The number is the Frobenius–Perron dimension `TensorCat.finiteFPdim`. -/
theorem frobeniusPerronDimRegular_eq_finiteFPdim (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] : frobeniusPerronDimRegular C = finiteFPdim C :=
  rfl

/-- Property (the notion of the source). In a finite tensor category, for simple objects `X_i`,
one from each class, and any projective covers `P_i` of them, the number is
`∑ FPdim(X_i) FPdim(P_i)`: neither choice matters. -/
theorem frobeniusPerronDimRegular_eq_sum {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    {ι : Type*} [Fintype ι] (X P : ι → C) [∀ i, Simple (X i)]
    (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ X i)) (p : ∀ i, P i ⟶ X i)
    [∀ i, Projective (P i)] [∀ i, Epi (p i)]
    (hp : ∀ i (Q : C) (q : Q ⟶ P i), Epi (q ≫ p i) → Epi q) :
    frobeniusPerronDimRegular C = ∑ i, FPdim (X i) * FPdim (P i) :=
  FiniteFPdimSanity.finiteFPdim_eq_sum k hfin X P hinj hsurj p hp

/-- Property. The number is not negative. -/
theorem frobeniusPerronDimRegular_nonneg (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] : 0 ≤ frobeniusPerronDimRegular C :=
  FiniteFPdimSanity.finiteFPdim_nonneg

/-- Property. In a multifusion category each simple object is its own projective cover, so the
number is `∑ FPdim(X)²`. -/
theorem frobeniusPerronDimRegular_of_isMultifusion (k : Type*) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [TensorCat.IsMultifusion k C] :
    frobeniusPerronDimRegular C = ∑ᶠ a : TensorCat.SimpleClass C, FPdim a.out ^ 2 :=
  FiniteFPdimSanity.finiteFPdim_of_isMultifusion k

/-- Value. The representations of a finite group whose order is invertible in `k` give the order
of the group. -/
theorem frobeniusPerronDimRegular_fdRep {k : Type u} [Field k] [IsAlgClosed k] {G : Type u}
    [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    frobeniusPerronDimRegular (FDRep k G) = Nat.card G :=
  FiniteFPdimSanity.finiteFPdim_fdRep

/-- Example of a category that is not semisimple. In characteristic two the representations of
the group of order two give `2`: the cover of the one simple object, of dimension `1`, has
dimension `2`. -/
theorem frobeniusPerronDimRegular_fdRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    frobeniusPerronDimRegular (FDRep k (Multiplicative (ZMod 2))) = 2 :=
  FiniteFPdimSanity.finiteFPdim_fdRep_cyclicTwo k

/-- Something that fails. In that category the sum of `FPdim(X)²` over the simple objects is not
the number. -/
theorem frobeniusPerronDimRegular_fdRep_cyclicTwo_ne_sum_sq (k : Type u) [Field k] [CharP k 2] :
    frobeniusPerronDimRegular (FDRep k (Multiplicative (ZMod 2))) ≠
      ∑ᶠ a : TensorCat.SimpleClass (FDRep k (Multiplicative (ZMod 2))), FPdim a.out ^ 2 := by
  rw [frobeniusPerronDimRegular_fdRep_cyclicTwo k, FiniteFPdimSanity.finsum_sq_fdRep_cyclicTwo k]
  norm_num

open FSymbol.Fibonacci in
/-- Value: for a Fibonacci category the number is `(5 + √5) / 2`, so the dimension of each
projective cover is weighted by that of its simple object, once. -/
theorem frobeniusPerronDimRegular_fibonacci {k : Type} [Field k] (d : Datum k)
    [Abelian (Fib d)] : frobeniusPerronDimRegular (Fib d) = (5 + √5) / 2 := by
  convert FiniteFPdimSanity.finiteFPdim_fibonacci d using 0
  unfold frobeniusPerronDimRegular
  congr! 2
  exact Subsingleton.elim _ _

end Regular

/-! ### Finite-dimensional vector spaces -/

section Vec

open TensorCat

variable (k : Type u) [Field k]

/-- Example. Finite-dimensional vector spaces have one class of simple objects, that of the
one-dimensional space, and their only fusion coefficient is `1`. -/
theorem jordanHolderFusionCoeff_fgModuleCat (i j l : SimpleClass (FGModuleCat.{u} k)) :
    jordanHolderFusionCoeff i j l = 1 := by
  have h : ∀ c : SimpleClass (FGModuleCat.{u} k), Module.finrank k c.1.out = 1 := fun c => by
    have : Simple c.1.out := c.2
    obtain ⟨e⟩ := fgModuleCat_simple_iso c.1.out
    exact ((fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1 ⟨e⟩).trans (Module.finrank_self k)
  rw [jordanHolderFusionCoeff_eq_fusionCoeff]
  exact (Abelian.fusionCoeff_fgModuleCat k (fun c : SimpleClass (FGModuleCat.{u} k) => c.1.out)
    l i j (h l)).trans (by rw [h i, h j])

end Vec

end CategoryTheory.MonoidalCategory
