import Canon.AlgebraicTopology.Chromatic.LocalSystem
import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace ChromaticLocalSystemSanity

open CategoryTheory.Pretriangulated

section PLocal

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
variable (p : ℕ) [hp : Fact p.Prime]

/-- A spectrum killed by `p` (an `𝔽_p`-module spectrum, such as `X/p` when `p · 𝟙 = 0`) is
`p`-local: every integer prime to `p` is invertible modulo `p`.
Catalogue: ht-def-p-local-spectrum. -/
theorem isPLocal_of_nsmul_id_eq_zero {X : C} (h : p • 𝟙 X = 0) : isPLocal p X := by
  intro k n hn
  have key : ∀ a : (𝟙_ C)⟦k⟧ ⟶ X, (p : ℤ) • a = 0 := fun a => by
    have e : a ≫ (p • 𝟙 X) = p • a := by rw [Preadditive.comp_nsmul, Category.comp_id]
    rw [natCast_zsmul, ← e, h, comp_zero]
  have hb : (n : ℤ) * Nat.gcdA n p + p * Nat.gcdB n p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one hn, Nat.cast_one]
  have e : ∀ a : (𝟙_ C)⟦k⟧ ⟶ X, a = (Nat.gcdA n p : ℤ) • ((n : ℤ) • a) := fun a => by
    calc a = ((n : ℤ) * Nat.gcdA n p + p * Nat.gcdB n p) • a := by rw [hb, one_smul]
      _ = (Nat.gcdA n p : ℤ) • ((n : ℤ) • a) := by
        rw [add_smul, mul_comm (p : ℤ), mul_smul (Nat.gcdB n p : ℤ) (p : ℤ) a, key, smul_zero,
          add_zero, mul_comm, mul_smul]
  have hs : ∀ a : (𝟙_ C)⟦k⟧ ⟶ X, n • a = (n : ℤ) • a := fun a => (natCast_zsmul a n).symm
  refine ⟨fun a b hab => ?_, fun b => ⟨(Nat.gcdA n p : ℤ) • b, ?_⟩⟩
  · have hab' : n • a = n • b := hab
    calc a = (Nat.gcdA n p : ℤ) • ((n : ℤ) • a) := e a
      _ = (Nat.gcdA n p : ℤ) • ((n : ℤ) • b) := by rw [← hs, ← hs, hab']
      _ = b := (e b).symm
  · show n • ((Nat.gcdA n p : ℤ) • b) = b
    conv_rhs => rw [e b]
    rw [hs]
    exact smul_comm _ _ _

/-- A rational spectrum is `p`-local for every prime `p`.
Catalogue: ht-def-p-local-spectrum. -/
theorem isPLocal_of_isRational {X : C} (h : IsRational X) : isPLocal p X := fun k n hn =>
  h k n (by rintro rfl; exact hp.out.one_lt.ne' ((Nat.coprime_zero_left p).1 hn))

/-- `ℤ_(p) ⊆ ℚ`, the rationals whose denominator is prime to `p`.
Catalogue: ht-def-p-local-spectrum. -/
def zLocal : Subring ℚ where
  carrier := {q | q.den.Coprime p}
  mul_mem' {a b} ha hb :=
    Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd a b) (Nat.coprime_mul_iff_left.2 ⟨ha, hb⟩)
  one_mem' := by show Nat.Coprime (1 : ℚ).den p; simp
  add_mem' {a b} ha hb :=
    Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd a b) (Nat.coprime_mul_iff_left.2 ⟨ha, hb⟩)
  zero_mem' := by show Nat.Coprime (0 : ℚ).den p; simp
  neg_mem' {a} ha := by show (-a).den.Coprime p; rw [Rat.neg_den]; exact ha

/-- An integer prime to `p` is a unit of `ℤ_(p)`.
Catalogue: ht-def-p-local-spectrum. -/
theorem isUnit_natCast_zLocal {n : ℕ} (hn : n.Coprime p) : IsUnit ((n : ℤ) : zLocal p) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hp.out.one_lt.ne' ((Nat.coprime_zero_left p).1 hn)
  refine isUnit_iff_exists_inv.2 ⟨⟨(n : ℚ)⁻¹, ?_⟩, ?_⟩
  · show ((n : ℚ)⁻¹).den.Coprime p
    rw [Rat.inv_natCast_den, if_neg hn0]
    exact hn
  · apply Subtype.ext
    simp [hn0]

/-- The Moore spectrum `S_(p)` of `ℤ_(p)` (the unit `𝕊 → S_(p)` inducing `π_k 𝕊 → ℤ_(p) ⊗ π_k 𝕊`
on homotopy) is `p`-local.
Catalogue: ht-def-p-local-spectrum. -/
theorem SubringMooreSpectrum.isPLocal_obj (M : SubringMooreSpectrum C (zLocal p)) :
    isPLocal p M.obj := by
  intro k n hn
  have hu := (M.isLocalizedModule k).map_units
    ⟨(n : ℤ), isUnit_natCast_zLocal p hn⟩
  convert (Module.End.isUnit_iff _).1 hu using 1
  funext a
  exact (natCast_zsmul _ _).symm

/-- A spectrum killed by `p` is an object of `Sp_(p)`.
Catalogue: ht-def-p-local-spectrum. -/
theorem PLocalSpectra.exists_of_nsmul_id_eq_zero {X : C} (h : p • 𝟙 X = 0) :
    ∃ Y : PLocalSpectra C p, Y.obj = X :=
  ⟨⟨X, isPLocal_of_nsmul_id_eq_zero p h⟩, rfl⟩

/-- A rational spectrum is an object of `Sp_(p)`.
Catalogue: ht-def-p-local-spectrum. -/
theorem PLocalSpectra.exists_of_isRational {X : C} (h : IsRational X) :
    ∃ Y : PLocalSpectra C p, Y.obj = X :=
  ⟨⟨X, isPLocal_of_isRational p h⟩, rfl⟩

/-- Under the fixed-prime convention, a spectrum killed by an integer `n` prime to `p` (e.g. an
`𝔽_ℓ`-module spectrum, `ℓ ≠ p`) has zero homotopy groups.
Catalogue: ht-not-standing-convention-fixed-prime-and-p-localization-of-all-sp. -/
theorem PLocalConvention.homotopy_eq_zero [PLocalConvention C p] {X : C} {n : ℕ}
    (hn : n.Coprime p) (h : n • 𝟙 X = 0) (k : ℤ) (a : (𝟙_ C)⟦k⟧ ⟶ X) : a = 0 := by
  apply (PLocalConvention.pLocal (p := p) X k n hn).1
  show n • a = n • 0
  rw [smul_zero, ← Category.comp_id a, ← Preadditive.comp_nsmul, h, comp_zero]

/-- A category all of whose objects are killed by `p` (spectra over `𝔽_p`) satisfies the
fixed-prime convention.
Catalogue: ht-not-standing-convention-fixed-prime-and-p-localization-of-all-sp. -/
theorem PLocalConvention.of_nsmul_id_eq_zero (h : ∀ X : C, p • 𝟙 X = 0) :
    PLocalConvention C p :=
  ⟨fun X => isPLocal_of_nsmul_id_eq_zero p (h X)⟩

end PLocal

section LocalSystems

universe u

open SSet

/-- The pointwise tensor product of local systems is computed pointwise:
`(L ⊗ M)_x = L_x ⊗ M_x` on every simplex `x`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem LocalSystem.tensor_app {X : SSet.{u}} [KanComplex X] {C : QCat.{u}}
    (t : C.obj ⊗ C.obj ⟶ C.obj) (L M : LocalSystem X C) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    (LocalSystem.tensor t L M).app n x = t.app n (L.app n x, M.app n x) := by
  rfl

/-- The tensor product of constant local systems is constant: `A_X ⊗ B_X = (A ⊗ B)_X`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem LocalSystem.tensor_const {X : SSet.{u}} [KanComplex X] {C : QCat.{u}}
    (t : C.obj ⊗ C.obj ⟶ C.obj) (A B : C.obj _⦋0⦌) :
    LocalSystem.tensor t (LocalSystem.const (X := X) A) (LocalSystem.const B) =
      LocalSystem.const (t.app _ (A, B)) := by
  have h : lift (SSet.const (X := X) A) (SSet.const B) =
      SSet.const (X := X) ((A, B) : (C.obj ⊗ C.obj) _⦋0⦌) := by
    rfl
  show lift (SSet.const A) (SSet.const B) ≫ t = _
  rw [h]
  exact SSet.const_comp (X := X) ((A, B) : (C.obj ⊗ C.obj) _⦋0⦌) t

/-- Evaluating the pointwise tensor product functor at a vertex `x` gives the tensor product of
the values: `ev_x ∘ ⊗ = ⊗ ∘ (ev_x × ev_x)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemTensor_eval (X : SSet.{u}) (C : QCat.{u}) (t : C.obj ⊗ C.obj ⟶ C.obj)
    (x : X _⦋0⦌) : localSystemTensor X C t ≫ (localSystemEval X C x).hom =
      ((localSystemEval X C x).hom ⊗ₘ (localSystemEval X C x).hom) ≫ t := by
  have key : ∀ h : (ihom X).obj C.obj ⊗ (ihom X).obj C.obj ⟶ (ihom X).obj C.obj,
      lift (const x) h = lift (const x) (𝟙 _) ≫ X ◁ h := fun h => by
    rw [lift_whiskerLeft, Category.id_comp]
  change curry (lift (X ◁ fst ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj)
        (X ◁ snd ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj) ≫ t) ≫
      lift (const x) (𝟙 ((ihom X).obj C.obj)) ≫ (ihom.ev X).app C.obj =
    ((lift (const x) (𝟙 ((ihom X).obj C.obj)) ≫ (ihom.ev X).app C.obj) ⊗ₘ
      (lift (const x) (𝟙 ((ihom X).obj C.obj)) ≫ (ihom.ev X).app C.obj)) ≫ t
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, key, Category.assoc,
    whiskerLeft_curry_ihom_ev_app, ← Category.assoc]
  congr 1

/-- The pullback `f^* : Fun(Y, C) ⟶ Fun(X, C)` preserves the pointwise tensor product on the
nose: `⊗ ∘ (f^* × f^*) = f^* ∘ ⊗`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemTensor_pullback {X Y : SSet.{u}} (f : X ⟶ Y) (C : QCat.{u})
    (t : C.obj ⊗ C.obj ⟶ C.obj) :
    ((localSystemPullback f C).hom ⊗ₘ (localSystemPullback f C).hom) ≫ localSystemTensor X C t =
      localSystemTensor Y C t ≫ (localSystemPullback f C).hom := by
  change ((pre f).app C.obj ⊗ₘ (pre f).app C.obj) ≫
      curry (lift (X ◁ fst ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj)
        (X ◁ snd ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj) ≫ t) =
    curry (lift (Y ◁ fst ((ihom Y).obj C.obj) ((ihom Y).obj C.obj) ≫ (ihom.ev Y).app C.obj)
        (Y ◁ snd ((ihom Y).obj C.obj) ((ihom Y).obj C.obj) ≫ (ihom.ev Y).app C.obj) ≫ t) ≫
      (pre f).app C.obj
  rw [← curry_natural_left, curry_pre_app]
  congr 1

/-- The constant local system functor `δ` preserves the pointwise tensor product on the nose:
`δ A ⊗ δ B = δ (A ⊗ B)`, i.e. `⊗ ∘ (δ × δ) = δ ∘ ⊗`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemTensor_const (X : SSet.{u}) (C : QCat.{u}) (t : C.obj ⊗ C.obj ⟶ C.obj) :
    ((constLocalSystem X C).hom ⊗ₘ (constLocalSystem X C).hom) ≫ localSystemTensor X C t =
      t ≫ (constLocalSystem X C).hom := by
  change (curry (snd X C.obj) ⊗ₘ curry (snd X C.obj)) ≫
      curry (lift (X ◁ fst ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj)
        (X ◁ snd ((ihom X).obj C.obj) ((ihom X).obj C.obj) ≫ (ihom.ev X).app C.obj) ≫ t) =
    t ≫ curry (snd X C.obj)
  rw [← curry_natural_left, ← curry_natural_left]
  congr 1
  rw [whiskerLeft_snd, comp_lift_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    tensorHom_fst, tensorHom_snd, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    whiskerLeft_curry_ihom_ev_app]
  show lift (X ◁ fst C.obj C.obj ≫ snd X C.obj) (X ◁ snd C.obj C.obj ≫ snd X C.obj) ≫ t =
    snd X (C.obj ⊗ C.obj) ≫ t
  rw [whiskerLeft_snd, whiskerLeft_snd, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]

section Monoidal

variable {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u})

/-- The projection `Fun(X, C)^⊗ ⟶ Fun(X, C^⊗)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
def localSystemsMonoidalFst (X : SSet.{u}) : (localSystemsMonoidal p X).left ⟶ (ihom X).obj C :=
  pullback.fst ((ihom X).map p) (curry (snd X finPointedNerve.{u}))

/-- A map into `Fun(X, C)^⊗` is determined by its diagram in `Fun(X, C^⊗)` and its image
in `N(Fin∗)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemsMonoidal_hom_ext {X Z : SSet.{u}} {a b : Z ⟶ (localSystemsMonoidal p X).left}
    (h₀ : a ≫ localSystemsMonoidalFst p X = b ≫ localSystemsMonoidalFst p X)
    (h₁ : a ≫ (localSystemsMonoidal p X).hom = b ≫ (localSystemsMonoidal p X).hom) : a = b :=
  pullback.hom_ext h₀ h₁

/-- `(f^*)^⊗` is `f^*` on the underlying diagrams `X ⟶ C^⊗`: it lies over
`f^* : Fun(Y, C^⊗) ⟶ Fun(X, C^⊗)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemPullbackMonoidal_fst {X Y : SSet.{u}} (f : X ⟶ Y) :
    (localSystemPullbackMonoidal p f).left ≫ localSystemsMonoidalFst p X =
      localSystemsMonoidalFst p Y ≫ (pre f).app C :=
  pullback.lift_fst _ _ _

/-- `(f^*)^⊗` commutes with the projections to `N(Fin∗)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemPullbackMonoidal_hom {X Y : SSet.{u}} (f : X ⟶ Y) :
    (localSystemPullbackMonoidal p f).left ≫ (localSystemsMonoidal p X).hom =
      (localSystemsMonoidal p Y).hom :=
  Over.w _

/-- `(𝟙^*)^⊗ = 𝟙`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemPullbackMonoidal_id (X : SSet.{u}) :
    localSystemPullbackMonoidal p (𝟙 X) = 𝟙 _ := by
  ext : 1
  apply localSystemsMonoidal_hom_ext
  · rw [Over.id_left, Category.id_comp, localSystemPullbackMonoidal_fst, pre_id, NatTrans.id_app,
      Category.comp_id]
  · rw [Over.id_left, Category.id_comp, localSystemPullbackMonoidal_hom]

/-- `((g ≫ f)^*)^⊗ = (f^*)^⊗ ≫ (g^*)^⊗`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemPullbackMonoidal_comp {W X Y : SSet.{u}} (g : W ⟶ X) (f : X ⟶ Y) :
    localSystemPullbackMonoidal p f ≫ localSystemPullbackMonoidal p g =
      localSystemPullbackMonoidal p (g ≫ f) := by
  ext : 1
  apply localSystemsMonoidal_hom_ext
  · rw [Over.comp_left, Category.assoc, localSystemPullbackMonoidal_fst, ← Category.assoc,
      localSystemPullbackMonoidal_fst, localSystemPullbackMonoidal_fst, pre_map, NatTrans.comp_app,
      Category.assoc]
  · rw [Over.comp_left, Category.assoc, localSystemPullbackMonoidal_hom,
      localSystemPullbackMonoidal_hom, localSystemPullbackMonoidal_hom]

/-- `Fun(X, -)` of a constant map is the curried constant map.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem ihom_map_const {X A B : SSet.{u}} (b : B _⦋0⦌) :
    (ihom X).map (const (X := A) b) = curry (const b) := by
  rw [← Category.id_comp ((ihom X).map _), ← curry_uncurry (𝟙 _), ← curry_natural_right,
    comp_const]

/-- A constant map into `N(Fin∗)` followed by the constant diagrams
`N(Fin∗) ⟶ Fun(X, N(Fin∗))`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem const_comp_curry_snd (X : SSet.{u}) {Z : SSet.{u}} (v : finPointedNerve.{u} _⦋0⦌) :
    const (X := Z) v ≫ curry (snd X finPointedNerve.{u}) = curry (const v) := by
  rw [← curry_natural_left, whiskerLeft_snd, comp_const]

/-- `Fun(X, C) = Fun(X, C^⊗_⟨1⟩) ⟶ Fun(X, C)^⊗`, a local system valued in the underlying
∞-category, as a diagram `X ⟶ C^⊗` over the constant diagram at `⟨1⟩`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
def localSystemsMonoidalIncl (X : SSet.{u}) :
    (ihom X).obj (underlyingCategory p) ⟶ (localSystemsMonoidal p X).left :=
  pullback.lift ((ihom X).map (underlyingι p)) (const (finStarVertex.{u} 1)) (by
    rw [← Functor.map_comp, pullback.condition, comp_const, ihom_map_const,
      const_comp_curry_snd])

/-- `Fun(X, C)` lies in `Fun(X, C)^⊗` over `⟨1⟩`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemsMonoidalIncl_hom (X : SSet.{u}) :
    localSystemsMonoidalIncl p X ≫ (localSystemsMonoidal p X).hom = const (finStarVertex.{u} 1) :=
  pullback.lift_snd _ _ _

/-- The diagram in `Fun(X, C^⊗)` of a local system valued in `C = C^⊗_⟨1⟩`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemsMonoidalIncl_fst (X : SSet.{u}) :
    localSystemsMonoidalIncl p X ≫ localSystemsMonoidalFst p X = (ihom X).map (underlyingι p) :=
  pullback.lift_fst _ _ _

/-- On the fibre `Fun(Y, C)` over `⟨1⟩`, `(f^*)^⊗` restricts to the pullback
`f^* : Fun(Y, C) ⟶ Fun(X, C)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemPullbackMonoidal_incl {X Y : SSet.{u}} (f : X ⟶ Y) :
    localSystemsMonoidalIncl p Y ≫ (localSystemPullbackMonoidal p f).left =
      (pre f).app (underlyingCategory p) ≫ localSystemsMonoidalIncl p X := by
  apply localSystemsMonoidal_hom_ext
  · rw [Category.assoc, localSystemPullbackMonoidal_fst,
      reassoc_of% (localSystemsMonoidalIncl_fst p Y), Category.assoc, localSystemsMonoidalIncl_fst,
      pre_comm_ihom_map]
  · rw [Category.assoc, localSystemPullbackMonoidal_hom, localSystemsMonoidalIncl_hom,
      Category.assoc, localSystemsMonoidalIncl_hom, comp_const]

/-- The fibre of `Fun(X, C)^⊗` over `⟨1⟩` is `Fun(X, C)`: every map into `Fun(X, C)^⊗` lying over
`⟨1⟩` factors through `Fun(X, C) = Fun(X, C^⊗_⟨1⟩)`.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
theorem localSystemsMonoidal_exists_incl {X Z : SSet.{u}}
    (d : Z ⟶ (localSystemsMonoidal p X).left)
    (hd : d ≫ (localSystemsMonoidal p X).hom = const (finStarVertex.{u} 1)) :
    ∃ L : Z ⟶ (ihom X).obj (underlyingCategory p), L ≫ localSystemsMonoidalIncl p X = d := by
  have ha : uncurry (d ≫ localSystemsMonoidalFst p X) ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ const (X := Δ[0]) (finStarVertex.{u} 1) := by
    have hc : localSystemsMonoidalFst p X ≫ (ihom X).map p =
        (localSystemsMonoidal p X).hom ≫ curry (snd X finPointedNerve.{u}) :=
      pullback.condition
    rw [← uncurry_natural_right, Category.assoc, hc, reassoc_of% hd, const_comp_curry_snd,
      uncurry_curry, comp_const]
  refine ⟨curry (pullback.lift _ _ ha), ?_⟩
  apply localSystemsMonoidal_hom_ext
  · rw [Category.assoc, localSystemsMonoidalIncl_fst, ← curry_natural_right, pullback.lift_fst,
      curry_uncurry]
  · rw [Category.assoc, localSystemsMonoidalIncl_hom, comp_const, hd]

end Monoidal

end LocalSystems

end ChromaticLocalSystemSanity
