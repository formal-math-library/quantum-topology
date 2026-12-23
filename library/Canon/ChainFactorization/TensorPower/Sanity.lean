import Canon.Algebra.Module.GradedModule.TensorHom
import Canon.ChainFactorization.TensorPower
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Monoidal
import Canon.Lemmas.ChainFactorization.ClosedSector.Formal
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology

namespace ChainFactorization.TensorPowerSanity

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u

variable {K : Type u} [CommRing K]

/-- The empty power is `K` in degree zero and zero elsewhere. -/
theorem chainTensorPower_zero_X (X : ChainComplex (ModuleCat.{u} K) ℤ) :
    Nonempty ((chainTensorPower X 0).X 0 ≅ ModuleCat.of K K) ∧
      ∀ n : ℤ, n ≠ 0 → IsZero ((chainTensorPower X 0).X n) :=
  ⟨⟨singleObjXSelf (ComplexShape.down ℤ) 0 _⟩,
    fun n hn => isZero_single_obj_X (ComplexShape.down ℤ) 0 _ n hn⟩

/-- The first power is the complex itself. -/
theorem nonempty_chainTensorPower_one_iso (X : ChainComplex (ModuleCat.{u} K) ℤ) :
    Nonempty (chainTensorPower X 1 ≅ X) :=
  ⟨HomologicalComplex.rightUnitor X⟩

/-- Every positive power of a zero complex is zero. -/
theorem isZero_chainTensorPower_succ {X : ChainComplex (ModuleCat.{u} K) ℤ} (hX : IsZero X)
    (n : ℕ) (m : ℤ) : IsZero ((chainTensorPower X (n + 1)).X m) := by
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext (C := ModuleCat.{u} K) _ _ fun p q h => ?_
  exact ((MonoidalCategory.tensorRight _).map_isZero
    ((HomologicalComplex.eval _ _ p).map_isZero hX)).eq_of_src _ _

open MonoidalCategory in
/-- The powers turn sums into tensor products, as the powers over disjoint index sets do. -/
theorem nonempty_chainTensorPower_add_iso (X : ChainComplex (ModuleCat.{u} K) ℤ) (m n : ℕ) :
    Nonempty (chainTensorPower X (m + n) ≅ chainTensorPower X m ⊗ chainTensorPower X n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨(MonoidalCategory.leftUnitor (chainTensorPower X n)).symm⟩
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih.map fun i => whiskerLeftIso X i ≪≫
      (MonoidalCategory.associator X (chainTensorPower X m) (chainTensorPower X n)).symm

/-- The homology complex has the homology of the complex in each degree. -/
theorem homologyComplex_X (X : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) :
    (homologyComplex X).X n = X.homology n ∧ ∀ m, (homologyComplex X).d n m = 0 := by
  refine ⟨rfl, fun m => ?_⟩
  by_cases h : m + 1 = n
  · subst h
    simp [homologyComplex]
    rfl
  · exact (homologyComplex X).shape n m h

/-- Where every element is a boundary the homology complex is zero, though there are cycles. -/
theorem isZero_homologyComplex_of_epi (X : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ)
    (h : Epi (X.d (n + 1) n)) : IsZero ((homologyComplex X).X n) := by
  have hg : X.d n (n - 1) = 0 := by rw [← cancel_epi (X.d (n + 1) n), d_comp_d, comp_zero]
  refine ExactAt.isZero_homology ((X.exactAt_iff' (n + 1) n (n - 1) (by simp) (by simp)).2 ?_)
  exact (ShortComplex.exact_iff_epi _ hg).2 h

/-- The homology of `M` placed in degree one is `M` in degree one, not in degree minus one. -/
theorem homologyComplex_single (M : ModuleCat.{u} K) :
    Nonempty ((homologyComplex ((single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj M)).X 1 ≅ M)
      ∧ IsZero ((homologyComplex
        ((single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj M)).X (-1)) :=
  ⟨⟨singleObjHomologySelfIso (ComplexShape.down ℤ) 1 M⟩,
    (ExactAt.isZero_homology (exactAt_single_obj _ 1 M (-1) (by norm_num)))⟩

/-- A summand of a tensor product is the whole of it if the first factor lives in one degree. -/
theorem isIso_ιTensorObj {V : ChainComplex (ModuleCat.{u} K) ℤ} {a : ℤ}
    (hV : ∀ p, p ≠ a → IsZero (V.X p)) (W : ChainComplex (ModuleCat.{u} K) ℤ) (b m : ℤ)
    (h : a + b = m) : IsIso (ιTensorObj V W a b m h) := by
  refine ⟨mapBifunctorDesc fun p q hpq => if hp : p = a then
      eqToHom (by obtain rfl : q = b := (by have : p + q = m := hpq; omega); rw [hp]; rfl)
    else 0, ?_, ?_⟩
  · simp [ιTensorObj]
  · refine mapBifunctor.hom_ext fun p q hpq => ?_
    by_cases hp : p = a
    · subst hp
      obtain rfl : q = b := by have : p + q = m := hpq; omega
      simp
    · exact ((MonoidalCategory.tensorRight _).map_isZero (hV p hp)).eq_of_src _ _

/-- The powers of `K` placed in degree one are `K` in degree `n` and zero elsewhere: degrees
add, and nothing cancels. -/
theorem chainTensorPower_single (n : ℕ) :
    Nonempty ((chainTensorPower
        ((single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj (ModuleCat.of K K)) n).X n ≅
      ModuleCat.of K K) ∧
      ∀ m : ℤ, m ≠ n → IsZero ((chainTensorPower
        ((single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj (ModuleCat.of K K)) n).X m) := by
  set V := (single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj (ModuleCat.of K K)
  have hV : ∀ p, p ≠ 1 → IsZero (V.X p) := isZero_single_obj_X _ 1 _
  induction n with
  | zero =>
    exact ⟨⟨singleObjXSelf (ComplexShape.down ℤ) 0 _⟩,
      fun m hm => isZero_single_obj_X (ComplexShape.down ℤ) 0 _ m hm⟩
  | succ n ih =>
    obtain ⟨⟨e⟩, h0⟩ := ih
    let i (m b : ℤ) (h : 1 + b = m) :=
      @asIso _ _ _ _ _ (isIso_ιTensorObj hV (chainTensorPower V n) b m h)
    refine ⟨⟨(i (n + 1 : ℕ) n (by push_cast; omega)).symm ≪≫
      MonoidalCategory.tensorIso (singleObjXSelf (ComplexShape.down ℤ) 1 _) e ≪≫
        MonoidalCategory.leftUnitor _⟩, fun m hm => ?_⟩
    exact ((MonoidalCategory.tensorLeft (V.X 1)).map_isZero (h0 (m - 1) (by push_cast at hm; omega))).of_iso
      (i m (m - 1) (by omega)).symm

/-- Künneth over a field: the homology of a tensor power is the power of the homology. -/
theorem nonempty_homology_chainTensorPower_iso {F : Type u} [Field F]
    (X : ChainComplex (ModuleCat.{u} F) ℤ) (C : ℕ) (n : ℤ) :
    Nonempty ((chainTensorPower X C).homology n ≅
      (chainTensorPower (homologyComplex X) C).X n) := by
  obtain ⟨e⟩ := ClosedSector.nonempty_homotopyEquiv_homologyComplex X
  have h : ∀ i j, (chainTensorPower (homologyComplex X) C).d i j = 0 :=
    ClosedSector.chainTensorPower_d_eq_zero (ClosedSector.homologyComplex_d X) C
  exact ⟨((ClosedSector.tensorPowerHomotopyEquiv e C).toHomologyIso n).symm ≪≫
    (isoHomologyπ _ (n + 1) n (by simp) (h _ _)).symm ≪≫
    iCyclesIso _ n (n - 1) (by simp) (h _ _)⟩

/-- Where the differential is injective the homology complex is zero, though the elements modulo
boundaries need not be: so it is for the identity of `K` from degree one to degree zero. -/
theorem isZero_homologyComplex_of_mono :
    (∀ (X : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ), Mono (X.d n (n - 1)) →
        IsZero ((homologyComplex X).X n)) ∧
      IsZero ((homologyComplex (double (𝟙 (ModuleCat.of K K))
        (show (ComplexShape.down ℤ).Rel 1 0 from rfl))).X 1) := by
  have key : ∀ (X : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ), Mono (X.d n (n - 1)) →
      IsZero ((homologyComplex X).X n) := fun X n h => by
    have hf : X.d (n + 1) n = 0 := by rw [← cancel_mono (X.d n (n - 1)), d_comp_d, zero_comp]
    refine ExactAt.isZero_homology ((X.exactAt_iff' (n + 1) n (n - 1) (by simp) (by simp)).2 ?_)
    exact (ShortComplex.exact_iff_mono _ hf).2 h
  refine ⟨key, key _ 1 ?_⟩
  show Mono ((double (𝟙 (ModuleCat.of K K)) _).d 1 (1 - 1))
  rw [sub_self, double_d _ _ (by simp)]
  infer_instance

end

end ChainFactorization.TensorPowerSanity
