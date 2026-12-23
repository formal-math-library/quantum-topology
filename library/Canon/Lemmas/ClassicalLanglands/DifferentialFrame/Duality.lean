import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ComponentInequality
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.RingTheory.Filtered.DualResolution

/-!
# Duality for holonomic modules over a differential frame

Over a coordinate frame with regular symbol algebra of equidimension `2 n`, a module with
characteristic variety of dimension at most `n` has a resolution of length `n` by finite
projective modules whose dual has homology in place `n` only, and that homology, a module over
the opposite ring, again has characteristic variety of dimension at most `n` for the transposed
frame. Since finite projective modules are reflexive, the dual of the dual is the module again.
-/

noncomputable section

open MvPolynomial FilteredAlgebra

universe u v w

namespace DifferentialFrame

theorem le_natCast_iff_of_add_eq {a n : ℕ} {x : WithBot ℕ∞}
    (h : ((a : ℕ∞) : WithBot ℕ∞) + x = (n + n : ℕ)) : x ≤ n ↔ n ≤ a := by
  induction x with
  | bot =>
    rw [WithBot.add_bot] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe x =>
    induction x with
    | top =>
      rw [← WithBot.coe_add, add_top] at h
      exact absurd (WithBot.coe_eq_coe.1 (h.trans (by norm_cast : ((n + n : ℕ) : WithBot ℕ∞) =
        (((n + n : ℕ) : ℕ∞) : WithBot ℕ∞)))) (ENat.natCast_ne_top _).symm
    | coe x =>
      have hx : a + x = n + n := by exact_mod_cast h
      constructor
      · intro hn
        have : x ≤ n := by exact_mod_cast hn
        omega
      · intro hn
        have : x ≤ n := by omega
        exact_mod_cast this

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
variable [IsNoetherianRing R]

variable (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
  (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))

include hdim

theorem height_le_add_self (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime] :
    P.height ≤ (n + n : ℕ) := by
  have h := hdim P
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := P))
  rw [← ha] at h ⊢
  have hq : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) R ⧸ P) :=
    ringKrullDim_nonneg_of_nontrivial
  have : ((a : ℕ∞) : WithBot ℕ∞) ≤ ((n + n : ℕ) : WithBot ℕ∞) := by
    rw [← h]
    exact le_add_of_nonneg_right hq
  exact_mod_cast this

theorem ringKrullDim_le_iff_le_height (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime] :
    ringKrullDim (MvPolynomial (Fin n) R ⧸ P) ≤ (n : WithBot ℕ∞) ↔ (n : ℕ∞) ≤ P.height := by
  have h := hdim P
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := P))
  rw [← ha] at h ⊢
  rw [le_natCast_iff_of_add_eq h, Nat.cast_le]

omit hdim

open Matrix in
/-- The homology of a filtered complex over the opposite ring has a good filtration for the
transposed frame whose support, with the signs of the variables flipped, lies where the symbols
are not exact. -/
theorem exists_isGood_homology {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Finite μ] {d : ι → ℤ}
    {e : κ → ℤ} {f : μ → ℤ} {A : Matrix ι κ Dᵐᵒᵖ} {B : Matrix κ μ Dᵐᵒᵖ}
    (hA : Φ.symbolRing.op.IsFilteredMatrix d e A) (hB : Φ.symbolRing.op.IsFilteredMatrix e f B)
    (hAB : A * B = 0) :
    ∃ G : Φ.transpose.Filtration (LinearMap.ker B.vecMulLinear ⧸
        (LinearMap.range A.vecMulLinear).comap (LinearMap.ker B.vecMulLinear).subtype),
      G.IsGood ∧ ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
        Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P →
          ¬ IsExactAtPrime (P.comap (signFlip R n).toRingEquiv)
            (Φ.symbolRing.op.symbolMatrix d e A) (Φ.symbolRing.op.symbolMatrix e f B) := by
  obtain ⟨m, z, Z, hZ⟩ := Φ.symbolRing.op.exists_isSymbolBasis e (LinearMap.ker B.vecMulLinear)
  set K := (LinearMap.range A.vecMulLinear).comap Z.vecMulLinear with hK
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => -z i
  let d' : Fin m → ℕ := fun i => (z i + c).toNat
  have hd' : (fun i => (d' i : ℤ)) = fun i => z i + c := funext fun i => by
    have := hc i
    simp only [d']
    omega
  obtain ⟨hgood, hann⟩ := Φ.transpose.quotientFiltration_isGood_and_annihilator_le d' K
  rw [hd', symbolSpan_add_const] at hann
  have hsurj : Function.Surjective (K.mapQ
      ((LinearMap.range A.vecMulLinear).comap (LinearMap.ker B.vecMulLinear).subtype)
      (Z.vecMulLinear.codRestrict (LinearMap.ker B.vecMulLinear) hZ.vecMul_mem_submodule)
      fun x hx => hx) := fun x => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w, hw⟩ := hZ.range_vecMulLinear.ge hy
    exact ⟨Submodule.Quotient.mk w, congrArg Submodule.Quotient.mk (Subtype.ext hw)⟩
  refine ⟨_, hgood.map _ hsurj, fun P hP hle => ?_⟩
  exact SymbolRing.not_isExactAtPrime_of_annihilator_le (hq := Ideal.IsPrime.comap _) hA hB hAB hZ
    (Φ.annihilator_op_le_comap_signFlip
      (hann.trans ((Filtration.annihilator_le_map _ _ hsurj).trans hle)))

/-- The coboundaries in the last place of the dual of the cut resolution. -/
def dualBoundaries (t : SymbolRing.Stage D) : ∀ m : ℕ,
    Submodule Dᵐᵒᵖ (Φ.symbolRing.CutModule t m m →ₗ[D] D)
  | 0 => ⊥
  | k + 1 => LinearMap.range (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t (k + 1) k))

/-- Functionals on the last module of the cut resolution as cycles of the dual complex. -/
theorem exists_cutDualEquiv (t : SymbolRing.Stage D) (m : ℕ) :
    ∃ e : (Φ.symbolRing.CutModule t m m →ₗ[D] D) ≃ₗ[Dᵐᵒᵖ]
        LinearMap.ker (Φ.symbolRing.dualDifferential t m).vecMulLinear,
      ∀ φ, (e φ : Fin (Φ.symbolRing.stage t m).rank → Dᵐᵒᵖ) =
        ProjectiveDual.dualVectorEquiv D _ (φ.comp (Φ.symbolRing.cutSub t m m).mkQ) := by
  classical
  set F := Φ.symbolRing with hF
  have hrange := (F.isSymbolBasis_differential t m).range_vecMulLinear
  have hmem : ∀ φ : F.CutModule t m m →ₗ[D] D,
      ProjectiveDual.dualVectorEquiv D _ (φ.comp (F.cutSub t m m).mkQ) ∈
        LinearMap.ker (F.dualDifferential t m).vecMulLinear := fun φ => by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, SymbolRing.dualDifferential,
      FilteredAlgebra.dualMatrix, ← ProjectiveDual.dualVectorEquiv_comp, LinearEquiv.map_eq_zero_iff]
    refine LinearMap.ext fun x => ?_
    have hx : (Submodule.Quotient.mk ((F.differential t m).vecMulLinear x) :
        F.CutModule t m m) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, F.cutSub_self t, ← hrange]
      exact ⟨x, rfl⟩
    show φ (Submodule.Quotient.mk ((F.differential t m).vecMulLinear x)) = 0
    rw [hx, map_zero]
  let g : (F.CutModule t m m →ₗ[D] D) →ₗ[Dᵐᵒᵖ]
      LinearMap.ker (F.dualDifferential t m).vecMulLinear :=
    ((ProjectiveDual.dualVectorEquiv D _).toLinearMap.comp
      (LinearMap.lcomp Dᵐᵒᵖ D (F.cutSub t m m).mkQ)).codRestrict _ hmem
  refine ⟨LinearEquiv.ofBijective g
    ⟨(injective_iff_map_eq_zero g).2 fun φ hφ => ?_, fun v => ?_⟩, fun φ => rfl⟩
  · exact Submodule.linearMap_qext _ ((ProjectiveDual.dualVectorEquiv D _).injective
      ((congrArg Subtype.val hφ).trans (map_zero _).symm))
  · obtain ⟨v, hv⟩ := v
    let χ := (ProjectiveDual.dualVectorEquiv D _).symm v
    have hχ : F.cutSub t m m ≤ LinearMap.ker χ := by
      rw [F.cutSub_self t, ← hrange]
      rintro _ ⟨x, rfl⟩
      have h0 : χ.comp (F.differential t m).vecMulLinear = 0 := by
        refine (ProjectiveDual.dualVectorEquiv D _).injective ?_
        rw [ProjectiveDual.dualVectorEquiv_comp, map_zero]
        simp only [χ, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.1 hv
      exact LinearMap.congr_fun h0 x
    exact ⟨(F.cutSub t m m).liftQ χ hχ, Subtype.ext (by
      show ProjectiveDual.dualVectorEquiv D _
        (((F.cutSub t m m).liftQ χ hχ).comp (F.cutSub t m m).mkQ) = v
      rw [Submodule.liftQ_mkQ, LinearEquiv.apply_symm_apply])⟩

/-- A good filtration of the homology of the dual of the cut resolution in the last place is
supported where, with the signs of the variables flipped, the dual symbol complex is not exact. -/
theorem exists_isGood_dualHomology (t : SymbolRing.Stage D)
    (S : Ideal (MvPolynomial (Fin n) R) → Prop)
    (hloc : ∀ q : Ideal (MvPolynomial (Fin n) R), q.IsPrime → ¬ S q →
      IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (Φ.symbolRing.stage t 0).rank) _)
          (Φ.symbolRing.symbolDifferential t 0).transpose ∧
        ∀ i, IsExactAtPrime q (Φ.symbolRing.symbolDifferential t i).transpose
          (Φ.symbolRing.symbolDifferential t (i + 1)).transpose) :
    ∃ G : Φ.transpose.Filtration
        ((Φ.symbolRing.CutModule t n n →ₗ[D] D) ⧸ Φ.dualBoundaries t n),
      G.IsGood ∧ ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
        Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P →
          S (P.comap (signFlip R n).toRingEquiv) := by
  classical
  set F := Φ.symbolRing with hF
  have key : ∀ {m : ℕ} {ι : Type} [Fintype ι] {d : ι → ℤ}
      {A : Matrix ι (Fin (F.stage t m).rank) Dᵐᵒᵖ},
      F.op.IsFilteredMatrix d (F.dualShift t m) A → A * F.dualDifferential t m = 0 →
      (∀ q : Ideal (MvPolynomial (Fin n) R), q.IsPrime → ¬ S q →
        IsExactAtPrime q (F.op.symbolMatrix d (F.dualShift t m) A)
          (F.op.symbolMatrix (F.dualShift t m) (F.dualShift t (m + 1))
            (F.dualDifferential t m))) →
      (∀ φ, ProjectiveDual.dualVectorEquiv D _ (φ.comp (F.cutSub t m m).mkQ) ∈
          LinearMap.range A.vecMulLinear → φ ∈ Φ.dualBoundaries t m) →
      ∃ G : Φ.transpose.Filtration ((F.CutModule t m m →ₗ[D] D) ⧸ Φ.dualBoundaries t m),
        G.IsGood ∧ ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
          Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P →
            S (P.comap (signFlip R n).toRingEquiv) := by
    intro m ι _ d A hA hAB hex hbd
    obtain ⟨ε, hε⟩ := Φ.exists_cutDualEquiv t m
    obtain ⟨G, hG, hsup⟩ :=
      Φ.exists_isGood_homology hA (F.isFilteredMatrix_dualDifferential t m) hAB
    have hsurj : Function.Surjective (Submodule.mapQ
        ((LinearMap.range A.vecMulLinear).comap
          (LinearMap.ker (F.dualDifferential t m).vecMulLinear).subtype)
        (Φ.dualBoundaries t m) ε.symm.toLinearMap fun v hv => hbd _ (by
          rw [← hε, show ε (ε.symm.toLinearMap v) = v from ε.apply_symm_apply v]
          exact hv)) := fun x => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨Submodule.Quotient.mk (ε φ), congrArg Submodule.Quotient.mk (ε.symm_apply_apply φ)⟩
    refine ⟨_, hG.map _ hsurj, fun P hP hle => ?_⟩
    by_contra hS
    exact hsup P hP ((Filtration.annihilator_le_map _ _ hsurj).trans hle)
      (hex _ (Ideal.IsPrime.comap _) hS)
  cases n with
  | zero =>
    refine key (F.op.isFilteredMatrix_zero_fin (fun _ => 0) _) (Matrix.zero_mul _)
      (fun q hq hS => ?_) fun φ hφ => ?_
    · have := (hloc q hq hS).1
      rwa [F.symbolMatrix_dualDifferential,
        show F.op.symbolMatrix (fun _ => 0) (F.dualShift t 0)
          (0 : Matrix (Fin 0) (Fin (F.stage t 0).rank) Dᵐᵒᵖ) = 0 from
            Matrix.ext fun a => a.elim0]
    · obtain ⟨u, hu⟩ := hφ
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_zero] at hu
      have : φ = 0 := Submodule.linearMap_qext _
        ((ProjectiveDual.dualVectorEquiv D _).injective (hu.symm.trans (map_zero _).symm))
      rw [this]
      exact zero_mem _
  | succ j =>
    refine key (F.isFilteredMatrix_dualDifferential t j) (F.dualDifferential_mul t j)
      (fun q hq hS => ?_) fun φ hφ => ?_
    · rw [F.symbolMatrix_dualDifferential, F.symbolMatrix_dualDifferential]
      exact (hloc q hq hS).2 j
    · obtain ⟨u, hu⟩ := hφ
      let χ := (ProjectiveDual.dualVectorEquiv D _).symm u
      refine ⟨(F.cutSub t (j + 1) j).liftQ χ
        (by rw [F.cutSub_of_lt t (Nat.lt_succ_self j)]; exact bot_le),
        Submodule.linearMap_qext _ ((ProjectiveDual.dualVectorEquiv D _).injective ?_)⟩
      rw [← hu]
      have hcomp : (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t (j + 1) j)
          ((F.cutSub t (j + 1) j).liftQ χ
            (by rw [F.cutSub_of_lt t (Nat.lt_succ_self j)]; exact bot_le))).comp
          (F.cutSub t (j + 1) (j + 1)).mkQ = χ.comp (F.differential t j).vecMulLinear :=
        LinearMap.ext fun x => rfl
      rw [hcomp, ProjectiveDual.dualVectorEquiv_comp]
      simp only [χ, LinearEquiv.apply_symm_apply]
      rfl

variable {k : Type u} [Field k] [CharZero k] [Algebra k R]

include hdim

/-- **Duality for holonomic modules over a frame.** The presented module has a resolution of
length `n` by finite projective modules whose dual is exact away from place `n`, and the homology
in place `n` has characteristic variety of dimension at most `n` for the transposed frame. -/
theorem exists_dual_resolution [Algebra.FiniteType k R] (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    {M : Type w} [AddCommGroup M] [Module D M] (hM : Φ.HasCharDimLE M n) :
    ∃ (t : SymbolRing.Stage D) (_ : ((Fin t.rank → D) ⧸ t.sub) ≃ₗ[D] M),
      (∀ i, Module.Projective D (Φ.symbolRing.CutModule t n i)) ∧
      (0 < n → Function.Injective
        (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t n 0))) ∧
      (∀ i, i + 1 ≠ n → Function.Exact
        (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t n i))
        (LinearMap.lcomp Dᵐᵒᵖ D (Φ.symbolRing.cutDifferential t n (i + 1)))) ∧
      Φ.transpose.HasCharDimLE
        ((Φ.symbolRing.CutModule t n n →ₗ[D] D) ⧸ Φ.dualBoundaries t n) n := by
  classical
  obtain ⟨G, hG, hGdim⟩ := hM.exists_isGood
  obtain ⟨t, π, hπ, hker, ⟨e⟩⟩ := hG.exists_stage
  set F := Φ.symbolRing with hF
  have weak := Φ.hasHeightBound_op hΦ hdim
  have hsupp : ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
      Module.annihilator (MvPolynomial (Fin n) R)
        ((Fin t.rank → MvPolynomial (Fin n) R) ⧸ F.symbolSpan t.shift t.sub) ≤ P → n ≤ P.height :=
    fun P hP hle =>
      (ringKrullDim_le_iff_le_height hdim P).1 (hGdim P hP (e.annihilator_eq ▸ hle))
  have hproj := F.projective_cutModule t weak hreg
    (fun P hP => height_le_add_self hdim P)
  obtain ⟨hinj, hex⟩ := F.exact_dual_cutDifferential t weak hreg hsupp
  refine ⟨t, (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hπ),
    hproj, hinj, hex, ?_⟩
  -- the dual homology
  obtain ⟨G', hG', hsupp'⟩ := Φ.exists_isGood_dualHomology t
    (fun q => (n : ℕ∞) ≤ q.height) fun q hq hlt => by
      have hnle : ¬ Module.annihilator (MvPolynomial (Fin n) R)
          ((Fin (F.stage t 0).rank → MvPolynomial (Fin n) R) ⧸
            LinearMap.range (F.symbolDifferential t 0).vecMulLinear) ≤ q := fun hle =>
        hlt (hsupp q hq ((F.annihilator_symbolDifferential_zero t).ge.trans hle))
      obtain ⟨s, hs, hsq⟩ := SetLike.not_le_iff_exists.1 hnle
      exact isExactAtPrime_of_smul_eq_zero (rk := fun k => (F.stage t k).rank)
        (F.range_symbolDifferential_succ t) hsq hs
  refine hasCharDimLE_of_isGood hG' fun P hP hle =>
    (ringKrullDim_le_iff_le_height hdim P).2 ?_
  exact (hsupp' P hP hle).trans (RingEquiv.height_comap _ _).le

end DifferentialFrame
