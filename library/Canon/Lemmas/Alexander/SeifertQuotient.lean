/-
The module presented by the matrix T S - Sᵀ, modulo T + 1.
-/
import Canon.Lemmas.Alexander.DoubleCover
import Canon.Lemmas.Alexander.SeifertPresentation
import Canon.Lemmas.Burau.ColouringGroupCard

/-!
# A module presented by the matrix `T S - Sᵀ`, modulo `T + 1`

Let `A` be a module over the ring `ℤ[T;T⁻¹]` of Laurent polynomials with a presentation matrix
`P` with `s` rows.  Then `A / (T + 1) A` is the quotient of `ℤ^s` by the image of the integer
matrix `P(-1)` (`Alexander.nonempty_addEquiv_quotient_T_add_one`).  For the matrix `T S - Sᵀ` of
an integer square matrix `S` this is the cokernel of `S + Sᵀ`: it is finite with
`|det (S + Sᵀ)|` elements when the determinant is not zero, and infinite when the determinant
vanishes (`Alexander.natCard_quotient_T_add_one_of_seifert`).

The matrix `T S - Sᵀ` presents a module `A` that is universal for a pair of maps `Ip`, `Im`
into an abelian group `H`, as soon as a bijective homomorphism from `H` to `ℤ^r` carries `Ip` and
`Im` to `S` and `Sᵀ` (`Alexander.isPresentationMatrix_of_seifert_presentation`); no condition on
the determinant of `S - Sᵀ` is needed for this.

This is the algebra behind the determinant of a link by a Seifert matrix: `A` is the Alexander
module of a homomorphism that sends every meridian to a generator, `H` the first homology of
the complement of a Seifert surface, `ℓ` the linking numbers with a basis of the first homology
of the surface, and `A / (T + 1) A` the first homology of the double branched covering.
-/

open LaurentPolynomial

namespace Alexander

/-- **The presentation matrix `T S - Sᵀ`, from coordinates.**  Let the module `A` over the
Laurent polynomials be universal among the modules receiving the abelian group `H` by a map `f`
with `f (Im x) = T • f (Ip x)`.  If a bijective homomorphism `ℓ` from `H` to `ℤ^r` carries `Ip`
and `Im`, in a basis of their free source, to an integer matrix `S` and to its transpose, then
`A` is presented by the square matrix `T S - Sᵀ`. -/
theorem isPresentationMatrix_of_seifert_presentation {A H HF : Type} [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup H] [AddCommGroup HF] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ HF) (κ : H →+ A) (Ip Im : HF →+ H) (ℓ : H →+ (Fin r → ℤ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ i j, ℓ (Ip (b j)) i = S i j) (hm : ∀ i j, ℓ (Im (b j)) i = S j i)
    (hℓ : Function.Bijective ℓ)
    (hrel : ∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x))
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] (f : H →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : A →ₗ[ℤ[T;T⁻¹]] M, ∀ h, F (κ h) = f h) :
    _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) := by
  choose g hg using fun i : Fin r => hℓ.2 (Pi.single i 1)
  -- the coordinates of an element of `H`, with Laurent polynomial coefficients
  let c : H →+ (Fin r → ℤ[T;T⁻¹]) :=
    ((C : ℤ →+* ℤ[T;T⁻¹]).toAddMonoidHom.compLeft (Fin r)).comp ℓ
  have hc : ∀ h i, c h i = C (ℓ h i) := fun _ _ => rfl
  -- the map from the free module onto `A`
  let p : (Fin r → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] A :=
    Fintype.linearCombination ℤ[T;T⁻¹] fun i => κ (g i)
  have hpκ : ∀ h : H, p (c h) = κ h := by
    intro h
    have hsum : h = ∑ i, ℓ h i • g i := by
      apply hℓ.1
      rw [map_sum]
      funext k
      simp [hg, Pi.single_apply]
    rw [Fintype.linearCombination_apply]
    conv_rhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hc, eq_intCast C, Int.cast_smul_eq_zsmul]
  -- the columns of the matrix
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹],
      P = (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C := ⟨_, rfl⟩
  have hcol : ∀ j, P.col j = (T 1 : ℤ[T;T⁻¹]) • c (Ip (b j)) - c (Im (b j)) := by
    intro j
    funext i
    simp [hP, hc, hp, hm]
  rw [← hP]
  refine ⟨p, ?_, le_antisymm ?_ ?_⟩
  · -- `p` is onto: the quotient by its range receives `H` by the zero map
    obtain ⟨F, -, huniq⟩ := huniv (A ⧸ LinearMap.range p) 0 (fun x => by simp)
    have h1 : (LinearMap.range p).mkQ = F :=
      huniq _ fun h => (Submodule.Quotient.mk_eq_zero _).2 ⟨c h, hpκ h⟩
    have h2 : (0 : A →ₗ[ℤ[T;T⁻¹]] A ⧸ LinearMap.range p) = F := huniq 0 fun h => rfl
    have h3 : LinearMap.range p = ⊤ := by
      rw [← Submodule.ker_mkQ (LinearMap.range p), h1, ← h2, LinearMap.ker_zero]
    exact LinearMap.range_eq_top.1 h3
  · -- the kernel of `p` lies in the range of the matrix: the inverse map from `A`
    have hf : ∀ x, (LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c (Im x) =
        (T 1 : ℤ[T;T⁻¹]) • (LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c (Ip x) := by
      have key : (((LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c).comp
            Im).toIntLinearMap =
          ((DistribSMul.toAddMonoidHom _ (T 1 : ℤ[T;T⁻¹])).comp
            (((LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c).comp
              Ip)).toIntLinearMap := by
        refine b.ext fun j => ?_
        show (LinearMap.range P.mulVecLin).mkQ (c (Im (b j))) =
          (T 1 : ℤ[T;T⁻¹]) • (LinearMap.range P.mulVecLin).mkQ (c (Ip (b j)))
        rw [← map_smul, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          ← hcol j, ← Matrix.mulVec_single_one]
        exact ⟨Pi.single j 1, rfl⟩
      exact fun x => DFunLike.congr_fun key x
    obtain ⟨F, hF, -⟩ := huniv _ _ hf
    have hcomp : F ∘ₗ p = (LinearMap.range P.mulVecLin).mkQ := by
      refine (Pi.basisFun ℤ[T;T⁻¹] (Fin r)).ext fun i => ?_
      have hpi : p (Pi.single i 1) = κ (g i) := by
        simp [p, Fintype.linearCombination_apply_single]
      have hci : c (g i) = Pi.single i 1 := by
        funext k
        rw [hc, hg i, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [Pi.basisFun_apply, LinearMap.comp_apply, hpi, hF]
      show (LinearMap.range P.mulVecLin).mkQ (c (g i)) = _
      rw [hci]
    intro v hv
    have h0 : (LinearMap.range P.mulVecLin).mkQ v = 0 := by
      rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  · -- the columns of the matrix go to zero
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hcol j, map_sub, map_smul, hpκ, hpκ, hrel, sub_self]

variable {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]

/-- **A presented module modulo `T + 1`.**  Let `P` be a presentation matrix, with `s` rows, of
a module `A` over the Laurent polynomials with integer coefficients.  Then `A / (T + 1) A` is
the quotient of `ℤ^s` by the image of the integer matrix `P(-1)`. -/
theorem nonempty_addEquiv_quotient_T_add_one {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A P) :
    Nonempty ((A ⧸ (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A)) ≃+
      (Fin s → ℤ) ⧸ LinearMap.range (P.map (eval₂ (RingHom.id ℤ) (-1))).mulVecLin) := by
  obtain ⟨p, hp, hker⟩ := hP
  let ev : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) (-1)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin r) ℤ, M = P.map ev := ⟨_, rfl⟩
  show Nonempty (_ ≃+ (Fin s → ℤ) ⧸ LinearMap.range (P.map ev).mulVecLin)
  rw [← hM]
  have hevC : ∀ z : ℤ, ev (C z) = z := fun z => eval₂_C _ _ z
  have hevT : ev (T 1 + 1) = 0 := by
    have h1 : ev (T 1) = -1 := by
      show eval₂ (RingHom.id ℤ) (-1) (T 1) = -1
      rw [eval₂_T]
      simp
    rw [map_add, h1, map_one]
    simp
  -- evaluation of vectors, and the map to the quotient by the image of the matrix
  let evv : (Fin s → ℤ[T;T⁻¹]) →+ (Fin s → ℤ) := ev.toAddMonoidHom.compLeft (Fin s)
  have hevv : ∀ (a : ℤ[T;T⁻¹]) (v : Fin s → ℤ[T;T⁻¹]), evv (a • v) = ev a • evv v :=
    fun a v => funext fun i => map_mul ev a (v i)
  have hevP : ∀ v : Fin r → ℤ[T;T⁻¹], evv (P.mulVec v) = M.mulVec fun j => ev (v j) := by
    intro v
    rw [hM]
    exact funext fun i => RingHom.map_mulVec ev P v i
  let Ψ : (Fin s → ℤ[T;T⁻¹]) →+ (Fin s → ℤ) ⧸ LinearMap.range M.mulVecLin :=
    (LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom.comp evv
  have hΨ : ∀ v, Ψ v = (LinearMap.range M.mulVecLin).mkQ (evv v) := fun v => rfl
  have hle : p.toAddMonoidHom.ker ≤ Ψ.ker := by
    intro v hv
    have hv' : v ∈ LinearMap.ker p := hv
    rw [hker] at hv'
    obtain ⟨u, rfl⟩ := hv'
    rw [AddMonoidHom.mem_ker, hΨ, Matrix.mulVecLin_apply, hevP, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨_, rfl⟩
  let Φ : A →+ (Fin s → ℤ) ⧸ LinearMap.range M.mulVecLin :=
    p.toAddMonoidHom.liftOfRightInverse (Function.surjInv hp) (Function.rightInverse_surjInv hp)
      ⟨Ψ, hle⟩
  have hΦ : ∀ v, Φ (p v) = Ψ v := fun v =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hp) ⟨Ψ, hle⟩ v
  have hΦsmul : ∀ (a : ℤ[T;T⁻¹]) (x : A), Φ (a • x) = ev a • Φ x := by
    intro a x
    obtain ⟨v, rfl⟩ := hp x
    rw [← map_smul, hΦ, hΦ, hΨ, hΨ, hevv, map_smul]
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨p fun i => C (z i), ?_⟩
    have h2 : evv (fun i => C (z i)) = z := funext fun i => hevC (z i)
    rw [hΦ, hΨ, h2]
    rfl
  have hkerΦ : (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A).toAddSubgroup =
      Φ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Submodule.ideal_span_singleton_smul]
    constructor
    · intro hx
      obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      rw [hΦsmul, hevT, zero_smul]
    · intro hx
      obtain ⟨v, rfl⟩ := hp x
      rw [hΦ, hΨ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨z, hz⟩ := hx
      have hz' : M.mulVec z = evv v := hz
      -- subtract a vector of the image of `P` to land in the kernel of the evaluation
      have hu : ∀ i, ev ((v - P.mulVec fun j => C (z j)) i) = 0 := by
        intro i
        have h1 : evv (v - P.mulVec fun j => C (z j)) = 0 := by
          rw [map_sub, hevP, ← hz']
          have h2 : (fun j => ev (C (z j))) = z := funext fun j => hevC (z j)
          rw [h2, sub_self]
        exact congrFun h1 i
      have hw : ∀ i, ∃ w : ℤ[T;T⁻¹], (v - P.mulVec fun j => C (z j)) i = (T 1 + 1) * w := by
        intro i
        obtain ⟨w, hw⟩ := T_add_one_dvd_sub_C_eval₂ ((v - P.mulVec fun j => C (z j)) i)
        have h1 : eval₂ (RingHom.id ℤ) (-1) ((v - P.mulVec fun j => C (z j)) i) = 0 := hu i
        rw [h1, map_zero, sub_zero] at hw
        exact ⟨w, hw⟩
      choose w hw using hw
      have hv : v = (T 1 + 1 : ℤ[T;T⁻¹]) • w + P.mulVec fun j => C (z j) := by
        have h2 : (T 1 + 1 : ℤ[T;T⁻¹]) • w = v - P.mulVec fun j => C (z j) :=
          funext fun i => (hw i).symm
        rw [h2, sub_add_cancel]
      have hPz : p (P.mulVec fun j => C (z j)) = 0 := by
        have hmem : (P.mulVec fun j => C (z j)) ∈ LinearMap.ker p := by
          rw [hker]
          exact ⟨_, rfl⟩
        exact hmem
      rw [Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨p w, Submodule.mem_top, ?_⟩
      rw [hv, map_add, hPz, add_zero, map_smul]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hkerΦ).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj)⟩

/-- At `T = -1` the matrix `T S - Sᵀ` becomes `-(S + Sᵀ)`. -/
theorem map_eval₂_neg_one_smul_sub_transpose {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).map (eval₂ (RingHom.id ℤ) (-1)) =
      -(S + S.transpose) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    map_mul, eval₂_T, eval₂_C, Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply,
    RingHom.id_apply]
  simp
  ring

/-- **A module presented by `T S - Sᵀ`, modulo `T + 1`.**  Let the square matrix `T S - Sᵀ`,
for an integer matrix `S`, present the module `A` over the Laurent polynomials.  If the
determinant of `S + Sᵀ` is not zero, then `A / (T + 1) A` is finite and its number of elements
is the absolute value of this determinant; if the determinant is zero, `A / (T + 1) A` is
infinite. -/
theorem natCard_quotient_T_add_one_of_seifert {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] A
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C)) :
    ((S + S.transpose).det ≠ 0 →
      Finite (A ⧸ (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A)) ∧
      Nat.card (A ⧸ (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A)) =
        (S + S.transpose).det.natAbs) ∧
    ((S + S.transpose).det = 0 →
      Infinite (A ⧸ (Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A))) := by
  obtain ⟨e⟩ := nonempty_addEquiv_quotient_T_add_one hP
  rw [map_eval₂_neg_one_smul_sub_transpose] at e
  have hcard := Matrix.natCard_quotient_of_forall_mem_iff_vecMul (-(S + S.transpose)).transpose
    (LinearMap.range (-(S + S.transpose)).mulVecLin).toAddSubgroup (fun v => by
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [Matrix.vecMul_transpose]; rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [Matrix.vecMul_transpose]; rfl⟩)
  rw [Matrix.det_transpose] at hcard
  have hdet : (-(S + S.transpose)).det.natAbs = (S + S.transpose).det.natAbs := by
    rw [Matrix.det_neg, Int.natAbs_mul, Int.natAbs_pow]
    simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (-(S + S.transpose)).det ≠ 0 := by
      rw [← Int.natAbs_ne_zero, hdet]
      exact Int.natAbs_ne_zero.2 h
    obtain ⟨hfin, hc⟩ := hcard.1 h'
    have hfin' : Finite ((Fin r → ℤ) ⧸ LinearMap.range (-(S + S.transpose)).mulVecLin) := hfin
    refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_⟩
    rw [Nat.card_congr e.toEquiv, ← hdet, ← hc]
    rfl
  · have h' : (-(S + S.transpose)).det = 0 := by
      rw [← Int.natAbs_eq_zero, hdet]
      exact Int.natAbs_eq_zero.2 h
    have hinf : Infinite ((Fin r → ℤ) ⧸ LinearMap.range (-(S + S.transpose)).mulVecLin) :=
      hcard.2 h'
    exact Infinite.of_injective _ e.symm.injective

end Alexander
