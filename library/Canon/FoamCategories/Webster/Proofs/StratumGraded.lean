/-
The juxtapositions into a stratum along the last red strand, with their degrees.
-/
import Canon.FoamCategories.Webster.Proofs.StratumSplit
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.FloerLinks.Webster.InducedOuter
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# The strata as graded juxtapositions

The stratum of rank `q` of a block of `T^λ` with at least two red strands is spanned by the
juxtapositions of the blocks of the red strands before the last and of the last one. These keep
the degrees, and the quotient by the lower strata is a summand of a free right module over each
of these products, the standard bimodule being projective on the right.

## Main statements

* `FloerLinks.Webster.exists_isRightSplit_of_family`: one factor of a projective bimodule.
* `FloerLinks.Webster.exists_stratum_juxtapositions`: the graded juxtapositions of a stratum.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open _root_.KLR.CupCap (form symmetrizer)
open scoped TensorProduct Classical

universe u v

section Family

variable {k : Type v} [CommRing k] {R : Type u} [Ring R] [Algebra k R] {ι : Type*} [Fintype ι]
  {C : ι → Type u} [∀ x, Ring (C x)] [∀ x, Algebra k (C x)] {E : R} {f : ∀ x, C x →ₙₐ[k] R}
  (horth : ∀ x y, x ≠ y → ∀ a b, f x a * f y b = 0) (hone : ∑ x, f x 1 = E)

include horth hone

/-- The sum of the units fixes an image on the left. -/
theorem sum_one_mul_apply (x : ι) (a : C x) : E * f x a = f x a := by
  rw [← hone, Finset.sum_mul, Finset.sum_eq_single x (fun y _ hy => horth y x hy _ _)
    (fun h => absurd (Finset.mem_univ x) h), ← map_mul, one_mul]

/-- The sum of the units fixes an image on the right. -/
theorem apply_mul_sum_one (x : ι) (a : C x) : f x a * E = f x a := by
  rw [← hone, Finset.mul_sum, Finset.sum_eq_single x (fun y _ hy => horth x y hy.symm _ _)
    (fun h => absurd (Finset.mem_univ x) h), ← map_mul, mul_one]

/-- A module of elements fixed by `E` on the right, projective over the corner of `E`, makes
`R (f x 1)` a summand of a free right module over each factor of the corner. -/
theorem exists_isRightSplit_of_family (hE : IsIdempotentElem E)
    (hinj : ∀ x, Function.Injective (f x))
    (hspan : ∀ z, E * z * E ∈ ⨆ x, LinearMap.range (f x : C x →ₗ[k] R))
    {M : Type u} [AddCommGroup M] [Module hE.Cornerᵐᵒᵖ M] [Module.Projective hE.Cornerᵐᵒᵖ M]
    (val : M →+ R) (hval : Function.Injective val)
    (hsmul : ∀ (c : hE.Cornerᵐᵒᵖ) m, val (c • m) = val m * c.unop.1)
    (hfix : ∀ z, z * E = z → ∃ m, val m = z) (x : ι) :
    ∃ c : R →+ M →₀ C x, IsRightSplit (f x : C x →ₙ+* R) val c := by
  have hl := sum_one_mul_apply horth hone
  have hr := apply_mul_sum_one horth hone
  -- a corner element times the unit of the factor lies in the image of the factor
  have hrange : ∀ z : R, ∃ g, f x g = E * z * E * f x 1 := fun z => by
    refine Submodule.iSup_induction _ (motive := fun w => ∃ g, f x g = w * f x 1) (hspan z)
      ?_ ⟨0, by rw [map_zero, zero_mul]⟩ ?_
    · rintro y _ ⟨a, rfl⟩
      rcases eq_or_ne y x with rfl | hy
      · exact ⟨a, by
          show f y a = f y a * f y 1
          rw [← map_mul, mul_one]⟩
      · refine ⟨0, ?_⟩
        show f x 0 = f y a * f x 1
        rw [map_zero, horth y x hy]
    · rintro w w' ⟨g, hg⟩ ⟨g', hg'⟩
      exact ⟨g + g', by rw [map_add, hg, hg', add_mul]⟩
  choose pr hpr using hrange
  have hcoord : ∀ r : hE.Corner, f x (pr r.1) = r.1 * f x 1 := fun r => by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hE).1 r.2
    rw [hpr, h1, h2]
  have hbar : ∀ y : R, ∃ m, val m = y * f x 1 := fun y =>
    hfix _ (by rw [mul_assoc, hr])
  choose bar hbar using hbar
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := hE.Cornerᵐᵒᵖ) (P := M)).1 ‹_›
  let F : (hE.Cornerᵐᵒᵖ) →+ C x := AddMonoidHom.mk' (fun c => pr c.unop.1) fun c c' =>
    hinj x (by rw [map_add, hcoord, hcoord, hcoord]; exact add_mul _ _ _)
  let c : R →+ M →₀ C x := AddMonoidHom.mk' (fun y => Finsupp.mapRange.addMonoidHom F (s (bar y)))
    fun y y' => by
      rw [show bar (y + y') = bar y + bar y' from hval (by
        rw [map_add, hbar, hbar, hbar, add_mul]), map_add, map_add]
  refine ⟨c, fun y a m => ?_, fun y => ?_⟩
  · -- coordinates commute with the factor on the right
    let w : hE.Corner := ⟨f x a, (Subsemigroup.mem_corner_iff hE).2 ⟨hl x a, hr x a⟩⟩
    have hw : bar (y * f x a) = MulOpposite.op w • bar y := hval (by
      rw [hsmul, hbar, hbar, MulOpposite.unop_op]
      show y * f x a * f x 1 = y * f x 1 * f x a
      rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, one_mul, mul_one])
    refine hinj x ?_
    show f x (pr ((s (bar (y * f x a))) m).unop.1) = f x (pr ((s (bar y)) m).unop.1 * a)
    rw [hw, map_smul, Finsupp.smul_apply, map_mul, hcoord, hcoord]
    show ((s (bar y)) m).unop.1 * f x a * f x 1 = ((s (bar y)) m).unop.1 * f x 1 * f x a
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, one_mul, mul_one]
  · show ((Finsupp.mapRange.addMonoidHom F (s (bar y))).sum fun j a => val j * f x a) = y * f x 1
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.sum_mapRange_index fun j => by
      rw [map_zero, mul_zero]]
    have h := congrArg val (LinearMap.congr_fun hs (bar y))
    rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, hbar] at h
    conv_rhs => rw [← mul_one (1 : C x), map_mul, ← mul_assoc, ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    show val j * f x (pr ((s (bar y)) j).unop.1) = val _ * f x 1
    rw [hsmul, hcoord, mul_assoc]
    rfl

end Family

variable {I : Type u}

/-- Degrees add under juxtaposition modulo lower rank. -/
theorem exists_splitHom_eq_stratumMk {D : CartanDatum I} {k : Type v} [Field k]
    (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) {ν ν₁ ν₂ : I →₀ ℕ} {q : ℕ}
    (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) {i j : ℤ}
    {a : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁}
    {b : TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂}
    (ha : a ∈ TensorProductAlgebra.degreePiece P _ ν₁ i)
    (hb : b ∈ TensorProductAlgebra.degreePiece P _ ν₂ j) :
    ∃ z ∈ TensorProductAlgebra.degreePiece P lam ν (i + j),
      splitHom P lam h hq (a ⊗ₜ b) = stratumMk P lam ν q z := by
  subst h hq
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨_, ⟨_, StendhalAlgebra.juxtapose_mem_degreePiece P lam ν₁ ν₂ ha hb, rfl⟩,
    sumHom_ofStendhal P lam ν₁ ν₂ a b⟩

variable {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (_root_.KLR.IsParameterPolynomials C Q)]
  (D : ℕ)

omit hQ in
/-- The idempotents of the strata have degree `0`. -/
theorem rankIdem_mem_grading {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I) (j : ℕ) :
    Ranked.rankIdem (_root_.KLR.TensorProductAlgebra.idem Q lam) (lastBlockCount lam) j ∈
      _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν 0 := by
  rw [Ranked.rankIdem]
  exact sum_mem fun s _ => _root_.KLR.TensorProductAlgebra.idem_mem_grading _ _ Q lam s

variable [NeZero D]

/-- **The juxtapositions of a stratum.** The stratum of rank `q` is spanned by orthogonal
juxtapositions that keep the degrees and have right splittings in the quotient by the lower
strata. -/
theorem exists_stratum_juxtapositions {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (ν : Multiset I)
    (hB : HasLastRedBases Q lam ν) (q : Fin (lastRedStratification Q lam hB).length) :
    ∃ (ι : Type u) (_ : Fintype ι) (ν₁ ν₂ : ι → Multiset I)
      (f : ∀ x, _root_.KLR.TensorProductAlgebra Q (fun a => lam (Fin.castAdd 1 a)) (ν₁ x) ⊗[k]
        _root_.KLR.TensorProductAlgebra Q (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) (ν₂ x)
          →ₙₐ[k] _root_.KLR.TensorProductAlgebra Q lam ν ⧸
            (lastRedStratification Q lam hB).ideal q),
      (∀ x i j, ∀ a ∈ _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
          (fun a => lam (Fin.castAdd 1 a)) (ν₁ x) i,
        ∀ b ∈ _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
          (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) (ν₂ x) j,
        f x (a ⊗ₜ b) ∈ quotientGrading (_root_.KLR.TensorProductAlgebra.grading (form C D)
          (symmetrizer C D) Q lam ν) ((lastRedStratification Q lam hB).ideal q) (i + j)) ∧
      (∀ x y, x ≠ y → ∀ a b, f x a * f y b = 0) ∧
      ∑ x, f x 1 = (lastRedStratification Q lam hB).stratumIdem q ∧
      (∀ z, (lastRedStratification Q lam hB).stratumIdem q * z *
          (lastRedStratification Q lam hB).stratumIdem q ∈ ⨆ x, LinearMap.range
            (f x : _root_.KLR.TensorProductAlgebra Q (fun a => lam (Fin.castAdd 1 a)) (ν₁ x) ⊗[k]
              _root_.KLR.TensorProductAlgebra Q (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b))
                (ν₂ x) →ₗ[k] _)) ∧
      ∀ x, ∃ (u : (lastRedStratification Q lam hB).standardBimodule q → _)
        (c : _ →+ (lastRedStratification Q lam hB).standardBimodule q →₀ _),
        IsRightSplit (f x : _root_.KLR.TensorProductAlgebra Q (fun a => lam (Fin.castAdd 1 a))
            (ν₁ x) ⊗[k] _root_.KLR.TensorProductAlgebra Q
              (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) (ν₂ x) →ₙ+*
            _root_.KLR.TensorProductAlgebra Q lam ν ⧸ (lastRedStratification Q lam hB).ideal q)
          u c := by
  let μ : I →₀ ℕ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  let S := lastRedStratification Q lam hB
  let φ := _root_.KLR.TensorProductAlgebra.otherEquiv hQ.out lam hν
  let ψ := Ideal.quotientEquivAlg (S.ideal q) (layerIdeal (ν := μ) hQ.out.toOther lam q) φ
    (layerIdeal_eq_map hQ.out lam hν hB q)
  have hψE : ψ (S.stratumIdem q) = stratumMk hQ.out.toOther lam μ q (Ranked.rankIdem
      (fun w : Triple μ (l + 2) => TensorProductAlgebra.e hQ.out.toOther lam w)
      (fun w => tailLength w.1) q) :=
    congrArg (stratumMk hQ.out.toOther lam μ q) (otherEquiv_rankIdem hQ.out lam hν q)
  obtain ⟨ι, _, μ₁, μ₂, h, hq, horth, hone, hspan⟩ :=
    exists_splitting_family hQ.out.toOther lam (ν := μ) q
  let e₁ := fun x => _root_.KLR.TensorProductAlgebra.otherEquiv hQ.out
    (fun a => lam (Fin.castAdd 1 a)) (rfl : Finsupp.toMultiset (μ₁ x) = _)
  let e₂ := fun x => _root_.KLR.TensorProductAlgebra.otherEquiv hQ.out
    (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) (rfl : Finsupp.toMultiset (μ₂ x) = _)
  let f := fun x => (ψ.symm.toAlgHom.toNonUnitalAlgHom.comp
    (splitHom hQ.out.toOther lam (h x) (hq x))).comp
      (Algebra.TensorProduct.congr (e₁ x) (e₂ x)).toAlgHom.toNonUnitalAlgHom
  have hf : ∀ x a, f x a = ψ.symm (splitHom hQ.out.toOther lam (h x) (hq x)
      (Algebra.TensorProduct.congr (e₁ x) (e₂ x) a)) := fun _ _ => rfl
  have hforth : ∀ x y, x ≠ y → ∀ a b, f x a * f y b = 0 := fun x y hxy a b => by
    rw [hf, hf, ← map_mul, horth x y hxy, map_zero]
  have hfone : ∑ x, f x 1 = S.stratumIdem q := by
    apply ψ.injective
    rw [hψE, ← hone, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hf, map_one, AlgEquiv.apply_symm_apply]
  have hfinj : ∀ x, Function.Injective (f x) := fun x =>
    ψ.symm.injective.comp ((splitHom_injective _ lam (h x) (hq x)).comp
      (Algebra.TensorProduct.congr (e₁ x) (e₂ x)).injective)
  have hfspan : ∀ z, S.stratumIdem q * z * S.stratumIdem q ∈ ⨆ x, LinearMap.range
      (f x : _root_.KLR.TensorProductAlgebra Q (fun a => lam (Fin.castAdd 1 a))
          (Finsupp.toMultiset (μ₁ x)) ⊗[k] _root_.KLR.TensorProductAlgebra Q
            (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) (Finsupp.toMultiset (μ₂ x)) →ₗ[k]
          _root_.KLR.TensorProductAlgebra Q lam ν ⧸ S.ideal q) := fun z => by
    have hz := hspan (ψ z)
    rw [← hψE, ← map_mul, ← map_mul] at hz
    rw [← ψ.symm_apply_apply (S.stratumIdem q * z * S.stratumIdem q)]
    refine Submodule.iSup_induction _ (motive := fun w => ψ.symm w ∈ _) hz ?_
      (by rw [map_zero]; exact zero_mem _) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rintro x _ ⟨a, rfl⟩
    refine Submodule.mem_iSup_of_mem x ⟨(Algebra.TensorProduct.congr (e₁ x) (e₂ x)).symm a, ?_⟩
    show f x _ = _
    rw [hf, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨ι, inferInstance, fun x => Finsupp.toMultiset (μ₁ x), fun x => Finsupp.toMultiset (μ₂ x),
    f, fun x i j a ha b hb => ?_, hforth, hfone, hfspan, fun x => ?_⟩
  · by_cases hi : (D : ℤ) ∣ i
    swap
    · have ha0 : a = 0 := by
        rw [show _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
          (fun a => lam (Fin.castAdd 1 a)) _ i = ⊥ from grading_eq_bot hi] at ha
        exact (Submodule.mem_bot k).1 ha
      rw [ha0, TensorProduct.zero_tmul, map_zero]
      exact zero_mem _
    by_cases hj : (D : ℤ) ∣ j
    swap
    · have hb0 : b = 0 := by
        rw [show _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
          (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) _ j = ⊥ from grading_eq_bot hj] at hb
        exact (Submodule.mem_bot k).1 hb
      rw [hb0, TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
    obtain ⟨i, rfl⟩ := hi
    obtain ⟨j, rfl⟩ := hj
    rw [show _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      (fun a => lam (Fin.castAdd 1 a)) _ ((D : ℤ) * i) = _ from grading_mul i] at ha
    rw [show _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) _ ((D : ℤ) * j) = _ from grading_mul j] at hb
    obtain ⟨z, hz, he⟩ := exists_splitHom_eq_stratumMk hQ.out.toOther lam (h x) (hq x)
      (_root_.KLR.TensorProductAlgebra.otherEquiv_mem_degreePiece hQ.out rfl ha)
      (_root_.KLR.TensorProductAlgebra.otherEquiv_mem_degreePiece hQ.out rfl hb)
    refine ⟨φ.symm z, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← mul_add, show _root_.KLR.TensorProductAlgebra.grading (form C D)
        (symmetrizer C D) Q lam ν ((D : ℤ) * (i + j)) = _ from grading_mul (i + j)]
      exact _root_.KLR.TensorProductAlgebra.otherEquiv_symm_mem_grading hQ.out hν hz
    · rw [hf, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      refine ψ.injective (Eq.trans ?_ (ψ.apply_symm_apply _).symm)
      refine Eq.trans ?_ he.symm
      exact congrArg (stratumMk hQ.out.toOther lam μ q) (φ.apply_symm_apply z)
  · have : Module.Projective (S.isIdempotentElem_stratumIdem q).Cornerᵐᵒᵖ (S.standardBimodule q) :=
      projective_lastRedStandardBimodule Q lam hB q
    obtain ⟨c, hc⟩ := exists_isRightSplit_of_family (k := k) hforth hfone
      (S.isIdempotentElem_stratumIdem q) hfinj hfspan (S.standardBimodule q).subtype.toAddMonoidHom
      Subtype.val_injective (fun _ _ => rfl) (fun z hz => ⟨⟨z, hz⟩, rfl⟩) x
    exact ⟨_, c, hc⟩

end FloerLinks.Webster

end
