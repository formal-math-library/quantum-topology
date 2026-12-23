import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Free
import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace Aliases.AlgebraC

open CategoryTheory

universe u

/-- Mathlib's `L →₀ ℕ` and `FreeAbelianGroup L` are the sources' `Z_+{L}` and `Z{L}`: every element
is the finite formal sum `Σ n_l {l}` of its generators, and each is free on the generators.
Catalogue: qt-con-free-abelian-monoid-z-l-and-free-abelian-group-z-l-on-a-set. -/
theorem finsupp_freeAbelianGroup_agreement {L M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : L → M) (g : L → G) :
    (∀ x : L →₀ ℕ, (x.sum fun l n => n • Finsupp.single l 1) = x) ∧
    (∃! φ : (L →₀ ℕ) →+ M, ∀ l, φ (Finsupp.single l 1) = f l) ∧
    (∀ x : FreeAbelianGroup L,
      ((FreeAbelianGroup.toFinsupp x).sum fun l n => n • FreeAbelianGroup.of l) = x) ∧
    (∃! ψ : FreeAbelianGroup L →+ G, ∀ l, ψ (FreeAbelianGroup.of l) = g l) := by
  refine ⟨fun x => ?_, ⟨Finsupp.liftAddHom fun l => (multiplesHom M) (f l), ?_, ?_⟩,
    fun x => ?_, ⟨FreeAbelianGroup.lift g, FreeAbelianGroup.lift_apply_of g, ?_⟩⟩
  · simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single x
  · intro l
    simp
  · intro φ hφ
    refine Finsupp.addHom_ext' fun l => AddMonoidHom.ext_nat ?_
    simp [hφ]
  · conv_rhs => rw [← Finsupp.toFreeAbelianGroup_toFinsupp x]
    simp only [Finsupp.toFreeAbelianGroup, Finsupp.liftAddHom_apply]
    rfl
  · intro ψ hψ
    exact FreeAbelianGroup.lift_ext _ _ fun l => by
      rw [hψ, FreeAbelianGroup.lift_apply_of]

/-- `Z_+{L}` on a one-point set is `ℕ`; sums are commutative and not idempotent there
(`{l} + {l} = 2{l} ≠ {l}`), which the free monoid or the finite subsets would get wrong. -/
theorem finsupp_freeAbelianGroup_agreement_value :
    Nonempty ((Unit →₀ ℕ) ≃+ ℕ) ∧
    (Finsupp.single () 1 + Finsupp.single () 1 : Unit →₀ ℕ) ≠ Finsupp.single () 1 ∧
    (Finsupp.single true 1 + Finsupp.single false 1 : Bool →₀ ℕ) =
      Finsupp.single false 1 + Finsupp.single true 1 := by
  refine ⟨⟨(Finsupp.uniqueLinearEquiv ℕ ℕ ()).toAddEquiv⟩, ?_, add_comm _ _⟩
  intro h
  have := congrArg (fun x : Unit →₀ ℕ => x ()) h
  simp at this

/-- Mathlib's `FreeGroup.norm` is the length `|W|` of a freely reduced word, `toWord` recovers the
word, and the identity `1` is the empty word `e`, the only element of length `0`.
Catalogue: qt-not-word-length-and-the-identity-word. -/
theorem freeGroup_norm_agreement {α : Type*} [DecidableEq α] (W : List (α × Bool))
    (hW : FreeGroup.reduce W = W) :
    FreeGroup.norm (FreeGroup.mk W) = W.length ∧ FreeGroup.toWord (FreeGroup.mk W) = W ∧
      FreeGroup.toWord (1 : FreeGroup α) = [] ∧ FreeGroup.norm (1 : FreeGroup α) = 0 ∧
      (FreeGroup.norm (FreeGroup.mk W) = 0 ↔ FreeGroup.mk W = 1) := by
  refine ⟨?_, ?_, FreeGroup.toWord_one, FreeGroup.norm_one, FreeGroup.norm_eq_zero⟩
  · simp only [FreeGroup.norm, FreeGroup.toWord_mk, hW]
  · rw [FreeGroup.toWord_mk, hW]

/-- `|a b b⁻¹| = 1`: the length is taken after free reduction (the raw word has
length `3`). -/
theorem freeGroup_norm_agreement_value :
    FreeGroup.norm (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1)⁻¹ : FreeGroup ℕ) = 1 := by
  simp [FreeGroup.norm_of]

/-- Mathlib's `FreeMagma X` is Hazewinkel's `M_X`: it is free on `X` (`FreeMagma.lift`),
`FreeMagma.length` is `1` on `X` and additive, and every word of length `> 1` is uniquely a
product `w' w''`.
Catalogue: ht-def-free-magma. -/
theorem freeMagma_agreement {X N : Type*} [Mul N] (f : X → N) :
    (∃! φ : FreeMagma X →ₙ* N, ∀ x, φ (FreeMagma.of x) = f x) ∧
    FreeMagma.lift f ∘ FreeMagma.of = f ∧
    (∀ x : X, (FreeMagma.of x).length = 1) ∧
    (∀ u v : FreeMagma X, (u * v).length = u.length + v.length) ∧
    (∀ w : FreeMagma X, 1 < w.length → ∃! p : FreeMagma X × FreeMagma X, p.1 * p.2 = w) := by
  refine ⟨⟨FreeMagma.lift f, FreeMagma.lift_of f, fun φ hφ => ?_⟩, FreeMagma.lift_comp_of f,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  · exact FreeMagma.hom_ext (funext fun x => by simp [hφ])
  · intro w hw
    cases w with
    | of x => exact absurd hw (by simp [FreeMagma.length])
    | mul a b =>
      refine ⟨(a, b), rfl, fun ⟨p, q⟩ h => ?_⟩
      change FreeMagma.mul p q = FreeMagma.mul a b at h
      injection h with h1 h2
      rw [h1, h2]

/-- `a(ba)` has length `3` and differs from `(ab)a` (no associativity). -/
theorem freeMagma_agreement_value :
    (FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 0) : FreeMagma ℕ).length = 3 ∧
    (FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 0) : FreeMagma ℕ) ≠
      FreeMagma.of 0 * FreeMagma.of 1 * FreeMagma.of 0 := by
  decide

/-- Words of length `n` span the length-`n` part, which is the part supported on those words. -/
lemma freeNonUnitalNonAssocAlgebra_grade_eq_span (R : Type*) {X : Type*} [CommRing R]
    (n : ℕ) :
    (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) =
      Submodule.span R ((fun w : FreeMagma X =>
        (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) ''
          {w | w.length = n}) :=
  MonoidAlgebra.supported_eq_span_single ..

/-- The length grading: the words form a basis, the parts `Al_Xⁿ` supported on words of length
`n` form an internal direct sum with `Al_X⁰ = 0`, and `Al_Xᵐ · Al_Xⁿ ⊆ Al_X^{m+n}`. -/
theorem freeNonUnitalNonAssocAlgebra_grading (R : Type*) {X : Type*} [CommRing R] :
    LinearIndependent R (fun w : FreeMagma X =>
      (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) ∧
    DirectSum.IsInternal (fun n : ℕ =>
      (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X))) ∧
    (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = 0} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) = ⊥ ∧
    ∀ m n (x y : FreeNonUnitalNonAssocAlgebra R X),
      x ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m} →
      y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} →
      x * y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m + n} := by
  have hdisj : ∀ (s t : Set (FreeMagma X)), Disjoint s t →
      Disjoint (MonoidAlgebra.supported R R s : Submodule R (FreeNonUnitalNonAssocAlgebra R X))
        (MonoidAlgebra.supported R R t) := by
    intro s t hst
    rw [Submodule.disjoint_def]
    intro x hs ht
    rw [MonoidAlgebra.mem_supported] at hs ht
    apply MonoidAlgebra.coeff_injective
    have : (x.coeff.support : Set (FreeMagma X)) = ∅ :=
      Set.subset_empty_iff.mp fun a ha => (Set.disjoint_left.mp hst (hs ha) (ht ha)).elim
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (MonoidAlgebra.basis (FreeMagma X) R).linearIndependent using 1
    funext w; exact (MonoidAlgebra.basis_apply R w).symm
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      refine (hdisj {w | w.length = i} {w | w.length ≠ i} ?_).mono_right ?_
      · exact Set.disjoint_left.mpr fun a ha hb => hb ha
      · exact iSup₂_le fun j hj => MonoidAlgebra.supported_mono fun w hw => by
          simp only [Set.mem_ofPred_eq] at hw ⊢; omega
    · rw [eq_top_iff, ← (MonoidAlgebra.basis (FreeMagma X) R).span_eq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      refine Submodule.mem_iSup_of_mem w.length ?_
      rw [freeNonUnitalNonAssocAlgebra_grade_eq_span]
      exact Submodule.subset_span ⟨w, rfl, rfl⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have := hdisj {w : FreeMagma X | w.length = 0} {w | w.length = 0} (by
      rw [Set.disjoint_left]; intro a ha; exact absurd ha (FreeMagma.length_pos a).ne')
    exact (Submodule.disjoint_def.mp this) x hx hx
  · intro m n x y hx hy
    rw [freeNonUnitalNonAssocAlgebra_grade_eq_span] at hx hy ⊢
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨w, hw, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        rw [MonoidAlgebra.single_mul_single]
        refine Submodule.subset_span ⟨w * v, ?_, by simp⟩
        simp only [Set.mem_ofPred_eq] at hw hv ⊢
        rw [← hw, ← hv]; rfl
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul r _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- Mathlib's `FreeNonUnitalNonAssocAlgebra R X` is Hazewinkel's `Al_X`: its elements are
`R`-combinations of words of the free magma, the product of basis words is their magma product,
it is free on `X` (`FreeNonUnitalNonAssocAlgebra.lift`), and the word length makes it the direct
sum over `n ≥ 1` of the free modules `Al_Xⁿ` on the words of length `n`, with
`Al_Xᵐ · Al_Xⁿ ⊆ Al_X^{m+n}`.
Catalogue: ht-def-free-algebra-2. -/
theorem freeNonUnitalNonAssocAlgebra_agreement (R : Type*) {X A : Type*} [CommRing R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (f : X → A) :
    (∃! F : FreeNonUnitalNonAssocAlgebra R X →ₙₐ[R] A,
      ∀ x, F (FreeNonUnitalNonAssocAlgebra.of R x) = f x) ∧
    (∀ x, FreeNonUnitalNonAssocAlgebra.lift R f (FreeNonUnitalNonAssocAlgebra.of R x) = f x) ∧
    (∀ x : X, FreeNonUnitalNonAssocAlgebra.of R x = MonoidAlgebra.single (FreeMagma.of x) 1) ∧
    (∀ (m n : FreeMagma X) (a b : R),
      (MonoidAlgebra.single m a * MonoidAlgebra.single n b : FreeNonUnitalNonAssocAlgebra R X) =
        MonoidAlgebra.single (m * n) (a * b)) ∧
    Submodule.span R (Set.range fun m : FreeMagma X =>
      (MonoidAlgebra.single m 1 : FreeNonUnitalNonAssocAlgebra R X)) = ⊤ ∧
    LinearIndependent R (fun w : FreeMagma X =>
      (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) ∧
    (∀ n, (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) =
      Submodule.span R ((fun w : FreeMagma X =>
        (MonoidAlgebra.single w 1 : FreeNonUnitalNonAssocAlgebra R X)) '' {w | w.length = n})) ∧
    DirectSum.IsInternal (fun n : ℕ =>
      (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X))) ∧
    (MonoidAlgebra.supported R R {w : FreeMagma X | w.length = 0} :
        Submodule R (FreeNonUnitalNonAssocAlgebra R X)) = ⊥ ∧
    ∀ m n (x y : FreeNonUnitalNonAssocAlgebra R X),
      x ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m} →
      y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = n} →
      x * y ∈ MonoidAlgebra.supported R R {w : FreeMagma X | w.length = m + n} := by
  refine ⟨⟨FreeNonUnitalNonAssocAlgebra.lift R f,
    FreeNonUnitalNonAssocAlgebra.lift_of_apply R f, fun F hF => ?_⟩,
    FreeNonUnitalNonAssocAlgebra.lift_of_apply R f, fun _ => rfl,
    fun m n a b => MonoidAlgebra.single_mul_single .., ?_,
    (freeNonUnitalNonAssocAlgebra_grading R).1,
    freeNonUnitalNonAssocAlgebra_grade_eq_span R, (freeNonUnitalNonAssocAlgebra_grading R).2⟩
  · exact FreeNonUnitalNonAssocAlgebra.hom_ext R fun x => by
      rw [hF, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  · rw [← Set.image_univ, ← MonoidAlgebra.supported_eq_span_single]
    ext x
    simp [MonoidAlgebra.mem_supported]

/-- Mathlib's `Group` is Stein's group: a multiplication `m` and an element `e` on `G` come from a
`Group` structure iff `m` is associative, `e` is a two-sided identity and right inverses exist.
Catalogue: nt-def-group. -/
theorem group_agreement {G : Type*} (m : G → G → G) (e : G) :
    (∃ inst : Group G, (∀ a b, @HMul.hMul G G G (@instHMul G inst.toMul) a b = m a b) ∧
      @OfNat.ofNat G 1 (@One.toOfNat1 G inst.toOne) = e) ↔
    (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a, m e a = a ∧ m a e = a) ∧
      ∀ a, ∃ b, m a b = e := by
  constructor
  · rintro ⟨inst, hm, he⟩
    simp only [← hm, ← he]
    exact ⟨mul_assoc, fun a => ⟨one_mul a, mul_one a⟩, fun a => ⟨a⁻¹, mul_inv_cancel a⟩⟩
  · rintro ⟨hassoc, hid, hinv⟩
    let _ : Mul G := ⟨m⟩
    let _ : One G := ⟨e⟩
    let _ : Inv G := ⟨fun a => Classical.choose (hinv a)⟩
    exact ⟨Group.ofRightAxioms hassoc (fun a => (hid a).2)
      (fun a => Classical.choose_spec (hinv a)), fun _ _ => rfl, rfl⟩

/-- `GL₂(ℤ)`, the integer `2 × 2` matrices of determinant `±1`, is a non-abelian group. -/
theorem group_agreement_value :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, IsUnit A ↔ A.det = 1 ∨ A.det = -1) ∧
      ∃ a b : GL (Fin 2) ℤ, a * b ≠ b * a := by
  refine ⟨fun A => by rw [Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff],
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ?_, ?_⟩, ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], ?_, ?_⟩, ?_⟩
  all_goals try simp [Matrix.one_fin_two]
  · intro h
    have := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    simp at this

/-- `H⁰(π; B) = B^π`, the invariants, and `H₀(π; B) = B_π`, the coinvariants (over any
coefficient ring `k`, in particular `k = ℤ`). -/
theorem groupCohomology_agreement_value {k π : Type u} [CommRing k] [Group π] (B : Rep k π) :
    Nonempty (groupCohomology B 0 ≅ ModuleCat.of k B.ρ.invariants) ∧
    Nonempty (groupHomology B 0 ≅ (Rep.coinvariantsFunctor k π).obj B) :=
  ⟨⟨groupCohomology.H0Iso B⟩, ⟨groupHomology.H0Iso B⟩⟩

/-- `x·x = xx` and `xx·xx = (xx)(xx)`, which is neither `((xx)x)x` nor `x(x(xx))`. -/
theorem withOne_freeMagma_mul_agreement_value :
    ((FreeMagma.of () : WithOne (FreeMagma Unit)) * (FreeMagma.of () : WithOne (FreeMagma Unit)))
      = ((FreeMagma.mul (.of ()) (.of ()) : FreeMagma Unit) : WithOne (FreeMagma Unit)) ∧
    ((FreeMagma.mul (.of ()) (.of ()) : FreeMagma Unit) : WithOne (FreeMagma Unit)) *
      ((FreeMagma.mul (.of ()) (.of ()) : FreeMagma Unit) : WithOne (FreeMagma Unit)) =
      ((FreeMagma.mul (.mul (.of ()) (.of ())) (.mul (.of ()) (.of ())) : FreeMagma Unit) :
        WithOne (FreeMagma Unit)) ∧
    (FreeMagma.mul (.mul (.of ()) (.of ())) (.mul (.of ()) (.of ())) : FreeMagma Unit) ≠
      .mul (.mul (.mul (.of ()) (.of ())) (.of ())) (.of ()) ∧
    (FreeMagma.mul (.mul (.of ()) (.of ())) (.mul (.of ()) (.of ())) : FreeMagma Unit) ≠
      .mul (.of ()) (.mul (.of ()) (.mul (.of ()) (.of ()))) :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- Mathlib's `HopfAlgebra.antipode` is the antipode of `U_q(g)` of Berenstein–Zelevinsky: in any
Hopf algebra, for `K` group-like with inverse `K'`, `E` with `Δ E = E ⊗ 1 + K ⊗ E` and `F` with
`Δ F = F ⊗ K' + 1 ⊗ F`, one has `S(K) = K'`, `S(E) = -K' E`, `S(F) = -F K`.
Catalogue: qt-def-antipode-of-a-hopf-algebra. -/
theorem hopfAlgebra_antipode_generators_agreement {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] {K K' E F : H} (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hK : Coalgebra.comul (R := k) K = K ⊗ₜ[k] K) (hK' : Coalgebra.comul (R := k) K' = K' ⊗ₜ[k] K')
    (hεK : Coalgebra.counit (R := k) K = 1) (hεK' : Coalgebra.counit (R := k) K' = 1)
    (hE : Coalgebra.comul (R := k) E = E ⊗ₜ[k] 1 + K ⊗ₜ[k] E)
    (hεE : Coalgebra.counit (R := k) E = 0)
    (hF : Coalgebra.comul (R := k) F = F ⊗ₜ[k] K' + 1 ⊗ₜ[k] F)
    (hεF : Coalgebra.counit (R := k) F = 0) :
    HopfAlgebra.antipode k K = K' ∧ HopfAlgebra.antipode k E = -(K' * E) ∧
      HopfAlgebra.antipode k F = -(F * K) := by
  have hSK : HopfAlgebra.antipode k K * K = 1 := by
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) K
    rwa [hK, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hεK, map_one] at this
  have hSK' : HopfAlgebra.antipode k K' * K' = 1 := by
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) K'
    rwa [hK', LinearMap.rTensor_tmul, LinearMap.mul'_apply, hεK', map_one] at this
  have SK : HopfAlgebra.antipode k K = K' := by
    calc HopfAlgebra.antipode k K = HopfAlgebra.antipode k K * (K * K') := by rw [hKK', mul_one]
      _ = K' := by rw [← mul_assoc, hSK, one_mul]
  have SK' : HopfAlgebra.antipode k K' = K := by
    calc HopfAlgebra.antipode k K' = HopfAlgebra.antipode k K' * (K' * K) := by
          rw [hK'K, mul_one]
      _ = K := by rw [← mul_assoc, hSK', one_mul]
  refine ⟨SK, ?_, ?_⟩
  · have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) E
    rw [hE, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, hεE, map_zero, mul_one, SK] at this
    exact eq_neg_iff_add_eq_zero.2 this
  · have := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) F
    rw [hF, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add,
      LinearMap.mul'_apply, LinearMap.mul'_apply, hεF, map_zero, one_mul, SK'] at this
    exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact this)

/-- Mathlib's `HopfAlgebra.antipode` is Drinfeld's antipode: a linear map `S : A → A` satisfies
`m ∘ (S ⊗ id) ∘ Δ = i ∘ ε = m ∘ (id ⊗ S) ∘ Δ` iff `S` is the antipode.
Catalogue: qt-def-antipode. -/
theorem hopfAlgebra_antipode_agreement {R A : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (S : A →ₗ[R] A) :
    (LinearMap.mul' R A ∘ₗ S.rTensor A ∘ₗ Coalgebra.comul =
        Algebra.linearMap R A ∘ₗ Coalgebra.counit ∧
      LinearMap.mul' R A ∘ₗ S.lTensor A ∘ₗ Coalgebra.comul =
        Algebra.linearMap R A ∘ₗ Coalgebra.counit) ↔
    S = HopfAlgebra.antipode R := by
  constructor
  · rintro ⟨h, -⟩
    have h1 : WithConv.toConv S * WithConv.toConv LinearMap.id = 1 :=
      congrArg WithConv.toConv h
    have h2 := LinearMap.id_mul_antipode (R := R) (C := A)
    have : WithConv.toConv S = WithConv.toConv (HopfAlgebra.antipode R (A := A)) := by
      calc WithConv.toConv S
          = WithConv.toConv S * (WithConv.toConv LinearMap.id *
              WithConv.toConv (HopfAlgebra.antipode R)) := by rw [h2, mul_one]
        _ = WithConv.toConv (HopfAlgebra.antipode R) := by rw [← mul_assoc, h1, one_mul]
    exact congrArg WithConv.ofConv this
  · rintro rfl
    exact ⟨HopfAlgebra.mul_antipode_rTensor_comul, HopfAlgebra.mul_antipode_lTensor_comul⟩

/-- On the group algebra `k[G]` (functions on `G` dualised) the antipode is `g ↦ g⁻¹`. -/
theorem hopfAlgebra_antipode_agreement_value {R G : Type*} [CommRing R] [Group G] (g : G) :
    HopfAlgebra.antipode R (MonoidAlgebra.single g (1 : R)) = MonoidAlgebra.single g⁻¹ 1 := by
  rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]

/-- The left regular action is free with trivial isotropy groups, while a nontrivial
group acting on the point `G/G` is not free. -/
theorem isCancelSMul_agreement_value (G : Type*) [Group G] [Nontrivial G] :
    IsCancelSMul G G ∧ (∀ g : G, MulAction.stabilizer G g = ⊥) ∧
      ¬ IsCancelSMul G (G ⧸ (⊤ : Subgroup G)) := by
  refine ⟨inferInstance, fun g => ?_, fun h => ?_⟩
  · ext h
    simp
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (h.right_cancel' g 1 (QuotientGroup.mk 1)
      (@Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _))

end Aliases.AlgebraC
