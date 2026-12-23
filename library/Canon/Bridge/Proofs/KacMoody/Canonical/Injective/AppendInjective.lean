import Canon.Bridge.Proofs.KacMoody.Canonical.Injective.AppendLift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# KLR diagrams right of the last red strand in low degrees

The kernel of the map onto `T^lam` is the ideal of the red dots and of the sequences that begin
with a black colour. It meets the juxtapositions of what lies left of the last red strand with
what lies right of it, that strand included, in the tensors with a factor in such an ideal. With
one red strand the ideal meets the KLR diagrams only in degrees growing with the label. So in low
degrees KLR diagrams to the right of the last red strand act injectively.

## Main definitions

* `Canon.Stendhal.frontIdeal`: the ideal of the red dots and the sequences with a black front.

## Main statements

* `Canon.TensorProductAlgebra.exists_appendBlack_appendRed_injective`: injectivity in low degree.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon

universe u v

open scoped TensorProduct
open scoped Classical

namespace KLR

variable {J : Type u} {E : CartanDatum J} {k : Type v} [Field k] (Q : KLRParameters E k)
  {β γ : J →₀ ℕ}

/-- The part of one degree of an element. -/
def degreeCoeff (n : ℤ) : KLRAlgebra Q β →ₗ[k] KLRAlgebra Q β where
  toFun y := (degreeMap Q β y).coeff n
  map_add' y z := by simp
  map_smul' c y := by simp

lemma degreeCoeff_of_mem {n i : ℤ} {y : KLRAlgebra Q β} (hy : y ∈ degreePiece Q β i) :
    degreeCoeff Q n y = if i = n then y else 0 := by
  show (degreeMap Q β y).coeff n = _
  rw [(mem_degreePiece Q β).1 hy, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- If the pieces from `b` on span, those below are zero. -/
lemma degreePiece_eq_bot_of_span {b : ℤ}
    (h : ∀ y : KLRAlgebra Q β, y ∈ ⨆ (i : ℤ) (_ : b ≤ i), degreePiece Q β i) {j : ℤ}
    (hj : j < b) : degreePiece Q β j = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  have h0 : ⨆ (i : ℤ) (_ : b ≤ i), degreePiece Q β i ≤ LinearMap.ker (degreeCoeff Q j) :=
    iSup₂_le fun i hi y hy => LinearMap.mem_ker.2 <| by
      rw [degreeCoeff_of_mem Q hy, if_neg (by omega)]
  have h1 := LinearMap.mem_ker.1 (h0 (h y))
  rwa [degreeCoeff_of_mem Q hy, if_pos rfl] at h1

lemma reflection_concatUnit :
    (reflection Q (β + γ) (concatUnit Q β γ)).unop = concatUnit Q β γ := by
  simp [concatUnit]

/-- One strand of one colour: everything is a scalar up to multiples of its dot. -/
lemma exists_eq_smul_one_add_mul_x {p : J} (y : KLRAlgebra Q (Finsupp.single p 1)) :
    ∃ (c : k) (z : KLRAlgebra Q (Finsupp.single p 1)),
      y = c • (1 : KLRAlgebra Q (Finsupp.single p 1)) + z * x Q _ 0 := by
  have hs : size (Finsupp.single p 1) = 1 := by simp [size]
  induction y using KLR.induction with
  | algebraMap c => exact ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | e s =>
    have : Subsingleton (Seq (Finsupp.single p 1)) := ⟨fun a b => Seq.ext (by
      have h : ∀ a : Seq (Finsupp.single p 1), a.1 = [p] := fun a => by
        refine Multiset.coe_eq_singleton.1 ?_
        rw [a.2]
        simp
      rw [h a, h b])⟩
    refine ⟨1, 0, ?_⟩
    rw [← sum_e Q, Fintype.sum_subsingleton _ s]
    simp
  | x a =>
    rcases a with _ | a
    · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp [x_out Q (show size (Finsupp.single p 1) ≤ a + 1 by omega)]⟩
  | tau a =>
    exact ⟨0, 0, by simp [tau_out Q (show size (Finsupp.single p 1) ≤ a + 1 by omega)]⟩
  | add y y' hy hy' =>
    obtain ⟨⟨c, z, rfl⟩, ⟨c', z', rfl⟩⟩ := And.intro hy hy'
    exact ⟨c + c', z + z', by simp [add_smul, add_mul]; abel⟩
  | mul y y' hy hy' =>
    obtain ⟨⟨c, z, rfl⟩, ⟨c', z', rfl⟩⟩ := And.intro hy hy'
    refine ⟨c' * c, c • z' + z * (x Q _ 0 * z') + c' • z, ?_⟩
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      mul_smul, mul_assoc]
    abel

/-- A linear form on the diagrams of one strand that is `1` on `1` and kills multiples of the
dot. -/
lemma exists_linearMap_one_strand (p : J) :
    ∃ φ : KLRAlgebra Q (Finsupp.single p 1) →ₗ[k] k,
      φ 1 = 1 ∧ ∀ y, φ (x Q _ 0 * y) = 0 := by
  have hs : size (Finsupp.single p 1) = 1 := by simp [size]
  let s : Seq (Finsupp.single p 1) := ⟨[p], by simp⟩
  refine ⟨{
    toFun := fun y => MvPolynomial.constantCoeff
      (polynomialRepresentation Q _ y (Pi.single s 1) s)
    map_add' := fun y z => by simp
    map_smul' := fun c y => by simp }, ?_, fun y => ?_⟩
  · simp
  · have h : ∀ v : PolySpace k (Finsupp.single p 1),
        polynomialRepresentation Q _ (x Q _ 0) v s = MvPolynomial.X 0 * v s := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
      · rw [polynomialRepresentation_x Q (by omega), Pi.single_eq_same]
      · intro t _ ht
        rw [polynomialRepresentation_x Q (by omega), Pi.single_eq_of_ne ht.symm]
      · simp
    simp [h]

end KLR

namespace Stendhal

open KLR (KLRAlgebra)

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The sum of the dots on the strands of one colour. -/
def colourDot (β : I ⊕ ℕ →₀ ℕ) (p : I ⊕ ℕ) : KLRAlgebra (extParams P lam) β :=
  ∑ s : KLR.Seq β, KLR.x (extParams P lam) β (s.1.idxOf p) * KLR.e (extParams P lam) s

/-- The idempotents of the sequences with a black colour in front, and the dots of the red
colours. -/
def frontGen (β : I ⊕ ℕ →₀ ℕ) : Set (KLRAlgebra (extParams P lam) β) :=
  {g | (∃ (f : KLR.Seq β) (i : I), f.1.head? = some (Sum.inl i) ∧
      g = KLR.e (extParams P lam) f) ∨
    ∃ m : ℕ, Sum.inr m ∈ β.support ∧ g = colourDot P lam β (Sum.inr m)}

/-- The ideal of the red dots and the sequences with a black front. -/
def frontIdeal (β : I ⊕ ℕ →₀ ℕ) : Ideal (KLRAlgebra (extParams P lam) β) :=
  Ideal.span {y | ∃ g ∈ frontGen P lam β, ∃ b, y = g * b}

instance (β : I ⊕ ℕ →₀ ℕ) : (frontIdeal P lam β).IsTwoSided := ⟨fun {a} b ha => by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, c, rfl⟩ := hy
    exact Ideal.subset_span ⟨g, hg, c * b, mul_assoc _ _ _⟩
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hy⟩

variable {P lam}

lemma mk_frontGen_eq_zero {β : I ⊕ ℕ →₀ ℕ} {g : KLRAlgebra (extParams P lam) β}
    (hg : g ∈ frontGen P lam β) :
    Ideal.Quotient.mkₐ k (frontIdeal P lam β) g = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨g, hg, 1, (mul_one g).symm⟩)

lemma weightCast_colourDot {β γ : I ⊕ ℕ →₀ ℕ} (h : β = γ) (p : I ⊕ ℕ) :
    KLR.weightCast (extParams P lam) h (colourDot P lam β p) = colourDot P lam γ p := by
  subst h; rfl

variable {ν μ : I →₀ ℕ}

lemma redDot_eq_colourDot (m : ℕ) :
    redDot P lam ν m = colourDot P lam (redContent ν ℓ) (Sum.inr m) := rfl

lemma inr_mem_support_redContent {m : ℕ} :
    (Sum.inr m : I ⊕ ℕ) ∈ (redContent ν ℓ).support ↔ m < ℓ := by
  rw [← Finsupp.mem_toMultiset, toMultiset_redContent, Multiset.mem_add]
  simp

/-- The kernel of the map onto `T^lam` lies in the front ideal, also after a change of the
presentation of the content. -/
lemma weightCast_mem_frontIdeal {β : I ⊕ ℕ →₀ ℕ} (h : redContent ν ℓ = β)
    {y : RedAlgebra P lam ν}
    (hy : y ∈ blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k) :
    KLR.weightCast (extParams P lam) h y ∈ frontIdeal P lam β := by
  subst h
  rw [KLR.weightCast_rfl]
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  refine add_mem ?_ ?_
  · clear hy
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, c, f, i, l, hf, rfl⟩ := hx
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ a
        (Ideal.subset_span ⟨_, .inl ⟨f, i, by rw [hf]; rfl, rfl⟩, c, rfl⟩)
    | zero => exact zero_mem _
    | add x x' _ _ hx hx' => exact add_mem hx hx'
    | smul c x _ hx =>
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hx
  · refine Ideal.span_le.2 ?_ hz
    rintro _ ⟨m, rfl⟩
    exact Ideal.subset_span ⟨redDot P lam ν (m : ℕ),
      .inr ⟨m, inr_mem_support_redContent.2 m.2, redDot_eq_colourDot _⟩, 1, (mul_one _).symm⟩

/-- The front ideal of a sum of contents meets the juxtapositions in the tensors with a factor
in a front ideal. -/
theorem map_eq_zero_of_juxtapose_mem_frontIdeal {β₁ β₂ : I ⊕ ℕ →₀ ℕ}
    (hcomm : ∀ m : ℕ, Sum.inr m ∈ (β₁ + β₂).support →
      ∀ y, Commute (colourDot P lam (β₁ + β₂) (Sum.inr m)) y)
    {z : KLRAlgebra (extParams P lam) β₁ ⊗[k] KLRAlgebra (extParams P lam) β₂}
    (hz : KLR.juxtapose (extParams P lam) β₁ β₂ z ∈ frontIdeal P lam (β₁ + β₂)) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (frontIdeal P lam β₁))
      (Ideal.Quotient.mkₐ k (frontIdeal P lam β₂)) z = 0 := by
  set π := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (frontIdeal P lam β₁))
    (Ideal.Quotient.mkₐ k (frontIdeal P lam β₂))
  refine KLR.map_eq_zero_of_juxtapose_mem_span (extParams P lam) π
    (G := {y | (∃ (f : KLR.Seq (β₁ + β₂)) (i : I) (a : KLRAlgebra (extParams P lam) (β₁ + β₂)),
        f.1.head? = some (Sum.inl i) ∧ y = a * KLR.e (extParams P lam) f) ∨
      ∃ m : ℕ, Sum.inr m ∈ (β₁ + β₂).support ∧
        y = colourDot P lam (β₁ + β₂) (Sum.inr m) * 1}) ?_ ?_
  · rintro _ (⟨f, i, a, hf, rfl⟩ | ⟨m, hm, rfl⟩) s
    · refine KLR.shuffleCoeff_e_vanishes (extParams P lam) π hf ?_ ?_ a s
      · intro u hu y
        rw [Algebra.TensorProduct.map_tmul, mk_frontGen_eq_zero (.inl ⟨u, i, hu, rfl⟩),
          TensorProduct.zero_tmul]
      · intro u hu y
        rw [Algebra.TensorProduct.map_tmul, mk_frontGen_eq_zero (.inl ⟨u, i, hu, rfl⟩),
          TensorProduct.tmul_zero]
    · by_cases h1 : (Sum.inr m : I ⊕ ℕ) ∈ β₁.support
      · refine KLR.shuffleCoeff_mul_vanishes (extParams P lam) π
          (KLR.concatUnit_mul_sum_dot_left (extParams P lam) _ h1) ?_ 1 s
        rw [Algebra.TensorProduct.map_tmul]
        exact (congrArg (· ⊗ₜ _) (mk_frontGen_eq_zero (.inr ⟨m, h1, rfl⟩))).trans
          (TensorProduct.zero_tmul _ _)
      · have h2 : (Sum.inr m : I ⊕ ℕ) ∈ β₂.support := by
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hm h1 ⊢
          omega
        refine KLR.shuffleCoeff_mul_vanishes (extParams P lam) π
          (KLR.concatUnit_mul_sum_dot_right (extParams P lam) _ h1) ?_ 1 s
        rw [Algebra.TensorProduct.map_tmul]
        exact (congrArg (_ ⊗ₜ ·) (mk_frontGen_eq_zero (.inr ⟨m, h2, rfl⟩))).trans
          (TensorProduct.tmul_zero _ _)
  · generalize KLR.juxtapose (extParams P lam) β₁ β₂ z = w at hz ⊢
    suffices ∀ c : KLRAlgebra (extParams P lam) (β₁ + β₂), c * w ∈ Submodule.span k _ by
      have h1 := this 1
      rw [one_mul] at h1
      exact h1
    induction hz using Submodule.span_induction with
    | mem y hy =>
      intro c
      obtain ⟨g, hg, b, rfl⟩ := hy
      rcases hg with ⟨f, i, hf, rfl⟩ | ⟨m, hm, rfl⟩
      · exact Submodule.subset_span ⟨c * KLR.e (extParams P lam) f,
          .inl ⟨f, i, c, hf, rfl⟩, b, (mul_assoc _ _ _).symm⟩
      · refine Submodule.subset_span ⟨colourDot P lam (β₁ + β₂) (Sum.inr m) * 1,
          .inr ⟨m, hm, rfl⟩, c * b, ?_⟩
        rw [mul_one, ← mul_assoc, ← (hcomm m hm c).eq, mul_assoc]
    | zero => intro c; rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => intro c; rw [mul_add]; exact add_mem (hy c) (hy' c)
    | smul r y _ hy => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hy _

lemma mul_mul_mem_kernel {ν : I →₀ ℕ} {y : RedAlgebra P lam ν}
    (hy : y ∈ blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k)
    (a b : RedAlgebra P lam ν) :
    a * y * b ∈ blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k := by
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  rw [mul_add, add_mul]
  exact Submodule.mem_sup.2 ⟨_, mul_mul_mem_blackFirst hu a b, _,
    Ideal.mul_mem_right b (redIdeal P lam ν) (Ideal.mul_mem_left _ a hz), rfl⟩

/-- The idempotents of colour sequences commute with that of triples. -/
lemma commute_e_redUnit (q : KLR.Seq (redContent ν ℓ)) :
    Commute (KLR.e (extParams P lam) q) (redUnit P lam ν) :=
  (e_mul_redUnit q).trans (redUnit_mul_e q).symm

lemma weightCast_trans {α β γ : I ⊕ ℕ →₀ ℕ} (h : α = β) (h' : β = γ)
    (y : KLRAlgebra (extParams P lam) α) :
    KLR.weightCast (extParams P lam) h' (KLR.weightCast (extParams P lam) h y) =
      KLR.weightCast (extParams P lam) (h.trans h') y := by
  subst h h'; rfl

lemma juxtapose_weightCast_left {α β γ : I ⊕ ℕ →₀ ℕ} (h : α = β)
    (y : KLRAlgebra (extParams P lam) α) (z : KLRAlgebra (extParams P lam) γ) :
    KLR.juxtapose (extParams P lam) β γ (KLR.weightCast (extParams P lam) h y ⊗ₜ z) =
      KLR.weightCast (extParams P lam) (congrArg (· + γ) h)
        (KLR.juxtapose (extParams P lam) α γ (y ⊗ₜ z)) := by
  subst h; rfl

/-- KLR diagrams keep their degree in the extended datum. -/
lemma blackLift_mem_degreePiece {n : ℤ} {r : KLRAlgebra P μ} (hr : r ∈ KLR.degreePiece P μ n) :
    blackLift P lam μ r ∈ KLR.degreePiece (extParams P lam) (μ.mapDomain Sum.inl) n := by
  refine KLR.map_mem_of_generators P (KLR.degreePiece (extParams P lam) (μ.mapDomain Sum.inl))
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz)
    ((blackLift P lam μ : KLRAlgebra P μ →ₐ[k] _).toNonUnitalAlgHom)
    ?_ (fun t => ?_) (fun c t => ?_) (fun c t => ?_) hr
  · show blackLift P lam μ 1 ∈ _
    rw [map_one]
    exact SetLike.GradedOne.one_mem
  · show blackLift P lam μ _ ∈ _
    rw [blackLift_e]
    exact KLR.e_mem_degreePiece _ _
  · show blackLift P lam μ _ ∈ _
    rw [map_mul, blackLift_x, blackLift_e]
    have hd : KLR.dotDegree (redDatum D (redValue lam)) (t.1.map Sum.inl) c =
        KLR.dotDegree D t.1 c := by
      simp only [KLR.dotDegree, List.getElem?_map]
      rcases t.1[c]? with _ | i
      · rfl
      · simp [CartanDatum.dot, redDatum]
    have h := KLR.x_mul_e_mem_degreePiece (extParams P lam) (ν := μ.mapDomain Sum.inl) c
      (KLR.seqEquiv ⟨Sum.inl, Sum.inl_injective⟩ rfl t)
    simp only [KLR.seqEquiv_val, Function.Embedding.coeFn_mk, hd] at h
    exact h
  · show blackLift P lam μ _ ∈ _
    rw [map_mul, blackLift_tau, blackLift_e]
    have hd : KLR.crossingDegree (redDatum D (redValue lam)) (t.1.map Sum.inl) c =
        KLR.crossingDegree D t.1 c := by
      simp only [KLR.crossingDegree, List.getElem?_map]
      rcases t.1[c]? with _ | i <;> rcases t.1[c + 1]? with _ | j <;>
        simp [CartanDatum.dot, redDatum]
    have h := KLR.tau_mul_e_mem_degreePiece (extParams P lam) (ν := μ.mapDomain Sum.inl) c
      (KLR.seqEquiv ⟨Sum.inl, Sum.inl_injective⟩ rfl t)
    simp only [KLR.seqEquiv_val, Function.Embedding.coeFn_mk, hd] at h
    exact h

/-- A bound on the degrees of the old algebra holds in the extended datum. -/
lemma degreePiece_mapDomain_eq_bot {b : ℤ} (hb : ∀ j < b, KLR.degreePiece P μ j = ⊥) {j : ℤ}
    (hj : j < b) : KLR.degreePiece (extParams P lam) (μ.mapDomain Sum.inl) j = ⊥ := by
  refine KLR.degreePiece_eq_bot_of_span _ (fun y => ?_) hj
  obtain ⟨r, rfl⟩ := (blackLift P lam μ).surjective y
  have hr : r ∈ ⨆ i, KLR.degreePiece P μ i := by simp [KLR.iSup_degreePiece]
  refine Submodule.iSup_induction _ (motive := fun r => blackLift P lam μ r ∈ ⨆ (i : ℤ)
    (_ : b ≤ i), KLR.degreePiece (extParams P lam) (μ.mapDomain Sum.inl) i) hr (fun i r hr => ?_)
    (by simp) fun r r' h h' => by rw [map_add]; exact add_mem h h'
  rcases lt_or_ge i b with hi | hi
  · rw [hb i hi, Submodule.mem_bot] at hr
    simp [hr]
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (blackLift_mem_degreePiece hr))

/-- Degrees on one strand are not negative. -/
lemma degreePiece_single_eq_bot (m : ℕ) {j : ℤ} (hj : j < 0) :
    KLR.degreePiece (extParams P lam) (Finsupp.single (Sum.inr m : I ⊕ ℕ) 1) j = ⊥ := by
  set δ := Finsupp.single (Sum.inr m : I ⊕ ℕ) 1
  refine KLR.degreePiece_eq_bot_of_span _ (b := 0) (fun y => ?_) hj
  set V : Submodule k (KLRAlgebra (extParams P lam) δ) :=
    ⨆ (i : ℤ) (_ : 0 ≤ i), KLR.degreePiece (extParams P lam) δ i
  have hV : ∀ {i : ℤ} {z}, 0 ≤ i → z ∈ KLR.degreePiece (extParams P lam) δ i → z ∈ V :=
    fun h hz => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h hz)
  have hsize : KLR.size δ = 1 := by simp [δ, KLR.size]
  induction y using KLR.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (hV le_rfl (SetLike.GradedOne.one_mem (A := KLR.degreePiece _ δ)))
  | e s => exact hV le_rfl (KLR.e_mem_degreePiece _ s)
  | x a =>
    rw [← mul_one (KLR.x _ δ a), ← KLR.sum_e (extParams P lam) (ν := δ), Finset.mul_sum]
    refine sum_mem fun s _ => hV ?_ (KLR.x_mul_e_mem_degreePiece _ a s)
    simp only [KLR.dotDegree]
    rcases s.1[a]? with _ | p
    · exact le_rfl
    · have := (redDatum D (redValue lam)).d_pos p
      simp only [CartanDatum.dot, (redDatum D (redValue lam)).a_self]
      positivity
  | tau a => simp [KLR.tau_out _ (show KLR.size δ ≤ a + 1 by omega)]
  | add y z hy hz => exact add_mem hy hz
  | mul y z hy hz =>
    refine Submodule.iSup_induction _ (motive := fun y => y * z ∈ V) hy (fun i y hy => ?_)
      (by simp) fun y y' h h' => by rw [add_mul]; exact add_mem h h'
    refine Submodule.iSup_induction _ (motive := fun y => y * z ∈ V) hy (fun hi y hy => ?_)
      (by simp) fun y y' h h' => by rw [add_mul]; exact add_mem h h'
    refine Submodule.iSup_induction _ (motive := fun z => y * z ∈ V) hz (fun i' z hz => ?_)
      (by simp) fun y y' h h' => by rw [mul_add]; exact add_mem h h'
    refine Submodule.iSup_induction _ (motive := fun z => y * z ∈ V) hz (fun hi' z hz => ?_)
      (by simp) fun y y' h h' => by rw [mul_add]; exact add_mem h h'
    exact hV (add_nonneg hi hi') (SetLike.GradedMul.mul_mem hy hz)

/-- The shuffles that take a colour from behind the front to the left cross it at least once. -/
lemma le_shuffleDegree {E : CartanDatum (I ⊕ ℕ)} {p : I ⊕ ℕ} {N : ℤ} (hN : 0 ≤ N) :
    ∀ (f : List Bool) (l : List (I ⊕ ℕ)), f.length = l.length → KLR.leftPart f l = [p] →
      (∀ i ∈ KLR.rightPart f l, E.dot i p ≤ -N) →
        0 ≤ KLR.shuffleDegree E f l ∧ (l.head? ≠ some p → N ≤ KLR.shuffleDegree E f l)
  | [], [], _, h, _ => by simp [KLR.leftPart] at h
  | true :: f, i :: l, hl, h, _ => by
    simp only [KLR.leftPart, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, fun hne => absurd rfl hne⟩
    have h0 : ∀ (f : List Bool) (l : List (I ⊕ ℕ)), f.length = l.length → KLR.leftPart f l = [] →
        KLR.shuffleDegree E f l = 0 := fun f => by
      induction f with
      | nil => intro l hl _; simp [KLR.shuffleDegree]
      | cons b f ih =>
        intro l hl h'
        rcases l with _ | ⟨j, l⟩
        · simp at hl
        cases b
        · simp only [KLR.leftPart] at h'
          simp [KLR.shuffleDegree, h', ih l (by simpa using hl) h']
        · simp [KLR.leftPart] at h'
    simp only [KLR.shuffleDegree]
    rw [h0 f l (by simpa using hl) h]
  | false :: f, i :: l, hl, h, hr => by
    simp only [KLR.leftPart] at h
    obtain ⟨h1, -⟩ := le_shuffleDegree hN f l (by simpa using hl) h
      (fun j hj => hr j (by simp [KLR.rightPart, hj]))
    have h2 : E.dot i p ≤ -N := hr i (by simp [KLR.rightPart])
    simp only [KLR.shuffleDegree, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    exact ⟨by linarith, fun _ => by linarith⟩

/-- With one red strand the front ideal meets the KLR diagrams in high degree only. -/
theorem eq_zero_of_juxtapose_one_mem_frontIdeal {m : ℕ} {n b : ℤ} {N : ℕ}
    (hb : ∀ j < b, KLR.degreePiece P μ j = ⊥) (hn : n < 2 * (b + N))
    (hN : ∀ i ∈ μ.support, N ≤ redValue lam m i) {r : KLRAlgebra P μ}
    (hr : r ∈ KLR.degreePiece P μ n)
    (hmem : KLR.juxtapose (extParams P lam) (Finsupp.single (Sum.inr m) 1) _
      (1 ⊗ₜ blackLift P lam μ r) ∈
        frontIdeal P lam (Finsupp.single (Sum.inr m) 1 + μ.mapDomain Sum.inl)) : r = 0 := by
  set Q := extParams P lam
  set δ := Finsupp.single (Sum.inr m : I ⊕ ℕ) 1
  set B := μ.mapDomain (Sum.inl : I → I ⊕ ℕ)
  set C := KLR.concatUnit Q δ B
  have hδ : δ.support = {Sum.inr m} := Finsupp.support_single _ one_ne_zero
  have hB : ∀ q ∈ B.support, ∃ i ∈ μ.support, q = Sum.inl i := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    exact ⟨i, hi, rfl⟩
  have hdisj : Disjoint δ.support B.support := by
    rw [hδ, Finset.disjoint_singleton_left]
    intro h
    obtain ⟨i, -, hi⟩ := hB _ h
    simp at hi
  have hbound : ∀ j < b, KLR.tensorDegreePiece Q δ B j = ⊥ := fun j hj =>
    KLR.tensorDegreePiece_eq_bot Q (b := 0) (fun i hi => degreePiece_single_eq_bot m hi)
      (fun i hi => degreePiece_mapDomain_eq_bot hb hi) (by simpa using hj)
  -- what passes through a black front has high degree
  have hfront : ∀ (f : KLR.Seq (δ + B)), f.1.head? ≠ some (Sum.inr m) →
      ∀ g : KLR.Shuffle δ B f, b + N ≤ b + KLR.shuffleDegree (redDatum D (redValue lam)) g.1 f.1 :=
    fun f hf g => by
      have hleft : KLR.leftPart g.1 f.1 = [Sum.inr m] := by
        refine Multiset.coe_eq_singleton.1 ?_
        rw [g.2.2]
        simp [δ]
      have h2 := (le_shuffleDegree (E := redDatum D (redValue lam)) (Int.natCast_nonneg N) g.1 f.1
        g.length_eq hleft fun q hq => ?_).2 hf
      · linarith
      have hq' : q ∈ B.support := by
        rw [← Finsupp.mem_toMultiset, ← g.rightSeq.2]
        exact hq
      obtain ⟨i, hi, rfl⟩ := hB q hq'
      show ((D.d i : ℕ) : ℤ) * -((redValue lam m i : ℕ) : ℤ) ≤ _
      have h3 : (N : ℤ) ≤ ((D.d i : ℕ) : ℤ) * (redValue lam m i : ℕ) := by
        exact_mod_cast (hN i hi).trans (Nat.le_mul_of_pos_left _ (D.d_pos i))
      linarith
  have hblack : ∀ f : KLR.Seq (δ + B), f.1.head? ≠ some (Sum.inr m) → ∀ c u,
      KLR.degreeCoeff Q n (C * (c * (KLR.e Q f * u)) * C) = 0 := by
    intro f hf c u
    have hc : c ∈ ⨆ i, KLR.degreePiece Q (δ + B) i := by simp [KLR.iSup_degreePiece]
    have hu : u ∈ ⨆ i, KLR.degreePiece Q (δ + B) i := by simp [KLR.iSup_degreePiece]
    refine Submodule.iSup_induction _ (motive := fun c =>
      KLR.degreeCoeff Q n (C * (c * (KLR.e Q f * u)) * C) = 0) hc (fun i c hc => ?_) (by simp)
      fun c c' h h' => by rw [add_mul, mul_add, add_mul, map_add, h, h', add_zero]
    refine Submodule.iSup_induction _ (motive := fun u =>
      KLR.degreeCoeff Q n (C * (c * (KLR.e Q f * u)) * C) = 0) hu (fun j u hu => ?_) (by simp)
      fun u u' h h' => by rw [mul_add, mul_add, mul_add, add_mul, map_add, h, h', add_zero]
    have hC := KLR.concatUnit_mem_degreePiece Q δ B
    have hd : C * (c * (KLR.e Q f * u)) * C ∈ KLR.degreePiece Q (δ + B) (i + j) := by
      have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem hC
        (SetLike.GradedMul.mul_mem hc (SetLike.GradedMul.mul_mem
          (KLR.e_mem_degreePiece Q f) hu))) hC
      simpa using this
    rw [KLR.degreeCoeff_of_mem Q hd]
    split_ifs with hij
    swap
    · rfl
    rcases lt_or_ge i (b + N) with hi | hi
    · have h0 := KLR.concatUnit_mul_mul_e_eq_zero Q f hbound
        (fun g => lt_of_lt_of_le hi (hfront f hf g)) hc
      rw [show C * (c * (KLR.e Q f * u)) = C * c * KLR.e Q f * u by simp only [mul_assoc], h0,
        zero_mul, zero_mul]
    · have hj : j < b + N := by omega
      have h0 := KLR.concatUnit_mul_mul_e_eq_zero Q f hbound
        (fun g => lt_of_lt_of_le hj (hfront f hf g)) (KLR.reflection_mem_degreePiece Q hu)
      have h1 : KLR.e Q f * u * C = 0 := by
        rw [← KLR.reflection_reflection (KLR.e Q f * u * C)]
        simp [C, KLR.reflection_concatUnit, ← mul_assoc, h0]
      simp only [mul_assoc] at h1 ⊢
      rw [h1, mul_zero, mul_zero]
  -- juxtapositions with a multiple of the red dot
  set X := KLR.x Q δ 0 ⊗ₜ[k] (1 : KLRAlgebra Q B) with hXdef
  have hX : ∀ z, X * z = z * X := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [hXdef, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
      refine congrArg (· ⊗ₜ v) ?_
      induction u using KLR.induction with
      | algebraMap c => exact (Algebra.commutes c _).symm
      | e s => exact KLR.x_mul_e Q 0 s
      | x a => exact KLR.x_mul_x Q 0 a
      | tau a => simp [KLR.tau_out Q (show KLR.size δ ≤ a + 1 by simp [δ, KLR.size])]
      | add u u' h h' => rw [mul_add, add_mul, h, h']
      | mul u u' h h' => rw [← mul_assoc, h, mul_assoc, h', mul_assoc]
    | add z z' h h' => rw [mul_add, add_mul, h, h']
  set L : KLRAlgebra Q δ ⊗[k] KLRAlgebra Q B →ₗ[k] KLRAlgebra Q (δ + B) :=
    { toFun := fun z => KLR.juxtapose Q δ B (X * z)
      map_add' := fun z z' => by rw [mul_add, map_add]
      map_smul' := fun c z => by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  set W := LinearMap.range L
  have hW : ∀ z, KLR.degreeCoeff Q n (KLR.juxtapose Q δ B (X * z)) ∈ W := fun z => by
    have hxd : KLR.juxtapose Q δ B X ∈
        KLR.degreePiece Q (δ + B) ((redDatum D (redValue lam)).dot (Sum.inr m) (Sum.inr m)) := by
      have hx : KLR.x Q δ 0 ∈ KLR.degreePiece Q δ
          ((redDatum D (redValue lam)).dot (Sum.inr m) (Sum.inr m)) := by
        rw [← mul_one (KLR.x Q δ 0), ← KLR.sum_e Q (ν := δ), Finset.mul_sum]
        refine sum_mem fun s _ => ?_
        have h := KLR.x_mul_e_mem_degreePiece Q 0 s
        rwa [show s.1 = [Sum.inr m] from Multiset.coe_eq_singleton.1 (by rw [s.2]; simp [δ])] at h
      simpa using KLR.juxtapose_mem_degreePiece Q δ B hx
        (SetLike.GradedOne.one_mem (A := KLR.degreePiece Q B))
    obtain ⟨zj, -, hzj⟩ := KLR.exists_component Q z
      (n - (redDatum D (redValue lam)).dot (Sum.inr m) (Sum.inr m))
    refine ⟨zj, ?_⟩
    show KLR.juxtapose Q δ B (X * zj) = (KLR.degreeMap Q (δ + B) _).coeff n
    have h := hzj C 0 (KLR.concatUnit_mem_degreePiece Q δ B)
    rw [KLR.juxtapose_mul_concatUnit, KLR.juxtapose_mul_concatUnit, add_zero] at h
    rw [map_mul, map_mul (KLR.juxtapose Q δ B), map_mul, (KLR.mem_degreePiece Q _).1 hxd, ← h]
    conv_rhs => rw [show n = (redDatum D (redValue lam)).dot (Sum.inr m) (Sum.inr m) +
      (n - (redDatum D (redValue lam)).dot (Sum.inr m) (Sum.inr m)) by ring]
    rw [AddMonoidAlgebra.coeff_single_mul_add]
  have key : ∀ y ∈ frontIdeal P lam (δ + B), ∀ c, KLR.degreeCoeff Q n (C * (c * y) * C) ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => intro c; simp
    | add y y' _ _ h h' =>
      intro c
      rw [mul_add, mul_add, add_mul, map_add]
      exact add_mem (h c) (h' c)
    | smul a y _ h => intro c; rw [smul_eq_mul, ← mul_assoc c]; exact h _
    | mem y hy =>
      intro c
      obtain ⟨g, hg, u, rfl⟩ := hy
      rcases hg with ⟨f, i, hf, rfl⟩ | ⟨m', hm', rfl⟩
      · rw [hblack f (by simp [hf]) c u]
        exact zero_mem _
      obtain rfl : m' = m := by
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hm'
        by_contra hne
        refine hm' (Nat.add_eq_zero_iff.2 ⟨?_, Finsupp.notMem_support_iff.1 fun h => ?_⟩)
        · simp [δ, Ne.symm hne]
        · obtain ⟨i, -, hi⟩ := hB _ h
          simp at hi
      rw [colourDot, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine sum_mem fun f _ => ?_
      by_cases hf : f.1.head? = some (Sum.inr m')
      swap
      · rw [KLR.x_mul_e, mul_assoc (KLR.e Q f), hblack f hf c]
        exact zero_mem _
      obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hf
      rw [hl, List.idxOf_cons_self]
      let s : KLR.Seq δ := ⟨[Sum.inr m'], by simp [δ]⟩
      let t : KLR.Seq B := ⟨l, by
        have h := f.2
        rw [hl, ← Multiset.cons_coe, map_add, Finsupp.toMultiset_single, one_smul,
          Multiset.singleton_add] at h
        exact (Multiset.cons_inj_right _).1 h⟩
      rw [show f = s.append t from KLR.Seq.ext hl]
      obtain ⟨zc, hzc⟩ := KLR.exists_juxtapose_eq_of_disjoint Q hdisj c
      obtain ⟨zu, hzu⟩ := KLR.exists_juxtapose_eq_of_disjoint Q hdisj u
      have e : C * (c * (KLR.x Q (δ + B) 0 * KLR.e Q (s.append t) * u)) * C =
          KLR.juxtapose Q δ B (X * (zc * (KLR.e Q s ⊗ₜ KLR.e Q t) * zu)) := by
        rw [← mul_assoc X, ← mul_assoc X, hX zc, mul_assoc zc X, map_mul, map_mul, map_mul,
          hzc, hzu, KLR.juxtapose_e, hXdef, KLR.juxtapose_x_one Q (by simp [δ, KLR.size])]
        simp only [C, mul_assoc]
        have h1 : ∀ w, KLR.concatUnit Q δ B * (KLR.e Q (s.append t) * w) =
            KLR.e Q (s.append t) * w := fun w => by
          rw [← mul_assoc, KLR.concatUnit_mul_e_append]
        have h2 : ∀ w, KLR.e Q (s.append t) * (KLR.concatUnit Q δ B * w) =
            KLR.e Q (s.append t) * w := fun w => by
          rw [← mul_assoc, KLR.e_append_mul_concatUnit]
        have h3 : ∀ w, KLR.concatUnit Q δ B * (KLR.x Q (δ + B) 0 * w) =
            KLR.x Q (δ + B) 0 * (KLR.concatUnit Q δ B * w) := fun w => by
          rw [← mul_assoc, ← KLR.x_mul_concatUnit, mul_assoc]
        simp only [h1, h2, h3]
      rw [e]
      exact hW _
  have h1 := key _ hmem 1
  have hlift : KLR.juxtapose Q δ B (1 ⊗ₜ blackLift P lam μ r) ∈
      KLR.degreePiece Q (δ + B) n := by
    simpa using KLR.juxtapose_mem_degreePiece Q δ B
      (SetLike.GradedOne.one_mem (A := KLR.degreePiece Q δ)) (blackLift_mem_degreePiece hr)
  rw [one_mul, KLR.concatUnit_mul_juxtapose, KLR.juxtapose_mul_concatUnit,
    KLR.degreeCoeff_of_mem Q hlift, if_pos rfl] at h1
  obtain ⟨z, hz⟩ := h1
  replace hz : X * z = 1 ⊗ₜ blackLift P lam μ r := KLR.juxtapose_injective Q δ B hz
  obtain ⟨φ, hφ, hφx⟩ := KLR.exists_linearMap_one_strand Q (Sum.inr m : I ⊕ ℕ)
  let ψ : KLRAlgebra Q δ ⊗[k] KLRAlgebra Q B →ₗ[k] KLRAlgebra Q B :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id
  have h0 : ∀ z, ψ (X * z) = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [ψ, hXdef, hφx, δ]
    | add z z' h h' => rw [mul_add, map_add, h, h', add_zero]
  have h2 := h0 z
  rw [hz] at h2
  have h3 : blackLift P lam μ r = 0 := by simpa [ψ, hφ] using h2
  simpa using h3

end Stendhal

namespace TensorProductAlgebra

open KLR (KLRAlgebra)
open Stendhal

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k]

/-- In low degrees, relative to the label of the last red strand, KLR diagrams to the right of
that strand act injectively. -/
theorem exists_appendBlack_appendRed_injective (P : KLRParameters D k) (μ : I →₀ ℕ) (n : ℤ) :
    ∃ N : ℕ, ∀ {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ), (∀ i ∈ μ.support, N ≤ lam (Fin.last ℓ) i) →
      ∀ {ν : I →₀ ℕ} (a : TensorProductAlgebra P (Fin.init lam) ν),
        appendRed P ν lam a ≠ 0 → ∀ r ∈ KLR.degreePiece P μ n,
          appendBlack P lam ν μ (appendRed P ν lam a ⊗ₜ r) = 0 → r = 0 := by
  obtain ⟨b, hb⟩ := KLR.degreePiece_bddBelow P (ν := μ)
  refine ⟨(n - 2 * b + 1).toNat, fun {ℓ} lam hlam {ν} a ha r hr h0 => ?_⟩
  set N := (n - 2 * b + 1).toNat with hNdef
  set Q := extParams P lam
  set δ := Finsupp.single (Sum.inr ℓ : I ⊕ ℕ) 1
  set β := redContent ν ℓ
  set B := μ.mapDomain (Sum.inl : I → I ⊕ ℕ)
  have h1 : β + δ = redContent ν (ℓ + 1) := by
    simp [β, δ, redContent, Finset.sum_range_succ, add_assoc]
  have hdisj : Disjoint β.support δ.support := by
    rw [show δ.support = {Sum.inr ℓ} from Finsupp.support_single _ one_ne_zero,
      Finset.disjoint_singleton_right, inr_mem_support_redContent]
    simp
  set C := KLR.weightCast Q h1 (KLR.concatUnit Q β δ) with hCdef
  set U := redUnit P lam ν
  have hCU : Commute C U := by
    rw [hCdef, KLR.concatUnit, map_sum]
    refine Commute.sum_left _ _ _ fun s _ => ?_
    rw [map_sum]
    refine Commute.sum_left _ _ _ fun t _ => ?_
    rw [KLR.weightCast_e]
    exact commute_e_redUnit _
  have hCC : C * C = C := by rw [hCdef, ← map_mul, KLR.concatUnit_mul_self]
  obtain ⟨a₂, ha₂⟩ := cornerMap_surjective (appendRed P ν lam a)
  -- a lift cut out by the idempotent of the triples that end in the last red strand
  set Y := C * (U * a₂ * U) * C with hYdef
  have hCappend : cornerMap P lam ν C * appendRed P ν lam 1 = appendRed P ν lam 1 ∧
      appendRed P ν lam 1 * cornerMap P lam ν C = appendRed P ν lam 1 := by
    have e1 : (1 : TensorProductAlgebra P (Fin.init lam) ν) =
        ∑ w, TensorProductAlgebra.e P (Fin.init lam) w := by
      simp only [TensorProductAlgebra.e]
      rw [← map_sum, StendhalAlgebra.sum_e, map_one]
    have key : ∀ w : Triple ν ℓ,
        C * KLR.e Q ((Placement.lastRed ν lam).place ⟨⟩ w).toSeq =
            KLR.e Q ((Placement.lastRed ν lam).place ⟨⟩ w).toSeq ∧
          KLR.e Q ((Placement.lastRed ν lam).place ⟨⟩ w).toSeq * C =
            KLR.e Q ((Placement.lastRed ν lam).place ⟨⟩ w).toSeq := fun w => by
      let s : KLR.Seq δ := ⟨[Sum.inr ℓ], by simp [δ]⟩
      have he : KLR.e Q ((Placement.lastRed ν lam).place ⟨⟩ w).toSeq =
          KLR.weightCast Q h1 (KLR.e Q (w.toSeq.append s)) := by
        rw [KLR.weightCast_e]
        refine congrArg _ (KLR.Seq.ext ?_)
        show colours 0 (w.1 ++ [none]) = colours 0 w.1 ++ [Sum.inr ℓ]
        rw [colours_append, w.redCount_eq]
        simp [colours]
      rw [he, hCdef, ← map_mul, ← map_mul, KLR.concatUnit_mul_e_append,
        KLR.e_append_mul_concatUnit]
      exact ⟨rfl, rfl⟩
    rw [e1, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine ⟨Finset.sum_congr rfl fun w _ => ?_, Finset.sum_congr rfl fun w _ => ?_⟩
    · rw [appendRed_e, ← cornerMap_e, ← cornerMap_mul, mul_assoc, redUnit_mul_toSeq, (key w).1]
    · rw [appendRed_e, ← cornerMap_e, ← cornerMap_mul, toSeq_mul_redUnit, (key w).2]
  have hYU : U * Y * U = Y := by
    have hU : U * U = U := (isIdempotentElem_redUnit P lam ν).eq
    calc U * Y * U = (U * C) * (U * a₂ * U) * (C * U) := by simp only [hYdef, mul_assoc]
      _ = (C * U) * (U * a₂ * U) * (U * C) := by rw [hCU.eq]
      _ = C * ((U * U) * a₂ * (U * U)) * C := by simp only [mul_assoc]
      _ = Y := by rw [hU]
  have hY : cornerMap P lam ν Y = appendRed P ν lam a := by
    have hid : cornerMap P lam ν C * appendRed P ν lam a * cornerMap P lam ν C =
        appendRed P ν lam a := by
      rw [show appendRed P ν lam a =
        appendRed P ν lam 1 * appendRed P ν lam a * appendRed P ν lam 1 by
          rw [← map_mul, ← map_mul, one_mul, mul_one]]
      simp only [← mul_assoc, hCappend.1]
      rw [mul_assoc _ (appendRed P ν lam 1) (cornerMap P lam ν C), hCappend.2]
    rw [← ha₂, ← cornerMap_mul, ← cornerMap_mul] at hid
    rw [← ha₂, ← hid]
    refine congrArg _ ?_
    simp only [hYdef, mul_assoc]
    rfl
  obtain ⟨z₁, hz₁⟩ := KLR.exists_juxtapose_eq_of_disjoint Q hdisj
    (KLR.weightCast Q h1.symm (U * a₂ * U))
  have hY' : Y = KLR.weightCast Q h1 (KLR.juxtapose Q β δ z₁) := by
    rw [hz₁, map_mul, map_mul, KLR.weightCast_weightCast]
  -- split off the multiples of the dot on the last red strand
  obtain ⟨a₁, w₁, hw₁⟩ : ∃ a₁ w₁, z₁ = a₁ ⊗ₜ 1 + w₁ * (1 ⊗ₜ KLR.x Q δ 0) := by
    clear hz₁ hY'
    induction z₁ using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul u v =>
      obtain ⟨c, w, rfl⟩ := KLR.exists_eq_smul_one_add_mul_x Q v
      exact ⟨c • u, u ⊗ₜ w, by
        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]⟩
    | add z z' h h' =>
      obtain ⟨⟨u, w, rfl⟩, ⟨u', w', rfl⟩⟩ := And.intro h h'
      exact ⟨u + u', w + w', by rw [TensorProduct.add_tmul, add_mul]; abel⟩
  have hred : KLR.weightCast Q h1 (KLR.juxtapose Q β δ (w₁ * (1 ⊗ₜ KLR.x Q δ 0))) ∈
      redIdeal P lam ν := by
    have hdot : KLR.x Q δ 0 = colourDot P lam δ (Sum.inr ℓ) := by
      rw [← mul_one (KLR.x Q δ 0), ← KLR.sum_e Q (ν := δ), Finset.mul_sum, colourDot]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show s.1 = [Sum.inr ℓ] from Multiset.coe_eq_singleton.1 (by rw [s.2]; simp [δ]),
        List.idxOf_cons_self]
    have hnot : (Sum.inr ℓ : I ⊕ ℕ) ∉ β.support := fun h =>
      lt_irrefl ℓ (inr_mem_support_redContent.1 h)
    rw [map_mul, map_mul (KLR.weightCast Q h1), hdot, colourDot,
      ← KLR.concatUnit_mul_sum_dot_right Q _ hnot, map_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
    rw [show KLR.weightCast Q h1 (∑ s : KLR.Seq (β + δ), KLR.x Q (β + δ)
      (s.1.idxOf (Sum.inr ℓ)) * KLR.e Q s) = redDot P lam ν ℓ from
        (weightCast_colourDot h1 _).trans (redDot_eq_colourDot ℓ).symm]
    exact Ideal.subset_span ⟨Fin.last ℓ, rfl⟩
  set y₁ := KLR.weightCast Q h1 (KLR.juxtapose Q β δ (a₁ ⊗ₜ 1))
  have hy₁ : Y = y₁ + KLR.weightCast Q h1 (KLR.juxtapose Q β δ (w₁ * (1 ⊗ₜ KLR.x Q δ 0))) := by
    rw [hY', hw₁, map_add, map_add]
  -- the whole diagram in the front ideal of the two blocks
  have hK : appendLift y₁ r ∈
      blackFirst P lam (ν + μ) ⊔ (redIdeal P lam (ν + μ)).restrictScalars k := by
    have h2 := (cornerMap_eq_zero_iff (r := appendLift Y r)).1 (by
      rw [cornerMap_appendLift, hY]; exact h0)
    rw [redUnit_mul_appendLift_mul_redUnit, hYU, hy₁, appendLift_add] at h2
    rw [show appendLift y₁ r = appendLift y₁ r + appendLift (KLR.weightCast Q h1
      (KLR.juxtapose Q β δ (w₁ * (1 ⊗ₜ KLR.x Q δ 0)))) r - appendLift (KLR.weightCast Q h1
        (KLR.juxtapose Q β δ (w₁ * (1 ⊗ₜ KLR.x Q δ 0)))) r from (add_sub_cancel_right _ _).symm]
    exact sub_mem h2 (Submodule.mem_sup_right (appendLift_mem_redIdeal hred r))
  set r₁ := KLR.juxtapose Q δ B (1 ⊗ₜ blackLift P lam μ r)
  have h3 : redContent (ν + μ) (ℓ + 1) = β + (δ + B) := by
    rw [← add_assoc, h1, redContent_add_mapDomain]
  have hfront := weightCast_mem_frontIdeal h3 hK
  rw [appendLift, show y₁ = KLR.weightCast Q h1 (KLR.juxtapose Q β δ (a₁ ⊗ₜ 1)) from rfl,
    juxtapose_weightCast_left, KLR.juxtapose_assoc, weightCast_trans, weightCast_trans,
    weightCast_trans, KLR.weightCast_rfl] at hfront
  have hπ := map_eq_zero_of_juxtapose_mem_frontIdeal (fun m _ y => ?_) hfront
  swap
  · obtain ⟨y', rfl⟩ := (KLR.weightCast Q h3).surjective y
    rw [← weightCast_colourDot h3]
    exact (commute_redDot m y').map _
  rw [Algebra.TensorProduct.map_tmul] at hπ
  have hr₁ : r₁ ∈ frontIdeal P lam (δ + B) := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : Ideal.Quotient.mkₐ k _ r₁ = 0)
    by_contra hne
    have ha₁ : a₁ ∈ frontIdeal P lam β := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : Ideal.Quotient.mkₐ k _ a₁ = 0)
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
      have := congrArg (TensorProduct.lid k _ ∘ TensorProduct.map φ LinearMap.id) hπ
      simp only [Function.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
        LinearMap.id_apply, map_zero] at this
      exact (smul_eq_zero.1 this).resolve_right hne
    refine ha ?_
    rw [← hY, hy₁, map_add, cornerMap_eq_zero_of_mem_redIdeal hred, add_zero]
    have hker : ∀ g ∈ frontIdeal P lam β, ∀ c,
        KLR.weightCast Q h1 (KLR.juxtapose Q β δ ((c * g) ⊗ₜ 1)) ∈
          blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k := by
      intro g hg
      induction hg using Submodule.span_induction with
      | zero => intro c; simp
      | add g g' _ _ h h' =>
        intro c
        rw [mul_add, TensorProduct.add_tmul, map_add, map_add]
        exact add_mem (h c) (h' c)
      | smul c' g _ h => intro c; rw [smul_eq_mul, ← mul_assoc]; exact h _
      | mem g hg =>
        intro c
        obtain ⟨g, hg, u, rfl⟩ := hg
        rw [show (c * (g * u)) ⊗ₜ[k] (1 : KLRAlgebra Q δ) = c ⊗ₜ 1 * (g ⊗ₜ 1) * (u ⊗ₜ 1) by
          simp [mul_assoc], map_mul, map_mul, map_mul, map_mul]
        refine mul_mul_mem_kernel ?_ _ _
        rcases hg with ⟨f, i, hf, rfl⟩ | ⟨m, hm, rfl⟩
        · refine Submodule.mem_sup_left ?_
          rw [← KLR.sum_e Q (ν := δ), TensorProduct.tmul_sum, map_sum, map_sum]
          refine sum_mem fun t _ => ?_
          rw [KLR.juxtapose_e, KLR.weightCast_e]
          obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hf
          refine Submodule.subset_span ⟨1, 1, ⟨f.1 ++ t.1, h1 ▸ (f.append t).2⟩, i, l ++ t.1, ?_,
            ((mul_one _).trans (one_mul _)).symm⟩
          show f.1 ++ t.1 = _
          rw [hl, List.cons_append]
        · refine Submodule.mem_sup_right ?_
          rw [colourDot, ← KLR.concatUnit_mul_sum_dot_left Q _ hm, map_mul]
          refine Ideal.mul_mem_left _ _ ?_
          rw [show KLR.weightCast Q h1 (∑ s : KLR.Seq (β + δ), KLR.x Q (β + δ)
            (s.1.idxOf (Sum.inr m)) * KLR.e Q s) = redDot P lam ν m from
              (weightCast_colourDot h1 _).trans (redDot_eq_colourDot m).symm]
          exact Ideal.subset_span ⟨⟨m, (inr_mem_support_redContent.1 hm).trans ℓ.lt_succ_self⟩, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hker a₁ ha₁ 1)
    rw [show y₁ = KLR.weightCast Q h1 (KLR.juxtapose Q β δ ((1 * a₁) ⊗ₜ 1)) by rw [one_mul],
      ← huv, map_add, cornerMap_eq_zero_of_mem_blackFirst hu,
      cornerMap_eq_zero_of_mem_redIdeal hv, add_zero]
  refine eq_zero_of_juxtapose_one_mem_frontIdeal (N := N) hb (by omega) (fun i hi => ?_) hr hr₁
  refine (hlam i hi).trans (le_of_eq ?_)
  exact (redValue_fin (lam := lam) (m' := Fin.last ℓ) rfl i).symm

end TensorProductAlgebra

end Canon

end
