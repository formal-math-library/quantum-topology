/-
The algebras of the strata along the last red strand are products of juxtaposed blocks.
-/
import Canon.FoamCategories.Webster.Proofs.MinusculeGlobal
import Canon.FoamCategories.Webster.Proofs.StandardLayerBases
import Canon.Lemmas.Stratified.Standardization
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional

/-!
# The strata along the last red strand

Modulo lower rank the diagrams between triples of rank `q` are juxtapositions, so the corner of
the quotient at the triples of rank `q` is the product, over the splittings `ν₁ + ν₂ = ν` with `q`
strands in `ν₂`, of the tensor products of the algebra of the red strands before the last and that
of the last one, since juxtapositions lose no dimension.

## Main statements

* `FloerLinks.Webster.exists_corner_equiv_pi`: a corner spanned by orthogonal images.
* `FloerLinks.Webster.exists_stratumCorner_equiv`: the stratum in the presentation by positions.
* `FloerLinks.Webster.exists_stratumRing_equiv`: the stratum of `T^λ`.
* `FloerLinks.Webster.hasStratumSplittings`: the layers have bases and the strata split.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped TensorProduct Classical

universe u v

section Corner

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R]

/-- A corner spanned by orthogonal injective images of algebras is their product. -/
theorem exists_corner_equiv_pi {ι : Type*} [Fintype ι] {C : ι → Type*} [∀ x, Ring (C x)]
    [∀ x, Algebra k (C x)] {E : R} (hE : IsIdempotentElem E) (f : ∀ x, C x →ₙₐ[k] R)
    (hinj : ∀ x, Function.Injective (f x))
    (horth : ∀ x y, x ≠ y → ∀ a b, f x a * f y b = 0) (hone : ∑ x, f x 1 = E)
    (hspan : ∀ z, E * z * E ∈ ⨆ x, LinearMap.range (f x : C x →ₗ[k] R)) :
    Nonempty (hE.Corner ≃+* ∀ x, C x) := by
  have hl : ∀ x a, E * f x a = f x a := fun x a => by
    rw [← hone, Finset.sum_mul, Finset.sum_eq_single x (fun y _ hy => horth y x hy _ _)
      (fun h => absurd (Finset.mem_univ x) h), ← map_mul, one_mul]
  have hr : ∀ x a, f x a * E = f x a := fun x a => by
    rw [← hone, Finset.mul_sum, Finset.sum_eq_single x (fun y _ hy => horth x y hy.symm _ _)
      (fun h => absurd (Finset.mem_univ x) h), ← map_mul, mul_one]
  have hmem : ∀ g : ∀ x, C x, ∑ x, f x (g x) ∈ Subsemigroup.corner E := fun g =>
    (Subsemigroup.mem_corner_iff hE).2 ⟨by rw [Finset.mul_sum]; simp only [hl],
      by rw [Finset.sum_mul]; simp only [hr]⟩
  let φ : (∀ x, C x) →+* hE.Corner :=
    { toFun := fun g => ⟨∑ x, f x (g x), hmem g⟩
      map_one' := Subtype.ext hone
      map_mul' := fun g g' => Subtype.ext (by
        show ∑ x, f x (g x * g' x) = (∑ x, f x (g x)) * ∑ x, f x (g' x)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single x (fun y _ hy => horth x y hy.symm _ _)
          (fun h => absurd (Finset.mem_univ x) h), map_mul])
      map_zero' := Subtype.ext ((Finset.sum_eq_zero fun x _ => map_zero (f x)).trans rfl)
      map_add' := fun g g' => Subtype.ext (by
        show ∑ x, f x (g x + g' x) = ∑ x, f x (g x) + ∑ x, f x (g' x)
        simp only [map_add, Finset.sum_add_distrib]) }
  refine ⟨(RingEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun g hg => funext fun x =>
    ?_, fun r => ?_⟩).symm⟩
  · refine hinj x ?_
    have h0 : ∑ y, f y (g y) = 0 := congrArg Subtype.val hg
    rw [Pi.zero_apply, map_zero, show f x (g x) = f x 1 * ∑ y, f y (g y) from ?_, h0, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single x (fun y _ hy => horth x y hy.symm _ _)
      (fun h => absurd (Finset.mem_univ x) h), ← map_mul, one_mul]
  · obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hE).1 r.2
    have hr' := hspan r.1
    rw [h1, h2] at hr'
    obtain ⟨g, hg⟩ : ∃ g : ∀ x, C x, ∑ x, f x (g x) = r.1 := by
      refine Submodule.iSup_induction _ (motive := fun z => ∃ g : ∀ x, C x, ∑ x, f x (g x) = z)
        hr' ?_ ⟨0, by simp⟩ ?_
      · rintro x _ ⟨a, rfl⟩
        refine ⟨Pi.single x a, (Finset.sum_eq_single x (fun y _ hy => ?_)
          (fun h => absurd (Finset.mem_univ x) h)).trans ?_⟩
        · rw [Pi.single_eq_of_ne hy, map_zero]
        · rw [Pi.single_eq_same]; rfl
      · rintro z z' ⟨g, rfl⟩ ⟨g', rfl⟩
        exact ⟨g + g', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
    exact ⟨g, Subtype.ext hg⟩

/-- An isomorphism of rings restricts to the corners at corresponding idempotents. -/
theorem exists_corner_equiv {S : Type*} [Ring S] (ψ : R ≃+* S) {e : R} {f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : ψ e = f) :
    Nonempty (he.Corner ≃+* hf.Corner) :=
  ⟨{ toFun := fun r => ⟨ψ r.1, (Subsemigroup.mem_corner_iff hf).2 (by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).1 r.2
      rw [← h, ← map_mul, ← map_mul, h1, h2]
      exact ⟨rfl, rfl⟩)⟩
     invFun := fun r => ⟨ψ.symm r.1, (Subsemigroup.mem_corner_iff he).2 (by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hf).1 r.2
      rw [← ψ.symm_apply_eq.2 h.symm, ← map_mul, ← map_mul, h1, h2]
      exact ⟨rfl, rfl⟩)⟩
     left_inv := fun r => Subtype.ext (ψ.symm_apply_apply r.1)
     right_inv := fun r => Subtype.ext (ψ.apply_symm_apply r.1)
     map_mul' := fun r r' => Subtype.ext (map_mul ψ r.1 r'.1)
     map_add' := fun r r' => Subtype.ext (map_add ψ r.1 r'.1) }⟩

end Corner

/-- A linear map whose range is as large as its source is injective. -/
theorem injective_of_finrank_le_range {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (h : Module.finrank k V ≤ Module.finrank k (LinearMap.range f)) : Function.Injective f := by
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := k)]
  omega

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ)

/-- A block of one red strand, read as a word. -/
theorem IsLastBlock.exists_eq {ν₂ : I →₀ ℕ} {c : Triple ν₂ 1} (hc : IsLastBlock ν₂ c) :
    ∃ S : List I, c.1 = none :: S.map some ∧ Finsupp.toMultiset ν₂ = (S : Multiset I) := by
  obtain ⟨hw, -, hred, -, -⟩ := exists_leftPart c
  have hnil : leftPart c.1 = [] := by
    rcases hh : leftPart c.1 with _ | ⟨p, l⟩
    · rfl
    · rw [IsLastBlock, hw, hh] at hc
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      rw [hh] at hred
      simp [redCount] at hred
  rw [hnil, List.nil_append] at hw
  refine ⟨_, hw, ?_⟩
  rw [toMultiset_eq_add (t := c) (A := []) (S := (tailBlock c.1).reverse) hw rfl]
  simp

/-- A triple of one red strand that is no block is violated. -/
theorem isViolated_of_not_isLastBlock {ν₂ : I →₀ ℕ} {c : Triple ν₂ 1}
    (hc : ¬IsLastBlock ν₂ c) : c.IsViolated := by
  rcases h : c.1 with _ | ⟨_ | i, l⟩
  · have := c.length_eq
    rw [h] at this
    simp at this
  · exact absurd (by rw [IsLastBlock, h]; rfl) hc
  · exact ⟨i, l, h⟩

variable {ν ν₁ ν₂ : I →₀ ℕ}

/-- The juxtaposition of two triples, as a triple of the sum of their contents. -/
def placeAppend (h : ν₁ + ν₂ = ν) (u : Triple ν₁ ℓ) (c : Triple ν₂ 1) : Triple ν (ℓ + 1) :=
  ⟨u.1 ++ c.1, by subst h; exact (u.append c).2⟩

/-- The rank of a juxtaposition with a block. -/
theorem tailLength_placeAppend (h : ν₁ + ν₂ = ν) (u : Triple ν₁ ℓ) {c : Triple ν₂ 1}
    (hc : IsLastBlock ν₂ c) : tailLength (placeAppend h u c).1 = KLR.size ν₂ := by
  obtain ⟨S, hS, hν⟩ := hc.exists_eq
  show tailLength (u.1 ++ c.1) = _
  rw [hS, ← List.reverse_reverse S, (tailBlock_eq _ _).2.1, List.length_reverse]
  show _ = Multiset.card (Finsupp.toMultiset ν₂)
  rw [hν, Multiset.coe_card]

/-- Juxtapositions with blocks know the content of the block. -/
theorem eq_of_placeAppend_eq {ν₁' ν₂' : I →₀ ℕ} {h : ν₁ + ν₂ = ν} {h' : ν₁' + ν₂' = ν}
    {u : Triple ν₁ ℓ} {c : Triple ν₂ 1} {u' : Triple ν₁' ℓ} {c' : Triple ν₂' 1}
    (hc : IsLastBlock ν₂ c) (hc' : IsLastBlock ν₂' c')
    (he : placeAppend h u c = placeAppend h' u' c') : ν₂ = ν₂' := by
  obtain ⟨S, hS, hν⟩ := hc.exists_eq
  obtain ⟨S', hS', hν'⟩ := hc'.exists_eq
  have he : u.1 ++ c.1 = u'.1 ++ c'.1 := congrArg Triple.val he
  rw [hS, hS', ← List.reverse_reverse S, ← List.reverse_reverse S'] at he
  have h1 := congrArg tailBlock he
  rw [(tailBlock_eq _ _).1, (tailBlock_eq _ _).1, List.reverse_inj] at h1
  rw [← Finsupp.toMultiset_toFinsupp ν₂, ← Finsupp.toMultiset_toFinsupp ν₂', hν, hν', h1]

/-- A triple is a juxtaposition at its last red strand. -/
theorem exists_placeAppend (t : Triple ν (ℓ + 1)) :
    ∃ (ν₁ ν₂ : I →₀ ℕ) (h : ν₁ + ν₂ = ν) (u : Triple ν₁ ℓ) (c : Triple ν₂ 1),
      IsLastBlock ν₂ c ∧ placeAppend h u c = t ∧ KLR.size ν₂ = tailLength t.1 := by
  obtain ⟨hw, hlen, hred, -, -⟩ := exists_leftPart t
  set A := leftPart t.1
  set S := (tailBlock t.1).reverse with hS
  refine ⟨Multiset.toFinsupp ((A.filterMap id : List I) : Multiset I),
    Multiset.toFinsupp (S : Multiset I), ?_, ⟨A, ?_⟩, blockTriple S _ ?_, ?_, ?_, ?_⟩
  · rw [← map_add, ← toMultiset_eq_add hw hred, Finsupp.toMultiset_toFinsupp]
  · rw [coe_eq_map_some_add A, hred, Multiset.toFinsupp_toMultiset]
  · rw [Multiset.toFinsupp_toMultiset]
  · rw [IsLastBlock]; rfl
  · exact Triple.ext hw.symm
  · show Multiset.card (Finsupp.toMultiset _) = _
    rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, hS, List.length_reverse, hlen]

/-- The quotient by the diagrams of rank less than `q`. -/
abbrev StratumQuotient (ν : I →₀ ℕ) (q : ℕ) : Type max u v :=
  TensorProductAlgebra P lam ν ⧸ layerIdeal (ν := ν) P lam q

/-- The projection to the quotient. -/
abbrev stratumMk (ν : I →₀ ℕ) (q : ℕ) :
    TensorProductAlgebra P lam ν →ₐ[k] StratumQuotient P lam ν q :=
  Ideal.Quotient.mkₐ k (layerIdeal (ν := ν) P lam q)

/-- A block on the right, modulo the diagrams of lower rank. -/
def blockHom (ν₁ ν₂ : I →₀ ℕ) :
    TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂ →ₙₐ[k]
      StratumQuotient P lam (ν₁ + ν₂) (KLR.size ν₂) :=
  RingQuot.liftNonUnital
    (((stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂)).comp
      (ofStendhal P lam (ν₁ + ν₂))).toNonUnitalAlgHom.comp
        ((Placement.right ν₁ ν₂ lam).hom P))
    fun _ _ ⟨w, hw, ha, hb⟩ => by
      subst ha hb
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (ofStendhal_right_mem (TensorProductAlgebra.e_eq_zero_of_isViolated P _ hw))

/-- The value of the block map on a diagram. -/
theorem blockHom_ofStendhal (ν₁ ν₂ : I →₀ ℕ)
    (b : StendhalAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂) :
    blockHom P lam ν₁ ν₂ (ofStendhal P _ ν₂ b) =
      stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂)
        (ofStendhal P lam (ν₁ + ν₂) ((Placement.right ν₁ ν₂ lam).hom P b)) :=
  RingQuot.liftNonUnital_mkAlgHom _ _ b

/-- The juxtaposition of the two tensor product algebras, modulo lower rank. -/
def sumHom (ν₁ ν₂ : I →₀ ℕ) :
    TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
      TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂ →ₙₐ[k]
        StratumQuotient P lam (ν₁ + ν₂) (KLR.size ν₂) :=
  NonUnitalAlgHom.mulTensor
    ((stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂)).toNonUnitalAlgHom.comp
      (TensorProductAlgebra.leftHom P lam ν₁ ν₂))
    (blockHom P lam ν₁ ν₂) fun a b => by
      obtain ⟨a, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P _ a
      obtain ⟨b, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P _ b
      rw [NonUnitalAlgHom.comp_apply, TensorProductAlgebra.leftHom_ofStendhal, blockHom_ofStendhal]
      exact ((StendhalAlgebra.commute_left_right P lam ν₁ ν₂ a b).map
        (ofStendhal P lam (ν₁ + ν₂))).map (stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂))

/-- The juxtaposition modulo lower rank, on diagrams. -/
theorem sumHom_ofStendhal (ν₁ ν₂ : I →₀ ℕ)
    (a : StendhalAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁)
    (b : StendhalAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂) :
    sumHom P lam ν₁ ν₂ (ofStendhal P _ ν₁ a ⊗ₜ ofStendhal P _ ν₂ b) =
      stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂)
        (ofStendhal P lam (ν₁ + ν₂) (StendhalAlgebra.juxtapose P lam ν₁ ν₂ (a ⊗ₜ b))) := by
  rw [StendhalAlgebra.juxtapose_tmul, map_mul, map_mul, sumHom, NonUnitalAlgHom.mulTensor_tmul,
    blockHom_ofStendhal, NonUnitalAlgHom.comp_apply, TensorProductAlgebra.leftHom_ofStendhal]
  rfl

/-- The juxtaposition for a splitting of the content. -/
def splitHom {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) :
    TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
      TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂ →ₙₐ[k]
        StratumQuotient P lam ν q := by
  subst h hq
  exact sumHom P lam ν₁ ν₂

/-- Vertical strands juxtapose. -/
theorem splitHom_e {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) (u : Triple ν₁ ℓ)
    (c : Triple ν₂ 1) :
    splitHom P lam h hq
        (TensorProductAlgebra.e P _ u ⊗ₜ TensorProductAlgebra.e P _ c) =
      stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h u c)) := by
  subst h hq
  show sumHom P lam ν₁ ν₂ (_ ⊗ₜ _) = _
  rw [TensorProductAlgebra.e, TensorProductAlgebra.e, sumHom_ofStendhal,
    StendhalAlgebra.juxtapose_e]
  rfl

/-- Vertical strands of a juxtaposition with a triple that is no block are zero modulo lower
rank. -/
theorem stratumMk_e_eq_zero {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) (u : Triple ν₁ ℓ)
    {c : Triple ν₂ 1} (hc : ¬IsLastBlock ν₂ c) :
    stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h u c)) = 0 := by
  rw [← splitHom_e P lam h hq, TensorProductAlgebra.e_eq_zero_of_isViolated P _
    (isViolated_of_not_isLastBlock hc), TensorProduct.tmul_zero, map_zero]

/-- The unit of a splitting. -/
theorem splitHom_one {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) :
    splitHom P lam h hq 1 =
      ∑ u, ∑ c, stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h u c)) := by
  simp only [← splitHom_e P lam h hq, ← map_sum, ← TensorProduct.tmul_sum,
    ← TensorProduct.sum_tmul, Components.sum_e]
  rfl

/-- Vertical strands of the two factors, as tensors, are the unit. -/
theorem one_eq_sum_tmul_e (ν₁ ν₂ : I →₀ ℕ) :
    (1 : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
        TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂) =
      ∑ u : Triple ν₁ ℓ, ∑ c : Triple ν₂ 1,
        TensorProductAlgebra.e P _ u ⊗ₜ TensorProductAlgebra.e P _ c := by
  simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, Components.sum_e]
  rfl

/-- The restriction of a juxtaposition to what lies between two pairs of triples. -/
def betweenHom {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) (u' u : Triple ν₁ ℓ)
    (c' c : Triple ν₂ 1) :
    between P (fun a => lam (Fin.castAdd 1 a)) u' u ⊗[k]
      between P (fun b => lam (Fin.natAdd ℓ b)) c' c →ₗ[k] StratumQuotient P lam ν q :=
  (splitHom P lam h hq : _ →ₗ[k] StratumQuotient P lam ν q).comp
    (TensorProduct.map (Submodule.subtype _) (Submodule.subtype _))

/-- What is between juxtapositions is a juxtaposition modulo lower rank. -/
theorem stratumMk_between {q : ℕ} (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) (u' : Triple ν₁ ℓ)
    {c' : Triple ν₂ 1} (hc' : IsLastBlock ν₂ c') (t : Triple ν (ℓ + 1)) (ht : tailLength t.1 = q)
    (y : TensorProductAlgebra P lam ν) :
    (∀ u c, placeAppend h u c = t →
      stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
          TensorProductAlgebra.e P lam t) ∈
        LinearMap.range (betweenHom P lam h hq u' u c' c)) ∧
    ((∀ u c, IsLastBlock ν₂ c → placeAppend h u c ≠ t) →
      stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
        TensorProductAlgebra.e P lam t) = 0) := by
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
  subst h hq
  set S := stendhalCutSetting P lam (ν₁ + ν₂) with hSdef
  have hadd := KLR.size_add ν₁ ν₂
  have hr : KLR.size ν₁ + ℓ < S.size := by
    show _ < KLR.size (ν₁ + ν₂) + (ℓ + 1)
    omega
  have hcut : ∀ w : Triple (ν₁ + ν₂) (ℓ + 1), S.IsCut w S.size (KLR.size ν₁ + ℓ) ↔
      tailLength w.1 = KLR.size ν₂ := fun w => by
    rw [show S.size = KLR.size (ν₁ + ν₂) + (ℓ + 1) from rfl, hSdef, isCut_iff P lam (by omega)]
    omega
  obtain ⟨hw, hlen, -, hN, -⟩ := exists_leftPart t
  have hlow : ∀ (z : Triple (ν₁ + ν₂) (ℓ + 1)),
      S.IsCut z S.size (KLR.size ν₁ + ℓ + 1) → KLR.size ν₁ + ℓ + 1 < S.size →
      stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂) (TensorProductAlgebra.e P lam z) = 0 :=
      fun z hz hlt => by
    rw [show S.size = KLR.size (ν₁ + ν₂) + (ℓ + 1) from rfl, hSdef,
      isCut_iff P lam hlt] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.2 (e_mem_layerIdeal P lam (by omega))
  let π := ((stratumMk P lam (ν₁ + ν₂) (KLR.size ν₂)).comp
    (ofStendhal P lam (ν₁ + ν₂))).toLinearMap
  have hgen : ∀ M : Submodule k (StratumQuotient P lam (ν₁ + ν₂) (KLR.size ν₂)),
      (∀ b ∈ S.blocks S.size (KLR.size ν₁ + ℓ), π (StendhalAlgebra.e P lam (placeAppend rfl u' c') *
        b * StendhalAlgebra.e P lam t) ∈ M) →
      π (StendhalAlgebra.e P lam (placeAppend rfl u' c') * y * StendhalAlgebra.e P lam t) ∈ M := by
    intro M hM
    refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) : _ ≤ M.comap π)
      (S.e_mul_mem_choiceSpan (stendhalCutSetting_isOfTriples P lam _) (d := fun _ => 0)
        (a := fun _ _ => 0) (fun _ _ => 0) (z := t) (z₁ := leftPart t.1) (bs := tailBlock t.1)
        hw hr ((hcut _).2 (tailLength_placeAppend rfl u' hc')) y)
    · rintro _ ⟨b, hb, z, -, c, hc, hcr, rfl⟩
      have hlenc : c.unsel.length = 0 := by
        have := congrArg List.length hw
        simp at this
        omega
      rw [word_eq_one_of_unsel_eq_nil c hc (List.length_eq_zero_iff.1 hlenc), one_mul]
      show π _ ∈ M
      by_cases hzt : z = t
      · rw [hzt, mul_assoc, show S.e t * S.e t = S.e t from StendhalAlgebra.e_mul_self P lam t]
        exact hM b hb
      · rw [mul_assoc, show S.e z * S.e t = 0 from StendhalAlgebra.e_mul_of_ne P lam hzt, mul_zero,
          map_zero]
        exact zero_mem _
    · rintro _ ⟨v, v', z, hz, hlt, rfl⟩
      show π _ ∈ M
      simp only [π, AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_mul]
      rw [show stratumMk P lam _ _ (ofStendhal P lam _ (S.e z)) = 0 from hlow z hz hlt, mul_zero,
        zero_mul]
      exact zero_mem _
  constructor
  · intro u c hue
    subst hue
    simp only [TensorProductAlgebra.e, ← map_mul]
    refine hgen _ fun b hb => ?_
    refine (Submodule.span_le.2 ?_ : _ ≤ (LinearMap.range
      (betweenHom P lam rfl rfl u' u c' c)).comap π)
      ((e_mul_blocks_mul_e_mem P lam hb u' c' hc').1 u c)
    rintro _ ⟨a, a', rfl⟩
    refine ⟨⟨_, mul_mem_between P _ u' u (ofStendhal P _ ν₁ a)⟩ ⊗ₜ
      ⟨_, mul_mem_between P _ c' c (ofStendhal P _ ν₂ a')⟩, ?_⟩
    show sumHom P lam ν₁ ν₂ (_ ⊗ₜ _) = _
    simp only [Submodule.coe_subtype, TensorProductAlgebra.e, ← map_mul, sumHom_ofStendhal]
    rfl
  · intro hne
    simp only [TensorProductAlgebra.e, ← map_mul]
    refine (Submodule.mem_bot k).1 (hgen ⊥ fun b hb => (Submodule.mem_bot k).2 ?_)
    rw [show StendhalAlgebra.e P lam (placeAppend rfl u' c') * b *
        StendhalAlgebra.e P lam t = 0 from
      (e_mul_blocks_mul_e_mem P lam hb u' c' hc').2 t fun u c hc => hne u c hc, map_zero]
where
  /-- A choice in which no strand crosses is the trivial word. -/
  word_eq_one_of_unsel_eq_nil {I : Type u} {A : Type (max u v)} [Monoid A] {d : I → ℤ}
      {a : I → I → ℤ} {μ : I → ℤ} {word : ℕ → ℕ → A} {P₀ : ℕ} : ∀ {bs : List I}
      (c : CutChoice I A), c ∈ cutChoices d a μ word P₀ bs → c.unsel = [] → c.word = 1
    | [], c, hc, _ => by simp [cutChoices] at hc; subst hc; rfl
    | b :: r, c, hc, hu => by
      obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact word_eq_one_of_unsel_eq_nil c' hc' hu
      · simp at hu

/-- Juxtapositions of different contents are orthogonal modulo lower rank. -/
theorem splitHom_mul_splitHom {q : ℕ} {ν₁' ν₂' : I →₀ ℕ} (h : ν₁ + ν₂ = ν)
    (hq : KLR.size ν₂ = q) (h' : ν₁' + ν₂' = ν) (hq' : KLR.size ν₂' = q) (hne : ν₂ ≠ ν₂')
    (a : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
      TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂)
    (b : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁' ⊗[k]
      TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) ν₂') :
    splitHom P lam h hq a * splitHom P lam h' hq' b = 0 := by
  have h0 : splitHom P lam h hq 1 * splitHom P lam h' hq' 1 = 0 := by
    rw [splitHom_one, splitHom_one]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero
      fun u _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : IsLastBlock ν₂ c
    swap
    · rw [stratumMk_e_eq_zero P lam h hq u hc, zero_mul]
    by_cases hc' : IsLastBlock ν₂' c'
    swap
    · rw [stratumMk_e_eq_zero P lam h' hq' u' hc', mul_zero]
    rw [← map_mul, (orthogonalIdempotents_e P lam).ortho
      fun he => hne (eq_of_placeAppend_eq hc hc' he), map_zero]
  rw [← mul_one a, ← one_mul b, map_mul, map_mul, mul_assoc, ← mul_assoc (splitHom P lam h hq 1),
    h0, zero_mul, mul_zero]

variable {q : ℕ}

/-- **Juxtaposition loses nothing modulo lower rank.** -/
theorem splitHom_injective (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) :
    Function.Injective (splitHom P lam h hq) := by
  subst h hq
  -- each piece between two pairs of triples goes in injectively
  have hpiece : ∀ (u' u : Triple ν₁ ℓ) (c' c : Triple ν₂ 1), IsLastBlock ν₂ c' →
      IsLastBlock ν₂ c → Function.Injective (betweenHom P lam rfl rfl u' u c' c) := by
    intro u' u c' c hc' hc
    let φ := (Submodule.Quotient.restrictScalarsEquiv k
      (layerIdeal (ν := ν₁ + ν₂) P lam (KLR.size ν₂))).toLinearMap
    have hle : ((between P lam (u'.append c') (u.append c)).map
        (layerSpace (ν := ν₁ + ν₂) P lam (KLR.size ν₂)).mkQ).map φ ≤
        LinearMap.range (betweenHom P lam rfl rfl u' u c' c) := by
      rintro _ ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
      exact (stratumMk_between P lam rfl rfl u' hc' (u.append c)
        (tailLength_placeAppend rfl u hc) y).1 u c rfl
    have h1 : _ * _ ≤ Module.finrank k (LinearMap.range (betweenHom P lam rfl rfl u' u c' c)) :=
      (finrank_between_mul_le P lam u' u c' c hc' hc).trans (((Submodule.equivMapOfInjective φ
        (LinearEquiv.injective _) _).finrank_eq.le).trans (Submodule.finrank_mono hle))
    refine injective_of_finrank_le_range (k := k)
      (V := between P (fun a => lam (Fin.castAdd 1 a)) u' u ⊗[k]
        between P (fun b => lam (Fin.natAdd ℓ b)) c' c)
      (W := StratumQuotient P lam (ν₁ + ν₂) (KLR.size ν₂))
      (betweenHom P lam rfl rfl u' u c' c) ?_
    rw [Module.finrank_tensorProduct]
    exact h1
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  rw [show p = 1 * p * 1 by rw [one_mul, mul_one], one_eq_sum_tmul_e]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero
    fun u' _ => Finset.sum_eq_zero fun c' _ => ?_
  by_cases hc : IsLastBlock ν₂ c
  swap
  · rw [TensorProductAlgebra.e_eq_zero_of_isViolated P _ (isViolated_of_not_isLastBlock hc),
      TensorProduct.tmul_zero, mul_zero]
  by_cases hc' : IsLastBlock ν₂ c'
  swap
  · rw [TensorProductAlgebra.e_eq_zero_of_isViolated P _ (isViolated_of_not_isLastBlock hc'),
      TensorProduct.tmul_zero, zero_mul, zero_mul]
  obtain ⟨d, hd⟩ : ∃ d, TensorProduct.map (between P _ u' u).subtype (between P _ c' c).subtype d =
      (TensorProductAlgebra.e P _ u' ⊗ₜ TensorProductAlgebra.e P _ c') * p *
        (TensorProductAlgebra.e P _ u ⊗ₜ TensorProductAlgebra.e P _ c) := by
    clear hp
    induction p using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      exact ⟨⟨_, mul_mem_between P _ u' u a⟩ ⊗ₜ ⟨_, mul_mem_between P _ c' c b⟩, by
        simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
    | add a b ha hb =>
      obtain ⟨da, hda⟩ := ha
      obtain ⟨db, hdb⟩ := hb
      exact ⟨da + db, by rw [map_add, hda, hdb, mul_add, add_mul]⟩
  rw [← hd, hpiece u' u c' c hc' hc (a₁ := d) (a₂ := 0) ?_, map_zero]
  rw [map_zero]
  show splitHom P lam rfl rfl (TensorProduct.map _ _ d) = 0
  rw [hd, map_mul, map_mul, hp, mul_zero, zero_mul]

/-- **The splittings of rank `q`** give orthogonal juxtapositions that span the stratum and whose
units add up to its idempotent. -/
theorem exists_splitting_family (q : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (ν₁ ν₂ : ι → I →₀ ℕ) (h : ∀ x, ν₁ x + ν₂ x = ν)
      (hq : ∀ x, KLR.size (ν₂ x) = q),
      (∀ x y, x ≠ y → ∀ a b,
        splitHom P lam (h x) (hq x) a * splitHom P lam (h y) (hq y) b = 0) ∧
      ∑ x, splitHom P lam (h x) (hq x) 1 = stratumMk P lam ν q (Ranked.rankIdem
        (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
        (fun w => tailLength w.1) q) ∧
      ∀ z, stratumMk P lam ν q (Ranked.rankIdem
          (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
          (fun w => tailLength w.1) q) * z * stratumMk P lam ν q (Ranked.rankIdem
          (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
          (fun w => tailLength w.1) q) ∈
        ⨆ x, LinearMap.range (splitHom P lam (h x) (hq x) :
          TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) (ν₁ x) ⊗[k]
            TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) (ν₂ x) →ₗ[k]
              StratumQuotient P lam ν q) := by
  set X := {ν₂ : I →₀ ℕ // ν₂ ≤ ν ∧ KLR.size ν₂ = q}
  have : Finite X := Set.Finite.to_subtype ((Set.finite_Iic ν).subset fun _ h => h.1)
  let _ := Fintype.ofFinite X
  have hadd : ∀ x : X, ν - x.1 + x.1 = ν := fun x => tsub_add_cancel_of_le x.2.1
  refine ⟨X, inferInstance, fun x => ν - x.1, fun x => x.1, hadd, fun x => x.2.2,
    fun x y hxy => splitHom_mul_splitHom P lam _ _ _ _ fun h => hxy (Subtype.ext h), ?_,
    fun z => ?_⟩
  · -- the units add up to the idempotent of the rank
    let g : (Σ x : X, Triple (ν - x.1) ℓ × Triple x.1 1) → Triple ν (ℓ + 1) :=
      fun p => placeAppend (hadd p.1) p.2.1 p.2.2
    rw [Ranked.rankIdem, map_sum]
    calc ∑ x : X, splitHom P lam (hadd x) x.2.2 1
        = ∑ p, stratumMk P lam ν q (TensorProductAlgebra.e P lam (g p)) := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun x _ => by rw [splitHom_one, Fintype.sum_prod_type]
      _ = ∑ p with IsLastBlock _ p.2.2,
            stratumMk P lam ν q (TensorProductAlgebra.e P lam (g p)) := by
          refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
          by_contra hc
          exact hp (stratumMk_e_eq_zero P lam (hadd p.1) p.1.2.2 p.2.1 hc)
      _ = _ := by
          refine Finset.sum_bij (fun p _ => g p) (fun p hp => ?_) (fun p hp p' hp' he => ?_)
            (fun t ht => ?_) fun _ _ => rfl
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact (tailLength_placeAppend _ _ hp).trans p.1.2.2
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
            obtain ⟨x, u, c⟩ := p
            obtain ⟨x', u', c'⟩ := p'
            obtain rfl : x = x' := Subtype.ext (eq_of_placeAppend_eq hp hp' he)
            obtain ⟨h1, h2⟩ := List.append_inj (congrArg Triple.val he)
              (u.length_eq.trans u'.length_eq.symm)
            obtain rfl : u = u' := Triple.ext h1
            obtain rfl : c = c' := Triple.ext h2
            rfl
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            obtain ⟨ν₁, ν₂, h, u, c, hc, he, hsize⟩ := exists_placeAppend t
            obtain rfl : ν₁ = ν - ν₂ := by rw [← h, add_tsub_cancel_right]
            exact ⟨⟨⟨ν₂, (le_add_self).trans_eq h, hsize.trans ht⟩, u, c⟩, hc, he⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ z
    rw [Ranked.rankIdem, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun t' ht' => ?_
    rw [Finset.mul_sum]
    refine sum_mem fun t ht => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    rw [← map_mul, ← map_mul]
    obtain ⟨ν₁, ν₂, h, u', c', hc', rfl, hsize⟩ := exists_placeAppend t'
    obtain rfl : ν₁ = ν - ν₂ := by rw [← h, add_tsub_cancel_right]
    have hq : KLR.size ν₂ = q := hsize.trans ht'
    obtain ⟨h1, h2⟩ := stratumMk_between P lam h hq u' hc' t ht y
    by_cases hex : ∃ u c, IsLastBlock ν₂ c ∧ placeAppend h u c = t
    · obtain ⟨u, c, -, he⟩ := hex
      obtain ⟨d, hd⟩ := h1 u c he
      exact Submodule.mem_iSup_of_mem ⟨ν₂, (le_add_self).trans_eq h, hq⟩ ⟨_, hd⟩
    · rw [h2 fun u c hc he => hex ⟨u, c, hc, he⟩]
      exact zero_mem _

/-- **The stratum of rank `q`** is the product over the splittings with `q` strands in the last
block of the tensor products of the algebras of the two sides. -/
theorem exists_stratumCorner_equiv
    (hE : IsIdempotentElem (stratumMk P lam ν q (Ranked.rankIdem
      (fun w : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam w)
      (fun w => tailLength w.1) q))) :
    ∃ (ι : Type u) (_ : Finite ι) (ν₁ ν₂ : ι → I →₀ ℕ),
      (∀ x, ν₁ x + ν₂ x = ν ∧ KLR.size (ν₂ x) = q) ∧ Nonempty (hE.Corner ≃+*
        ∀ x, TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) (ν₁ x) ⊗[k]
          TensorProductAlgebra P (fun b => lam (Fin.natAdd ℓ b)) (ν₂ x)) := by
  obtain ⟨ι, _, ν₁, ν₂, h, hq, horth, hone, hspan⟩ := exists_splitting_family P lam (ν := ν) q
  exact ⟨ι, inferInstance, ν₁, ν₂, fun x => ⟨h x, hq x⟩, exists_corner_equiv_pi hE
    (fun x => splitHom P lam (h x) (hq x)) (fun x => splitHom_injective P lam _ _) horth hone
    hspan⟩

section Transfer

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : _root_.KLR.IsParameterPolynomials C Q)

/-- The isomorphism of the two presentations carries the idempotent of a rank to that of the
rank. -/
theorem otherEquiv_rankIdem {l : ℕ} (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν) (j : ℕ) :
    _root_.KLR.TensorProductAlgebra.otherEquiv hQ lam hν
        (Ranked.rankIdem (_root_.KLR.TensorProductAlgebra.idem Q lam) (lastBlockCount lam) j) =
      Ranked.rankIdem (fun w : Triple μ (l + 1) => TensorProductAlgebra.e hQ.toOther lam w)
        (fun w => tailLength w.1) j := by
  subst hν
  rw [Ranked.rankIdem, Ranked.rankIdem, map_sum]
  exact Finset.sum_equiv (_root_.KLR.StendhalTriple.tripleEquiv rfl)
    (fun s => by simp [← tailLength_word])
    fun s _ => _root_.KLR.TensorProductAlgebra.otherEquiv_idem hQ rfl s

/-- The isomorphism of the two presentations carries the ideal of lower rank to that of lower
rank. -/
theorem layerIdeal_eq_map {l : ℕ} (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν) (hB : HasLastRedBases Q lam ν) (q : ℕ) :
    layerIdeal (ν := μ) hQ.toOther lam q = ((lastRedStratification Q lam hB).ideal q).map
      (_root_.KLR.TensorProductAlgebra.otherEquiv hQ lam hν :
        _root_.KLR.TensorProductAlgebra Q lam ν →+*
          TensorProductAlgebra hQ.toOther lam μ) := by
  subst hν
  let φ := (_root_.KLR.TensorProductAlgebra.otherEquiv hQ lam
    (rfl : Finsupp.toMultiset μ = _)).toRingEquiv
  refine le_antisymm (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx =>
    Ranked.HasLayerBases.of_equiv.mem_of_map.{max u v, u, u} φ.toRingHom
      (fun j => otherEquiv_rankIdem hQ lam rfl j) hx)
  rw [← φ.apply_symm_apply y]
  exact Ideal.mem_map_of_mem φ.toRingHom
    (Ranked.HasLayerBases.of_equiv.mem_of_map.{max u v, u, u} φ.symm.toRingHom
      (fun j => (congrArg φ.symm (otherEquiv_rankIdem hQ lam rfl j).symm).trans
        (φ.symm_apply_apply _)) hy)

include hQ in
/-- **The strata of `T^λ`** along the last red strand are products of tensor products of blocks
with one red strand fewer and blocks of the last one. -/
theorem exists_stratumRing_equiv {l : ℕ} (lam : Fin (l + 2) → I → ℕ) {ν : Multiset I}
    {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (hB : HasLastRedBases Q lam ν)
    (q : Fin (lastRedStratification Q lam hB).length) :
    ∃ (ι : Type u) (_ : Finite ι) (ν₁ ν₂ : ι → Multiset I),
      (∀ x, ν₁ x + ν₂ x = ν ∧ Multiset.card (ν₂ x) = q) ∧
      Nonempty ((lastRedStratification Q lam hB).StratumRing q ≃+*
        ∀ x, _root_.KLR.TensorProductAlgebra Q (Fin.init lam) (ν₁ x) ⊗[k]
          _root_.KLR.TensorProductAlgebra Q (fun _ : Fin 1 => lam (Fin.last (l + 1))) (ν₂ x)) := by
  subst hν
  let S := lastRedStratification Q lam hB
  let φ := (_root_.KLR.TensorProductAlgebra.otherEquiv hQ lam
    (rfl : Finsupp.toMultiset μ = _)).toRingEquiv
  have hidem : ∀ j, φ (Ranked.rankIdem (_root_.KLR.TensorProductAlgebra.idem Q lam)
      (lastBlockCount lam) j) = Ranked.rankIdem
        (fun w : Triple μ (l + 2) => TensorProductAlgebra.e hQ.toOther lam w)
        (fun w => tailLength w.1) j := otherEquiv_rankIdem hQ lam rfl
  have hideal : layerIdeal (ν := μ) hQ.toOther lam q = (S.ideal q).map φ.toRingHom :=
    layerIdeal_eq_map hQ lam rfl hB q
  have hE : IsIdempotentElem (stratumMk hQ.toOther lam μ q (Ranked.rankIdem
      (fun w : Triple μ (l + 2) => TensorProductAlgebra.e hQ.toOther lam w)
      (fun w => tailLength w.1) q)) :=
    (Ranked.isIdempotentElem_rankIdem (orthogonalIdempotents_e _ lam) q).map _
  obtain ⟨e₁⟩ := exists_corner_equiv (Ideal.quotientEquiv _ _ φ hideal)
    (S.isIdempotentElem_stratumIdem q) hE
    (congrArg (Ideal.Quotient.mk (layerIdeal (ν := μ) hQ.toOther lam q)) (hidem q))
  obtain ⟨ι, hι, μ₁, μ₂, hμ, he⟩ := exists_stratumCorner_equiv hQ.toOther lam hE
  have hlast : (fun b : Fin 1 => lam (Fin.natAdd (l + 1) b)) = fun _ => lam (Fin.last (l + 1)) :=
    funext fun b => by rw [Subsingleton.elim b 0]; rfl
  rw [hlast] at he
  obtain ⟨e₂⟩ := he
  exact ⟨ι, hι, fun x => Finsupp.toMultiset (μ₁ x), fun x => Finsupp.toMultiset (μ₂ x),
    fun x => ⟨by rw [← map_add, (hμ x).1], (hμ x).2⟩,
    ⟨e₁.trans (e₂.trans (RingEquiv.piCongrRight fun x => (Algebra.TensorProduct.congr
      (_root_.KLR.TensorProductAlgebra.otherEquiv hQ (Fin.init lam) rfl).symm
      (_root_.KLR.TensorProductAlgebra.otherEquiv hQ _ rfl).symm).toRingEquiv))⟩⟩

include hQ in
/-- **The stratification along the last red strand splits** into blocks of fewer red strands. -/
theorem hasStratumSplittings : HasStratumSplittings Q := fun _ lam ν =>
  ⟨hasLastRedBases lam hQ ν, fun q =>
    let ⟨ι, hι, ν₁, ν₂, _, he⟩ :=
      exists_stratumRing_equiv hQ lam (Multiset.toFinsupp_toMultiset ν) _ q
    ⟨ι, hι, ν₁, ν₂, he⟩⟩

end Transfer

end FloerLinks.Webster

end
