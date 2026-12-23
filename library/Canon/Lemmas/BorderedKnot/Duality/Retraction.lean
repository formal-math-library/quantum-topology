/-
The retraction of the words onto the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Duality.Matrices
import Canon.Lemmas.BorderedKnot.Duality.WordAcyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The retraction of the words onto the dual basis

On each piece the words of the dual basis span a subcomplex whose quotient is acyclic, so over the
field with two elements a complement gives a projection onto them and a homotopy.  Their parts of
the right degree form a retraction that keeps weights and degrees.  Cutting the words of an
element is splitting it, and so the dual basis represents the algebra of the complementary states.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.Duality.DualBasis.retraction`: the retraction.

## Main results

* `BorderedKnot.Duality.DualBasis.represents_retraction`: it represents the algebra.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement Finsupp DAOperations Coefficients DD

/-- A subcomplex with acyclic quotient is a retract of the complex, by a homotopy. -/
theorem exists_projection {V M : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup M]
    [Module (ZMod 2) M] (b : V →ₗ[ZMod 2] V) (δ : M →ₗ[ZMod 2] M) (κ : M →ₗ[ZMod 2] V)
    (hb : ∀ v, b (b v) = 0) (hκ : Function.Injective κ) (hc : ∀ μ, b (κ μ) = κ (δ μ))
    (hex : ∀ v, b v ∈ LinearMap.range κ → ∃ u, v + b u ∈ LinearMap.range κ) :
    ∃ (π : V →ₗ[ZMod 2] M) (s : V →ₗ[ZMod 2] V), (∀ v, π (b v) = δ (π v)) ∧
      (∀ v, b (s v) + s (b v) = v + κ (π v)) ∧ (∀ μ, π (κ μ) = μ) ∧ ∀ μ, s (κ μ) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((LinearMap.range κ).comap b)
  let L : C × C × M →ₗ[ZMod 2] V := C.subtype.coprod ((b ∘ₗ C.subtype).coprod κ)
  have hL : ∀ c c' μ, L (c, c', μ) = c + (b c' + κ μ) := fun c c' μ => rfl
  have hker : ∀ c : C, b c ∈ LinearMap.range κ → c = 0 := fun c h => Subtype.ext
    (Submodule.disjoint_def.1 hC.disjoint (c : V) h c.2)
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨c, c', μ⟩ h => by
    rw [hL] at h
    have h1 : c = 0 := hker c ⟨δ μ, by
      have := congrArg b h
      rw [map_add, map_add, hb, zero_add, hc, map_zero] at this
      rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm]
      exact this⟩
    subst h1
    rw [Submodule.coe_zero, zero_add] at h
    have h2 : c' = 0 := hker c' ⟨μ, by
      rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm]
      exact h⟩
    subst h2
    rw [Submodule.coe_zero, map_zero, zero_add] at h
    rw [show μ = 0 from hκ (h.trans (map_zero κ).symm)]
    rfl
  have hsurj : Function.Surjective L := fun v => by
    obtain ⟨k, hk, c, hc', rfl⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top.ge (Submodule.mem_top (x := v)))
    obtain ⟨u, μ, hu⟩ := hex k hk
    obtain ⟨k', hk', c₂, hc₂, rfl⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top.ge (Submodule.mem_top (x := u)))
    obtain ⟨μ', hμ'⟩ := Submodule.mem_comap.1 hk'
    refine ⟨(⟨c, hc'⟩, ⟨c₂, hc₂⟩, μ + μ'), ?_⟩
    rw [hL, map_add, hu, hμ', map_add]
    simp only
    abel_nf
    simp [two_smul, ZModModule.add_self]
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  let π : V →ₗ[ZMod 2] M :=
    LinearMap.snd (ZMod 2) C M ∘ₗ LinearMap.snd (ZMod 2) C (C × M) ∘ₗ e.symm.toLinearMap
  let s : V →ₗ[ZMod 2] V := C.subtype ∘ₗ LinearMap.fst (ZMod 2) C M ∘ₗ
    LinearMap.snd (ZMod 2) C (C × M) ∘ₗ e.symm.toLinearMap
  have hπ : ∀ t, π (L t) = t.2.2 := fun t => congrArg (fun r => r.2.2) (e.symm_apply_apply t)
  have hs : ∀ t, s (L t) = t.2.1 := fun t =>
    congrArg (fun r : C × C × M => (r.2.1 : V)) (e.symm_apply_apply t)
  have hbL : ∀ c c' μ, b (L (c, c', μ)) = L (0, c, δ μ) := fun c c' μ => by
    rw [hL, hL, map_add, map_add, hb, zero_add, hc, Submodule.coe_zero, zero_add]
  refine ⟨π, s, fun v => ?_, fun v => ?_, fun μ => ?_, fun μ => ?_⟩
  · obtain ⟨⟨c, c', μ⟩, rfl⟩ := hsurj v
    rw [hbL, hπ, hπ]
  · obtain ⟨⟨c, c', μ⟩, rfl⟩ := hsurj v
    rw [hbL, hπ, hs, hs, hL]
    simp only
    abel_nf
    simp [two_smul, ZModModule.add_self]
  · exact (congrArg π (show L (0, 0, μ) = κ μ by rw [hL]; simp)).symm.trans (hπ (0, 0, μ))
  · rw [show κ μ = L (0, 0, μ) by rw [hL]; simp, hs]
    rfl

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {Z : ℕ → ℕ}

/-- A linear map is the linear extension of its values. -/
theorem spread_apply_single {X Y : Type*} (L : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2)
    (v : X →₀ ZMod 2) : spread (fun a => L (single a 1)) v = L v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single a r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, spread_single]

/-- A part of a linear extension. -/
theorem filter_spread {X Y : Type*} (f : X → Y →₀ ZMod 2) (q : Y → Prop) [DecidablePred q]
    (v : X →₀ ZMod 2) :
    (spread f v).filter q = spread (fun a => (f a).filter q) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add u v hu hv => simp [Finsupp.filter_add, hu, hv]
  | single a r => simp [spread, Finsupp.filter_smul]

/-- A linear extension carries parts to parts. -/
theorem filter_spread_eq {X Y : Type*} (f : X → Y →₀ ZMod 2) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, ∀ b ∈ (f a).support, q b ↔ p a)
    (v : X →₀ ZMod 2) :
    (spread f v).filter q = spread f (v.filter p) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add u v hu hv => simp [Finsupp.filter_add, hu, hv]
  | single a r =>
    have e : spread f (single a r) = r • f a := by simp [spread]
    by_cases hp : p a
    · rw [Finsupp.filter_single_of_pos _ hp, e, Finsupp.filter_smul,
        (Finsupp.filter_eq_self_iff q _).2 fun b hb => (h a b (Finsupp.mem_support_iff.2 hb)).2 hp]
    · rw [Finsupp.filter_single_of_neg _ hp, e, Finsupp.filter_smul,
        (Finsupp.filter_eq_zero_iff q _).2 fun b hb => by_contra fun hne =>
          hp ((h a b (Finsupp.mem_support_iff.2 hne)).1 hb), smul_zero, map_zero]

/-- The coefficients of a combination of products of two combinations. -/
theorem spread_pair_apply {X Y : Type*} (a : X →₀ ZMod 2) (b : Y →₀ ZMod 2) (u : X) (v : Y) :
    spread (fun i => mapDomain (fun j => (i, j)) b) a (u, v) = a u * b v := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp [h, h', add_mul]
  | single i r =>
    simp only [spread, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : i = u
    · subst hi
      rw [mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2), Finsupp.single_eq_same]
    · rw [mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => hi (Prod.mk.inj hj).1,
        Finsupp.single_eq_of_ne (Ne.symm hi), mul_zero, zero_mul]

open Classical in
/-- The ways to cut a list, read at one pair. -/
theorem splitSum_single_apply {α : Type*} (w u v : List α) :
    splitSum (fun a b => (single (a, b) 1 : List α × List α →₀ ZMod 2)) w (u, v) =
      if u ++ v = w then 1 else 0 := by
  rw [splitSum_eq_sum, Finsupp.finsetSum_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single u.length (fun j hj hne => Finsupp.single_eq_of_ne fun e => hne ?_)
      fun hn => absurd (Finset.mem_range.2 (by simp)) hn]
    · simp
    · have := congrArg List.length (Prod.mk.inj e).1
      simp only [List.length_take] at this
      have := Finset.mem_range.1 hj
      omega
  · exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun e => h (by
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, List.take_append_drop])

/-- The product of terms of products of partners is a term of theirs. -/
theorem coeff_wordMap_append {u v : List (PureElement m k S)} {p q r : DualElement m k S}
    (hp : coeff (wordMap u) p ≠ 0) (hq : coeff (wordMap v) q ≠ 0) (h : mul p q = some r) :
    coeff (wordMap (u ++ v)) r = 1 := by
  obtain ⟨hpq, -, hl, -, -, -⟩ := of_mul_eq_some h
  have h1 := apply_wordMap (coeffAt r ∘ₗ mulHom.flip (wordMap v)) hp fun e he => by
    rw [LinearMap.comp_apply, LinearMap.flip_apply, coeffAt_apply, ← mul_def] at he
    obtain ⟨e', f, he', -, hef⟩ := exists_mul_of_coeff_ne_zero he
    obtain rfl : e = e' := by_contra fun hne => he' (by
      rw [coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_of_ne (Ne.symm hne)])
    exact (of_mul_eq_some hef).2.2.1.symm.trans hl
  have h2 := apply_wordMap (coeffAt r ∘ₗ mulHom (basisElem p)) hq fun e he => by
    rw [LinearMap.comp_apply, coeffAt_apply, ← mul_def] at he
    exact (of_mul_eq_some (mul_of_coeff he)).1.symm.trans hpq
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, coeffAt_apply] at h1 h2
  rw [wordMap_append, mul_def, h1, h2, mulHom_basisElem, h, ofOption, coeff_eq,
    toFinsupp_basisElem, Finsupp.single_eq_same]

/-- The rank from the degree and the weights at the upward points. -/
theorem rank_eq (w : List (PureElement m k S)) :
    (rank w : ℤ) = wordDegree w + ∑ t ∈ S ∩ Finset.Icc 1 m, (inputWeight w t : ℤ) := by
  induction w with
  | nil => simp [rank, wordDegree, inputWeight]
  | cons a w ih =>
    simp only [rank, wordDegree, inputWeight, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Finset.sum_add_distrib, PureElement.maslov, Nat.cast_one] at ih ⊢
    linarith

namespace DualBasis

/-- The ends of an element in a piece. -/
theorem ends_of_isPiece {ξ : DualBasis m k S} (h : IsPiece x y Z ξ.elem) :
    ξ.start = x ∧ ξ.stop = y :=
  ⟨IdemState.compl_injective (ξ.left_eq.symm.trans h.1),
    IdemState.compl_injective (ξ.right_eq.symm.trans h.2.1)⟩

/-- The combinations of the dual basis of a piece. -/
noncomputable def dualSpace (x y : IdemState m k) (Z : ℕ → ℕ) :
    Submodule (ZMod 2) (DualBasis m k S →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {ξ | IsPiece x y Z ξ.elem}

/-- The functional of a combination of the dual basis. -/
noncomputable def functional : (DualBasis m k S →₀ ZMod 2) →ₗ[ZMod 2]
    DualAlgebra m k S →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun ξ => coeffAt ξ.elem

/-- The functional at an element. -/
theorem functional_elem (μ : DualBasis m k S →₀ ZMod 2) (ζ : DualBasis m k S) :
    functional μ (basisElem ζ.elem) = μ ζ := by
  classical
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single ξ r =>
    by_cases h : ξ = ζ
    · subst h
      simp [functional, coeff_eq]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      simp only [functional, Finsupp.linearCombination_single, LinearMap.smul_apply, coeffAt_apply,
        coeff_eq, toFinsupp_basisElem, smul_eq_mul]
      rw [Finsupp.single_eq_of_ne fun e => h (DualBasis.ext e), mul_zero]

/-- The differential of a combination. -/
theorem spread_dual_apply (μ : DualBasis m k S →₀ ZMod 2) (ζ : DualBasis m k S) :
    spread dual μ ζ = functional μ (differential (basisElem ζ.elem)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single ξ r =>
    simp [spread, functional, dual_apply, coeff_eq]

/-- A functional of a piece that is not zero at an element has a term in it. -/
theorem exists_of_functional {μ : DualBasis m k S →₀ ZMod 2} (hμ : μ ∈ dualSpace x y Z)
    {X : DualAlgebra m k S} (h : functional μ X ≠ 0) :
    ∃ p, IsPiece x y Z p ∧ coeff X p ≠ 0 := by
  rw [functional, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply] at h
  obtain ⟨ξ, hξ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [LinearMap.smul_apply, coeffAt_apply, smul_eq_mul] at hne
  exact ⟨ξ.elem, hμ hξ, right_ne_zero_of_mul hne⟩

/-- The functional of a piece vanishes off the piece. -/
theorem isPiece_of_functional {μ : DualBasis m k S →₀ ZMod 2} (hμ : μ ∈ dualSpace x y Z)
    {p : DualElement m k S} (h : functional μ (basisElem p) ≠ 0) : IsPiece x y Z p := by
  obtain ⟨q, hq, hne⟩ := exists_of_functional hμ h
  obtain rfl : q = p := by_contra fun e => hne (by
    rw [coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_of_ne e])
  exact hq

/-- The words of a combination, through its functional. -/
theorem spread_incl_functional {μ : DualBasis m k S →₀ ZMod 2} (hμ : μ ∈ dualSpace x y Z)
    (w : List (PureElement m k S)) :
    spread incl μ w = functional μ (wordMap w) :=
  spread_incl_apply (fun _ hp => isPiece_of_functional hμ hp)
    (fun _ hξ => hμ (Finsupp.mem_support_iff.2 hξ)) (fun ξ _ => (functional_elem μ ξ).symm) w

/-- The differential of the words of a combination. -/
theorem spread_barD_incl {μ : DualBasis m k S →₀ ZMod 2} (hμ : μ ∈ dualSpace x y Z) :
    spread dual μ ∈ dualSpace x y Z ∧
      spread (barD mulCoef diffCoef) (spread incl μ) = spread incl (spread dual μ) := by
  have hpiece : ∀ p, functional μ (differential (basisElem p)) ≠ 0 → IsPiece x y Z p := by
    intro p hp
    obtain ⟨q, ⟨h1, h2, h3⟩, hq⟩ := exists_of_functional hμ hp
    obtain ⟨j, hj⟩ := exists_deriv_of_coeff hq
    obtain ⟨e1, e2, e3⟩ := of_deriv_eq_some hj
    exact ⟨e1.symm.trans h1, e2.symm.trans h2, (funext e3).symm.trans h3⟩
  have hmem : spread dual μ ∈ dualSpace x y Z := fun ζ hζ =>
    hpiece _ (by rw [← spread_dual_apply]; exact Finsupp.mem_support_iff.1 hζ)
  refine ⟨hmem, Finsupp.ext fun v => ?_⟩
  rw [spread_barD_image (spread_incl_functional hμ) v]
  exact (spread_incl_apply (ψ := functional μ ∘ₗ differential) hpiece
    (fun _ hξ => hmem (Finsupp.mem_support_iff.2 hξ))
    (fun ξ _ => spread_dual_apply μ ξ) v).symm

/-- The words of a combination of a piece. -/
theorem isImage_spread_incl {μ : DualBasis m k S →₀ ZMod 2} (hμ : μ ∈ dualSpace x y Z) :
    IsImage x y Z (spread incl μ) :=
  ⟨functional μ, fun _ hp => isPiece_of_functional hμ hp, spread_incl_functional hμ⟩

/-- A combination that comes from a functional consists of words of the dual basis. -/
theorem exists_spread_incl {u : List (PureElement m k S) →₀ ZMod 2} (h : IsImage x y Z u) :
    ∃ μ ∈ dualSpace (S := S) x y Z, spread incl μ = u := by
  classical
  obtain ⟨ψ, hψ, hu⟩ := h
  let μ : DualBasis m k S →₀ ZMod 2 := Finsupp.onFinset (below Z)
    (fun ξ => if IsPiece x y Z ξ.elem then ψ (basisElem ξ.elem) else 0) fun ξ hξ => by
      split_ifs at hξ with hp
      · exact (Set.Finite.mem_toFinset _).2 fun t => (congrFun hp.2.2 t).le
      · exact absurd rfl hξ
  have hμ : ∀ ξ, μ ξ ≠ 0 → IsPiece x y Z ξ.elem := fun ξ hξ => by
    simp only [μ, Finsupp.onFinset_apply] at hξ
    by_contra hn
    exact hξ (if_neg hn)
  exact ⟨μ, fun ξ hξ => hμ ξ (Finsupp.mem_support_iff.1 hξ), Finsupp.ext fun w =>
    (spread_incl_apply hψ hμ (fun ξ hp => by simp [μ, hp]) w).trans (hu w).symm⟩

/-- A derivative lowers the degree by one, read backwards. -/
theorem degree_of_mem_dual {ξ η : DualBasis m k S} (h : η ∈ (dual ξ).support) :
    η.degree = ξ.degree - 1 := by
  rw [Finsupp.mem_support_iff, dual_apply] at h
  obtain ⟨j, hj⟩ := exists_deriv_of_coeff h
  obtain ⟨hja, -, -, -, hg⟩ := data_of_deriv hj
  have hcard := Finset.card_erase_add_one hja
  simp only [degree, PureElement.maslov, (of_deriv_eq_some hj).2.2, hg]
  omega

/-- The degree of the words of an element. -/
theorem wordDegree_of_mem_incl {ξ : DualBasis m k S} {w : List (PureElement m k S)}
    (h : w ∈ (incl ξ).support) : wordDegree w = ξ.degree := by
  rw [Finsupp.mem_support_iff, incl_apply] at h
  split_ifs at h with hw
  · exact wordDegree_of_coeff h
  · exact absurd rfl h

/-- An element lies in the piece of its ends and weights. -/
theorem isPiece_self (ξ : DualBasis m k S) : IsPiece ξ.start ξ.stop ξ.weight ξ.elem :=
  ⟨ξ.left_eq, ξ.right_eq, rfl⟩

/-- The properties of a projection and a homotopy on one piece. -/
structure IsPieceRetraction (x y : IdemState m k) (Z : ℕ → ℕ)
    (π : List (PureElement m k S) → DualBasis m k S →₀ ZMod 2)
    (s : List (PureElement m k S) → List (PureElement m k S) →₀ ZMod 2) : Prop where
  proj_mem : ∀ w, InPiece x y Z w → ∀ ξ ∈ (π w).support,
    IsPiece x y Z ξ.elem ∧ ξ.degree = wordDegree w
  homotopy_mem : ∀ w, InPiece x y Z w → ∀ w' ∈ (s w).support,
    InPiece x y Z w' ∧ wordDegree w' = wordDegree w + 1
  proj_barD : ∀ w, InPiece x y Z w →
    spread π (barD mulCoef diffCoef w) = spread dual (π w)
  homotopy_barD : ∀ w, InPiece x y Z w →
    spread (barD mulCoef diffCoef) (s w) + spread s (barD mulCoef diffCoef w) =
      single w 1 + spread incl (π w)
  proj_incl : ∀ ξ, IsPiece x y Z ξ.elem → spread π (incl ξ) = single ξ 1
  homotopy_incl : ∀ ξ, IsPiece x y Z ξ.elem → spread s (incl ξ) = 0

open Classical in
/-- A projection and a homotopy on each piece. -/
theorem exists_isPieceRetraction (x y : IdemState m k) (Z : ℕ → ℕ) :
    ∃ (π : List (PureElement m k S) → DualBasis m k S →₀ ZMod 2)
      (s : List (PureElement m k S) → List (PureElement m k S) →₀ ZMod 2),
      IsPieceRetraction x y Z π s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := pieceSpace (S := S) x y Z
  let M := dualSpace (S := S) x y Z
  let b : V →ₗ[ZMod 2] V := (spread (barD mulCoef diffCoef)).restrict
    fun _ h => spread_barD_mem_pieceSpace h
  let δ : M →ₗ[ZMod 2] M := (spread dual).restrict fun _ h => (spread_barD_incl h).1
  let κ : M →ₗ[ZMod 2] V := (spread incl).restrict fun _ h => (isImage_spread_incl h).mem
  obtain ⟨π, s, hπb, hsb, hπκ, hsκ⟩ := exists_projection b δ κ
    (fun v => Subtype.ext (spread_spread_barD v.1))
    (fun μ μ' hμ => Subtype.ext (Finsupp.ext fun ξ => by
      by_cases hp : IsPiece x y Z ξ.elem
      · obtain ⟨w, -, hw⟩ := ξ.realisable
        have key : ∀ ν : M, ν.1 ξ = spread incl ν.1 w := fun ν => by
          rw [spread_incl_functional ν.2, apply_wordMap (functional ν.1) hw fun q hq =>
            ((isPiece_of_functional ν.2 hq).1.trans hp.1.symm), functional_elem]
        rw [key, key, show spread incl μ.1 = spread incl μ'.1 from congrArg Subtype.val hμ]
      · have key : ∀ ν : M, ν.1 ξ = 0 := fun ν =>
          Finsupp.notMem_support_iff.1 fun h => hp (ν.2 h)
        rw [key, key]))
    (fun μ => Subtype.ext (spread_barD_incl μ.2).2)
    fun v ⟨μ, hμ⟩ => by
      have himage := isImage_spread_incl μ.2
      rw [show spread incl μ.1 = spread (barD mulCoef diffCoef) v.1 from congrArg Subtype.val hμ]
        at himage
      obtain ⟨u, hu, hu'⟩ := exists_isImage_add_barD v.2 himage
      obtain ⟨ν, hν, hν'⟩ := exists_spread_incl hu'
      exact ⟨⟨u, hu⟩, ⟨ν, hν⟩, Subtype.ext hν'⟩
  obtain ⟨P, hP⟩ := (M.subtype ∘ₗ π).exists_extend
  obtain ⟨H, hH⟩ := (V.subtype ∘ₗ s).exists_extend
  have hP' : ∀ u : V, P u = π u := fun u => LinearMap.congr_fun hP u
  have hH' : ∀ u : V, H u = s u := fun u => LinearMap.congr_fun hH u
  let π' : List (PureElement m k S) → DualBasis m k S →₀ ZMod 2 := fun w =>
    (P (single w 1)).filter fun ξ => ξ.degree = wordDegree w
  let s' : List (PureElement m k S) → List (PureElement m k S) →₀ ZMod 2 := fun w =>
    (H (single w 1)).filter fun v => wordDegree v = wordDegree w + 1
  have hπd : ∀ (v : List (PureElement m k S) →₀ ZMod 2) (d : ℤ),
      (∀ w ∈ v.support, wordDegree w = d) →
        spread π' v = (P v).filter fun ξ => ξ.degree = d := fun v d hd => by
    rw [← spread_apply_single P v, filter_spread]
    exact spread_congr fun w hw => by simp only [π', hd w hw]
  have hsd : ∀ (v : List (PureElement m k S) →₀ ZMod 2) (d : ℤ),
      (∀ w ∈ v.support, wordDegree w = d) →
        spread s' v = (H v).filter fun u => wordDegree u = d + 1 := fun v d hd => by
    rw [← spread_apply_single H v, filter_spread]
    exact spread_congr fun w hw => by simp only [s', hd w hw]
  have hsingle : ∀ w, InPiece x y Z w → (single w 1 : List (PureElement m k S) →₀ ZMod 2) ∈ V :=
    fun w hw v hv => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
      exact hw
  refine ⟨π', s', ⟨fun w hw ξ hξ => ?_, fun w hw w' hw' => ?_, fun w hw => ?_, fun w hw => ?_,
    fun ξ hξ => ?_, fun ξ hξ => ?_⟩⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hξ
    exact ⟨(π ⟨_, hsingle w hw⟩).2 (by rw [← hP' ⟨_, hsingle w hw⟩]; exact hξ.1), hξ.2⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hw'
    exact ⟨(s ⟨_, hsingle w hw⟩).2 (by rw [← hH' ⟨_, hsingle w hw⟩]; exact hw'.1), hw'.2⟩
  · set u : V := ⟨_, hsingle w hw⟩
    have hbu : (b u : List (PureElement m k S) →₀ ZMod 2) = barD mulCoef diffCoef w :=
      spread_single _ _
    rw [hπd _ (wordDegree w - 1) fun v hv => (gradings_of_mem_barD hv).2, ← hbu, hP', hπb,
      show π' w = (π u : DualBasis m k S →₀ ZMod 2).filter (fun ξ => ξ.degree = wordDegree w) by
        rw [← hP']]
    exact filter_spread_eq dual _ _ (fun ξ η hη => by rw [degree_of_mem_dual hη]; omega) _
  · set u : V := ⟨_, hsingle w hw⟩
    have hbu : (b u : List (PureElement m k S) →₀ ZMod 2) = barD mulCoef diffCoef w :=
      spread_single _ _
    have h := congrArg (fun r : V => (r : List (PureElement m k S) →₀ ZMod 2).filter
      fun v => wordDegree v = wordDegree w) (hsb u)
    simp only [Submodule.coe_add, Finsupp.filter_add] at h
    rw [hsd _ (wordDegree w - 1) fun v hv => (gradings_of_mem_barD hv).2, ← hbu, hH',
      sub_add_cancel,
      show π' w = (π u : DualBasis m k S →₀ ZMod 2).filter (fun ξ => ξ.degree = wordDegree w) by
        rw [← hP'],
      show s' w = (s u : List (PureElement m k S) →₀ ZMod 2).filter
        (fun v => wordDegree v = wordDegree w + 1) by rw [← hH'],
      ← filter_spread_eq (barD mulCoef diffCoef) _ (fun v => wordDegree v = wordDegree w)
        (fun a v hv => by rw [(gradings_of_mem_barD hv).2]; omega),
      ← filter_spread_eq incl _ (fun v => wordDegree v = wordDegree w)
        (fun η v hv => by rw [wordDegree_of_mem_incl hv])]
    refine h.trans (congrArg (· + _) ?_)
    exact Finsupp.filter_single_of_pos _ rfl
  · have hmem : single ξ 1 ∈ M := fun η hη => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hη)]
      exact hξ
    have hκ : ((κ ⟨_, hmem⟩ : V) : List (PureElement m k S) →₀ ZMod 2) = incl ξ :=
      spread_single _ _
    rw [hπd _ ξ.degree fun v hv => wordDegree_of_mem_incl hv, ← hκ, hP', hπκ]
    exact Finsupp.filter_single_of_pos _ rfl
  · have hmem : single ξ 1 ∈ M := fun η hη => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hη)]
      exact hξ
    have hκ : ((κ ⟨_, hmem⟩ : V) : List (PureElement m k S) →₀ ZMod 2) = incl ξ :=
      spread_single _ _
    rw [hsd _ ξ.degree fun v hv => wordDegree_of_mem_incl hv, ← hκ, hH', hsκ]
    exact Finsupp.filter_zero _

/-- The projection on a piece. -/
noncomputable def pieceProj (x y : IdemState m k) (Z : ℕ → ℕ) :
    List (PureElement m k S) → DualBasis m k S →₀ ZMod 2 :=
  (exists_isPieceRetraction x y Z).choose

/-- The homotopy on a piece. -/
noncomputable def pieceHomotopy (x y : IdemState m k) (Z : ℕ → ℕ) :
    List (PureElement m k S) → List (PureElement m k S) →₀ ZMod 2 :=
  (exists_isPieceRetraction x y Z).choose_spec.choose

/-- The projection and the homotopy on a piece are a retraction of it. -/
theorem isPieceRetraction (x y : IdemState m k) (Z : ℕ → ℕ) :
    IsPieceRetraction (S := S) x y Z (pieceProj x y Z) (pieceHomotopy x y Z) :=
  (exists_isPieceRetraction x y Z).choose_spec.choose_spec

open Classical in
/-- The projection of words onto the dual basis. -/
noncomputable def proj (e e' : IdemState m k) (w : List (PureElement m k S)) :
    DualBasis m k S →₀ ZMod 2 :=
  if IsWord e w e' then pieceProj e e' (inputWeight w) w else 0

open Classical in
/-- The homotopy of words. -/
noncomputable def homotopy (e e' : IdemState m k) (w : List (PureElement m k S)) :
    List (PureElement m k S) →₀ ZMod 2 :=
  if IsWord e w e' then pieceHomotopy e e' (inputWeight w) w else 0

/-- The words of an element lie in its piece. -/
theorem inPiece_of_mem_incl {ξ : DualBasis m k S} {w : List (PureElement m k S)}
    (h : w ∈ (incl ξ).support) : InPiece ξ.start ξ.stop ξ.weight w := by
  rw [Finsupp.mem_support_iff, incl_apply] at h
  split_ifs at h with hw
  · exact ξ.isPiece_self.inPiece h
  · exact absurd rfl h

/-- The retraction of the words onto the dual basis. -/
noncomputable def retraction (m k : ℕ) (S : Finset ℕ) : Retraction m k S (DualBasis m k S) where
  start := DualBasis.start
  stop := DualBasis.stop
  dual := dual
  proj := proj
  incl := incl
  homotopy := homotopy
  isWord_incl _ _ h := (inPiece_of_mem_incl h).1
  proj_ends e e' w ξ h := by
    unfold proj at h
    split_ifs at h with hw
    · exact ends_of_isPiece ((isPieceRetraction e e' _).proj_mem w ⟨hw, rfl⟩ ξ h).1
    · simp at h
  homotopy_mem e e' w hw w' h := by
    rw [homotopy, if_pos hw] at h
    obtain ⟨⟨hw', hZ⟩, hd⟩ := (isPieceRetraction e e' _).homotopy_mem w ⟨hw, rfl⟩ w' h
    refine ⟨hw', ?_, by rw [listSize_eq_sum, listSize_eq_sum, hZ]⟩
    have h1 := rank_eq w
    have h2 := rank_eq w'
    rw [hZ, hd] at h2
    omega
  proj_barD e e' w hw := by
    rw [show proj e e' w = pieceProj e e' (inputWeight w) w from if_pos hw,
      ← (isPieceRetraction e e' _).proj_barD w ⟨hw, rfl⟩]
    exact spread_congr fun v hv => by
      rw [proj, if_pos (hw.of_mem_barD hv), (gradings_of_mem_barD hv).1]
  homotopy_barD e e' w hw := by
    rw [show proj e e' w = pieceProj e e' (inputWeight w) w from if_pos hw,
      ← (isPieceRetraction e e' _).homotopy_barD w ⟨hw, rfl⟩,
      show homotopy e e' w = pieceHomotopy e e' (inputWeight w) w from if_pos hw]
    exact congrArg _ (spread_congr fun v hv => by
      rw [homotopy, if_pos (hw.of_mem_barD hv), (gradings_of_mem_barD hv).1])
  proj_incl ξ := by
    rw [← (isPieceRetraction ξ.start ξ.stop ξ.weight).proj_incl ξ ξ.isPiece_self]
    refine spread_congr fun v hv => ?_
    obtain ⟨h1, h2⟩ := inPiece_of_mem_incl hv
    rw [proj, if_pos h1, h2]
  homotopy_incl ξ := by
    rw [← (isPieceRetraction ξ.start ξ.stop ξ.weight).homotopy_incl ξ ξ.isPiece_self]
    refine spread_congr fun v hv => ?_
    obtain ⟨h1, h2⟩ := inPiece_of_mem_incl hv
    rw [homotopy, if_pos h1, h2]

/-- The retraction keeps weights and degrees. -/
theorem isGraded_retraction : (retraction m k S).IsGraded weight degree where
  proj e e' w hw ξ h := by
    change ξ ∈ (proj e e' w).support at h
    rw [proj, if_pos hw] at h
    obtain ⟨⟨-, -, h3⟩, hd⟩ := (isPieceRetraction e e' _).proj_mem w ⟨hw, rfl⟩ ξ h
    exact ⟨h3.symm, hd.symm⟩
  homotopy e e' w hw w' h := by
    change w' ∈ (homotopy e e' w).support at h
    rw [homotopy, if_pos hw] at h
    obtain ⟨⟨-, hZ⟩, hd⟩ := (isPieceRetraction e e' _).homotopy_mem w ⟨hw, rfl⟩ w' h
    exact ⟨hZ, hd⟩

/-- Cutting the words of an element is splitting it. -/
theorem splits_retraction : Splits (retraction m k S) cut where
  ends ξ q h := by
    rw [Finsupp.mem_support_iff, cut_apply] at h
    obtain ⟨h1, -, h2, h3, -, -⟩ := of_mul_eq_some (mul_of_coeff h)
    exact ⟨IdemState.compl_injective (q.1.left_eq.symm.trans (h2.symm.trans ξ.left_eq)),
      IdemState.compl_injective (q.1.right_eq.symm.trans (h1.trans q.2.left_eq)),
      IdemState.compl_injective (q.2.right_eq.symm.trans (h3.symm.trans ξ.right_eq))⟩
  spread_cut ξ := by
    classical
    refine Finsupp.ext fun ⟨u, v⟩ => ?_
    change spread (splitSum fun a b => single (a, b) 1) (incl ξ) (u, v) =
      spread (fun p => spread (fun a => mapDomain (fun b => (a, b)) (incl p.2)) (incl p.1))
        (cut ξ) (u, v)
    have hleft : spread (splitSum fun a b => single (a, b) 1) (incl ξ) (u, v) =
        incl ξ (u ++ v) := by
      rw [spread_apply, Finsupp.sum_apply, Finsupp.sum]
      simp only [Finsupp.smul_apply, smul_eq_mul, splitSum_single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.1 h).symm
    rw [hleft, spread_apply, Finsupp.sum_apply, Finsupp.sum]
    simp only [Finsupp.smul_apply, smul_eq_mul, spread_pair_apply]
    have hterm : ∀ q ∈ (cut ξ).support, incl q.1 u ≠ 0 → incl q.2 v ≠ 0 →
        q.1.elem.left = ξ.elem.left ∧ mul q.1.elem q.2.elem = some ξ.elem ∧
          coeff (wordMap u) q.1.elem ≠ 0 ∧ coeff (wordMap v) q.2.elem ≠ 0 ∧
            IsWord ξ.start (u ++ v) ξ.stop := by
      intro q hq hu hv
      rw [Finsupp.mem_support_iff, cut_apply] at hq
      have hm := mul_of_coeff hq
      obtain ⟨h1, -, h2, h3, -, -⟩ := of_mul_eq_some hm
      rw [incl_apply] at hu hv
      split_ifs at hu with huw
      swap
      · exact absurd rfl hu
      split_ifs at hv with hvw
      swap
      · exact absurd rfl hv
      refine ⟨h2.symm, hm, hu, hv, isWord_of_coeff (x := ξ.start) ?_ ξ.left_eq ξ.right_eq⟩
      rw [coeff_wordMap_append hu hv hm]
      exact one_ne_zero
    by_cases hL : IsWord ξ.start (u ++ v) ξ.stop ∧ coeff (wordMap (u ++ v)) ξ.elem ≠ 0
    · obtain ⟨hword, hc⟩ := hL
      rw [incl_apply, if_pos hword, coeff_wordMap_eq_one hc]
      obtain ⟨z, hu, hv⟩ := hword.split
      have hc' := hc
      rw [wordMap_append] at hc'
      obtain ⟨p, q, hp, hq, hpq⟩ := exists_mul_of_coeff_ne_zero hc'
      obtain ⟨h1, -, h2, h3, -, -⟩ := of_mul_eq_some hpq
      have hpr : p.right = z.compl := right_of_coeff hu.1 hp (h2.symm.trans ξ.left_eq)
      let η : DualBasis m k S := ⟨ξ.start, z, p, h2.symm.trans ξ.left_eq, hpr, u, hu, hp⟩
      let ζ : DualBasis m k S :=
        ⟨z, ξ.stop, q, h1.symm.trans hpr, h3.symm.trans ξ.right_eq, v, hv, hq⟩
      have hval : cut ξ (η, ζ) = 1 := by
        rw [cut_apply, mul_def, mulHom_basisElem]
        change coeff (ofOption (mul p q)) ξ.elem = 1
        rw [hpq, ofOption, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]
      rw [Finset.sum_eq_single (η, ζ)]
      · rw [hval, one_mul, incl_apply, incl_apply, if_pos hu, if_pos hv,
          coeff_wordMap_eq_one hp, coeff_wordMap_eq_one hq, one_mul]
      · intro r hr hne
        by_contra h0
        obtain ⟨g1, g2, g3, g4, -⟩ := hterm r hr (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
          (right_ne_zero_of_mul (right_ne_zero_of_mul h0))
        have e1 : r.1 = η := DualBasis.ext (eq_of_coeff g3 hp (g1.trans h2))
        refine hne (Prod.ext e1 (DualBasis.ext (eq_of_coeff g4 hq ?_)))
        rw [← (of_mul_eq_some g2).1, e1]
        exact h1
      · intro h0
        rw [Finsupp.notMem_support_iff.1 h0] at hval
        exact absurd hval zero_ne_one
    · have hz : incl ξ (u ++ v) = 0 := by
        rw [incl_apply]
        split_ifs with hw
        · exact by_contra fun h => hL ⟨hw, h⟩
        · rfl
      rw [hz, eq_comm]
      refine Finset.sum_eq_zero fun q hq => by_contra fun h0 => hL ?_
      obtain ⟨-, g2, g3, g4, g5⟩ := hterm q hq (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
        (right_ne_zero_of_mul (right_ne_zero_of_mul h0))
      exact ⟨g5, by rw [coeff_wordMap_append g3 g4 g2]; exact one_ne_zero⟩

/-- The dual basis represents the algebra of the complementary states. -/
theorem represents_retraction :
    Represents (retraction m k S) cut (DualBasis.elem : DualBasis m k S → DualElement m k S) where
  graded := isGraded_retraction
  splits := splits_retraction
  injective _ _ h := DualBasis.ext h
  ends ξ := ⟨ξ.left_eq, ξ.right_eq⟩
  cut_apply ξ p := by
    rw [cut_apply]
    refine ⟨mul_of_coeff, fun h => ?_⟩
    rw [mul_def, mulHom_basisElem, h, ofOption, coeff_eq, toFinsupp_basisElem,
      Finsupp.single_eq_same]
    exact one_ne_zero
  dual_apply := dual_apply
  incl_apply ξ w h := by
    classical
    change incl ξ w = _
    rw [incl_apply, if_pos (show IsWord ξ.start w ξ.stop from h)]
    rfl
  exists_pt e e' w p hw hc hl hr := ⟨⟨e, e', p, hl, hr, w, hw, hc⟩, rfl⟩

end DualBasis

end BorderedKnot.Duality
