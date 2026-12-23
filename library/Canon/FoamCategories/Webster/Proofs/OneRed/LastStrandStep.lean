/-
The resolution of a violated part, one black strand at a time.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.LastStrand
import Canon.FoamCategories.Webster.Proofs.OneRed.ResolvedCone
import Canon.FoamCategories.Webster.Proofs.OneRed.ResolvedTransfer
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedCorner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandGraded

/-!
# Violated diagrams when a black strand is added beside one red strand

The diagrams into a triple that factor through violated ones, once a black strand `j` is added at
the right end, are those of the shorter triple and the multiples of the cycle word from the triple
with `j` at the left end. As the relations of a last strand are independent, when the first are
resolved so are all of them, in one step more.

## Main definitions

* `FloerLinks.Webster.OneRed.violatedPart`: the violated diagrams into a triple.
* `FloerLinks.Webster.OneRed.rightPart`: those of the shorter triple, beside the new strand.

## Main statements

* `FloerLinks.Webster.OneRed.mem_span_addRight`,
  `FloerLinks.Webster.OneRed.eq_zero_of_sum_addRight_eq_zero`: a basis over the insertion.
* `FloerLinks.Webster.OneRed.violatedPart_extend`: the violated part with one strand more.
* `FloerLinks.Webster.OneRed.isResolved_violatedPart_extend`: one step more with one strand more.
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.IsCrossingFamily (strandSpan cycleProd shorterSpan)
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) {μ : I →₀ ℕ}

/-- The diagrams into a triple that factor through violated triples. -/
def violatedPart (z : Triple μ 1) : Set (Canon.StendhalAlgebra P lam μ) :=
  {r | e P lam z * r = r ∧ ofStendhal P lam μ r = 0}

variable (j : I)

/-- The violated diagrams into a triple, beside one black strand on the right. -/
def rightPart (K : Set (Canon.StendhalAlgebra P lam μ)) :
    Submodule k (Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)) :=
  Submodule.span k {r | ∃ a ∈ K, ∃ u,
    r = (addRight P lam μ j : Canon.StendhalAlgebra P lam μ →ₗ[k] _) a * u}

variable {P lam j}

/-- A diagram of the shorter triple times any other. -/
theorem addRight_mul_mem {K : Set (Canon.StendhalAlgebra P lam μ)}
    {a : Canon.StendhalAlgebra P lam μ} (ha : a ∈ K)
    (u : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)) :
    addRight P lam μ j a * u ∈ rightPart P lam j K :=
  Submodule.subset_span ⟨a, ha, u, rfl⟩

/-- It is stable on the right. -/
theorem mul_mem_rightPart {K : Set (Canon.StendhalAlgebra P lam μ)}
    {r : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)} (hr : r ∈ rightPart P lam j K)
    (s : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)) :
    r * s ∈ rightPart P lam j K := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨a, ha, u, rfl⟩ := hr
    exact Submodule.subset_span ⟨a, ha, u * s, mul_assoc _ _ _⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- A diagram of the shorter triple, with the new strand first, read from the right. -/
theorem tripleRev_extend_tripleRev (w : Triple μ 1) :
    tripleRev ((lastStrand lam μ j).extend (tripleRev w)) = consTriple j w :=
  Triple.ext (by
    show ((lastStrand lam μ j).extend (tripleRev w)).1.reverse = _
    rw [AddsLastStrand.extend_val, consTriple_val]
    simp [tripleRev])

/-- The unit absorbs the triples that end in the new strand, also from the left. -/
theorem e_extend_mul_unit (z : Triple μ 1) :
    e P lam ((lastStrand lam μ j).extend z) *
        (rightPlacement lam μ j).unit P =
      e P lam ((lastStrand lam μ j).extend z) := by
  rw [← addRight_e, ← addRight_one, ← map_mul, mul_one]

/-- Coefficients multiplied from the left. -/
theorem evalB_mapRange_mul {y : Triple (μ + Finsupp.single j 1) 1}
    (b : Canon.StendhalAlgebra P lam μ)
    (F : ℕ →₀ ((lastStrand lam μ j).lengths y → Canon.StendhalAlgebra P lam μ)) :
    (lastStrand lam μ j).evalB P y
        (F.mapRange (fun v d => b * v d) (funext fun _ => mul_zero _)) =
      addRight P lam μ j b * (lastStrand lam μ j).evalB P y F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F F' hF hF' =>
    rw [Finsupp.mapRange_add (fun _ _ => funext fun _ => mul_add _ _ _), map_add, map_add,
      mul_add, hF, hF']
  | single c v =>
    rw [Finsupp.mapRange_single, AddsLastStrand.evalB_single, AddsLastStrand.evalB_single,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [map_mul, mul_assoc]
      rfl

/-- **Every diagram into an extended triple is spanned over the smaller algebra.** -/
theorem mem_span_addRight (w : Triple μ 1)
    (r : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1))
    (hr : e P lam ((lastStrand lam μ j).extend w) * r = r) :
    r ∈ Submodule.span k {s | ∃ (i : Σ y : Triple (μ + Finsupp.single j 1) 1,
        ℕ × (lastStrand lam μ j).lengths y) (a : Canon.StendhalAlgebra P lam μ),
      e P lam w * a = a ∧ a * e P lam ((lastStrand lam μ j).inner i.1 i.2.2) = a ∧
        s = (addRight P lam μ j : Canon.StendhalAlgebra P lam μ →ₗ[k] _) a *
          (x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1) ^ i.2.1 *
            cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) i.2.2 *
              e P lam i.1)} := by
  rw [← hr, ← mul_one (e P lam _ * r), ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
  refine sum_mem fun y _ => ?_
  obtain ⟨G, hG, hGr⟩ := (lastStrand lam μ j).exists_evalB_eq (P := P) y r
  rw [show e P lam ((lastStrand lam μ j).extend w) * r * e P lam y =
      addRight P lam μ j (e P lam w) * (lastStrand lam μ j).evalB P y G by
    rw [hGr, addRight_e, ← mul_assoc, ← mul_assoc, e_extend_mul_unit],
    ← G.sum_single, map_finsuppSum, Finsupp.mul_sum]
  refine sum_mem fun c _ => ?_
  simp only [AddsLastStrand.evalB_single, Finset.mul_sum]
  refine sum_mem fun d _ => Submodule.subset_span ⟨⟨y, c, d⟩, e P lam w * G c d, ?_, ?_, ?_⟩
  · rw [← mul_assoc, StendhalAlgebra.e_mul_self]
  · rw [mul_assoc, hG.1 c d]
  · show _ = addRight P lam μ j (e P lam w * G c d) * _
    rw [map_mul]
    exact (mul_assoc _ _ _).symm

/-- **The spanning diagrams are independent over the smaller algebra.** -/
theorem eq_zero_of_sum_addRight_eq_zero
    (S : Finset (Σ y : Triple (μ + Finsupp.single j 1) 1, ℕ × (lastStrand lam μ j).lengths y))
    (F : (Σ y : Triple (μ + Finsupp.single j 1) 1, ℕ × (lastStrand lam μ j).lengths y) →
      Canon.StendhalAlgebra P lam μ)
    (hF : ∀ i, F i * e P lam ((lastStrand lam μ j).inner i.1 i.2.2) = F i)
    (h0 : ∑ i ∈ S, (addRight P lam μ j : Canon.StendhalAlgebra P lam μ →ₗ[k] _) (F i) *
      (x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1) ^ i.2.1 *
        cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) i.2.2 *
          e P lam i.1) = 0) :
    ∀ i ∈ S, F i = 0 := by
  rintro ⟨y, c, d⟩ hi
  let T := S.preimage (Sigma.mk y) sigma_mk_injective.injOn
  let G : ℕ →₀ ((lastStrand lam μ j).lengths y → Canon.StendhalAlgebra P lam μ) :=
    ∑ q ∈ T, Finsupp.single q.1 (Pi.single q.2 (F ⟨y, q⟩))
  have hG : ∀ c' d', G c' d' = if (c', d') ∈ T then F ⟨y, c', d'⟩ else 0 := fun c' d' => by
    simp only [G, Finsupp.finsetSum_apply, Finset.sum_apply]
    rw [← Finset.sum_ite_eq' T (c', d') fun q => F ⟨y, q⟩]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨c₁, d₁⟩ := q
    by_cases h1 : c₁ = c'
    · subst h1
      by_cases h2 : d₁ = d'
      · subst h2; simp
      · simp [h2]
    · simp [h1, Finsupp.single_eq_of_ne (Ne.symm h1)]
  have hmem : G ∈ (lastStrand lam μ j).coeffs P y := ⟨fun c' d' => by
    rw [hG]; split_ifs
    exacts [hF ⟨y, c', d'⟩, zero_mul _], fun hp => absurd hp (by simp)⟩
  have hev : (lastStrand lam μ j).evalB P y G = 0 := by
    rw [← zero_mul (e P lam y), ← h0, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      ((Finset.sum_preimage (Sigma.mk y) S sigma_mk_injective.injOn _ fun i _ hi' => ?_))
    · rw [(lastStrand lam μ j).evalB_single,
        Finset.sum_eq_single q.2 (fun d' _ hd => by simp [hd]) (by simp), Pi.single_eq_same]
      simp only [mul_assoc, StendhalAlgebra.e_mul_self]
      rfl
    · obtain ⟨y', q⟩ := i
      have : y' ≠ y := fun e' => hi' ⟨e' ▸ q, by subst e'; rfl⟩
      simp [mul_assoc, StendhalAlgebra.e_mul_of_ne P lam this]
  have := congrFun (Finsupp.ext_iff.1 ((lastStrand lam μ j).evalB_eq_zero hmem hev) c) d
  rwa [hG, if_pos (Finset.mem_preimage.2 hi)] at this

/-- A diagram through a violated triple in which the new strand stays comes from the shorter
triple. -/
theorem e_extend_mul_mem_rightPart (z : Triple μ 1)
    {y : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)}
    (hy : y ∈ (lastStrand lam μ j).innerViolated P) :
    e P lam ((lastStrand lam μ j).extend z) * y ∈
      rightPart P lam j (violatedPart P lam z) := by
  set h := lastStrand lam μ j
  induction hy using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | mem y hy =>
    obtain ⟨-, c, u, s, hu, hc, rfl⟩ := hy
    have hcu : e P lam (h.extend z) * (c * e P lam u * s) = e P lam (h.extend z) *
        (c * ((rightPlacement lam μ j).unit P * e P lam u) * s) := by
      have hce : e P lam (h.extend z) * c =
          e P lam (h.extend z) * (c * (rightPlacement lam μ j).unit P) := by
        rw [(h.commute_unit_of_mem hc).eq, ← mul_assoc, e_extend_mul_unit]
      conv_lhs => rw [← mul_assoc, ← mul_assoc, hce]
      simp only [mul_assoc]
    rw [hcu]
    by_cases hlast : u.1.getLast? = some (some j)
    swap
    · rw [h.unit_mul_e_eq_zero hlast]
      simp
    obtain ⟨w, rfl⟩ := h.exists_extend hlast
    have hw : w.IsViolated := by
      obtain ⟨i, l, hl⟩ := hu
      rw [h.extend_val] at hl
      rcases hw : w.1 with _ | ⟨a, l'⟩
      · have := w.length_eq
        simp [hw] at this
      · rw [hw] at hl
        simp only [List.cons_append, List.cons.injEq] at hl
        exact ⟨i, l', by rw [hw, hl.1]⟩
    obtain ⟨f, hf, -⟩ := h.exists_attach_eq hc
    rw [← mul_assoc c, ← hf, h.attach_mul_e_extend, h.attach_eq_sum _ subset_rfl,
      Finset.sum_mul, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [Finsupp.mapRange_apply, mul_assoc, ← mul_assoc, ← addRight_e]
    show addRight P lam μ j (e P lam z) * addRight P lam μ j (f i * e P lam w) * _ ∈ _
    rw [← map_mul]
    refine addRight_mul_mem (K := violatedPart P lam z)
      ⟨by rw [← mul_assoc, StendhalAlgebra.e_mul_self], ?_⟩ _
    rw [map_mul, map_mul,
      show ofStendhal P lam μ (e P lam w) = 0 from
        TensorProductAlgebra.e_eq_zero_of_isViolated P lam hw, mul_zero, mul_zero]

/-- The shorter violated part stays violated. -/
theorem rightPart_le_violatedPart (z : Triple μ 1)
    {r : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)}
    (hr : r ∈ rightPart P lam j (violatedPart P lam z)) :
    r ∈ violatedPart P lam ((lastStrand lam μ j).extend z) := by
  induction hr using Submodule.span_induction with
  | zero => exact ⟨mul_zero _, map_zero _⟩
  | add a b _ _ ha hb => exact ⟨by rw [mul_add, ha.1, hb.1], by rw [map_add, ha.2, hb.2, add_zero]⟩
  | smul c a _ ha => exact ⟨by rw [mul_smul_comm, ha.1], by rw [map_smul, ha.2, smul_zero]⟩
  | mem r hr =>
    obtain ⟨a, ⟨ha, ha'⟩, u, rfl⟩ := hr
    refine ⟨?_, ?_⟩
    · show _ * (addRight P lam μ j a * u) = addRight P lam μ j a * u
      rw [← mul_assoc, ← addRight_e, ← map_mul, ha]
    · show ofStendhal P lam _ (addRight P lam μ j a * u) = 0
      rw [map_mul, show ofStendhal P lam _ (addRight P lam μ j a) = 0 from
        ((rightPlacement lam μ j).quotientHom_ofStendhal P
          (hπ := (lastStrand lam μ j).isViolated_place) a).symm.trans
          ((congrArg _ ha').trans (map_zero _)), zero_mul]

/-- The diagrams of the shorter triple have no coefficients. -/
theorem coord_eq_zero_of_mem_rightPart {z : Triple μ 1}
    (y : Triple (μ + Finsupp.single j 1) 1)
    {r : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)}
    (hr : r ∈ rightPart P lam j (violatedPart P lam z)) :
    (lastStrand lam μ j).coord P y r = 0 := by
  induction hr using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | mem r hr =>
    obtain ⟨a, ⟨-, ha⟩, u, rfl⟩ := hr
    show (lastStrand lam μ j).coord P y
      ((rightPlacement lam μ j).hom P a * u) = 0
    rw [AddsLastStrand.coord_hom_mul]
    refine Finsupp.ext fun c => funext fun d => ?_
    show ofStendhal P lam μ a * _ = 0
    rw [ha, zero_mul]

/-- Powers of the dot of the first strand past the long cycle word. -/
theorem cycleProd_mul_x_pow_sub_mem (w : Triple μ 1) : ∀ c : ℕ,
    (cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) *
          x P lam (μ + Finsupp.single j 1) 0 ^ c -
        x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1) ^ c *
          cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)) *
      e P lam (consTriple j w) ∈ (lastStrand lam μ j).innerViolated P
  | 0 => by simp
  | c + 1 => by
    set h := lastStrand lam μ j
    set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)
    set u := e P lam (consTriple j w)
    set x₀ := x P lam (μ + Finsupp.single j 1) 0
    set xn := x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1)
    have h1 : (W * x₀ - xn * W) * u ∈ h.innerViolated P := by
      have := cycleProd_mul_x_sub_mem (P := P) (lam := lam) (ν := μ + Finsupp.single j 1)
        (le_refl (KLR.size μ + 1)) 0
      rw [Nat.sub_self, if_pos rfl] at this
      exact mul_e_mem_innerViolated h this (isViolated_consTriple w)
    have e1 : (W * x₀ ^ (c + 1) - xn ^ (c + 1) * W) * u =
        1 * ((W * x₀ ^ c - xn ^ c * W) * u) * x₀ + xn ^ c * ((W * x₀ - xn * W) * u) * 1 := by
      have hu : x₀ * u = u * x₀ := StendhalAlgebra.x_mul_e P lam _ _
      simp only [one_mul, mul_one, pow_succ, sub_mul, mul_sub, mul_assoc, hu]
      abel
    rw [e1]
    exact add_mem (h.mul_mem_innerViolated (cycleProd_mul_x_pow_sub_mem w c) (one_mem _) _)
      (h.mul_mem_innerViolated h1
        (pow_mem (IsCrossingFamily.le_strandSpan _ (x_mem_dotAlgebra _)) c) 1)

/-- Left coefficients past the long cycle word are right ones. -/
theorem cycleProd_mul_addLeft_mul_sub_mem (b : Canon.StendhalAlgebra P lam μ) (w : Triple μ 1)
    (c : ℕ) :
    (cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) *
          addLeft P lam μ j b * x P lam (μ + Finsupp.single j 1) 0 ^ c -
        addRight P lam μ j b * x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1) ^ c *
          cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)) *
      e P lam (consTriple j w) ∈ (lastStrand lam μ j).innerViolated P := by
  set h := lastStrand lam μ j
  set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)
  set u := e P lam (consTriple j w)
  set x₀ := x P lam (μ + Finsupp.single j 1) 0
  set xn := x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1)
  have hu : u * x₀ ^ c = x₀ ^ c * u := by
    exact (Commute.pow_right (show Commute u x₀ from (StendhalAlgebra.x_mul_e P lam _ _).symm) c).eq
  have e1 : (W * addLeft P lam μ j b * x₀ ^ c - addRight P lam μ j b * xn ^ c * W) * u =
      1 * ((W * addLeft P lam μ j b - addRight P lam μ j b * W) * u) * x₀ ^ c +
        addRight P lam μ j b * ((W * x₀ ^ c - xn ^ c * W) * u) * 1 := by
    simp only [one_mul, mul_one, sub_mul, mul_sub, mul_assoc, hu]
    abel
  rw [e1]
  exact add_mem (h.mul_mem_innerViolated (cycleProd_mul_addLeft_sub_mem b w) (one_mem _) _)
    (h.mul_mem_innerViolated (cycleProd_mul_x_pow_sub_mem w c) (h.hom_mem_strandSpan le_rfl (by
      rw [strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]; trivial)) 1)

/-- **The violated part with one strand more.** -/
theorem violatedPart_extend (z : Triple μ 1) :
    violatedPart P lam ((lastStrand lam μ j).extend z) =
      {r | ∃ a ∈ (rightPart P lam j (violatedPart P lam z) :
          Set (Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1))),
        ∃ v, e P lam (consTriple j z) * v = v ∧
          r = a + cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1)
            (KLR.size μ + 1) * e P lam (consTriple j z) * v} := by
  set h := lastStrand lam μ j
  set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)
  set θ := W * e P lam (consTriple j z)
  refine Set.ext fun r => ⟨fun hr => ?_, ?_⟩
  swap
  · rintro ⟨a, ha, v, -, rfl⟩
    obtain ⟨ha1, ha2⟩ := rightPart_le_violatedPart z ha
    refine ⟨?_, ?_⟩
    · rw [mul_add, ha1, ← mul_assoc, ← mul_assoc,
        show e P lam (h.extend z) * W * e P lam (consTriple j z) = θ by
          rw [mul_assoc, cycleProd_mul_e_consTriple, ← mul_assoc, StendhalAlgebra.e_mul_self]
          exact (cycleProd_mul_e_consTriple z).symm]
    · rw [map_add, ha2, zero_add, map_mul, map_mul,
        show ofStendhal P lam _ (e P lam (consTriple j z)) = 0 from
          TensorProductAlgebra.e_eq_zero_of_isViolated P lam (isViolated_consTriple z),
        mul_zero, zero_mul]
  suffices key : ∀ a y, y ∈ Ideal.span {y : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1) |
        ∃ u b, Triple.IsViolated u ∧ y = e P lam u * b} →
      e P lam (h.extend z) * (a * y) ∈
        rightPart P lam j (violatedPart P lam z) ⊔ LinearMap.range (LinearMap.mulLeft k θ) by
    have := key 1 r (AddsLastStrand.mem_span_violated hr.2)
    rw [one_mul, hr.1, Submodule.mem_sup] at this
    obtain ⟨a, ha, _, ⟨v, rfl⟩, hv⟩ := this
    refine ⟨a, ha, e P lam (consTriple j z) * v, by rw [← mul_assoc, StendhalAlgebra.e_mul_self],
      ?_⟩
    rw [← hv]
    show a + W * e P lam (consTriple j z) * v =
      a + W * e P lam (consTriple j z) * (e P lam (consTriple j z) * v)
    rw [← mul_assoc (W * _), mul_assoc W _ (e P lam _), StendhalAlgebra.e_mul_self]
  intro a y hy
  induction hy using Submodule.span_induction generalizing a with
  | zero => simp
  | add y y' _ _ hy hy' => rw [mul_add, mul_add]; exact add_mem (hy a) (hy' a)
  | smul c y _ hy => rw [smul_eq_mul, ← mul_assoc a]; exact hy _
  | mem y hy =>
    obtain ⟨u, b, hu, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_lastCycle h.size_eq a
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum_mem fun d hd => ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)) with hlt | rfl
    · refine Submodule.mem_sup_left (e_extend_mul_mem_rightPart z ?_)
      rw [mul_assoc (c d), ← mul_assoc (cycleProd _ _ d), cycleProd_mul_e]
      exact Submodule.subset_span ⟨by omega, c d, _,
        cycleProd (tau P lam _) (KLR.size μ + 1) d * b,
        AddsLastStrand.isViolated_cycleTriple h.size_eq hlt hu, hc d, by simp only [mul_assoc]⟩
    obtain ⟨i, l, hl⟩ := hu
    set n := KLR.size μ + 1 with hn
    have hu' : e P lam (h.extend z) * (c n * W * (e P lam u * b)) =
        e P lam (h.extend z) * (c n * (rightPlacement lam μ j).unit P) * (W * e P lam u) * b := by
      rw [(h.commute_unit_of_mem (hc n)).eq, ← mul_assoc (e P lam (h.extend z))
        ((rightPlacement lam μ j).unit P), e_extend_mul_unit]
      simp only [mul_assoc]
      rfl
    rw [hu']
    have hcyc : (cycleTriple n n u).1 = l ++ [some i] := by
      have hlen := u.length_eq
      rw [hl, List.length_cons, size_add_single] at hlen
      simpa using cycleTriple_split n u [] l [] (some i) (by simpa using hl)
        (Nat.add_right_cancel hlen) (by simp)
    rcases eq_or_ne i j with rfl | hne
    swap
    · rw [cycleProd_mul_e, mul_assoc (e P lam _), mul_assoc (c n), ← mul_assoc
          ((rightPlacement lam μ j).unit P) (e P lam _),
        h.unit_mul_e_eq_zero (show (cycleTriple n n u).1.getLast? ≠ some (some j) by
          rw [hcyc]; simpa using hne)]
      simp
    obtain ⟨w, rfl⟩ := exists_consTriple hl
    obtain ⟨f, hf, -⟩ := h.exists_attach_eq (hc n)
    rw [← hf, h.attach_eq_sum _ subset_rfl, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun m _ => ?_
    set xn := x P lam (μ + Finsupp.single i 1) n
    set x₀ := x P lam (μ + Finsupp.single i 1) 0
    have hmem := h.mul_mem_innerViolated
      (cycleProd_mul_addLeft_mul_sub_mem (P := P) (lam := lam) (j := i) (e P lam z * f m) w m)
      (one_mem _) b
    have e1 : e P lam (h.extend z) * (addRight P lam μ i (f m) * xn ^ m) *
        (W * e P lam (consTriple i w)) * b =
        θ * (addLeft P lam μ i (e P lam z * f m) * x₀ ^ m * e P lam (consTriple i w) * b) -
          e P lam (h.extend z) * (1 * ((W * addLeft P lam μ i (e P lam z * f m) * x₀ ^ m -
            addRight P lam μ i (e P lam z * f m) * xn ^ m * W) *
              e P lam (consTriple i w)) * b) := by
      have hL : θ * addLeft P lam μ i (e P lam z * f m) =
          e P lam (h.extend z) * (W * addLeft P lam μ i (e P lam z * f m)) := by
        rw [map_mul, ← mul_assoc, ← mul_assoc W, addLeft_e, ← mul_assoc (e P lam _) (W * _),
          cycleProd_mul_e_consTriple, ← mul_assoc (e P lam _) (e P lam _),
          StendhalAlgebra.e_mul_self, mul_assoc W, StendhalAlgebra.e_mul_self,
          cycleProd_mul_e_consTriple]
      have hR : e P lam (h.extend z) * addRight P lam μ i (e P lam z * f m) =
          e P lam (h.extend z) * addRight P lam μ i (f m) := by
        rw [map_mul, addRight_e, ← mul_assoc, StendhalAlgebra.e_mul_self]
      simp only [← mul_assoc] at hL ⊢
      simp only [hL, mul_one, mul_sub, sub_mul, ← mul_assoc, hR, sub_sub_cancel]
    show e P lam (h.extend z) * (addRight P lam μ i (f m) * xn ^ m) * _ * b ∈ _
    rw [e1]
    exact sub_mem (Submodule.mem_sup_right ⟨_, rfl⟩)
      (Submodule.mem_sup_left (e_extend_mul_mem_rightPart z hmem))

/-- **The relations in the coefficients of a diagram read from the right.** -/
theorem exists_coord_eq_relationMap (y : Triple (μ + Finsupp.single j 1) 1) :
    ∀ F ∈ (lastStrand lam μ j).coeffs P y, ∃ H,
      (∀ c, H c ∈ (lastStrand lam μ j).quotientCoeffs P (tripleRev y)) ∧
      (lastStrand lam μ j).coord P (tripleRev y)
          (cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) *
            revFlip (μ + Finsupp.single j 1) P lam
              ((lastStrand lam μ j).evalB P y F)) =
        (lastStrand lam μ j).relationMap P (tripleRev y) H ∧
      (H = 0 → ∀ c d, ofStendhal P lam μ (revFlip μ P lam (F c d)) = 0) := by
  set h := lastStrand lam μ j
  set y' := tripleRev y with hy'
  set n := KLR.size μ + 1 with hn
  intro F hF
  have hpos : ∀ d : h.lengths y, ∃ A B, y'.1 = B ++ some j :: A ∧ B.length = d ∧
      (h.inner y d).1 = A.reverse ++ B.reverse := fun d => by
    obtain ⟨A, B, hz, -, hB, hin, -⟩ := h.exists_split y d
    exact ⟨A.reverse, B.reverse, by simp [hy', tripleRev, hz], by simp [hB], by simp [hin]⟩
  have hσ : ∀ d : h.lengths y, n - d ∈ h.lengths y' := fun d => by
    obtain ⟨A, B, hy'v, hB, -⟩ := hpos d
    exact (h.sub_mem_lengths (by simp) y' (a := d) (by simp [hy'v, hB])).2
  have hσ' : ∀ d : h.lengths y', n - d ∈ h.lengths y := fun d => by
    obtain ⟨A, B, hz, -, hB, -, -⟩ := h.exists_split y' d
    refine (h.sub_mem_lengths (by simp) y (a := d) ?_).2
    rw [show y = tripleRev y' by simp [hy']]
    simp [tripleRev, hz, hB]
  let σ : h.lengths y ≃ h.lengths y' :=
    { toFun := fun d => ⟨n - d, hσ d⟩
      invFun := fun d => ⟨n - d, hσ' d⟩
      left_inv := fun d => Subtype.ext (by have := h.le_of_mem_lengths d; simp [hn]; omega)
      right_inv := fun d => Subtype.ext (by have := h.le_of_mem_lengths d; simp [hn]; omega) }
  choose ε hε hflip using fun d : h.lengths y =>
    revFlip_cycleProd_mul_e (P := P) (lam := lam) (ν := μ + Finsupp.single j 1) (d := d)
      (by have := h.le_of_mem_lengths d; rw [size_add_single]; omega) y
  rw [size_add_single] at hflip
  let Λ : (h.lengths y → Canon.StendhalAlgebra P lam μ) →ₗ[k]
      (h.lengths y' → TensorProductAlgebra P lam μ) :=
    LinearMap.pi fun d => ε (σ.symm d) • ((ofStendhal P lam μ).toLinearMap ∘ₗ
      (revFlip μ P lam).toLinearMap ∘ₗ LinearMap.proj (σ.symm d))
  refine ⟨Finsupp.mapRange.linearMap Λ F, fun c d => ?_, ?_, fun h0 c d => ?_⟩
  · obtain ⟨A, B, hy'v, hB, hin⟩ := hpos (σ.symm d)
    have hinner : h.inner y' d = tripleRev (h.inner y (σ.symm d)) := by
      refine Triple.ext ?_
      have hd : (d : ℕ) = n - (σ.symm d : ℕ) := by
        conv_lhs => rw [← σ.apply_symm_apply d]
        rfl
      rw [(h.getElem?_position y' d).2, show KLR.size μ + 1 - (d : ℕ) = B.length by
        have := h.le_of_mem_lengths (σ.symm d); omega, hy'v,
        List.eraseIdx_append_of_length_le le_rfl]
      simp [tripleRev, hin]
    show (ε (σ.symm d) • ofStendhal P lam μ (revFlip μ P lam (F c (σ.symm d)))) * _ = _
    conv_rhs => rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    show _ = ε (σ.symm d) • ofStendhal P lam μ (revFlip μ P lam (F c (σ.symm d)))
    rw [smul_mul_assoc]
    congr 1
    rw [hinner, TensorProductAlgebra.e, ← revFlip_e, ← map_mul, ← map_mul, hF.1 c]
  swap
  · have := congrFun (Finsupp.ext_iff.1 h0 c) (σ d)
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Λ, LinearMap.pi_apply,
      σ.symm_apply_apply, LinearMap.smul_apply] at this
    exact (smul_eq_zero.1 this).resolve_left (hε d)
  clear hF
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F F' hF hF' => simp only [map_add, mul_add, hF, hF']
  | single c v =>
    rw [h.evalB_single, map_sum, Finset.mul_sum, map_sum, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, h.relationMap_single]
    refine Fintype.sum_equiv σ _ _ fun d => ?_
    obtain ⟨A, B, hy'v, hB, -⟩ := hpos d
    have hdn : (d : ℕ) ≤ n := h.le_of_mem_lengths d
    obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P lam hdn y' B A (some j) hy'v hB
    obtain ⟨w, rfl⟩ := exists_consTriple (l := B ++ A) hz'
    set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) n n
    set G := cycleProd (tauFromRight P lam (μ + Finsupp.single j 1) n) n d * e P lam y'
    have hG : e P lam (consTriple j w) * G = G := by
      rw [← mul_assoc, ← he, mul_assoc, StendhalAlgebra.e_mul_self]
    set b := revFlip μ P lam (v d)
    set x₀ := x P lam (μ + Finsupp.single j 1) 0
    set xn := x P lam (μ + Finsupp.single j 1) n
    have hterm : revFlip (μ + Finsupp.single j 1) P lam
        ((rightPlacement lam μ j).hom P (v d) *
          (xn ^ c * cycleProd (tau P lam (μ + Finsupp.single j 1)) n d * e P lam y)) =
        ε d • (addLeft P lam μ j b * x₀ ^ c * G) := by
      have hx : revFlip (μ + Finsupp.single j 1) P lam xn = x₀ := by
        rw [revFlip_x (by rw [size_add_single]; omega), size_add_single, Nat.sub_self]
      rw [mul_assoc (xn ^ c), map_mul, map_mul, map_pow, hx, hflip d, mul_smul_comm,
        mul_smul_comm, mul_assoc, addLeft_apply, revFlip_revFlip]
      rfl
    have hrel : h.relation P y' (σ d) = W * G := by
      show W * cycleProd (tauFromRight P lam _ n) n (n - (n - (d : ℕ))) * e P lam y' = _
      rw [show n - (n - (d : ℕ)) = d by omega, mul_assoc]
    have hval : W * (addLeft P lam μ j b * x₀ ^ c * G) =
        (1 * ((W * addLeft P lam μ j b * x₀ ^ c - addRight P lam μ j b * xn ^ c * W) *
          e P lam (consTriple j w)) * G) +
          (rightPlacement lam μ j).hom P b *
            (xn ^ c * h.relation P y' (σ d)) := by
      rw [one_mul, mul_assoc _ (e P lam _) G, hG, hrel, sub_mul]
      show _ = _ + addRight P lam μ j b * _
      simp only [mul_assoc]
      abel
    rw [hterm, mul_smul_comm, map_smul, hval, map_add,
      h.coord_innerViolated y'
        (h.mul_mem_innerViolated (cycleProd_mul_addLeft_mul_sub_mem b w c) (one_mem _) G),
      zero_add, h.coord_hom_mul, h.coord_x_pow_mul (by simp), h.scale_iterate_mapDomain]
    simp only [Λ, LinearMap.pi_apply, σ.symm_apply_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply]
    rw [show h.scale P y' (ε d • ofStendhal P lam μ b) (h.coord P y' (h.relation P y' (σ d))) =
      ε d • h.scale P y' (ofStendhal P lam μ b) (h.coord P y' (h.relation P y' (σ d))) from
        map_smul (h.scaleBy P y' _) _ _,
      show (Finsupp.mapDomain Nat.succ)^[c] = ⇑((Finsupp.lmapDomain
        (h.lengths y' → TensorProductAlgebra P lam μ) k Nat.succ) ^ c) from
        (Module.End.coe_pow (Finsupp.lmapDomain
          (h.lengths y' → TensorProductAlgebra P lam μ) k Nat.succ) c).symm, map_smul]

/-- **One strand more.** If the violated part at a triple is resolved in `n` steps, the one at the
triple with a strand more at the right is resolved in `n + 1` steps by the summands of the first
extended and by those with the new strand first, shifted by the weight of the cycle. -/
theorem isResolved_violatedPart_extend {z : Triple μ 1} {n : ℕ}
    {S : ℕ → Triple μ 1 → ℤ → Prop}
    (hR : IsResolved (e P lam) (StendhalAlgebra.degreePiece P lam μ) n S (fun _ : Unit => 0)
      (asColumn (violatedPart P lam z))) :
    IsResolved (e P lam) (StendhalAlgebra.degreePiece P lam (μ + Finsupp.single j 1)) (n + 1)
      (fun p t c => (∃ s, p < n ∧ (lastStrand lam μ j).extend s = t ∧ S p s c) ∨
        (p = 0 ∧ t = consTriple j z ∧
          c = D.d j * QuantumGroup.HighestWeightTensor.strandWeight D lam z.1 j) ∨
        ∃ q s, p = q + 1 ∧ consTriple j s = t ∧
          S q s (c - D.d j * QuantumGroup.HighestWeightTensor.strandWeight D lam z.1 j))
      (fun _ : Unit => 0) (asColumn (violatedPart P lam ((lastStrand lam μ j).extend z))) := by
  set h := lastStrand lam μ j
  set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)
  set δ : ℤ := D.d j * QuantumGroup.HighestWeightTensor.strandWeight D lam z.1 j
  let flip : ∀ ν : I →₀ ℕ, Canon.StendhalAlgebra P lam ν ≃ₐ[k] Canon.StendhalAlgebra P lam ν :=
    fun ν => AlgEquiv.ofAlgHom (revFlip ν P lam) (revFlip ν P lam)
      (AlgHom.ext revFlip_revFlip) (AlgHom.ext revFlip_revFlip)
  have hmap : ∀ {S' : ℕ → Triple μ 1 → ℤ → Prop} {K : Set (Canon.StendhalAlgebra P lam μ)},
      IsResolved (e P lam) (StendhalAlgebra.degreePiece P lam μ) n S' (fun _ : Unit => 0)
          (asColumn K) →
        IsResolved (e P lam) (StendhalAlgebra.degreePiece P lam (μ + Finsupp.single j 1)) n
          (fun p t c => ∃ s, h.extend s = t ∧ S' p s c) (fun _ : Unit => 0)
          (asColumn (rightPart P lam j K : Set _)) := fun hS => by
    have h' := hS.map
      (φ := (addRight P lam μ j : Canon.StendhalAlgebra P lam μ →ₗ[k] _)) (ext := h.extend)
      (map_mul (addRight P lam μ j)) (fun w => addRight_e w)
      (fun n a ha => (rightPlacement lam μ j).hom_mem_degreePiece P ha)
      (StendhalAlgebra.e_mul_self P lam)
      (e' := e P lam) (deg' := StendhalAlgebra.degreePiece P lam (μ + Finsupp.single j 1))
      (J := Σ y : Triple (μ + Finsupp.single j 1) 1, ℕ × h.lengths y)
      (s := fun i => h.inner i.1 i.2.2)
      (g := fun i => x P lam (μ + Finsupp.single j 1) (KLR.size μ + 1) ^ i.2.1 *
        cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) i.2.2 * e P lam i.1)
      (fun w r hr => mem_span_addRight w r hr)
      (fun A F hF h0 => eq_zero_of_sum_addRight_eq_zero A F hF h0)
    rwa [extendColumns_asColumn] at h'
  have hR₁ := (hmap (K := flip μ '' violatedPart P lam z) (by
    rw [← image_asColumn (flip μ)]
    exact hR.image (ext := tripleRev) (flip μ) (fun w => revFlip_e w)
      fun _ _ => revFlip_mem_degreePiece)).image (ext := tripleRev) (flip (μ + Finsupp.single j 1))
    (fun w => revFlip_e w) (deg' := StendhalAlgebra.degreePiece P lam (μ + Finsupp.single j 1))
    fun _ _ => revFlip_mem_degreePiece
  rw [image_asColumn (flip (μ + Finsupp.single j 1))] at hR₁
  have hu : tripleRev (h.extend (tripleRev z)) = consTriple j z := tripleRev_extend_tripleRev z
  have hWe : W * e P lam (consTriple j z) = e P lam (h.extend z) * W :=
    cycleProd_mul_e_consTriple z
  have hθ : W * e P lam (consTriple j z) ∈
      StendhalAlgebra.degreePiece P lam (μ + Finsupp.single j 1) δ := by
    have := cycleProd_mul_e_mem_degreePiece (P := P) (lam := lam) j z.1 [] [] (consTriple j z)
      (by simp)
    simpa [δ, z.length_eq, QuantumGroup.HighestWeightTensor.strandWeight_nil] using this
  have hK₀ := (hmap (hR.imp (S' := fun p t c => p < n ∧ S p t c)
    fun p hp s c hs => ⟨hp, hs⟩)).mono (Nat.le_succ n)
  rw [violatedPart_extend z]
  refine (IsResolved.add_cut (StendhalAlgebra.e_mul_self P lam) e_mem_degreePiece
    (z₁ := consTriple j z) (by rw [mul_assoc, StendhalAlgebra.e_mul_self]) hθ ?_ ?_ ?_ hK₀ hR₁).imp
    fun p _ t c hp => ?_
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : e P lam (h.extend (tripleRev z)) * t = t := by
      change t ∈ rightPart P lam j _ at ht
      induction ht using Submodule.span_induction with
      | zero => exact mul_zero _
      | add a b _ _ ha hb => rw [mul_add, ha, hb]
      | smul c a _ ha => rw [mul_smul_comm, ha]
      | mem t ht =>
        obtain ⟨_, ⟨b, hb, rfl⟩, s, rfl⟩ := ht
        rw [← mul_assoc]
        refine congrArg (· * s) ?_
        show _ * addRight P lam μ j (revFlip μ P lam b) = addRight P lam μ j (revFlip μ P lam b)
        rw [← addRight_e, ← map_mul, ← revFlip_e, ← map_mul, hb.1]
    show e P lam (consTriple j z) * revFlip _ P lam t = revFlip _ P lam t
    conv_rhs => rw [← ht', map_mul, revFlip_e, hu]
  · rintro _ ⟨t, ht, rfl⟩
    change W * e P lam _ * revFlip _ P lam t ∈ rightPart P lam j (violatedPart P lam z)
    change t ∈ rightPart P lam j _ at ht
    induction ht using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem t ht =>
      obtain ⟨_, ⟨b, hb, rfl⟩, s, rfl⟩ := ht
      change W * e P lam _ * revFlip _ P lam (addRight P lam μ j (revFlip μ P lam b) * s) ∈ _
      rw [map_mul, ← addLeft_apply, hWe]
      set s' := revFlip (μ + Finsupp.single j 1) P lam s
      have hin : (W * addLeft P lam μ j b - addRight P lam μ j b * W) *
          addLeft P lam μ j 1 * s' ∈ h.innerViolated P := by
        rw [addLeft_one, Finset.mul_sum, Finset.sum_mul]
        refine sum_mem fun w _ => ?_
        simpa using h.mul_mem_innerViolated (cycleProd_mul_addLeft_sub_mem (P := P) b w)
          (one_mem _) s'
      have hval : e P lam (h.extend z) * W * (addLeft P lam μ j b * s') =
          e P lam (h.extend z) * ((W * addLeft P lam μ j b - addRight P lam μ j b * W) *
            addLeft P lam μ j 1 * s') +
          addRight P lam μ j b * (W * addLeft P lam μ j 1 * s') := by
        have hb1 : e P lam (h.extend z) * addRight P lam μ j b = addRight P lam μ j b := by
          rw [← addRight_e, ← map_mul, hb.1]
        rw [sub_mul, mul_assoc W, ← map_mul, mul_one, sub_mul, mul_sub]
        simp only [← mul_assoc, hb1]
        abel
      rw [hval]
      exact add_mem (e_extend_mul_mem_rightPart z hin) (addRight_mul_mem hb _)
  · intro v hv hθv
    change W * e P lam _ * v ∈ rightPart P lam j (violatedPart P lam z) at hθv
    rw [mul_assoc, hv] at hθv
    refine ⟨revFlip _ P lam v, ?_, revFlip_revFlip v⟩
    set v' := revFlip (μ + Finsupp.single j 1) P lam v with hv'
    have hv'e : e P lam (h.extend (tripleRev z)) * v' = v' := by
      rw [hv', show h.extend (tripleRev z) = tripleRev (consTriple j z) by
        rw [← hu, tripleRev_tripleRev], ← revFlip_e, ← map_mul, hv]
    show v' ∈ rightPart P lam j _
    rw [← mul_one v', ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    obtain ⟨F₀, hF₀, hFv⟩ := h.exists_evalB_eq (P := P) y v'
    set F := F₀.mapRange (fun u d => e P lam (tripleRev z) * u d) (funext fun _ => mul_zero _)
      with hFdef
    have hF : F ∈ h.coeffs P y :=
      ⟨fun c d => by simp [hFdef, mul_assoc, hF₀.1 c d], fun hp => absurd hp (by simp)⟩
    have hev : h.evalB P y F = v' * e P lam y := by
      rw [hFdef, evalB_mapRange_mul, hFv, addRight_e, ← mul_assoc, ← mul_assoc,
        e_extend_mul_unit, hv'e]
    obtain ⟨H, hH, hcoord, hzero⟩ := exists_coord_eq_relationMap y F hF
    rw [hev, map_mul (revFlip (μ + Finsupp.single j 1) P lam), hv', revFlip_revFlip, revFlip_e,
      ← mul_assoc,
      coord_eq_zero_of_mem_rightPart _ (mul_mem_rightPart hθv _)] at hcoord
    have h0 := hzero (h.relationMap_eq_zero (by simp) hH hcoord.symm)
    rw [← hev]
    rw [show h.evalB P y F = F.sum fun c u => h.evalB P y (Finsupp.single c u) by
      rw [← map_finsuppSum, F.sum_single]]
    refine sum_mem fun c _ => ?_
    simp only [h.evalB_single]
    refine sum_mem fun d _ => addRight_mul_mem ?_ _
    refine ⟨_, ⟨?_, h0 c d⟩, revFlip_revFlip _⟩
    conv_lhs => rw [← tripleRev_tripleRev z, ← revFlip_e, ← map_mul]
    simp [hFdef, ← mul_assoc, StendhalAlgebra.e_mul_self]
  · rcases hp with ⟨s, hs, hpn, hS⟩ | hp | ⟨q, hq, _, rfl, _, rfl, s, rfl, hS⟩
    · exact Or.inl ⟨s, hpn, hs, hS⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨q, s, hq, (tripleRev_extend_tripleRev s).symm, hS⟩)

end FloerLinks.Webster.OneRed

end
