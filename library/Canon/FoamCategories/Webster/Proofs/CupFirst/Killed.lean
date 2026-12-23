import Canon.FoamCategories.Webster.Proofs.CupFirst.RedDots
import Canon.FoamCategories.Webster.Proofs.RedKLR.CornerValue
import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleSpanning

/-!
# What is killed below the box of a cup and the strands beside it

Let `R` be a right ideal of diagrams in the box that contains the violated ones. Below the box and
the other strands juxtaposed, what is killed in the box or is violated or a red dot in either part
is spanned by a right ideal, which contains all that begins with a black colour and all red dots.

## Main definitions

* `FloerLinks.Webster.CupFirst.boxKilledColours`, `FloerLinks.Webster.CupFirst.restKilled`:
  what is killed in the two parts.

## Main statements

* `FloerLinks.Webster.CupFirst.concatUnit_mul_mem_killed`: violated diagrams and red dots of the
  whole are killed.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}

variable (P : Canon.KLRParameters D k) {l : ℕ} (Lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
  (μ g : I →₀ ℕ) (R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam j) g))

/-- What is killed in the box, on coloured strands: the diagrams all whose continuations below
have their value in `R`. -/
def boxKilledColours : Submodule k (RedAlgebra P (boxLabels Lam j) g) :=
  ⨅ b : RedAlgebra P (boxLabels Lam j) g,
    R.comap (cornerValue P (boxLabels Lam j) g ∘ₗ LinearMap.mulRight k b)

/-- What is killed among the other strands: violated diagrams and red dots. -/
def restKilled : Submodule k (RedAlgebra P (Lam ∘ gapSkip j) μ) :=
  blackFirst P (Lam ∘ gapSkip j) μ ⊔ (redIdeal P (Lam ∘ gapSkip j) μ).restrictScalars k

/-- The two parts killed, in the algebra of the longer row before its content is identified. -/
abbrev juxtaposedKilled : Submodule k (Canon.KLR.KLRAlgebra (extParams P Lam)
    (embedContent (boxColour j) g 2 + embedContent (restColour j) μ l)) :=
  juxtaposeKilled
    ((boxKilledColours P Lam j g R).map (embedIso P g (redValue_boxColour j Lam)).toLinearMap)
    ((restKilled P Lam j μ).map (embedIso P μ (redValue_restColour j Lam)).toLinearMap)

variable {P Lam j μ g R}

/-- Membership in what is killed in the box. -/
theorem mem_boxKilledColours {x : RedAlgebra P (boxLabels Lam j) g} :
    x ∈ boxKilledColours P Lam j g R ↔ ∀ b, cornerValue P (boxLabels Lam j) g (x * b) ∈ R := by
  simp [boxKilledColours, Submodule.mem_iInf]

/-- It is a right ideal. -/
theorem mul_mem_boxKilledColours {x : RedAlgebra P (boxLabels Lam j) g}
    (hx : x ∈ boxKilledColours P Lam j g R) (a : RedAlgebra P (boxLabels Lam j) g) :
    x * a ∈ boxKilledColours P Lam j g R :=
  mem_boxKilledColours.2 fun b => by rw [mul_assoc]; exact mem_boxKilledColours.1 hx _

/-- What is killed among the other strands is a two-sided ideal. -/
theorem mul_mul_mem_restKilled {y : RedAlgebra P (Lam ∘ gapSkip j) μ}
    (hy : y ∈ restKilled P Lam j μ) (a b : RedAlgebra P (Lam ∘ gapSkip j) μ) :
    a * y * b ∈ restKilled P Lam j μ := by
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [mul_add, add_mul]
  exact Submodule.add_mem_sup (mul_mul_mem_blackFirst h₁ a b)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ a h₂))

/-- A diagram killed in one part gives killed juxtapositions. -/
theorem juxtapose_mem_killed {a : RedAlgebra P (boxLabels Lam j) g}
    {b : RedAlgebra P (Lam ∘ gapSkip j) μ}
    (h : a ∈ boxKilledColours P Lam j g R ∨ b ∈ restKilled P Lam j μ) :
    Canon.KLR.juxtapose (extParams P Lam) _ _ (embedIso P g (redValue_boxColour j Lam) a ⊗ₜ
      embedIso P μ (redValue_restColour j Lam) b) ∈ juxtaposedKilled P Lam j μ g R := by
  refine Submodule.subset_span ⟨_, 1, ?_, (mul_one _).symm⟩
  rcases h with h | h <;> rw [TensorProduct.map_tmul]
  · exact (congrArg (· ⊗ₜ[k] _) ((Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_map_of_mem h))).trans (TensorProduct.zero_tmul _ _)
  · exact (congrArg (_ ⊗ₜ[k] ·) ((Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_map_of_mem h))).trans (TensorProduct.tmul_zero _ _)

/-- The violated diagrams of the box are killed. -/
theorem blackFirst_le_boxKilledColours
    (hR : ∀ v, Canon.TensorProductAlgebra.ofStendhal P (boxLabels Lam j) g v = 0 → v ∈ R) :
    blackFirst P (boxLabels Lam j) g ≤ boxKilledColours P Lam j g R := fun x hx =>
  mem_boxKilledColours.2 fun b => hR _ <| by
    rw [ofStendhal_cornerValue]
    exact cornerMap_eq_zero_of_mem_blackFirst (one_mul x ▸ mul_mul_mem_blackFirst hx 1 b)

/-- The red dots of the box are killed. -/
theorem mem_boxKilledColours_of_mem_redIdeal {x : RedAlgebra P (boxLabels Lam j) g}
    (hx : x ∈ redIdeal P (boxLabels Lam j) g) : x ∈ boxKilledColours P Lam j g R :=
  mem_boxKilledColours.2 fun b => by
    rw [cornerValue_eq_zero_of_mem_redIdeal (Ideal.mul_mem_right b _ hx)]
    exact zero_mem _

/-- A product of red dots and juxtaposed sequences. -/
theorem redDot_mul_e_mem_killed (c : Fin (l + 2))
    (a : Canon.KLR.Seq (redContent g 2)) (b : Canon.KLR.Seq (redContent μ l)) :
    (Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)).symm (redDot P Lam (μ + g)
      c) *
      Canon.KLR.juxtapose (extParams P Lam) _ _
        (embedIso P g (redValue_boxColour j Lam) (Canon.KLR.e _ a) ⊗ₜ
          embedIso P μ (redValue_restColour j Lam) (Canon.KLR.e _ b)) ∈ juxtaposedKilled P Lam j
            μ g R := by
  set φ := Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)
  have key : φ.symm (redDot P Lam (μ + g) c) * Canon.KLR.juxtapose (extParams P Lam) _ _
      (embedIso P g (redValue_boxColour j Lam) (Canon.KLR.e _ a) ⊗ₜ
        embedIso P μ (redValue_restColour j Lam) (Canon.KLR.e _ b)) =
      φ.symm (redDot P Lam (μ + g) c * boxJoin j Lam P μ g (Canon.KLR.e _ a ⊗ₜ Canon.KLR.e _ b)) :=
    by rw [map_mul, boxJoin_tmul, AlgEquiv.symm_apply_apply]
  rw [key]
  obtain ⟨d, hd, hm⟩ | ⟨d, hd, hm⟩ :
      (∃ d, d < 2 ∧ boxColour j d = (c : ℕ)) ∨ ∃ d, d < l ∧ restColour j d = (c : ℕ) := by
    have := j.isLt
    have := c.isLt
    by_cases h : (j : ℕ) ≤ c ∧ (c : ℕ) ≤ (j : ℕ) + 1
    · refine Or.inl ⟨(c : ℕ) - j, by omega, ?_⟩
      show (if (c : ℕ) - j < 2 then _ else _) = _
      rw [if_pos (by omega)]
      omega
    · refine Or.inr ⟨if (c : ℕ) < j then c else (c : ℕ) - 2, by split_ifs <;> omega, ?_⟩
      show (if _ < (j : ℕ) then _ else _) = _
      split_ifs <;> omega
  · rw [← hm, ← boxJoin_redDot_left hd, boxJoin_tmul, AlgEquiv.symm_apply_apply]
    exact juxtapose_mem_killed (Or.inl (mem_boxKilledColours_of_mem_redIdeal
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨d, hd⟩, rfl⟩))))
  · rw [← hm, ← boxJoin_redDot_right, boxJoin_tmul, AlgEquiv.symm_apply_apply]
    refine juxtapose_mem_killed (Or.inr (Submodule.mem_sup_right ?_))
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨d, hd⟩, rfl⟩)

/-- An idempotent with a black colour in front lies among what begins with one. -/
theorem e_mem_blackFirst {P : Canon.KLRParameters D k} {n : ℕ} {lam : Fin n → I → ℕ}
    {μ : I →₀ ℕ} {s : Canon.KLR.Seq (redContent μ n)} {i : I} {L : List (I ⊕ ℕ)}
    (h : s.1 = Sum.inl i :: L) (x : RedAlgebra P lam μ) :
    x * Canon.KLR.e (extParams P lam) s ∈ blackFirst P lam μ :=
  Submodule.subset_span ⟨x, 1, s, i, L, h, (mul_one _).symm⟩

/-- What is violated or a red dot in the whole is killed below the two parts. -/
theorem concatUnit_mul_mem_killed
    (hR : ∀ v, Canon.TensorProductAlgebra.ofStendhal P (boxLabels Lam j) g v = 0 → v ∈ R)
    {r : RedAlgebra P Lam (μ + g)}
    (hr : r ∈ blackFirst P Lam (μ + g) ⊔ (redIdeal P Lam (μ + g)).restrictScalars k)
    (z : Canon.KLR.KLRAlgebra (extParams P Lam)
      (embedContent (boxColour j) g 2 + embedContent (restColour j) μ l)) :
    Canon.KLR.concatUnit (extParams P Lam) (embedContent (boxColour j) g 2)
        (embedContent (restColour j) μ l) *
      (Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)).symm r * z ∈
        juxtaposedKilled P Lam j μ g R := by
  set φ := Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)
  set eb := embedIso P g (redValue_boxColour j Lam)
  set er := embedIso P μ (redValue_restColour j Lam)
  obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := Submodule.mem_sup.1 hr
  rw [map_add, mul_add, add_mul]
  refine add_mem ?_ ?_
  · clear hr h₂
    induction h₁ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, f, i, L, hf, rfl⟩ := hy
      obtain ⟨f', hf'⟩ : ∃ f' : Canon.KLR.Seq
          (embedContent (boxColour j) g 2 + embedContent (restColour j) μ l),
          φ (Canon.KLR.e _ f') = Canon.KLR.e _ f ∧ f'.1 = f.1 :=
        ⟨⟨f.1, f.2.trans (congrArg _ (embedContent_add j μ g).symm)⟩,
          Canon.KLR.weightCast_e _ _ _, rfl⟩
      obtain ⟨c, hc⟩ := Canon.KLR.exists_shuffle_sum (P := extParams P Lam)
        (ν := embedContent (boxColour j) g 2) (ν' := embedContent (restColour j) μ l) f' (φ.symm a)
      rw [map_mul, map_mul, ← hf'.1, AlgEquiv.symm_apply_apply, ← mul_assoc, ← mul_assoc, hc,
        mul_assoc, Finset.sum_mul]
      refine sum_mem fun q _ => ?_
      rw [mul_assoc]
      refine mul_mem_juxtaposeKilled _ _ ?_ _
      generalize c q = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add d d' hd hd' => rw [add_mul, map_add]; exact add_mem hd hd'
      | tmul x y =>
        obtain ⟨x, rfl⟩ := eb.surjective x
        obtain ⟨y, rfl⟩ := er.surjective y
        obtain ⟨vl, hvl⟩ := (Canon.KLR.seqEquiv (strandColour I (boxColour j)) rfl).surjective
          q.leftSeq
        obtain ⟨vr, hvr⟩ := (Canon.KLR.seqEquiv (strandColour I (restColour j)) rfl).surjective
          q.rightSeq
        rw [← hvl, ← hvr, ← embedIso_e P g (redValue_boxColour j Lam),
          ← embedIso_e P μ (redValue_restColour j Lam), Algebra.TensorProduct.tmul_mul_tmul,
          ← map_mul, ← map_mul]
        have hl : vl.1.map (strandColour I (boxColour j)) = Canon.KLR.leftPart q.1 f'.1 :=
          congrArg Canon.KLR.Seq.val hvl
        have hr : vr.1.map (strandColour I (restColour j)) = Canon.KLR.rightPart q.1 f'.1 :=
          congrArg Canon.KLR.Seq.val hvr
        obtain ⟨Q', hQ', hlen⟩ : ∃ Q' : List Bool, q.1 = Q' ∧ Q'.length = f'.1.length :=
          ⟨q.1, rfl, q.length_eq⟩
        erw [hQ'] at hl hr
        rw [hf'.2, hf] at hl hr hlen
        rcases hq : Q' with _ | ⟨b', q'⟩
        · simp [hq] at hlen
        refine juxtapose_mem_killed ?_
        rw [hq] at hl hr
        cases b' with
        | true =>
          obtain ⟨d, T, hvl', hd, -⟩ := List.map_eq_cons_iff.1
            (show vl.1.map (strandColour I (boxColour j)) = Sum.inl i :: _ from hl)
          rcases d with d | d
          · exact Or.inl (blackFirst_le_boxKilledColours hR (e_mem_blackFirst hvl' x))
          · simp at hd
        | false =>
          obtain ⟨d, T, hvr', hd, -⟩ := List.map_eq_cons_iff.1
            (show vr.1.map (strandColour I (restColour j)) = Sum.inl i :: _ from hr)
          rcases d with d | d
          · exact Or.inr (Submodule.mem_sup_left (e_mem_blackFirst hvr' y))
          · simp at hd
    | zero => simp
    | add y y' _ _ hy hy' => rw [map_add, mul_add, add_mul]; exact add_mem hy hy'
    | smul a y _ hy =>
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ a hy
  · suffices h : ∀ y ∈ redIdeal P Lam (μ + g), ∀ a z, Canon.KLR.concatUnit (extParams P Lam)
        (embedContent (boxColour j) g 2) (embedContent (restColour j) μ l) * φ.symm (a * y) * z ∈
          juxtaposedKilled P Lam j μ g R by
      simpa using h r₂ h₂ 1 z
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      intro a z
      rw [← (commute_redDot (c : ℕ) a).eq, map_mul, ← mul_assoc, mul_assoc]
      refine mul_mem_juxtaposeKilled _ _ ?_ _
      have hcomm : ∀ t, φ.symm (redDot P Lam (μ + g) c) * t = t * φ.symm (redDot P Lam (μ + g) c) :=
        fun t => φ.injective (by
          rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
          exact (commute_redDot (c : ℕ) _).eq)
      rw [← hcomm, Canon.KLR.concatUnit, Finset.mul_sum]
      refine sum_mem fun A _ => ?_
      rw [Finset.mul_sum]
      refine sum_mem fun B _ => ?_
      obtain ⟨a, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (boxColour j)) rfl).surjective A
      obtain ⟨b, rfl⟩ := (Canon.KLR.seqEquiv (strandColour I (restColour j)) rfl).surjective B
      have := redDot_mul_e_mem_killed (R := R) (Lam := Lam) (P := P) c a b
      rwa [embedIso_e, embedIso_e, Canon.KLR.juxtapose_e] at this
    | zero => simp
    | add y y' _ _ hy hy' =>
      intro a z
      rw [mul_add, map_add, mul_add, add_mul]
      exact add_mem (hy a z) (hy' a z)
    | smul c y _ hy =>
      intro a z
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (a * c) z

end FloerLinks.Webster.CupFirst

end
