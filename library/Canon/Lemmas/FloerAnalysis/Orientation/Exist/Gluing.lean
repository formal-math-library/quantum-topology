/-
Glued borders frame glued normal forms.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingFraming

/-!
# Framings of glued normal forms

Framings of static potentials with common ends, moved far apart and joined, frame the glued
potential, uniformly over compact families.  The same holds for three of them, glued in either
order.

## Main results

* `FloerAnalysis.Orientation.exists_isFraming_gluedBorder_field`: two pieces, any coefficients.
* `FloerAnalysis.Orientation.exists_isFraming_gluedBorder`: two pieces, in compact families.
* `FloerAnalysis.Orientation.exists_isFraming_gluedBorder_left`,
  `FloerAnalysis.Orientation.exists_isFraming_gluedBorder_right`: three pieces.
-/

open Set Filter SingularInstanton
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (stripShift StripBorder stripForms stripTargets stripSections)

variable {d : ℕ} {ι ι' : Type*} {G G' : StripBorder d} {b : ι → StripBorder d}
  {b' : ι' → StripBorder d} {x : ι → ℝ} {x' : ι' → ℝ}

/-- A border is its one block, not moved. -/
theorem isSplicedBorder_self (f : StripBorder d) :
    IsSplicedBorder f (fun _ : Unit => f) (fun _ => 0) (fun _ => id) (fun _ => id) where
  bijective_m := ⟨fun _ _ h => by exact Sigma.ext rfl (heq_of_eq h), fun k => ⟨⟨(), k⟩, rfl⟩⟩
  bijective_n := ⟨fun _ _ h => by exact Sigma.ext rfl (heq_of_eq h), fun k => ⟨⟨(), k⟩, rfl⟩⟩
  ψ_eq _ j := (stripShift_zero _).symm
  Q_eq _ j u := by rw [neg_zero, stripShift_zero]; rfl
  M_eq _ _ _ := rfl
  M_eq_zero i k _ _ h := absurd (Subsingleton.elim i k) h

/-- The same blocks in another order. -/
theorem IsSplicedBorder.exists_reindex {pos : ∀ i, Fin (b i).m → Fin G.m}
    {posn : ∀ i, Fin (b i).n → Fin G.n} (h : IsSplicedBorder G b x pos posn) (e : ι' ≃ ι)
    (hb : ∀ i, b' i = b (e i)) (hx : ∀ i, x' i = x (e i)) :
    ∃ pos' posn', IsSplicedBorder G b' x' pos' posn' := by
  obtain rfl : b' = fun i => b (e i) := funext hb
  obtain rfl : x' = fun i => x (e i) := funext hx
  exact ⟨fun i => pos (e i), fun i => posn (e i),
    h.bijective_m.comp (Equiv.sigmaCongrLeft (β := fun i => Fin (b i).m) e).bijective,
    h.bijective_n.comp (Equiv.sigmaCongrLeft (β := fun i => Fin (b i).n) e).bijective,
    fun i => h.ψ_eq (e i), fun i => h.Q_eq (e i), fun i => h.M_eq (e i),
    fun i k j l hik => h.M_eq_zero (e i) (e k) j l (e.injective.ne hik)⟩

/-- Gluing two spliced borders moves the blocks of the first back and those of the second on. -/
theorem IsSplicedBorder.exists_gluedBorder {pos : ∀ i, Fin (b i).m → Fin G.m}
    {posn : ∀ i, Fin (b i).n → Fin G.n} (h : IsSplicedBorder G b x pos posn)
    {pos' : ∀ i, Fin (b' i).m → Fin G'.m} {posn' : ∀ i, Fin (b' i).n → Fin G'.n}
    (h' : IsSplicedBorder G' b' x' pos' posn') (T : ℝ) :
    ∃ P Pn, IsSplicedBorder (gluedBorder G G' T) (Sum.elim b b')
        (Sum.elim (fun i => x i - T) fun i => x' i + T) P Pn ∧
      (∀ i j, (P (.inl i) j : ℕ) = pos i j) ∧ ∀ i j, (Pn (.inl i) j : ℕ) = posn i j := by
  obtain ⟨m, n, ψ, Q, M⟩ := G
  obtain ⟨m', n', ψ', Q', M'⟩ := G'
  refine ⟨fun s => match s with
      | .inl i => fun j => Fin.castAdd m' (pos i j)
      | .inr i => fun j => Fin.natAdd m (pos' i j),
    fun s => match s with
      | .inl i => fun j => Fin.castAdd n' (posn i j)
      | .inr i => fun j => Fin.natAdd n (posn' i j), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨?_, fun k => ?_⟩
    · rintro ⟨i | i, j⟩ ⟨k | k, l⟩ he
      · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1
          (@h.bijective_m.1 ⟨i, j⟩ ⟨k, l⟩ (Fin.castAdd_injective _ _ he))
        obtain rfl := eq_of_heq he'
        rfl
      · have h₁ : (pos i j : ℕ) = m + pos' k l := congrArg Fin.val he
        have h₂ : (pos i j : ℕ) < m := (pos i j).isLt
        omega
      · have h₁ : m + (pos' i j : ℕ) = pos k l := congrArg Fin.val he
        have h₂ : (pos k l : ℕ) < m := (pos k l).isLt
        omega
      · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1
          (@h'.bijective_m.1 ⟨i, j⟩ ⟨k, l⟩ (Fin.natAdd_injective _ _ he))
        obtain rfl := eq_of_heq he'
        rfl
    · induction k using Fin.addCases with
      | left k => obtain ⟨⟨i, j⟩, rfl⟩ := h.bijective_m.2 k; exact ⟨⟨.inl i, j⟩, rfl⟩
      | right k => obtain ⟨⟨i, j⟩, rfl⟩ := h'.bijective_m.2 k; exact ⟨⟨.inr i, j⟩, rfl⟩
  · refine ⟨?_, fun k => ?_⟩
    · rintro ⟨i | i, j⟩ ⟨k | k, l⟩ he
      · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1
          (@h.bijective_n.1 ⟨i, j⟩ ⟨k, l⟩ (Fin.castAdd_injective _ _ he))
        obtain rfl := eq_of_heq he'
        rfl
      · have h₁ : (posn i j : ℕ) = n + posn' k l := congrArg Fin.val he
        have h₂ : (posn i j : ℕ) < n := (posn i j).isLt
        omega
      · have h₁ : n + (posn' i j : ℕ) = posn k l := congrArg Fin.val he
        have h₂ : (posn k l : ℕ) < n := (posn k l).isLt
        omega
      · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1
          (@h'.bijective_n.1 ⟨i, j⟩ ⟨k, l⟩ (Fin.natAdd_injective _ _ he))
        obtain rfl := eq_of_heq he'
        rfl
    · induction k using Fin.addCases with
      | left k => obtain ⟨⟨i, j⟩, rfl⟩ := h.bijective_n.2 k; exact ⟨⟨.inl i, j⟩, rfl⟩
      | right k => obtain ⟨⟨i, j⟩, rfl⟩ := h'.bijective_n.2 k; exact ⟨⟨.inr i, j⟩, rfl⟩
  · rintro (i | i) j
    · show Fin.append (fun j => stripShift (-T) (ψ j)) (fun j => stripShift T (ψ' j))
        (Fin.castAdd m' (pos i j)) = stripShift (x i - T) ((b i).ψ j)
      refine (Fin.append_left _ _ _).trans ((congrArg (stripShift (-T)) (h.ψ_eq i j)).trans ?_)
      rw [stripShift_stripShift, ← sub_eq_neg_add]
    · show Fin.append (fun j => stripShift (-T) (ψ j)) (fun j => stripShift T (ψ' j))
        (Fin.natAdd m (pos' i j)) = stripShift (x' i + T) ((b' i).ψ j)
      refine (Fin.append_right _ _ _).trans ((congrArg (stripShift T) (h'.ψ_eq i j)).trans ?_)
      rw [stripShift_stripShift, add_comm]
  · rintro (i | i) j u
    · show Fin.append (Q (stripShift T u)) (Q' (stripShift (-T) u)) (Fin.castAdd n' (posn i j)) =
        (b i).Q (stripShift (-(x i - T)) u) j
      refine (Fin.append_left _ _ _).trans ((h.Q_eq i j _).trans ?_)
      rw [stripShift_stripShift, neg_sub, neg_add_eq_sub]
    · show Fin.append (Q (stripShift T u)) (Q' (stripShift (-T) u)) (Fin.natAdd n (posn' i j)) =
        (b' i).Q (stripShift (-(x' i + T)) u) j
      refine (Fin.append_right _ _ _).trans ((h'.Q_eq i j _).trans ?_)
      rw [stripShift_stripShift, neg_add]
  · rintro (i | i) j l
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.castAdd m' (pos i l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.castAdd m' (pos i l))) (Fin.castAdd n' (posn i j)) = _
      exact (Fin.addCases_left _).trans ((Fin.addCases_left _).trans (h.M_eq i j l))
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.natAdd m (pos' i l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.natAdd m (pos' i l))) (Fin.natAdd n (posn' i j)) = _
      exact (Fin.addCases_right _).trans ((Fin.addCases_right _).trans (h'.M_eq i j l))
  · rintro (i | i) (k | k) j l hik
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.castAdd m' (pos k l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.castAdd m' (pos k l))) (Fin.castAdd n' (posn i j)) = 0
      exact (Fin.addCases_left _).trans ((Fin.addCases_left _).trans
        (h.M_eq_zero i k j l fun he => hik (congrArg Sum.inl he)))
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.natAdd m (pos' k l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.natAdd m (pos' k l))) (Fin.castAdd n' (posn i j)) = 0
      exact (Fin.addCases_left _).trans (Fin.addCases_right _)
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.castAdd m' (pos k l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.castAdd m' (pos k l))) (Fin.natAdd n (posn' i j)) = 0
      exact (Fin.addCases_right _).trans (Fin.addCases_left _)
    · show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ)
          (Fin.natAdd m (pos' k l)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂)
          (Fin.natAdd m (pos' k l))) (Fin.natAdd n (posn' i j)) = 0
      exact (Fin.addCases_right _).trans ((Fin.addCases_right _).trans
        (h'.M_eq_zero i k j l fun he => hik (congrArg Sum.inr he)))

/-- The glued border of two borders consists of them, moved to `-T` and `T`. -/
theorem exists_isSplicedBorder_gluedBorder (f f' : StripBorder d) (T : ℝ) :
    ∃ pos posn, IsSplicedBorder (gluedBorder f f' T) (fun i => bif i then f' else f)
      (fun i => bif i then T else -T) pos posn := by
  obtain ⟨P, Pn, h, -⟩ := (isSplicedBorder_self f).exists_gluedBorder (isSplicedBorder_self f') T
  exact h.exists_reindex Equiv.boolEquivPUnitSumPUnit (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> simp [Equiv.boolEquivPUnitSumPUnit])

/-- **Glued borders frame, for varying leading coefficients.**  Over a compact family of pairs of
Fredholm coefficients, matched at the inner ends, framings of the two pieces moved far apart frame
the glued operators. -/
theorem exists_isFraming_gluedBorder_field {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {R : ℝ} {A B A' B' : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : ∀ τ ∈ K, IsFredholmField 4 two_lt_four four_ne_top (A τ) (B τ))
    (hF' : ∀ τ ∈ K, IsFredholmField 4 two_lt_four four_ne_top (A' τ) (B' τ))
    (hcA : IsSupContinuous A K) (hcB : IsSupContinuous B K) (hcA' : IsSupContinuous A' K)
    (hcB' : IsSupContinuous B' K)
    (hm : ∀ τ ∈ K, IsMatched R (A τ) (A' τ) ∧ IsMatched R (B τ) (B' τ))
    (hglue : ∀ T, |R| < T → ∀ τ ∈ K, IsFredholmField 4 two_lt_four four_ne_top
      (glueField (A τ) (A' τ) T) (glueField (B τ) (B' τ) T))
    {f f' : StripBorder d}
    (hf : ∀ τ ∈ K, f.IsFraming (fieldOperator (A τ) (B τ)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : ∀ τ ∈ K, f'.IsFraming (fieldOperator (A' τ) (B' τ)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ τ ∈ K, (gluedBorder f f' T).IsFraming
      (fieldOperator (glueField (A τ) (A' τ) T) (glueField (B τ) (B' τ) T)) (stripSections d)
      (stripTargets d) (stripForms d) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨0, fun T _ τ hτ => absurd hτ (notMem_empty τ)⟩
  obtain ⟨Λ₁, hΛ₁, hA⟩ := hcA.exists_bound hK
    fun τ hτ => (hF τ hτ).exists_bound.imp fun C h q hq => (h q hq).1
  obtain ⟨Λ₂, -, hA'⟩ := hcA'.exists_bound hK
    fun τ hτ => (hF' τ hτ).exists_bound.imp fun C h q hq => (h q hq).1
  have hfr : ∀ i : Bool, ∀ τ ∈ K, (bif i then f' else f).IsFraming
      (fieldOperator (bif i then A' τ else A τ) (bif i then B' τ else B τ)) (stripSections d)
      (stripTargets d) (stripForms d) := by
    rintro (_ | _) τ hτ
    exacts [hf τ hτ, hf' τ hτ]
  choose ρ ℓ hℓ hwin using fun i : Bool => exists_borderForms_window (p := 4) two_lt_four
    four_ne_top (Q := (bif i then f' else f).Q) (hfr i τ₀ hτ₀).2.1
  obtain ⟨C, -, hC⟩ := exists_inverse_of_isSplicing (p := 4) two_lt_four four_ne_top hK
    (A := fun i τ => bif i then A' τ else A τ) (B := fun i τ => bif i then B' τ else B τ)
    (fun i => by cases i; exacts [hF, hF'])
    (fun i => by cases i; exacts [hcA, hcA']) (fun i => by cases i; exacts [hcB, hcB'])
    (Λ := max Λ₁ Λ₂) (hΛ₁.trans (le_max_left _ _))
    (fun i τ hτ q hq => by
      cases i
      exacts [(hA τ hτ q hq).trans (le_max_left _ _), (hA' τ hτ q hq).trans (le_max_right _ _)])
    (fun i => bif i then f' else f) hfr
    (fun i j => (hfr i τ₀ hτ₀).1 j) hℓ (ρ := |ρ false| + |ρ true|)
    (fun i j v w h => hwin i j v w fun q hq hqρ => h q hq (hqρ.trans ((le_abs_self _).trans
      (by cases i <;> simp))))
  obtain ⟨η, hη, w, hw⟩ := hC 1 one_pos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((eventually_exists_isSplicing R hη w).and (eventually_gt_atTop |R|))
  refine ⟨T₀, fun T hT τ hτ => ?_⟩
  obtain ⟨χ, φ, hsp⟩ := (hT₀ T hT).1 (fun q => (A τ q, B τ q)) (fun q => (A' τ q, B' τ q))
    fun s hs t t' ht ht' => Prod.ext ((hm τ hτ).1 s hs t t' ht ht') ((hm τ hτ).2 s hs t t' ht ht')
  rw [glueField_prodMk] at hsp
  obtain ⟨pos, posn, hG⟩ := exists_isSplicedBorder_gluedBorder f f' T
  refine (hw τ hτ _ _ (hglue T (hT₀ T hT).2 τ hτ) (fun q hq => ?_) (fun i => bif i then T else -T)
    χ φ (by convert hsp using 1; funext i; cases i <;> rfl) _ pos posn hG).1
  unfold glueField
  split_ifs
  exacts [(hA τ hτ (q.1, q.2 + T) ⟨hq.1, mem_univ _⟩).trans (le_max_left _ _),
    (hA' τ hτ (q.1, q.2 - T) ⟨hq.1, mem_univ _⟩).trans (le_max_right _ _)]

/-- **Glued borders frame.**  Over a compact family, framings of the two pieces moved far apart
frame the glued potentials. -/
theorem exists_isFraming_gluedBorder {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {a b c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) {R : ℝ} {S S' : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsPotential a b (S τ) ∧ IsStatic a b R (S τ))
    (hS' : ∀ τ ∈ K, IsPotential b c (S' τ) ∧ IsStatic b c R (S' τ))
    (hcS : IsSupContinuous S K) (hcS' : IsSupContinuous S' K) {f f' : StripBorder d}
    (hf : ∀ τ ∈ K, IsModelFraming f (S τ)) (hf' : ∀ τ ∈ K, IsModelFraming f' (S' τ)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ τ ∈ K,
      IsModelFraming (gluedBorder f f' T) (glueField (S τ) (S' τ) T) := by
  obtain ⟨T₀, h⟩ := exists_isFraming_gluedBorder_field hK (R := R)
    (A := fun _ _ => Gauge.mulI d) (A' := fun _ _ => Gauge.mulI d)
    (fun τ hτ => (hS τ hτ).1.isFredholmField two_lt_four four_ne_top ha hb)
    (fun τ hτ => (hS' τ hτ).1.isFredholmField two_lt_four four_ne_top hb hc)
    (isSupContinuous_const _) hcS (isSupContinuous_const _) hcS'
    (fun τ hτ => ⟨fun _ _ _ _ _ _ => rfl, (hS τ hτ).2.isMatched (hS' τ hτ).2⟩)
    (fun T hT τ hτ => by
      rw [glueField_const]
      exact ((hS τ hτ).1.glue (hS τ hτ).2 (hS' τ hτ).1 (hS' τ hτ).2 hT).isFredholmField
        two_lt_four four_ne_top ha hc)
    hf hf'
  refine ⟨T₀, fun T hT τ hτ => ?_⟩
  have := h T hT τ hτ
  rwa [glueField_const] at this

section Three

variable {a b c e : Fin d → ℝ} {R : ℝ} {S₁ S₂ S₃ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {f g h : StripBorder d}

/-- Three framings frame a potential spliced from their potentials far apart. -/
theorem exists_isFraming_three (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) (R : ℝ) (hS₁ : IsPotential a b S₁) (hS₂ : IsPotential b c S₂)
    (hS₃ : IsPotential c e S₃) (hf : IsModelFraming f S₁) (hg : IsModelFraming g S₂)
    (hh : IsModelFraming h S₃) :
    ∃ L : ℝ, ∀ (F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x₀ x₁ x₂ : ℝ),
      L ≤ x₁ - x₀ → L ≤ x₂ - x₁ → IsPotential a e F →
      (∀ q ∈ HeegaardFloer.strip, q.2 ≤ x₁ - |R| → F q = S₁ (q.1, q.2 - x₀)) →
      (∀ q ∈ HeegaardFloer.strip, x₀ + |R| ≤ q.2 → q.2 ≤ x₂ - |R| → F q = S₂ (q.1, q.2 - x₁)) →
      (∀ q ∈ HeegaardFloer.strip, x₁ + |R| ≤ q.2 → F q = S₃ (q.1, q.2 - x₂)) →
      ∀ G : StripBorder d, (∃ pos posn, IsSplicedBorder G ![f, g, h] ![x₀, x₁, x₂] pos posn) →
        IsModelFraming G F := by
  have hfr : ∀ i : Fin 3, IsModelFraming (![f, g, h] i) (![S₁, S₂, S₃] i) := by
    intro i
    fin_cases i
    exacts [hf, hg, hh]
  choose ρ ℓ hℓ hwin using fun i : Fin 3 => exists_borderForms_window (p := 4) two_lt_four
    four_ne_top (Q := (![f, g, h] i).Q) (hfr i).2.1
  obtain ⟨C, -, hC⟩ := exists_inverse_of_isSplicing (p := 4) two_lt_four four_ne_top
    (K := (univ : Set Unit)) isCompact_univ
    (A := fun _ _ _ => Gauge.mulI d) (B := fun i _ => ![S₁, S₂, S₃] i)
    (fun i _ _ => by
      fin_cases i
      exacts [hS₁.isFredholmField _ _ ha hb, hS₂.isFredholmField _ _ hb hc,
        hS₃.isFredholmField _ _ hc he])
    (fun _ => isSupContinuous_const _) (fun _ => isSupContinuous_const _)
    (Λ := ‖Gauge.mulI d‖) (norm_nonneg _) (fun _ _ _ _ _ => le_rfl)
    ![f, g, h] (fun i _ _ => hfr i) (fun i j => (hfr i).1 j) hℓ (ρ := ∑ i, |ρ i|)
    (fun i j v w hvw => hwin i j v w fun q hq hqρ => hvw q hq (hqρ.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |ρ i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)))))
  obtain ⟨η, hη, w, hw⟩ := hC 1 one_pos
  obtain ⟨L, hL⟩ := exists_isSplicing_three R hη w
  refine ⟨L, fun F x₀ x₁ x₂ h01 h12 hF h₀ h₁ h₂ G hG => ?_⟩
  obtain ⟨pos, posn, hG⟩ := hG
  obtain ⟨χ, φ, hsp⟩ := hL (fun q => (Gauge.mulI d, F q))
    (fun i q => (Gauge.mulI d, ![S₁, S₂, S₃] i q)) x₀ x₁ x₂ h01 h12
    (fun q hq h => Prod.ext rfl (h₀ q hq h)) (fun q hq h h' => Prod.ext rfl (h₁ q hq h h'))
    (fun q hq h => Prod.ext rfl (h₂ q hq h))
  exact (hw () trivial _ _ (hF.isFredholmField two_lt_four four_ne_top ha he)
    (fun _ _ => le_rfl) _ χ φ hsp G pos posn hG).1

/-- **Two glued borders followed by a third frame.** -/
theorem exists_isFraming_gluedBorder_left (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) (hS₁ : IsPotential a b S₁) (h₁ : IsStatic a b R S₁)
    (hS₂ : IsPotential b c S₂) (h₂ : IsStatic b c R S₂) (hS₃ : IsPotential c e S₃)
    (h₃ : IsStatic c e R S₃) (hf : IsModelFraming f S₁) (hg : IsModelFraming g S₂)
    (hh : IsModelFraming h S₃) :
    ∃ L : ℝ, ∀ T U, L ≤ T → T + L ≤ U →
      IsModelFraming (gluedBorder (gluedBorder f g T) h U)
        (glueField (glueField S₁ S₂ T) S₃ U) := by
  obtain ⟨L, hL⟩ := exists_isFraming_three ha hb hc he R hS₁ hS₂ hS₃ hf hg hh
  refine ⟨max L (2 * |R| + 1), fun T U hT hU => ?_⟩
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  have h2 := le_max_right L (2 * |R| + 1)
  have h1 := le_max_left L (2 * |R| + 1)
  refine hL _ (-T - U) (T - U) U (by linarith) (by linarith)
    ((hS₁.glue h₁ hS₂ h₂ (by linarith)).glue (h₁.glue h₂ (by linarith)) hS₃ (h₃.mono (by linarith))
      (by rw [abs_lt]; constructor <;> linarith [neg_abs_le R]))
    (fun q hs hq => ?_) (fun q hs hq hq' => ?_) (fun q hs hq => ?_) _ ?_
  · rw [glueField, if_pos (by linarith),
      glueField_eq_left (h₁.isMatched h₂) (q := (q.1, q.2 + U)) ⟨hs.1, mem_univ _⟩ (show q.2 + U ≤ T - |R| by linarith)]
    exact congrArg S₁ (Prod.ext rfl (show q.2 + U + T = q.2 - (-T - U) by ring))
  · by_cases h0 : q.2 ≤ 0
    · rw [glueField, if_pos h0,
        glueField_eq_right (h₁.isMatched h₂) (q := (q.1, q.2 + U)) ⟨hs.1, mem_univ _⟩ (show |R| - T ≤ q.2 + U by linarith)]
      exact congrArg S₂ (Prod.ext rfl (show q.2 + U - T = q.2 - (T - U) by ring))
    · rw [glueField, if_neg h0, (h₃ q.1 _).1 (by linarith), (h₂ q.1 _).2 (by linarith)]
  · by_cases h0 : q.2 ≤ 0
    · rw [glueField, if_pos h0,
        glueField_eq_right (h₁.isMatched h₂) (q := (q.1, q.2 + U)) ⟨hs.1, mem_univ _⟩ (show |R| - T ≤ q.2 + U by linarith),
        (h₃ q.1 _).1 (by linarith)]
      exact (h₂ q.1 _).2 (show R ≤ q.2 + U - T by linarith)
    · rw [glueField, if_neg h0]
  · obtain ⟨P, Pn, hP, -⟩ := (isSplicedBorder_self f).exists_gluedBorder (isSplicedBorder_self g) T
    obtain ⟨P', Pn', hP', -⟩ := hP.exists_gluedBorder (isSplicedBorder_self h) U
    refine hP'.exists_reindex
      ⟨![.inl (.inl ()), .inl (.inr ()), .inr ()],
        Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2,
        fun i => by fin_cases i <;> rfl, fun s => by rcases s with ((_ | _) | _) <;> rfl⟩
      (fun i => by fin_cases i <;> rfl) fun i => ?_
    fin_cases i <;> simp

/-- **A border followed by two glued ones frames.** -/
theorem exists_isFraming_gluedBorder_right (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) (hS₁ : IsPotential a b S₁) (h₁ : IsStatic a b R S₁)
    (hS₂ : IsPotential b c S₂) (h₂ : IsStatic b c R S₂) (hS₃ : IsPotential c e S₃)
    (h₃ : IsStatic c e R S₃) (hf : IsModelFraming f S₁) (hg : IsModelFraming g S₂)
    (hh : IsModelFraming h S₃) :
    ∃ L : ℝ, ∀ T U, L ≤ T → T + L ≤ U →
      IsModelFraming (gluedBorder f (gluedBorder g h T) U)
        (glueField S₁ (glueField S₂ S₃ T) U) := by
  obtain ⟨L, hL⟩ := exists_isFraming_three ha hb hc he R hS₁ hS₂ hS₃ hf hg hh
  refine ⟨max L (2 * |R| + 1), fun T U hT hU => ?_⟩
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  have h4 := le_max_right L (2 * |R| + 1)
  have h5 := le_max_left L (2 * |R| + 1)
  refine hL _ (-U) (U - T) (U + T) (by linarith) (by linarith)
    (hS₁.glue (h₁.mono (by linarith)) (hS₂.glue h₂ hS₃ h₃ (by linarith)) (h₂.glue h₃ (by linarith))
      (by rw [abs_lt]; constructor <;> linarith [neg_abs_le R]))
    (fun q hs hq => ?_) (fun q hs hq hq' => ?_) (fun q hs hq => ?_) _ ?_
  · by_cases h0 : q.2 ≤ 0
    · rw [glueField, if_pos h0, sub_neg_eq_add]
    · rw [glueField, if_neg h0,
        glueField_eq_left (h₂.isMatched h₃) (q := (q.1, q.2 - U)) ⟨hs.1, mem_univ _⟩ (show q.2 - U ≤ T - |R| by linarith),
        (h₁ q.1 _).2 (by linarith)]
      exact (h₂ q.1 _).1 (show q.2 - U + T ≤ -R by linarith)
  · by_cases h0 : q.2 ≤ 0
    · rw [glueField, if_pos h0, (h₁ q.1 _).2 (by linarith), (h₂ q.1 _).1 (by linarith)]
    · rw [glueField, if_neg h0,
        glueField_eq_left (h₂.isMatched h₃) (q := (q.1, q.2 - U)) ⟨hs.1, mem_univ _⟩ (show q.2 - U ≤ T - |R| by linarith)]
      exact congrArg S₂ (Prod.ext rfl (show q.2 - U + T = q.2 - (U - T) by ring))
  · rw [glueField, if_neg (by linarith),
      glueField_eq_right (h₂.isMatched h₃) (q := (q.1, q.2 - U)) ⟨hs.1, mem_univ _⟩ (show |R| - T ≤ q.2 - U by linarith)]
    exact congrArg S₃ (Prod.ext rfl (show q.2 - U - T = q.2 - (U + T) by ring))
  · obtain ⟨P, Pn, hP, -⟩ := (isSplicedBorder_self g).exists_gluedBorder (isSplicedBorder_self h) T
    obtain ⟨P', Pn', hP', -⟩ := (isSplicedBorder_self f).exists_gluedBorder hP U
    refine hP'.exists_reindex
      ⟨![.inl (), .inr (.inl ()), .inr (.inr ())],
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2),
        fun i => by fin_cases i <;> rfl, fun s => by rcases s with (_ | (_ | _)) <;> rfl⟩
      (fun i => by fin_cases i <;> rfl) fun i => ?_
    fin_cases i <;> simp <;> ring

end Three

end FloerAnalysis.Orientation
