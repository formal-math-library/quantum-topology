/-
The local equations of two different caps or crossings form regular pairs.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapUniversal
import Canon.Lemmas.RingTheory.MvPolynomial.UnitConstant

/-!
# Pairs of local equations are regular

On a stack chart, for any letters, the equation of the cap at `a` is linear in the coordinate of
index `a + 1` and involves no later one.  With a further coordinate `u` for the member that changes
the equation of a crossing is a product `l r` of such an equation and of a factor `l` linear in `u`.
So of two equations at different places each is a nonzerodivisor modulo the other: where two
correspondences are glued along their common chains the derived tensor product is the ordinary one.

## Main results

* `CautisKamnitzer.isLinearIn_capEquation`
* `CautisKamnitzer.mem_span_of_capEquation_mul_mem`: two caps.
* `CautisKamnitzer.mem_span_of_crossEquation_mul_mem`: a crossing modulo a cap.
* `CautisKamnitzer.mem_span_of_crossEquation_pair`: two crossings.
-/

noncomputable section

open MvPolynomial

namespace MvPolynomial

variable {R σ τ : Type*} [CommRing R]

/-- An injective renaming keeps the absence of a variable. -/
theorem rename_mem_supported_ne {f : σ → τ} (hf : Function.Injective f) {j : σ}
    {p : MvPolynomial σ R} (hp : p ∈ supported R {i | i ≠ j}) :
    rename f p ∈ supported R {i | i ≠ f j} := by
  rw [supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, rename_rename]
  rw [supported_eq_range_rename]
  exact ⟨rename (fun i => ⟨f i.1, fun e => i.2 (hf e)⟩) q, by simp [rename_rename]; rfl⟩

/-- A renaming avoiding a variable. -/
theorem rename_mem_supported_of_forall_ne {f : σ → τ} {k : τ} (h : ∀ i, f i ≠ k)
    (p : MvPolynomial σ R) : rename f p ∈ supported R {i | i ≠ k} := by
  rw [supported_eq_range_rename]
  exact ⟨rename (fun i => ⟨f i, h i⟩) p, by simp [rename_rename]; rfl⟩

/-- An injective renaming keeps linearity in a variable. -/
theorem IsLinearIn.rename {f : σ → τ} (hf : Function.Injective f) {j : σ} {p : MvPolynomial σ R}
    (h : IsLinearIn j p) : IsLinearIn (f j) (rename f p) := by
  obtain ⟨s, hs, rfl | rfl⟩ := h
  · exact ⟨MvPolynomial.rename f s, rename_mem_supported_ne hf hs, Or.inl (by simp)⟩
  · exact ⟨MvPolynomial.rename f s, rename_mem_supported_ne hf hs, Or.inr (by simp)⟩

end MvPolynomial

namespace CautisKamnitzer

variable {N n a b : ℕ} {w : ℕ → Fin 2} {κ : Type}

/-- **The equation of a cap is linear in the coordinate of index `a + 1`** and involves no later
coordinate. -/
theorem isLinearIn_capEquation (w : ℕ → Fin 2) (hn : n ≤ N) (ha : a + 2 ≤ n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    {M : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ)}
    (hM : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M) :
    IsLinearIn (⟨a + 1, by omega⟩ : Fin n)
        (capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩)) ∧
      ∀ k : Fin n, a + 1 < (k : ℕ) →
        capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩) ∈
          supported ℂ {i | i ≠ k} := by
  obtain ⟨s, hs⟩ := exists_capEntry_eq_rename w hn (by omega) hX hM
  have hlow (k : Fin n) (hk : a ≤ (k : ℕ)) :
      rename (Fin.castLE (show a ≤ n by omega)) s ∈ supported ℂ {i | i ≠ k} :=
    rename_mem_supported_of_forall_ne (fun i e => by
      have := congrArg Fin.val e
      simp only [Fin.val_castLE] at this
      omega) s
  have hX' (k : Fin n) (hk : a + 1 < (k : ℕ)) :
      (X ⟨a + 1, by omega⟩ : MvPolynomial (Fin n) ℂ) ∈ supported ℂ {i | i ≠ k} :=
    X_mem_supported.2 fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
  rcases eq_or_ne (w (a + 1)) (w a) with hw | hw
  · rw [capEquation_of_eq hw, hs]
    exact ⟨⟨_, hlow _ (Nat.le_succ a), Or.inr rfl⟩,
      fun k hk => sub_mem (one_mem _) (mul_mem (hX' k hk) (hlow k (by omega)))⟩
  · rw [capEquation_of_ne hw, hs]
    exact ⟨⟨_, hlow _ (Nat.le_succ a), Or.inl rfl⟩,
      fun k hk => sub_mem (hX' k hk) (hlow k (by omega))⟩

/-- A factor linear in a new coordinate times one linear in an old coordinate reflects membership
in ideals in the other variables. -/
theorem mem_span_of_linear_mul_mem {u : κ} {p : Fin n}
    {l : MvPolynomial (Fin n ⊕ κ) ℂ} (hl : IsLinearIn (Sum.inr u : Fin n ⊕ κ) l)
    {r : MvPolynomial (Fin n) ℂ} (hr : IsLinearIn p r)
    {G : Set (MvPolynomial (Fin n ⊕ κ) ℂ)}
    (hGu : G ⊆ supported ℂ {i : Fin n ⊕ κ | i ≠ Sum.inr u})
    (hGp : G ⊆ supported ℂ {i : Fin n ⊕ κ | i ≠ Sum.inl p})
    {q : MvPolynomial (Fin n ⊕ κ) ℂ} (h : l * rename Sum.inl r * q ∈ Ideal.span G) :
    q ∈ Ideal.span G := by
  rw [mul_assoc] at h
  exact mem_span_of_isLinearIn hGp (hr.rename Sum.inl_injective)
    (mem_span_of_isLinearIn hGu hl h)

/-- Such a product is a nonzerodivisor. -/
theorem isSMulRegular_linear_mul {u : κ} {p : Fin n} {l : MvPolynomial (Fin n ⊕ κ) ℂ}
    (hl : IsLinearIn (Sum.inr u : Fin n ⊕ κ) l) {r : MvPolynomial (Fin n) ℂ}
    (hr : IsLinearIn p r) : IsSMulRegular (MvPolynomial (Fin n ⊕ κ) ℂ) (l * rename Sum.inl r) :=
  isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq => by
    simpa using mem_span_of_linear_mul_mem hl hr (G := ∅) (Set.empty_subset _)
      (Set.empty_subset _) (q := q) (by
        rw [show l * rename Sum.inl r * q = 0 from hq]
        exact zero_mem _)

section Pairs

variable (hn : n ≤ N) {L : Chain (MvPolynomial (Fin n) ℂ) N n}
  (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
  (ha : a + 2 ≤ n) {Ma : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ)}
  (hMa : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) Ma)
  (hb : b + 2 ≤ n) {Mb : Matrix (Fin 2 × Fin N) (Fin b) (MvPolynomial (Fin n) ℂ)}
  (hMb : (L.member b).IsFrameMatrix (stack w (show b ≤ N by omega)) Mb)
  (hab : a ≠ b)

include hX hMa hMb hab

/-- **Two caps**: the equation of either is a nonzerodivisor modulo that of the other. -/
theorem mem_span_of_capEquation_mul_mem {q : MvPolynomial (Fin n) ℂ}
    (h : capEquation w (show a < N by omega) Ma (X ⟨a + 1, by omega⟩) * q ∈
      Ideal.span {capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩)}) :
    q ∈ Ideal.span {capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩)} := by
  obtain ⟨hA, hA'⟩ := isLinearIn_capEquation w hn ha hX hMa
  obtain ⟨hB, hB'⟩ := isLinearIn_capEquation w hn hb hX hMb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact IsSMulRegular.mem_span_comm
      (isSMulRegular_iff_right_eq_zero_of_smul.2 fun _ hx => hA.eq_zero hx)
      (fun x hx => mem_span_of_isLinearIn
        (Set.singleton_subset_iff.2 (hA' _ (by show a + 1 < b + 1; omega))) hB hx) h
  · exact mem_span_of_isLinearIn
      (Set.singleton_subset_iff.2 (hB' _ (by show b + 1 < a + 1; omega))) hA h

/-- **A crossing and a cap**: the equation of the crossing at `a` is a nonzerodivisor modulo that of
the cap at `b`. -/
theorem mem_span_of_crossEquation_mul_mem {u : κ} {l : MvPolynomial (Fin n ⊕ κ) ℂ}
    (hl : IsLinearIn (Sum.inr u : Fin n ⊕ κ) l)
    (hlb : l ∈ supported ℂ {i | i ≠ Sum.inl ⟨b + 1, by omega⟩} ∨ b < a)
    {q : MvPolynomial (Fin n ⊕ κ) ℂ}
    (h : l * rename Sum.inl (capEquation w (show a < N by omega) Ma (X ⟨a + 1, by omega⟩)) * q ∈
      Ideal.span {rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))}) :
    q ∈ Ideal.span
      {rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))} := by
  obtain ⟨hA, hA'⟩ := isLinearIn_capEquation w hn ha hX hMa
  obtain ⟨hB, hB'⟩ := isLinearIn_capEquation w hn hb hX hMb
  have hu : rename (Sum.inl : Fin n → Fin n ⊕ κ)
      (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩)) ∈
        supported ℂ {i | i ≠ Sum.inr u} :=
    rename_mem_supported_of_forall_ne (fun _ => Sum.inl_ne_inr) _
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hab' : ∀ k : Fin n, (k : ℕ) = b + 1 → a + 1 < (k : ℕ) := fun k hk => by omega
    have hr := rename_mem_supported_ne (Sum.inl_injective (α := Fin n) (β := κ))
      (hA' ⟨b + 1, by omega⟩ (hab' _ rfl))
    have hmem := mul_mem (hlb.resolve_right (by omega)) hr
    refine IsSMulRegular.mem_span_comm (isSMulRegular_linear_mul hl hA) ?_ h
    intro x hx
    exact mem_span_of_isLinearIn (Set.singleton_subset_iff.2 hmem)
      (hB.rename (Sum.inl_injective (α := Fin n) (β := κ))) hx
  · exact mem_span_of_linear_mul_mem hl hA (Set.singleton_subset_iff.2 hu)
      (Set.singleton_subset_iff.2
        (rename_mem_supported_ne Sum.inl_injective (hB' _ (by show b + 1 < a + 1; omega)))) h

/-- **Two crossings**: the equation of the crossing at `a` is a nonzerodivisor modulo that of the
crossing at `b`, the new coordinate of each not occurring in the other. -/
theorem mem_span_of_crossEquation_pair {u v : κ}
    {l m : MvPolynomial (Fin n ⊕ κ) ℂ} (hl : IsLinearIn (Sum.inr u : Fin n ⊕ κ) l)
    (hm : IsLinearIn (Sum.inr v : Fin n ⊕ κ) m)
    (hlv : l ∈ supported ℂ {i | i ≠ Sum.inr v}) (hmu : m ∈ supported ℂ {i | i ≠ Sum.inr u})
    (hlb : l ∈ supported ℂ {i | i ≠ Sum.inl ⟨b + 1, by omega⟩} ∨ b < a)
    (hma : m ∈ supported ℂ {i | i ≠ Sum.inl ⟨a + 1, by omega⟩} ∨ a < b)
    {q : MvPolynomial (Fin n ⊕ κ) ℂ}
    (h : l * rename Sum.inl (capEquation w (show a < N by omega) Ma (X ⟨a + 1, by omega⟩)) * q ∈
      Ideal.span
        {m * rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))}) :
    q ∈ Ideal.span
      {m * rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))} := by
  obtain ⟨hA, hA'⟩ := isLinearIn_capEquation w hn ha hX hMa
  obtain ⟨hB, hB'⟩ := isLinearIn_capEquation w hn hb hX hMb
  have hinl (p : MvPolynomial (Fin n) ℂ) (z : κ) :
      rename Sum.inl p ∈ supported ℂ {i : Fin n ⊕ κ | i ≠ Sum.inr z} :=
    rename_mem_supported_of_forall_ne (fun _ => Sum.inl_ne_inr) _
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact IsSMulRegular.mem_span_comm (isSMulRegular_linear_mul hl hA)
      (fun x hx => mem_span_of_linear_mul_mem hm hB
        (Set.singleton_subset_iff.2 (mul_mem hlv (hinl _ v)))
        (Set.singleton_subset_iff.2 (mul_mem (hlb.resolve_right (by omega))
          (rename_mem_supported_ne Sum.inl_injective
            (hA' _ (by show a + 1 < b + 1; omega))))) hx) h
  · exact mem_span_of_linear_mul_mem hl hA
      (Set.singleton_subset_iff.2 (mul_mem hmu (hinl _ u)))
      (Set.singleton_subset_iff.2 (mul_mem (hma.resolve_right (by omega))
        (rename_mem_supported_ne Sum.inl_injective (hB' _ (by show b + 1 < a + 1; omega))))) h

end Pairs

end CautisKamnitzer
