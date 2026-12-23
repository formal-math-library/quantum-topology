import Canon.Lemmas.BMW.TangleSurjective

/-!
# Generators of the Kauffman tangle algebra when a strand is present

On at least one strand the crossings and the cups over caps generate the Kauffman tangle algebra
for every value `δ` of a free loop.  A closure of the last two strands is undone by a zigzag with
the strand on their left, so that no loop has to be removed.

## Main results

* `KauffmanTangleAlgebra.generated_succ_eq_top`: the generators generate, on `n + 1` strands.
* `BWMAlgebra.toTangle_surjective_of_pos`: the map of Morton and Wassermann is surjective on at
  least one strand.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n m : ℕ}

/-- A cap at the last two of `m + 3` points over a cup at the two points before is a strand. -/
theorem regularEq_cap_cup (m : ℕ) :
    RegularEq (m + 1) (m + 1) [capRow (m + 1), pad m 1 [.min]] [] := by
  have hz : RegularEq (m + 1) (m + 1)
      ([[Elementary.id, .max], [.min, .id]].map (pad m 0)) ([[Elementary.id]].map (pad m 0)) :=
    regularEq_of_local (Or.inl (by decide)) m 0
      (isSliced_two (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends]))
      (isSliced_row (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends]))
  have h := hz.trans (by simpa [pad, List.replicate_add] using regularEq_strands (m + 1))
  simpa [capRow, pad, List.replicate_add] using h

/-- A cap at the two points before the last of `m + 3` over a cup at the last two is a strand. -/
theorem regularEq_cap_cup' (m : ℕ) :
    RegularEq (m + 1) (m + 1) [pad m 1 [.max], cupRow (m + 1)] [] := by
  have hz : RegularEq (m + 1) (m + 1)
      ([[Elementary.max, .id], [.id, .min]].map (pad m 0)) ([[Elementary.id]].map (pad m 0)) :=
    regularEq_of_local (Or.inl (by decide)) m 0
      (isSliced_two (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends]))
      (isSliced_row (by simp [simpleEnds, pad, Elementary.ends])
        (by simp [simpleEnds, pad, Elementary.ends]))
  have h := hz.trans (by simpa [pad, List.replicate_add] using regularEq_strands (m + 1))
  simpa [cupRow, pad, List.replicate_add] using h

/-- The cup over a cap at the two points before the last of `m + 3`. -/
theorem isSliced_before (m : ℕ) :
    IsSliced [pad m 1 [Elementary.min], pad m 1 [Elementary.max]] (m + 1 + 2) (m + 1 + 2) :=
  isSliced_cupCap (by omega)

/-- The class of the cup over a cap at the two points before the last of `m + 3`. -/
noncomputable abbrev before (m : ℕ) : KauffmanTangleAlgebra R lam δ z (m + 1 + 2) :=
  mk lam δ z (StripTangle.mk _ (isSliced_before m))

/-- A closure of the last two strands is not changed by two crossed cups over caps on top. -/
theorem closeLast_before_mul_E_mul (x : KauffmanTangleAlgebra R lam δ z (m + 1 + 2)) :
    closeLast lam δ z (m + 1)
        (before lam δ z m * (E lam δ z (n := m + 1 + 2) (Fin.last (m + 1)) * x)) =
      closeLast lam δ z (m + 1) x := by
  suffices H : (closeLast lam δ z (m + 1)).comp ((LinearMap.mulLeft R (before lam δ z m)).comp
      (LinearMap.mulLeft R (E lam δ z (Fin.last (m + 1))))) = closeLast lam δ z (m + 1) from
    LinearMap.congr_fun H x
  refine linearMap_ext lam δ z fun w hw => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, E_last_eq, mk_mul_mk, closeLast_mk]
  have hc := isSliced_closeWord hw
  have h₂ := (regularEq_cap_cup' m).append hc
  have h₁ := (regularEq_cap_cup m).append h₂.left
  rw [mk_cast lam δ z (w' := [capRow (m + 1), pad m 1 [.min]] ++
    ([pad m 1 [.max], cupRow (m + 1)] ++ closeWord (m + 1) w)) (by simp [closeWord]),
    mk_eq_of_regularEq lam δ z (h₁.trans (by simpa using h₂))]
  rfl

/-- A closure of the last two strands is not changed by two crossed cups over caps below. -/
theorem closeLast_mul_E_mul_before (x : KauffmanTangleAlgebra R lam δ z (m + 1 + 2)) :
    closeLast lam δ z (m + 1)
        (x * E lam δ z (n := m + 1 + 2) (Fin.last (m + 1)) * before lam δ z m) =
      closeLast lam δ z (m + 1) x := by
  suffices H : (closeLast lam δ z (m + 1)).comp ((LinearMap.mulRight R (before lam δ z m)).comp
      (LinearMap.mulRight R (E lam δ z (Fin.last (m + 1))))) = closeLast lam δ z (m + 1) from
    LinearMap.congr_fun H x
  refine linearMap_ext lam δ z fun w hw => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, E_last_eq, mk_mul_mk, closeLast_mk]
  have hc := isSliced_closeWord hw
  have h₂ := (regularEq_cap_cup m).prepend hc
  have h₁ := (regularEq_cap_cup' m).prepend h₂.left
  rw [mk_cast lam δ z (w' := closeWord (m + 1) w ++ [capRow (m + 1), pad m 1 [.min]] ++
    [pad m 1 [.max], cupRow (m + 1)]) (by simp [closeWord]),
    mk_eq_of_regularEq lam δ z (h₁.trans (by simpa using h₂))]
  exact mk_cast lam δ z (by simp) _

/-- The closure of the cup over a cap before the last two points is the unit. -/
theorem closeLast_before : closeLast lam δ z (m + 1) (before lam δ z m) = 1 := by
  rw [closeLast_mk]
  have h₁ := (regularEq_cap_cup m).append (regularEq_cap_cup' m).left
  rw [mk_cast lam δ z (w' := [capRow (m + 1), pad m 1 [.min]] ++
    [pad m 1 [.max], cupRow (m + 1)]) (by simp [closeWord]),
    mk_eq_of_regularEq lam δ z (h₁.trans (by simpa using regularEq_cap_cup' m))]
  exact mk_nil lam δ z _

/-- The closure takes generated elements to generated elements, when a strand is left. -/
theorem closeLast_succ_mem {x : KauffmanTangleAlgebra R lam δ z (m + 1 + 2)}
    (hx : x ∈ generated lam δ z (m + 1 + 2)) :
    closeLast lam δ z (m + 1) x ∈ generated lam δ z (m + 1) := by
  rw [← range_eq_generated lam δ z] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨c, hc⟩ := BWMAlgebra.exists_eLast_mul_mul_eLast lam δ z (m + 1) y
  refine ⟨c, ?_⟩
  rw [(BWMAlgebra.commute_incl_last lam δ z (m + 1) c).2.eq] at hc
  have h := congrArg (fun w => closeLast lam δ z (m + 1)
    (before lam δ z m * (BWMAlgebra.toTangle lam δ z (m + 1 + 2) w * before lam δ z m))) hc
  simp only [map_mul, BWMAlgebra.toTangle_e, mul_assoc] at h
  rw [closeLast_before_mul_E_mul, closeLast_before_mul_E_mul, closeLast_hom_incl_mul,
    closeLast_before, mul_one, ← mul_assoc, closeLast_mul_E_mul_before] at h
  exact h.symm

/-- A generated word between the caps and the cups is generated, when a strand is left. -/
theorem mk_sandwich_succ_mem : ∀ (k n : ℕ) (X : List (List Elementary))
    (hX : IsSliced X (n + 1 + 2 * k) (n + 1 + 2 * k)),
    mk lam δ z (StripTangle.mk X hX) ∈ generated lam δ z (n + 1 + 2 * k) →
    mk lam δ z (StripTangle.mk (caps (n + 1) k ++ X ++ cups (n + 1) k)
      (isSliced_stack (isSliced_stack (isSliced_caps _ k) hX) (isSliced_cups _ k))) ∈
        generated lam δ z (n + 1)
  | 0, n, X, hX, h => by
    rw [mk_cast lam δ z (w' := X) (by simp [caps, cups])]
    exact h
  | k + 1, n, X, hX, h => by
    have h' := mk_mem_of_eq lam δ z
      (show n + 1 + 2 * (k + 1) = n + 2 + 1 + 2 * k by omega) hX h
    have := closeLast_succ_mem lam δ z (mk_sandwich_succ_mem k (n + 2) X _ h')
    rw [closeLast_mk] at this
    rw [mk_cast lam δ z (w' := closeWord (n + 1) (caps (n + 2 + 1) k ++ X ++ cups (n + 2 + 1) k))
      (by simp [caps, cups, closeWord])]
    exact this

/-- Some word of cups over caps between the caps and the cups is no tangle at all. -/
theorem exists_letterWord_sandwich : ∀ k n : ℕ, ∃ Z, IsLetterWord (n + 1 + 2 * k) Z ∧
    RegularEq (n + 1) (n + 1) (caps (n + 1) k ++ (Z ++ cups (n + 1) k)) []
  | 0, n => ⟨[], .nil, .refl rfl⟩
  | k + 1, n => by
    obtain ⟨Z, hZ, hr⟩ := exists_letterWord_sandwich k (n + 2)
    obtain ⟨X, hX, hr'⟩ := (IsLetterWord.nil.cupCap n 1 (N := n + 2 + 1) (by omega)).exists_cups k
    have hw : n + 2 + 1 + 2 * k = n + 1 + 2 * (k + 1) := by omega
    refine ⟨Z ++ X, hw ▸ hZ.append hX, ?_⟩
    have hc := isSliced_cupRow (n + 1)
    have h₁ := ((hr'.symm.prepend hZ.isSliced).prepend (isSliced_stack (isSliced_capRow (n + 1))
      (isSliced_caps (n + 1 + 2) k))).append hc
    have h₂ := ((hr.append (isSliced_before n)).append hc).prepend (isSliced_capRow (n + 1))
    have h₃ := ((regularEq_cap_cup n).append (regularEq_cap_cup' n).left).trans
      (regularEq_cap_cup' n)
    simpa [caps, cups] using (h₁.trans (by simpa using h₂)).trans (by simpa using h₃)

/-- **On at least one strand the crossings and the cups over caps generate** the Kauffman tangle
algebra, for all parameters. -/
theorem generated_succ_eq_top : generated lam δ z (n + 1) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rintro x -
  obtain ⟨y, rfl⟩ := proj_surjective lam δ z (n + 1) x
  induction y using MonoidAlgebra.induction_on with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p hp => rw [map_smul]; exact Subalgebra.smul_mem _ hp c
  | of T =>
    induction T using Quotient.inductionOn with
    | _ a =>
      change mk lam δ z (StripTangle.mk a.1 a.2) ∈ generated lam δ z (n + 1)
      obtain ⟨k, X, hX, hr⟩ := exists_letterWord a.2
      obtain ⟨Z, hZ, hr'⟩ := exists_letterWord_sandwich k n
      have h := mk_sandwich_succ_mem lam δ z k n _ (hZ.append hX).isSliced
        ((hZ.append hX).mk_mem lam δ z)
      have h₁ := (hr.symm.prepend hZ.isSliced).prepend (isSliced_caps (n + 1) k)
      have h₂ := hr'.append a.2
      rw [mk_cast lam δ z (w' := caps (n + 1) k ++ (Z ++ (X ++ cups (n + 1) k))) (by simp),
        mk_eq_of_regularEq lam δ z (h₁.trans (by simpa using h₂))] at h
      exact h

end KauffmanTangleAlgebra

namespace BWMAlgebra

open KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- On at least one strand the map of Morton and Wassermann is surjective, for all parameters. -/
theorem toTangle_surjective_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (toTangle lam δ z n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← AlgHom.range_eq_top, range_eq_generated, generated_succ_eq_top]

end BWMAlgebra
