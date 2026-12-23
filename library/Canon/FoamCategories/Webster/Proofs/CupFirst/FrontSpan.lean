import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxShuffle
import Canon.FoamCategories.Webster.Proofs.CupFirst.Placed

/-!
# Diagrams below a box in front with no more black strands before the next red one

Let the box stand in front of all other strands and kill what ends with a black strand at one of
its edges. Below it take an arrangement with as many black strands before the third red one as the
box has. Then a diagram is, up to what the box kills, one of the box followed by one beside it.
Nothing violated is used, so this holds behind further strands on the left too.

## Main results

* `FloerLinks.Webster.CupFirst.unit_mul_e_mem`: the span.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open Canon.KLR (leftPart rightPart)
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}
  {R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)}

variable (R) in
/-- What the box in front kills, and the diagrams of the box followed by diagrams beside it down
to an arrangement. -/
def frontSpan (w : Triple μ l) (S : Triple (μ + g) (l + 2)) :
    Submodule k (Canon.StendhalAlgebra P Lam (μ + g)) :=
  placedKilled (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)) (R : Set _) ⊔
    Submodule.span k {y | ∃ a b w', y =
      (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).hom P a *
        cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (redUnit P _ g ⊗ₜ
          (Canon.KLR.e _ w.toSeq * b * Canon.KLR.e _ (w' : Triple μ l).toSeq))) *
        StendhalAlgebra.e P Lam S}

/-- A diagram of the box beside one of the others splits in values. -/
theorem cornerValue_boxJoin_mul (w : Triple μ l)
    (x : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
    (y : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) (r : RedAlgebra P Lam (μ + g)) :
    cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g
        ((redUnit P _ g * x * redUnit P _ g) ⊗ₜ (Canon.KLR.e _ w.toSeq * y)) * r) =
      (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).hom P
          (cornerValue P _ g x) *
        cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g
          (redUnit P _ g ⊗ₜ (Canon.KLR.e _ w.toSeq * y)) * r) := by
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) w.toSeq with hE
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  have hEE : E * E = E := Canon.KLR.e_mul_self _ _
  have hbU : boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ E) * redUnit P Lam (μ + g) =
      boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ E) := by
    rw [show (u * x * u) ⊗ₜ[k] E = (u * x * u * u) ⊗ₜ[k] (E * E) by
        rw [mul_assoc (u * x) u u, huu, hEE],
      boxJoin_mul_tmul, mul_assoc, boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl w]
  rw [← cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl w x, ← cornerValue_mul, hbU,
    ← mul_assoc, ← boxJoin_mul_tmul, mul_assoc (u * x) u u, huu, ← mul_assoc E E y, hEE]

variable (hmul : ∀ r ∈ R, ∀ u, r * u ∈ R)
  (hedge : HasBlackEdges (R : Set (Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)))

include hmul hedge

/-- **Below the box in front only the box and the strands beside it are left.** -/
theorem unit_mul_e_mem (w : Triple μ l) (S : Triple (μ + g) (l + 2)) {pre mid : List I}
    {post : List (Option I)}
    (hS : S.1 = pre.map some ++ none :: (mid.map some ++ none :: post))
    (hlen : pre.length + mid.length = Canon.KLR.size g)
    (y : Canon.StendhalAlgebra P Lam (μ + g)) :
    (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).unit P * y *
        StendhalAlgebra.e P Lam S ∈ frontSpan R w S := by
  set φ := Canon.KLR.weightCast (extParams P Lam) (embedContent_add (0 : Fin (l + 1)) μ g)
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) w.toSeq with hE
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  obtain ⟨r, rfl⟩ := cornerValue_surjective y
  -- the colours below
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨S.toSeq.1, by rw [embedContent_add]; exact S.toSeq.2⟩
  have hes : φ (Canon.KLR.e (extParams P Lam) s) = Canon.KLR.e _ S.toSeq :=
    Canon.KLR.weightCast_e _ _ _
  have hsub : (s.1.filterMap Sum.getRight?).Pairwise (· < ·) :=
    pairwise_getRight_of_sublist S (List.Sublist.refl _)
  have hzero : ∀ M : List I, redCount (M.map some) = 0 ∧
      ∀ (n : ℕ) (L : List (Option I)), colours n (M.map some ++ L) =
        M.map Sum.inl ++ colours n L := fun M => by
    induction M with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons i M ih => exact ⟨by simpa [redCount] using ih.1, fun n L => by simp [colours, ih.2]⟩
  have hsplit : s.1 = pre.map Sum.inl ++ Sum.inr ((0 : Fin (l + 1)) : ℕ) ::
      (mid.map Sum.inl ++ Sum.inr (((0 : Fin (l + 1)) : ℕ) + 1) :: colours 2 post) := by
    show colours 0 S.1 = _
    rw [hS, (hzero pre).2, colours, (hzero mid).2, colours]
    rfl
  obtain ⟨c, hc⟩ := Canon.KLR.exists_shuffle_sum (P := extParams P Lam) s (φ.symm r)
  -- the diagram is the sum over shuffles
  have hr : boxJoin 0 Lam P μ g (u ⊗ₜ E) * r * Canon.KLR.e _ S.toSeq =
      ∑ f, φ (Canon.KLR.juxtapose (extParams P Lam) _ _
        ((embedIso P g (redValue_boxColour 0 Lam) u ⊗ₜ
          embedIso P μ (redValue_restColour 0 Lam) E) *
          (c f * Canon.KLR.e _ f.leftSeq ⊗ₜ Canon.KLR.e _ f.rightSeq)) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) * Canon.KLR.e _ s)) := by
    rw [← hes, boxJoin_tmul]
    nth_rw 1 [← AlgEquiv.apply_symm_apply φ r]
    rw [← map_mul, ← map_mul, ← Canon.KLR.juxtapose_mul_concatUnit, mul_assoc, mul_assoc,
      ← mul_assoc _ (φ.symm r), hc, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [φ, map_mul, mul_assoc]
  have hval : (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).unit P *
      cornerValue P Lam (μ + g) r * StendhalAlgebra.e P Lam S =
      cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (u ⊗ₜ E) * r * Canon.KLR.e _ S.toSeq) := by
    rw [mul_assoc _ _ (Canon.KLR.e _ S.toSeq),
      cornerValue_redUnit_box_mul (j := (0 : Fin (l + 1))) rfl,
      cornerValue_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl w, ← redUnit_mul_toSeq S,
      ← mul_assoc r, cornerValue_mul, cornerValue_e, mul_assoc]
  rw [hval, hr, map_sum]
  refine sum_mem fun f _ => ?_
  obtain ⟨z, hz⟩ := exists_embedSeq_eq strictMono_boxColour f.leftSeq
    (hsub.sublist ((leftPart_sublist f.1 s.1).filterMap _))
  obtain ⟨w', hw'⟩ := exists_embedSeq_eq strictMono_restColour f.rightSeq
    (hsub.sublist ((rightPart_sublist f.1 s.1).filterMap _))
  induction c f using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd =>
    simp only [mul_add, add_mul, map_add]
    exact add_mem hc hd
  | tmul a b =>
    obtain ⟨a, rfl⟩ := (embedIso P g (redValue_boxColour 0 Lam)).surjective a
    obtain ⟨b, rfl⟩ := (embedIso P μ (redValue_restColour 0 Lam)).surjective b
    set x := u * a * Canon.KLR.e _ z.toSeq with hx
    have hxu : u * x * u = x := by
      rw [hx, ← mul_assoc, ← mul_assoc, huu, mul_assoc _ (Canon.KLR.e _ z.toSeq) u, hu,
        toSeq_mul_redUnit]
    have hterm : φ (Canon.KLR.juxtapose (extParams P Lam) _ _
        ((embedIso P g (redValue_boxColour 0 Lam) u ⊗ₜ
          embedIso P μ (redValue_restColour 0 Lam) E) *
          ((embedIso P g (redValue_boxColour 0 Lam) a ⊗ₜ
            embedIso P μ (redValue_restColour 0 Lam) b) *
              Canon.KLR.e _ f.leftSeq ⊗ₜ Canon.KLR.e _ f.rightSeq)) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) * Canon.KLR.e _ s)) =
      boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ (E * (b * Canon.KLR.e _ w'.toSeq))) *
        φ (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) * Canon.KLR.e _ s) := by
      rw [hxu, hx, boxJoin_tmul, map_mul φ, ← hz, ← hw', embedSeq, embedSeq, ← embedIso_e P g
        (redValue_boxColour 0 Lam), ← embedIso_e P μ (redValue_restColour 0 Lam)]
      simp only [φ, Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_assoc]
    rw [hterm, cornerValue_boxJoin_mul]
    by_cases hf : IsDeadShuffle ((boxKilledColours P Lam 0 g R).map
        (embedIso P g (redValue_boxColour 0 Lam)).toLinearMap) ⊥ f
    · rcases hf with hf | hf
      · -- killed in the box
        refine Submodule.mem_sup_left (Submodule.subset_span ⟨_, .inr ⟨_, ?_, rfl⟩⟩)
        have h := hf (embedIso P g (redValue_boxColour 0 Lam) (u * a))
        rw [← hz, embedSeq, ← embedIso_e P g (redValue_boxColour 0 Lam), ← map_mul] at h
        obtain ⟨x', hx', he⟩ := Submodule.mem_map.1 h
        obtain rfl := (embedIso P g (redValue_boxColour 0 Lam)).injective he
        simpa [hx] using mem_boxKilledColours.1 hx' 1
      · -- no strands beside it
        have h := hf 1
        rw [one_mul, ← hw', embedSeq, ← embedIso_e P μ (redValue_restColour 0 Lam),
          Submodule.mem_bot, map_eq_zero_iff _ (AlgEquiv.injective _)] at h
        rw [h, mul_zero, mul_zero, TensorProduct.tmul_zero, map_zero, zero_mul, map_zero,
          mul_zero]
        exact zero_mem _
    · obtain ⟨hle, hmask⟩ := eq_middleMask_of_not_dead hmul hedge hsub hsplit f hf
      have hmid : mid.length = Canon.KLR.size g := by omega
      have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hf1 : f.1 = List.replicate (mid.length + 2) true ++
          List.replicate (colours 2 post).length false := by
        rw [hmask hmid, middleMask, List.length_map, hpre]
        rfl
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨cornerValue P _ g x, b, w', ?_⟩)
      rw [hf1, Canon.KLR.shuffleLetters_replicate_append_replicate, mul_assoc _ b]
      simp only [Canon.KLR.crossingWord, List.map_nil, List.prod_nil, one_mul, hes]
      rw [mul_assoc, ← redUnit_mul_toSeq S, ← mul_assoc, cornerValue_mul, cornerValue_e]

end FloerLinks.Webster.CupFirst

end
