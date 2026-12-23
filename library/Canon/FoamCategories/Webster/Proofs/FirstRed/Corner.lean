/-
Bases of the layers of the left factor, juxtaposed with the last block.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.Front
import Canon.FoamCategories.Webster.Proofs.FirstRed.Slices
import Canon.FoamCategories.Webster.Proofs.StratumSplit

/-!
# Layers of the left factor inside a stratum

Between triples of rank `q` along the last red strand, the diagrams modulo lower rank are
juxtapositions, so bases of the layers of a ranking of the left parts give bases of the finer
layers of rank `q`.

## Main statements

* `FloerLinks.Webster.exists_fineLayerBases`: the bases inside a stratum.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped TensorProduct Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin (ℓ + 2) → I → ℕ) {ν ν₁ ν₂ : I →₀ ℕ} (r : List (Option I) → ℕ)

/-- The left part of a juxtaposition with a block. -/
theorem leftPart_placeAppend (h : ν₁ + ν₂ = ν) (u : Triple ν₁ (ℓ + 1)) {c : Triple ν₂ 1}
    (hc : IsLastBlock ν₂ c) : leftPart (placeAppend h u c).1 = u.1 := by
  obtain ⟨S, hS, -⟩ := hc.exists_eq
  show leftPart (u.1 ++ c.1) = _
  rw [hS, ← List.reverse_reverse S, (tailBlock_eq _ _).2.2]

/-- The triples below rank `q`, or of rank `q` with left part below `ρ`. -/
def fineIdeal (q ρ : ℕ) : Ideal (TensorProductAlgebra P lam ν) :=
  tripleIdeal P lam fun v => tailLength v.1 < q ∨ tailLength v.1 = q ∧ r (leftPart v.1) < ρ

/-- The finer ideals are two-sided. -/
instance fineIdeal_isTwoSided (q ρ : ℕ) : (fineIdeal (ν := ν) P lam r q ρ).IsTwoSided :=
  tripleIdeal_isTwoSided P lam _

/-- The finer ideals contain lower rank. -/
theorem layerIdeal_le_fineIdeal {q ρ : ℕ} (hq : q ≤ KLR.size ν + 1) :
    layerIdeal (ν := ν) P lam q ≤ fineIdeal P lam r q ρ := by
  rw [layerIdeal, rankIdeal_eq_tripleIdeal hq]
  exact tripleIdeal_mono fun v hv => Or.inl hv

variable {P lam r} {q ρ : ℕ}

/-- What goes to a juxtaposition modulo lower rank and lies in the finer ideal. -/
theorem mem_fineIdeal_of_mk_eq (hq : q ≤ KLR.size ν + 1) {x y : TensorProductAlgebra P lam ν}
    (h : stratumMk P lam ν q x = stratumMk P lam ν q y) (hy : y ∈ fineIdeal P lam r q ρ) :
    x ∈ fineIdeal P lam r q ρ := by
  rw [← sub_add_cancel x y]
  exact add_mem (layerIdeal_le_fineIdeal P lam r hq (Ideal.Quotient.eq.1 h)) hy

/-- Diagrams between juxtapositions of one splitting lift to tensors between the factors. -/
theorem exists_splitLift (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q) (u' : Triple ν₁ (ℓ + 1))
    {c' : Triple ν₂ 1} (hc' : IsLastBlock ν₂ c') (u : Triple ν₁ (ℓ + 1)) {c : Triple ν₂ 1}
    (hc : IsLastBlock ν₂ c) (y : TensorProductAlgebra P lam ν) :
    ∃ d, (TensorProductAlgebra.e P _ u' ⊗ₜ TensorProductAlgebra.e P _ c') * d *
          (TensorProductAlgebra.e P _ u ⊗ₜ TensorProductAlgebra.e P _ c) = d ∧
      splitHom P lam h hq d = stratumMk P lam ν q
        (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
          TensorProductAlgebra.e P lam (placeAppend h u c)) := by
  obtain ⟨d, hd⟩ := (stratumMk_between P lam h hq u' hc' (placeAppend h u c)
    ((tailLength_placeAppend h u hc).trans hq) y).1 u c rfl
  refine ⟨TensorProduct.map (Submodule.subtype _) (Submodule.subtype _) d, ?_, hd⟩
  clear hd
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨h1, h2⟩ := fixed_of_mem_between P _ a.2
    obtain ⟨h3, h4⟩ := fixed_of_mem_between P _ b.2
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
      Algebra.TensorProduct.tmul_mul_tmul, h1, h2, h3, h4]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- Diagrams between juxtapositions of different splittings have lower rank. -/
theorem stratumMk_between_eq_zero {ν₁' ν₂' : I →₀ ℕ} (h' : ν₁' + ν₂' = ν) (h : ν₁ + ν₂ = ν)
    (hq' : KLR.size ν₂' = q) (hne : ν₂' ≠ ν₂) (u' : Triple ν₁' (ℓ + 1)) {c' : Triple ν₂' 1}
    (hc' : IsLastBlock ν₂' c') (u : Triple ν₁ (ℓ + 1)) {c : Triple ν₂ 1}
    (hc : IsLastBlock ν₂ c) (hq : KLR.size ν₂ = q) (y : TensorProductAlgebra P lam ν) :
    stratumMk P lam ν q (TensorProductAlgebra.e P lam (placeAppend h' u' c') * y *
      TensorProductAlgebra.e P lam (placeAppend h u c)) = 0 :=
  (stratumMk_between P lam h' hq' u' hc' (placeAppend h u c)
    ((tailLength_placeAppend h u hc).trans hq) y).2 fun _ _ hc'' he =>
      hne (eq_of_placeAppend_eq hc'' hc he)

/-- Tensors of a layer ideal juxtapose into the finer ideal. -/
theorem exists_mem_fineIdeal_of_tensorIdeal (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q)
    {d : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
      TensorProductAlgebra P (fun b : Fin 1 => lam (Fin.natAdd (ℓ + 1) b)) ν₂}
    (hd : d ∈ tensorIdeal (tripleIdeal P (fun a => lam (Fin.castAdd 1 a)) fun u => r u.1 < ρ)) :
    ∃ y ∈ fineIdeal P lam r q ρ, stratumMk P lam ν q y = splitHom P lam h hq d := by
  have hqν : q ≤ KLR.size ν + 1 := by
    rw [← hq, ← h, KLR.size_add]
    omega
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, y', rfl⟩ := hz
    revert y'
    refine tripleIdeal_induction
      { carrier := {l | ∀ y', ∃ y ∈ fineIdeal P lam r q ρ,
          stratumMk P lam ν q y = splitHom P lam h hq (l ⊗ₜ y')}
        zero_mem' := fun y' => ⟨0, zero_mem _, by simp⟩
        add_mem' := fun {a b} ha hb y' => by
          obtain ⟨x, hx, hx'⟩ := ha y'
          obtain ⟨x₂, hx₂, hx₂'⟩ := hb y'
          exact ⟨x + x₂, add_mem hx hx₂, by
            rw [map_add, hx', hx₂', TensorProduct.add_tmul, map_add]⟩
        neg_mem' := fun {a} ha y' => by
          obtain ⟨x, hx, hx'⟩ := ha y'
          exact ⟨-x, neg_mem hx, by rw [map_neg, hx', TensorProduct.neg_tmul, map_neg]⟩ }
      (fun u a b hu y' => ?_) hl
    obtain ⟨A, hA⟩ := Ideal.Quotient.mkₐ_surjective k (layerIdeal (ν := ν) P lam q)
      (splitHom P lam h hq (a ⊗ₜ 1))
    obtain ⟨B, hB⟩ := Ideal.Quotient.mkₐ_surjective k (layerIdeal (ν := ν) P lam q)
      (splitHom P lam h hq (b ⊗ₜ y'))
    refine ⟨A * (∑ c, TensorProductAlgebra.e P lam (placeAppend h u c)) * B,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (sum_mem fun c _ => ?_)), ?_⟩
    · by_cases hc : IsLastBlock ν₂ c
      · refine e_mem_tripleIdeal (Or.inr ⟨(tailLength_placeAppend h u hc).trans hq, ?_⟩)
        rwa [leftPart_placeAppend h u hc]
      · exact layerIdeal_le_fineIdeal P lam r hqν
          (Ideal.Quotient.eq_zero_iff_mem.1 (stratumMk_e_eq_zero P lam h hq u hc))
    · rw [map_mul, map_mul, map_sum, hA, hB]
      simp only [← splitHom_e P lam h hq, ← map_sum, ← TensorProduct.tmul_sum, Components.sum_e,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      simp
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨x, hx, hx'⟩ := hz
    obtain ⟨x₂, hx₂, hx₂'⟩ := hz'
    exact ⟨x + x₂, add_mem hx hx₂, by rw [map_add, hx', hx₂', map_add]⟩
  | smul a z _ hz =>
    obtain ⟨x, hx, hx'⟩ := hz
    exact ⟨a • x, by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx,
      by rw [map_smul, hx', map_smul]⟩

/-- The finer ideal between juxtapositions comes from tensors of the layer ideal. -/
theorem tensorIdeal_of_mem_fineIdeal (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q)
    (u' : Triple ν₁ (ℓ + 1)) {c' : Triple ν₂ 1} (hc' : IsLastBlock ν₂ c')
    (u : Triple ν₁ (ℓ + 1)) {c : Triple ν₂ 1} (hc : IsLastBlock ν₂ c)
    {y : TensorProductAlgebra P lam ν} (hy : y ∈ fineIdeal P lam r q ρ)
    {d : TensorProductAlgebra P (fun a => lam (Fin.castAdd 1 a)) ν₁ ⊗[k]
      TensorProductAlgebra P (fun b : Fin 1 => lam (Fin.natAdd (ℓ + 1) b)) ν₂}
    (hd : splitHom P lam h hq d = stratumMk P lam ν q
      (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
        TensorProductAlgebra.e P lam (placeAppend h u c))) :
    d ∈ tensorIdeal (tripleIdeal P (fun a => lam (Fin.castAdd 1 a)) fun u => r u.1 < ρ) := by
  set T := tensorIdeal (k := k) (Y := TensorProductAlgebra P
    (fun b : Fin 1 => lam (Fin.natAdd (ℓ + 1) b)) ν₂)
    (tripleIdeal P (fun a => lam (Fin.castAdd 1 a)) fun u : Triple ν₁ (ℓ + 1) => r u.1 < ρ)
  obtain ⟨d₀, hd₀, he⟩ : ∃ d₀ ∈ T, splitHom P lam h hq d₀ = stratumMk P lam ν q
      (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
        TensorProductAlgebra.e P lam (placeAppend h u c)) := by
    refine tripleIdeal_induction
      { carrier := {y | ∃ d₀ ∈ T, splitHom P lam h hq d₀ = stratumMk P lam ν q
          (TensorProductAlgebra.e P lam (placeAppend h u' c') * y *
            TensorProductAlgebra.e P lam (placeAppend h u c))}
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        add_mem' := fun {a b} ⟨x, hx, hx'⟩ ⟨x₂, hx₂, hx₂'⟩ => ⟨x + x₂, add_mem hx hx₂, by
          rw [map_add, hx', hx₂', ← map_add, mul_add, add_mul]⟩
        neg_mem' := fun {a} ⟨x, hx, hx'⟩ => ⟨-x, neg_mem hx, by
          rw [map_neg, hx', ← map_neg, mul_neg, neg_mul]⟩ }
      (fun w a b hw => ?_) hy
    rw [AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    rw [show TensorProductAlgebra.e P lam (placeAppend h u' c') *
        (a * TensorProductAlgebra.e P lam w * b) *
          TensorProductAlgebra.e P lam (placeAppend h u c) =
          (TensorProductAlgebra.e P lam (placeAppend h u' c') * a *
            TensorProductAlgebra.e P lam w) * (TensorProductAlgebra.e P lam w * b *
              TensorProductAlgebra.e P lam (placeAppend h u c)) by
        simp only [mul_assoc]
        rw [← mul_assoc (TensorProductAlgebra.e P lam w) (TensorProductAlgebra.e P lam w),
          TensorProductAlgebra.e_mul_self], map_mul]
    rcases hw with hw | ⟨hwq, hwr⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, map_mul _ (_ * a), show stratumMk P lam ν q (TensorProductAlgebra.e P lam w) = 0
        from Ideal.Quotient.eq_zero_iff_mem.2 (e_mem_layerIdeal P lam hw), mul_zero, zero_mul]
    obtain ⟨ν₁', ν₂', h', u'', c'', hc'', rfl, hsize⟩ := exists_placeAppend w
    by_cases hν : ν₂' = ν₂
    swap
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, stratumMk_between_eq_zero h' h (hsize.trans hwq) hν u'' hc'' u hc hq b,
        mul_zero]
    subst hν
    obtain rfl : ν₁' = ν₁ := add_right_cancel (h'.trans h.symm)
    obtain ⟨d₁, -, he₁⟩ := exists_splitLift h hq u' hc' u'' hc'' a
    obtain ⟨d₂, hfix, he₂⟩ := exists_splitLift h hq u'' hc'' u hc b
    refine ⟨d₁ * d₂, mul_mem_tensorIdeal _ ?_, by rw [map_mul, he₁, he₂]⟩
    rw [← hfix, mul_assoc]
    refine tensorIdeal_mul_mem (tmul_mem_tensorIdeal (e_mem_tripleIdeal ?_) _) _
    rwa [← leftPart_placeAppend h u'' hc'']
  exact splitHom_injective P lam h hq (he.trans hd.symm) ▸ hd₀

variable (P lam)

/-- **Bases inside a stratum**: bases of a layer of the left parts, juxtaposed. -/
theorem exists_fineLayerBases {n : ℕ} (hρ : ρ ≤ n) (h : ν₁ + ν₂ = ν) (hq : KLR.size ν₂ = q)
    (u : Triple ν₁ (ℓ + 1)) {c : Triple ν₂ 1} (hc : IsLastBlock ν₂ c)
    (hB : Ranked.HasLayerBases
      (fun u : Triple ν₁ (ℓ + 1) => TensorProductAlgebra.e P (fun a => lam (Fin.castAdd 1 a)) u)
      (fun u => r u.1) n) :
    ∃ (m : ℕ) (row : Fin m → Triple ν (ℓ + 2)) (θ : Fin m → TensorProductAlgebra P lam ν),
      (∀ j, tailLength (row j).1 = q ∧ r (leftPart (row j).1) = ρ ∧
        TensorProductAlgebra.e P lam (row j) * θ j = θ j ∧
          θ j * TensorProductAlgebra.e P lam (placeAppend h u c) = θ j) ∧
      (∀ (v : Triple ν (ℓ + 2)) b, tailLength v.1 = q → r (leftPart v.1) = ρ →
        ∃ g : Fin m → TensorProductAlgebra P lam ν, TensorProductAlgebra.e P lam v * b *
          TensorProductAlgebra.e P lam (placeAppend h u c) - ∑ j, g j * θ j ∈
            fineIdeal P lam r q ρ) ∧
      ∀ (v : Triple ν (ℓ + 2)) (g : Fin m → TensorProductAlgebra P lam ν), tailLength v.1 = q →
        (∀ j, g j ∈ between P lam v (row j)) → ∑ j, g j * θ j ∈ fineIdeal P lam r q ρ →
          ∀ j, g j ∈ fineIdeal P lam r q ρ := by
  obtain ⟨m, row', θ', hθ', hspan, hfree⟩ := hB ρ u
  simp only [rankIdeal_eq_tripleIdeal hρ] at hspan hfree hθ'
  have hqν : q ≤ KLR.size ν + 1 := by
    rw [← hq, ← h, KLR.size_add]
    omega
  choose θ₀ hθ₀ using fun j => Ideal.Quotient.mkₐ_surjective k (layerIdeal (ν := ν) P lam q)
    (splitHom P lam h hq (θ' j ⊗ₜ TensorProductAlgebra.e P _ c))
  let θ : Fin m → TensorProductAlgebra P lam ν := fun j =>
    TensorProductAlgebra.e P lam (placeAppend h (row' j) c) * θ₀ j *
      TensorProductAlgebra.e P lam (placeAppend h u c)
  have hθ : ∀ j, stratumMk P lam ν q (θ j) =
      splitHom P lam h hq (θ' j ⊗ₜ TensorProductAlgebra.e P _ c) := fun j => by
    rw [map_mul, map_mul, hθ₀, ← splitHom_e P lam h hq, ← splitHom_e P lam h hq, ← map_mul,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      (hθ' j).2.1, (hθ' j).2.2, TensorProductAlgebra.e_mul_self, TensorProductAlgebra.e_mul_self]
  refine ⟨m, fun j => placeAppend h (row' j) c, θ, fun j => ⟨(tailLength_placeAppend h _ hc).trans
    hq, by rw [leftPart_placeAppend h _ hc, (hθ' j).1], ?_, ?_⟩, ?_, ?_⟩
  · simp only [θ, ← mul_assoc, TensorProductAlgebra.e_mul_self]
  · simp only [θ, mul_assoc, TensorProductAlgebra.e_mul_self]
  · intro v b hv hvr
    obtain ⟨ν₁', ν₂', h', u', c', hc', rfl, hsize⟩ := exists_placeAppend v
    by_cases hν : ν₂' = ν₂
    swap
    · refine ⟨0, mem_fineIdeal_of_mk_eq hqν
        (y := 0) ?_ (zero_mem _)⟩
      simp [stratumMk_between_eq_zero h' h (hsize.trans hv) hν u' hc' u hc hq b]
    subst hν
    obtain rfl : ν₁' = ν₁ := add_right_cancel (h'.trans h.symm)
    rw [leftPart_placeAppend h u' hc'] at hvr
    obtain ⟨d, hfix, hd⟩ := exists_splitLift h hq u' hc' u hc b
    obtain ⟨G, hG⟩ : ∃ G : Fin m → _,
        (TensorProductAlgebra.e P _ u' ⊗ₜ TensorProductAlgebra.e P _ c') * d *
            (TensorProductAlgebra.e P _ u ⊗ₜ TensorProductAlgebra.e P _ c) -
          ∑ j, G j * (θ' j ⊗ₜ[k] TensorProductAlgebra.e P _ c) ∈
            tensorIdeal (tripleIdeal P (fun a => lam (Fin.castAdd 1 a)) fun u => r u.1 < ρ) := by
      clear hfix hd
      induction d using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul a a' =>
        obtain ⟨g, hg⟩ := hspan u' 1 a hvr
        rw [one_mul] at hg
        refine ⟨fun j => g j ⊗ₜ (TensorProductAlgebra.e P _ c' * a'), ?_⟩
        simp only [Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.sum_tmul,
          ← TensorProduct.sub_tmul]
        exact tmul_mem_tensorIdeal hg _
      | add a a' ha ha' =>
        obtain ⟨G, hG⟩ := ha
        obtain ⟨G', hG'⟩ := ha'
        refine ⟨G + G', ?_⟩
        convert add_mem hG hG' using 1
        simp only [mul_add, add_mul, Pi.add_apply, Finset.sum_add_distrib]
        abel
    rw [hfix] at hG
    choose g hg using fun j => Ideal.Quotient.mkₐ_surjective k (layerIdeal (ν := ν) P lam q)
      (splitHom P lam h hq (G j))
    obtain ⟨y, hy, hy'⟩ := exists_mem_fineIdeal_of_tensorIdeal h hq hG
    refine ⟨g, mem_fineIdeal_of_mk_eq hqν ?_ hy⟩
    simp only [map_sub, map_sum, map_mul, hy', hd, hg, hθ]
  · intro v g hv hbet hsum j
    obtain ⟨ν₁', ν₂', h', u', c', hc', rfl, hsize⟩ := exists_placeAppend v
    have hfix := fun j => fixed_of_mem_between P lam (hbet j)
    by_cases hν : ν₂' = ν₂
    swap
    · refine mem_fineIdeal_of_mk_eq hqν (y := 0) ?_ (zero_mem _)
      rw [map_zero, ← (hfix j).2, ← (hfix j).1,
        stratumMk_between_eq_zero h' h (hsize.trans hv) hν u' hc' _ hc hq]
    subst hν
    obtain rfl : ν₁' = ν₁ := add_right_cancel (h'.trans h.symm)
    choose d hdfix hd using fun j => exists_splitLift h hq u' hc' (row' j) hc (g j)
    have hd' : ∀ j, splitHom P lam h hq (d j) = stratumMk P lam ν q (g j) := fun j => by
      rw [hd j, (hfix j).1, (hfix j).2]
    have hT := tensorIdeal_of_mem_fineIdeal h hq u' hc' u hc hsum
      (d := ∑ j, d j * (θ' j ⊗ₜ TensorProductAlgebra.e P _ c)) (by
        rw [map_sum]
        simp only [map_mul, hd', ← hθ]
        rw [← map_mul, ← map_mul]
        simp only [← map_mul, ← map_sum, Finset.mul_sum, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        simp only [θ, mul_assoc, TensorProductAlgebra.e_mul_self]
        rw [← mul_assoc (TensorProductAlgebra.e P lam (placeAppend h' u' c')) (g i), (hfix i).1])
    have hmem : d j ∈ tensorIdeal
        (tripleIdeal P (fun a => lam (Fin.castAdd 1 a)) fun u => r u.1 < ρ) := by
      refine mem_tensorIdeal_iff.2 fun φ => ?_
      have hdj : d j * (TensorProductAlgebra.e P _ (row' j) ⊗ₜ TensorProductAlgebra.e P _ c) =
          d j := by
        rw [← hdfix j, mul_assoc _ _ (_ ⊗ₜ _), Algebra.TensorProduct.tmul_mul_tmul,
          TensorProductAlgebra.e_mul_self, TensorProductAlgebra.e_mul_self]
      rw [← hdj, rightSlice_mul_tmul]
      refine hfree (fun i => rightSlice (φ.comp (LinearMap.mulRight k
        (TensorProductAlgebra.e P _ c))) (d i)) ?_ j
      have := mem_tensorIdeal_iff.1 hT φ
      simpa only [map_sum, rightSlice_mul_tmul] using this
    obtain ⟨y, hy, hy'⟩ := exists_mem_fineIdeal_of_tensorIdeal h hq hmem
    exact mem_fineIdeal_of_mk_eq hqν (by rw [hy', hd']) hy

end FloerLinks.Webster

end
