import Canon.Bridge.Proofs.Manifold3.Ohtsuki.Purify
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotReduction

/-!
# Insertions on rings beside a pure braid

A commutator of pure braids behind any braid may leave the strand at one position: that strand
gets a meridian framed `0`, and a ring framed `0` around the meridian takes its place in the
commutator, exactly and by one homomorphism. Done at each position of the slots and purified,
every alternating sum over insertions is that of boxes on the first `3 * D` strands, framed `0`,
behind a pure braid.

## Main results

* `Canon.BraidGroup.closureClass_ring_hom`: the ring at the last position.
* `Canon.BraidGroup.exists_ringed_slots`: insertion brackets on passengers behind pure braids.
-/

noncomputable section

open Function MonoidAlgebra

namespace Canon.BraidGroup

variable {n N M : ℕ}

/-- A commutator of pure braids has the exponents zero in each of its loops. -/
theorem exists_eq_inclusion_mul_loop_of_mem_commutator {y : BraidGroup (n + 1)}
    (hy : y ∈ ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆) :
    ∃ (b : BraidGroup n) (w : FreeGroup (Fin n)), toPerm b = 1 ∧
      w ∈ commutator (FreeGroup (Fin n)) ∧
      y = inclusion n.le_succ b * FreeGroup.lift (lastLoop n) w := by
  have hp : toPerm y = 1 := toPerm_eq_one_of_mem_commutator hy
  obtain ⟨b, w, rfl⟩ := exists_eq_inclusion_mul_loop (g := y) (by rw [hp]; rfl)
  have hb := toPerm_eq_one_of_inclusion_mul_loop hp
  refine ⟨b, w, hb, ?_, rfl⟩
  have h : loopExponent w = loopExponent (1 : FreeGroup (Fin n)) :=
    Multiplicative.toAdd.injective (funext fun j => by
      have := crossingCount_eq_zero_of_mem_commutator hy id s(Fin.last n, j.castSucc)
      rw [crossingCount_mul_of_pure (toPerm_inclusion _ _ hb), crossingCount_inclusion_last,
        (crossingCount_lift_lastLoop w).1, zero_add] at this
      simp only [map_one, toAdd_one, Pi.zero_apply]
      omega)
  simpa using mul_inv_mem_commutator_of_loopExponent h

/-- The braid that carries the position `n` to the ring. -/
def ringCarrier (n : ℕ) : BraidGroup (n + 3) :=
  natGen (n + 3) (n + 1) * natGen (n + 3) n

/-- The clasps of the ring with its meridian and of the meridian with the position `n`. -/
def ringClasp (n : ℕ) : BraidGroup (n + 3) :=
  (natGen (n + 3) (n + 1) ^ 2)⁻¹ * natGen (n + 3) n ^ 2

/-- The clasps of the ring and its meridian form a pure braid. -/
theorem toPerm_ringClasp (n : ℕ) : toPerm (ringClasp n) = 1 := by simp [ringClasp]

/-- **The ring at the last position**, for every commutator of pure braids at once. -/
theorem closureClass_ring_hom (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ)
    {y : BraidGroup (n + 1)} (hy : y ∈ ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆) :
    closureClass (β * y) φ =
      closureClass (inclusion (show n + 1 ≤ n + 3 by omega) β * ringClasp n *
          (ringCarrier n * inclusion (show n + 1 ≤ n + 3 by omega) y * (ringCarrier n)⁻¹))
        (Fin.snoc (Fin.snoc φ 0) 0) := by
  rw [ringClasp]
  obtain ⟨b, w, -, hw, rfl⟩ := exists_eq_inclusion_mul_loop_of_mem_commutator hy
  rw [← mul_assoc β, ← closureClass_ring _ hw]
  congr 1
  set ι := inclusion (show n + 1 ≤ n + 3 by omega)
  set t := natGen (n + 3) (n + 1)
  set s := natGen (n + 3) n
  set c := inclusion (show n ≤ n + 3 by omega) b
  have hO : outerLoop (n + 1) (FreeGroup.map Fin.castSucc w) =
      t * s * ι (FreeGroup.lift (lastLoop n) w) * (t * s)⁻¹ := by
    rw [outerLoop_eq_conj, ← outerLoop_eq_lift, outerLoop_eq_conj, map_mul, map_mul, map_inv,
      inclusion_natGen _ (show n < n + 2 - 1 by omega), inclusion_inclusion]
    simp [ι, t, s, mul_assoc]
  have hc : ι (inclusion n.le_succ b) = c := inclusion_inclusion _ _ _
  have hct : Commute c t := inclusion_commute_natGen _ (by omega) b
  have hcs : Commute c s := inclusion_commute_natGen _ le_rfl b
  have hA : Commute c ((t ^ 2)⁻¹ * s ^ 2) :=
    (hct.pow_right 2).inv_right.mul_right (hcs.pow_right 2)
  rw [hO, inclusion_inclusion, map_mul, map_mul, hc, ringCarrier,
    show t * s * (c * ι (FreeGroup.lift (lastLoop n) w)) * (t * s)⁻¹ =
      c * (t * s * ι (FreeGroup.lift (lastLoop n) w) * (t * s)⁻¹) by
        rw [← mul_assoc (t * s), ← (hct.mul_right hcs).eq]; group]
  have hswap : ∀ x, c * ((t ^ 2)⁻¹ * (s ^ 2 * x)) = (t ^ 2)⁻¹ * (s ^ 2 * (c * x)) := fun x => by
    rw [← mul_assoc ((t ^ 2)⁻¹), ← mul_assoc c, hA.eq]
    simp only [mul_assoc]
  simp only [mul_assoc, hswap]
  rfl

/-- A position among the first `M` is given to a ring framed `0`. -/
theorem exists_ring_position (h : M ≤ n + 1) (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ)
    (hφ : ∀ q, φ (toPerm β q) = φ q) (p : Fin M) :
    ∃ (γ : BraidGroup (n + 3)) (ψ : Fin (n + 3) → ℤ),
      (∀ q, ψ (toPerm γ q) = ψ q) ∧
      ψ (Fin.castLE (show M ≤ n + 3 by omega) p) = 0 ∧
      toPerm γ (Fin.castLE (show M ≤ n + 3 by omega) p) =
        Fin.castLE (show M ≤ n + 3 by omega) p ∧
      (∀ q : Fin M, q ≠ p → φ (Fin.castLE h q) = 0 →
        toPerm β (Fin.castLE h q) = Fin.castLE h q →
        ψ (Fin.castLE (show M ≤ n + 3 by omega) q) = 0 ∧
          toPerm γ (Fin.castLE (show M ≤ n + 3 by omega) q) =
            Fin.castLE (show M ≤ n + 3 by omega) q) ∧
      ∀ z ∈ ⁅pureBraidGroup M, pureBraidGroup M⁆,
        closureClass (β * inclusion h z) φ =
          closureClass (γ * inclusion (show M ≤ n + 3 by omega) z) ψ := by
  set A := ringClasp n with hAdef
  have hA : toPerm A = 1 := toPerm_ringClasp n
  set g := (toLast n (p : ℕ))⁻¹ with hg
  have hgp : toPerm g (Fin.last n) = Fin.castLE h p := by
    rw [hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact (toPerm_toLast n (Fin.castLE h p)).symm
  set ι := inclusion (show n + 1 ≤ n + 3 by omega)
  set G := ringCarrier n with hG
  set H := G * (ι g)⁻¹ with hH
  set X := ι (g⁻¹ * β * g) * A with hX
  set φ₁ : Fin (n + 3) → ℤ := Fin.snoc (Fin.snoc (φ ∘ toPerm g) 0) 0 with hφ₁
  set R : Fin (n + 3) := Fin.last (n + 2)
  set e : Fin M → Fin (n + 3) := Fin.castLE (show M ≤ n + 3 by omega)
  have hGlow : ∀ x : Fin (n + 1), x ≠ Fin.last n →
      toPerm G x.castSucc.castSucc = x.castSucc.castSucc := fun x hx => by
    have hx' := Fin.val_ne_of_ne hx
    simp only [Fin.val_last] at hx'
    rw [hG, ringCarrier, map_mul, Equiv.Perm.mul_apply,
      toPerm_natGen _ (show n + 1 < n + 2 by omega), toPerm_natGen _ (show n < n + 2 by omega),
      Equiv.swap_apply_of_ne_of_ne (a := (⟨n, _⟩ : Fin (n + 3))), Equiv.swap_apply_of_ne_of_ne] <;>
      exact Fin.ne_of_val_ne (by simp; omega)
  have hGlast : toPerm G (Fin.last n).castSucc.castSucc = R := by
    rw [hG, ringCarrier, map_mul, Equiv.Perm.mul_apply,
      toPerm_natGen _ (show n + 1 < n + 2 by omega), toPerm_natGen _ (show n < n + 2 by omega)]
    simp [R, Equiv.swap_apply_def, Fin.ext_iff]
  have hιπ : ∀ (b : BraidGroup (n + 1)) (x : Fin (n + 1)),
      toPerm (ι b) x.castSucc.castSucc = (toPerm b x).castSucc.castSucc := fun b x =>
    (toPerm_inclusion_apply (show n + 1 ≤ n + 3 by omega) b).1 x
  have hHq : ∀ q : Fin M, toPerm H (e q) =
      toPerm G ((toPerm g).symm (Fin.castLE h q)).castSucc.castSucc := fun q => by
    rw [hH, map_mul, Equiv.Perm.mul_apply, map_inv]
    congr 1
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hιπ, Equiv.apply_symm_apply]
    rfl
  have hHp : toPerm H (e p) = R := by
    rw [hHq, show (toPerm g).symm (Fin.castLE h p) = Fin.last n from
      (Equiv.symm_apply_eq _).2 hgp.symm, hGlast]
  have hHne : ∀ q : Fin M, q ≠ p →
      toPerm H (e q) = ((toPerm g).symm (Fin.castLE h q)).castSucc.castSucc := fun q hq => by
    rw [hHq, hGlow]
    rw [ne_eq, Equiv.symm_apply_eq, hgp]
    exact fun hh => hq (Fin.castLE_injective h hh)
  have hXπ : toPerm X = toPerm (ι (g⁻¹ * β * g)) := by rw [hX, map_mul, hA, mul_one]
  have hπ : ∀ q, toPerm (H⁻¹ * X * H) q = (toPerm H).symm (toPerm X (toPerm H q)) := fun q => by
    rw [map_mul, map_mul, map_inv]
    rfl
  refine ⟨H⁻¹ * X * H, φ₁ ∘ toPerm H, fun q => ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [comp_apply, comp_apply, hπ, Equiv.apply_symm_apply, hXπ]
    generalize toPerm H q = x
    induction x using Fin.lastCases with
    | last => rw [(toPerm_inclusion_apply _ _).2 _ (by simp)]
    | cast x =>
      induction x using Fin.lastCases with
      | last => rw [(toPerm_inclusion_apply _ _).2 _ (by simp)]
      | cast x =>
        rw [hιπ]
        simp only [hφ₁, Fin.snoc_castSucc, comp_apply, map_mul, map_inv, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hφ _
  · rw [comp_apply, hHp]
    simp [hφ₁, R]
  · rw [hπ, hHp, hXπ, (toPerm_inclusion_apply _ _).2 _ (by simp [R]), Equiv.symm_apply_eq, hHp]
  · intro q hq hq₀ hqβ
    refine ⟨?_, ?_⟩
    · rw [comp_apply, hHne q hq]
      simp [hφ₁, hq₀]
    · rw [hπ, hHne q hq, hXπ, hιπ, Equiv.symm_apply_eq, hHne q hq]
      congr 2
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply, hqβ, Equiv.Perm.inv_def]
  · have hzc : g⁻¹ * inclusion h z * g ∈ ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆ := by
      have hi : inclusion h z ∈ ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆ := by
        have := Subgroup.mem_map_of_mem (inclusion h) hz
        rw [Subgroup.map_commutator] at this
        refine Subgroup.commutator_mono ?_ ?_ this <;>
          (rintro _ ⟨b, hb, rfl⟩; exact inclusion_mem_pure h hb)
      have hN : (pureBraidGroup (n + 1)).Normal := MonoidHom.normal_ker _
      have := (Subgroup.commutator_normal (pureBraidGroup (n + 1))
        (pureBraidGroup (n + 1))).conj_mem _ hi g⁻¹
      simpa using this
    rw [← closureClass_conj (β * inclusion h z) g,
      show g⁻¹ * (β * inclusion h z) * g = g⁻¹ * β * g * (g⁻¹ * inclusion h z * g) by group,
      closureClass_ring_hom _ _ hzc, ← closureClass_conj _ H]
    congr 1
    rw [← inclusion_inclusion h (show n + 1 ≤ n + 3 by omega) z]
    simp only [ι, hX, hH, map_mul, map_inv, ← hG, ← hAdef]
    group

/-- All the positions among the first `M` are given to rings framed `0`. -/
theorem exists_ring_positions (h : M ≤ n) (β : BraidGroup n) (φ : Fin n → ℤ)
    (hφ : ∀ q, φ (toPerm β q) = φ q) : ∀ k ≤ M,
    ∃ (N : ℕ) (hN : M ≤ N) (γ : BraidGroup N) (ψ : Fin N → ℤ),
      (∀ q, ψ (toPerm γ q) = ψ q) ∧
      (∀ q : Fin M, (q : ℕ) < k → ψ (Fin.castLE hN q) = 0 ∧
        toPerm γ (Fin.castLE hN q) = Fin.castLE hN q) ∧
      ∀ z ∈ ⁅pureBraidGroup M, pureBraidGroup M⁆,
        closureClass (β * inclusion h z) φ = closureClass (γ * inclusion hN z) ψ
  | 0, _ => ⟨n, h, β, φ, hφ, fun q hq => absurd hq (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨N, hN, γ, ψ, hψ, hpos, heq⟩ := exists_ring_positions h β φ hφ k (by omega)
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨δ, ω, hω, hp₀, hpπ, hq, heq'⟩ :=
      exists_ring_position hN γ ψ hψ (⟨k, by omega⟩ : Fin M)
    refine ⟨N + 3, by omega, δ, ω, hω, fun q hqk => ?_, fun z hz => (heq z hz).trans (heq' z hz)⟩
    rcases eq_or_ne q ⟨k, by omega⟩ with he | hne
    · rw [he]
      exact ⟨hp₀, hpπ⟩
    · have hv := Fin.val_ne_of_ne hne
      obtain ⟨h₀, hπ⟩ := hpos q (by simp at hv; omega)
      exact hq q hne h₀ hπ

/-- The generators are shifted by a conjugation. -/
theorem exists_conj_natGen_add (N : ℕ) : ∀ k, ∃ g : BraidGroup N, ∀ i, i + k + 1 < N →
    g * natGen N i * g⁻¹ = natGen N (i + k)
  | 0 => ⟨1, fun i _ => by simp⟩
  | k + 1 => by
    obtain ⟨g, hg⟩ := exists_conj_natGen_add N k
    let D : ℕ → BraidGroup N := fun j => Nat.rec 1 (fun j P => P * natGen N j) j
    have hD : ∀ j, j < N → ∀ i, i + 1 < j → D j * natGen N i = natGen N (i + 1) * D j := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ j ih =>
        intro hj i hi
        show D j * natGen N j * natGen N i = _ * (D j * natGen N j)
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
        · show D i * natGen N i * natGen N (i + 1) * natGen N i =
            natGen N (i + 1) * (D i * natGen N i * natGen N (i + 1))
          have hc : Commute (D i) (natGen N (i + 1)) := by
            have : ∀ l, l ≤ i → Commute (D l) (natGen N (i + 1)) := by
              intro l hl
              induction l with
              | zero => exact Commute.one_left _
              | succ l ihl => exact (ihl (by omega)).mul_left (commute_natGen (Or.inl (by omega)))
            exact this i le_rfl
          rw [mul_assoc (D i), mul_assoc (D i), natGen_braid (by omega), ← mul_assoc,
            ← mul_assoc, hc.eq]
          simp only [mul_assoc]
        · rw [mul_assoc, (commute_natGen (Or.inr (by omega))).eq, ← mul_assoc,
            ih (by omega) i hlt, mul_assoc]
    refine ⟨g * D (N - 1), fun i hi => ?_⟩
    have h := hD (N - 1) (by omega) i (by omega)
    rw [← Nat.add_assoc i k 1, Nat.add_right_comm i k 1, ← hg (i + 1) (by omega), mul_inv_rev,
      mul_assoc g, h]
    group

/-- A box lies in the commutators of pure braids. -/
theorem boxAt_mem_commutator (N a : ℕ) :
    boxAt N a ∈ ⁅pureBraidGroup N, pureBraidGroup N⁆ :=
  Subgroup.commutator_mem_commutator (toPerm_natGen_sq N a) (toPerm_natGen_sq N (a + 1))

/-- Linear form of an identity of classes for all commutators of pure passengers. -/
theorem classMap_eq_of_forall_mem_commutator {K : ℕ} (h : M ≤ n) (hK : M ≤ K) {β : BraidGroup n}
    {φ : Fin n → ℤ} {γ : BraidGroup K} {ψ : Fin K → ℤ}
    (heq : ∀ z ∈ ⁅pureBraidGroup M, pureBraidGroup M⁆,
      closureClass (β * inclusion h z) φ = closureClass (γ * inclusion hK z) ψ)
    (a : MonoidAlgebra ℚ (⁅pureBraidGroup M, pureBraidGroup M⁆ : Subgroup (BraidGroup M))) :
    classMap n φ (of ℚ _ β * mapDomainAlgHom ℚ ℚ
        ((inclusion h).comp (⁅pureBraidGroup M, pureBraidGroup M⁆).subtype) a) =
      classMap K ψ (of ℚ _ γ * mapDomainAlgHom ℚ ℚ
        ((inclusion hK).comp (⁅pureBraidGroup M, pureBraidGroup M⁆).subtype) a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [mapDomainAlgHom_of, ← map_mul, classMap_of]
    exact heq g g.2
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | smul c a ha => simp only [map_smul, Algebra.mul_smul_comm, ha]

/-- **Insertion brackets on rings beside a pure braid.** -/
theorem exists_ringed_slots {D : ℕ} {x : HomologySphereClass →₀ ℚ}
    (hx : x ∈ insertionBrackets D) :
    x = 0 ∨ ∃ (N : ℕ) (hN : 3 * D ≤ N) (q : pureBraidGroup N) (ψ : Fin N → ℤ),
      (∀ p : Fin N, (p : ℕ) < 3 * D → ψ p = 0) ∧
      x = classMap N ψ (of ℚ _ (q : BraidGroup N) *
        mapDomainAlgHom ℚ ℚ (inclusion hN) (slotProduct (3 * D) 0 D)) := by
  rcases insertionBrackets_subset_slotBrackets D hx with rfl | ⟨n, N, φ, β, rfl, rfl⟩
  · exact Or.inl rfl
  set P' := ⁅pureBraidGroup (3 * D), pureBraidGroup (3 * D)⁆
  obtain ⟨a, ha⟩ : ∃ a : MonoidAlgebra ℚ P', a = (List.ofFn fun k : Fin D =>
    of ℚ P' ⟨boxAt (3 * D) (3 * k), boxAt_mem_commutator _ _⟩ - 1).prod := ⟨_, rfl⟩
  have hprod : ∀ {K : ℕ} (f : BraidGroup (3 * D) →* BraidGroup K),
      mapDomainAlgHom ℚ ℚ (f.comp P'.subtype) a =
        (List.ofFn fun k : Fin D => of ℚ _ (f (boxAt (3 * D) (3 * k))) - 1).prod := fun f => by
    rw [ha, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    rw [comp_apply, map_sub, map_one, mapDomainAlgHom_of]
    rfl
  -- the slots at the first positions
  obtain ⟨g, hg⟩ := exists_conj_natGen_add (n + 3 * D) n
  have hbox : ∀ k : Fin D, g * boxAt (n + 3 * D) (3 * k) * g⁻¹ =
      boxAt (n + 3 * D) (n + 3 * k) := fun k => by
    have := k.2
    rw [boxAt, boxAt, conjugate_commutatorElement, ← conj_pow, ← conj_pow, hg _ (by omega),
      hg _ (by omega), show 3 * (k : ℕ) + n = n + 3 * k by omega,
      show 3 * (k : ℕ) + 1 + n = n + 3 * k + 1 by omega]
  by_cases hφ : ∀ q, φ (toPerm β q) = φ q
  swap
  · refine Or.inl ?_
    have hz : ∀ y : BraidGroup (n + 3 * D), toPerm y = 1 → closureClass (β * y) φ = 0 :=
      fun y hy => closureClass_of_not fun ⟨c, hc⟩ => hφ fun q => by
        have := hc.apply_toPerm q
        rwa [map_mul, hy, mul_one] at this
    have hslot : slotProduct (n + 3 * D) n D = mapDomainAlgHom ℚ ℚ
        (((MulAut.conj g).toMonoidHom.comp (inclusion (Nat.le_add_left _ n))).comp P'.subtype)
          a := by
      rw [hprod, slotProduct]
      refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
      have := k.2
      rw [MonoidHom.comp_apply, inclusion_boxAt _ (by omega), MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, hbox]
    rw [hslot]
    generalize a = b
    induction b using MonoidAlgebra.induction_on with
    | of y =>
      rw [mapDomainAlgHom_of, ← map_mul, classMap_of]
      refine hz _ ?_
      simp [toPerm_inclusion _ _ (toPerm_eq_one_of_mem_commutator y.2)]
    | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
    | smul c a ha => rw [map_smul, Algebra.mul_smul_comm, map_smul, ha, smul_zero]
  refine Or.inr ?_
  set h := Nat.le_add_left (3 * D) n
  have hstart : classMap (n + 3 * D) φ (of ℚ _ β * slotProduct (n + 3 * D) n D) =
      classMap (n + 3 * D) (φ ∘ toPerm g) (of ℚ _ (g⁻¹ * β * g) *
        mapDomainAlgHom ℚ ℚ ((inclusion h).comp P'.subtype) a) := by
    have hslot : slotProduct (n + 3 * D) n D = mapDomainAlgHom ℚ ℚ
        (((MulAut.conj g).toMonoidHom.comp (inclusion h)).comp P'.subtype) a := by
      rw [hprod, slotProduct]
      refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
      have := k.2
      rw [MonoidHom.comp_apply, inclusion_boxAt _ (by omega), MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, hbox]
    rw [hslot]
    generalize a = b
    induction b using MonoidAlgebra.induction_on with
    | of y =>
      simp only [mapDomainAlgHom_of, ← map_mul, classMap_of]
      rw [← closureClass_conj (β * _) g]
      congr 1
      simp [mul_assoc]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | smul c a ha => simp only [map_smul, Algebra.mul_smul_comm, ha]
  obtain ⟨K, hK, γ, ψ, hψ, hpos, heq⟩ := exists_ring_positions h (g⁻¹ * β * g) (φ ∘ toPerm g)
    (fun q => by simp [Equiv.Perm.inv_def, hφ]) (3 * D) le_rfl
  obtain ⟨N, hN, q, ω, hq⟩ := exists_pure_purification hK γ (fun p => (hpos p p.2).2) ψ hψ
  have hext : ∀ {L : ℕ} (hL : 3 * D ≤ L) (f : Fin L → ℤ) (p : Fin L), (p : ℕ) < 3 * D →
      extend (Fin.castLE hL) (0 : Fin (3 * D) → ℤ) f p = 0 := fun hL f p hp =>
    extend_castLE_of_lt hL 0 f hp
  have hψ₀ : extend (Fin.castLE hK) (0 : Fin (3 * D) → ℤ) ψ = ψ := funext fun p => by
    rcases lt_or_ge (p : ℕ) (3 * D) with hp | hp
    · rw [hext hK ψ p hp]
      exact ((hpos ⟨p, hp⟩ hp).1).symm
    · exact extend_castLE_of_le _ _ _ hp
  refine ⟨N, hN, q, extend (Fin.castLE hN) 0 ω, fun p hp => hext hN ω p hp, ?_⟩
  have hclass : ∀ z ∈ P', closureClass (g⁻¹ * β * g * inclusion h z) (φ ∘ toPerm g) =
      closureClass ((q : BraidGroup N) * inclusion hN z) (extend (Fin.castLE hN) 0 ω) :=
    fun z hz => by
      rw [heq z hz, ← hψ₀]
      exact hq 0 ⟨z, toPerm_eq_one_of_mem_commutator hz⟩
  rw [hstart, classMap_eq_of_forall_mem_commutator h hN hclass a, hprod]
  simp only [slotProduct, map_list_prod, List.map_ofFn, comp_def, map_sub, map_one,
    mapDomainAlgHom_of, Nat.zero_add]

end Canon.BraidGroup

end
