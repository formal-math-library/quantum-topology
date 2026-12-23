import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetMoves
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingedSlots

/-!
# A ring for one strand of a factor

A commutator of pure braids behind a pure braid may leave the strand at one position `p` for a
new ring, at the cost of a pure braid of clasps between the ring, its meridian and `p`. The new
factor is given by a homomorphism, so forgetting the ring kills it when forgetting `p` killed the
old one, and forgetting any other strand fixes it when it fixed the old one.

## Main results

* `Canon.BraidGroup.exists_ring_step`
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ}

/-- A straight strand added is forgotten without effect. -/
theorem forgetStrand_last_pureInclusion (x : pureBraidGroup n) :
    forgetStrand (Fin.last n) (pureInclusion n x) = pureInclusion n x := by
  rw [forgetStrand_last, MonoidHom.comp_apply, deleteLast_pureInclusion]

/-- A braid that carries the passage of a strand to the end keeps doing so with a straight strand
added. -/
theorem exists_inclusion_mul_fromLast {g : BraidGroup (n + 1)} {i i' : Fin (n + 1)}
    {g' : BraidGroup n} (h : g * fromLast n i = fromLast n i' * inclusion n.le_succ g') :
    ∃ g'', inclusion (n + 1).le_succ g * fromLast (n + 1) i.castSucc =
      fromLast (n + 1) i'.castSucc * inclusion (n + 1).le_succ g'' := by
  refine ⟨inclusion n.le_succ g', ?_⟩
  have hc : Commute (inclusion (n + 1).le_succ (inclusion n.le_succ g')) (natGen (n + 2) n) := by
    rw [inclusion_inclusion]
    exact inclusion_commute_natGen _ le_rfl g'
  rw [Fin.val_castSucc, Fin.val_castSucc, fromLast_succ (Nat.le_of_lt_succ i.2),
    fromLast_succ (Nat.le_of_lt_succ i'.2), ← mul_assoc, ← map_mul, h, map_mul, mul_assoc, hc.eq,
    ← mul_assoc]

/-- A factor killed at the last position, after the passage of `p` there, is killed by forgetting
the last strand. -/
theorem forgetStrand_last_conjPure_toLast (p : Fin (n + 1)) {y : pureBraidGroup (n + 1)}
    (hy : forgetStrand p y = 1) :
    forgetStrand (Fin.last n) (conjPureHom (toLast n p) y) = 1 := by
  have hd : deleteStrand p y = 1 := by
    have h := congrArg Subtype.val hy
    rw [coe_forgetStrand, Subgroup.coe_one, mul_inv_eq_one, mul_eq_left,
      ← coe_pureInclusion] at h
    rw [← deleteLast_pureInclusion (deleteStrand p y),
      show pureInclusion n (deleteStrand p y) = 1 from Subtype.ext h, map_one]
  rw [forgetStrand_last, MonoidHom.comp_apply,
    ← deleteStrand_eq_toLast p (g := y) (coe_conjPure _ _), hd, map_one]

/-- **The ring for one factor.** -/
theorem exists_ring_step (p : Fin (n + 1)) :
    ∃ (h : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3)) (A : pureBraidGroup (n + 3)),
      (∀ (φ : Fin (n + 1) → ℤ) (X : pureBraidGroup (n + 1)),
        ∀ y ∈ commutator (pureBraidGroup (n + 1)),
          closureClass ((X * y : pureBraidGroup (n + 1)) : BraidGroup (n + 1)) φ =
            closureClass ((pureInclusion (n + 2) (pureInclusion (n + 1) X) * (A * h y) :
              pureBraidGroup (n + 3)) : BraidGroup (n + 3)) (Fin.snoc (Fin.snoc φ 0) 0)) ∧
      (∀ v : Fin (n + 1), v ≠ p → forgetStrand v.castSucc.castSucc A = A) ∧
      (∀ (v : Fin (n + 1)) (y : pureBraidGroup (n + 1)), v ≠ p → forgetStrand v y = y →
        forgetStrand v.castSucc.castSucc (h y) = h y) ∧
      (∀ y, forgetStrand p y = 1 → forgetStrand (Fin.last (n + 2)) (h y) = 1) ∧
      (∀ a b : Fin (n + 3), crossingCount (A : BraidGroup (n + 3)) id s(a, b) =
        (if s(p.castSucc.castSucc, (Fin.last (n + 1)).castSucc) = s(a, b) then 2 else 0) -
          if s((Fin.last (n + 1)).castSucc, Fin.last (n + 2)) = s(a, b) then 2 else 0) := by
  have hle : n + 1 ≤ n + 3 := by omega
  set g := (toLast n p)⁻¹ with hg
  set ι := inclusion hle with hι
  set G := ringCarrier n with hG
  set ι₂ := (pureInclusion (n + 2)).comp (pureInclusion (n + 1)) with hι₂
  have hι₂c : ∀ y, (ι₂ y : BraidGroup (n + 3)) = ι y := fun y => by
    simp [ι₂, ι, coe_pureInclusion, inclusion_inclusion]
  set band₁ : pureBraidGroup (n + 3) := standardBand (Fin.last (n + 2)) ⟨n + 1, by simp⟩ with hb₁
  set band₂ : pureBraidGroup (n + 3) :=
    standardBand (Fin.last (n + 1)).castSucc ⟨n, by simp⟩ with hb₂
  have hband₁ : (band₁ : BraidGroup (n + 3)) = natGen (n + 3) (n + 1) ^ 2 := by
    rw [hb₁, coe_standardBand]
    show inclusion _ (lastLoop (n + 2) (Fin.last (n + 1))) = _
    rw [lastLoop_last, map_pow, inclusion_natGen _ (by omega)]
  have hband₂ : (band₂ : BraidGroup (n + 3)) = natGen (n + 3) n ^ 2 := by
    rw [hb₂, coe_standardBand]
    show inclusion _ (lastLoop (n + 1) (Fin.last n)) = _
    rw [lastLoop_last, map_pow, inclusion_natGen _ (by omega)]
  refine ⟨(conjPureHom (ι g)).comp ((conjPureHom G).comp (ι₂.comp (conjPureHom g⁻¹))),
    conjPureHom (ι g) (band₁⁻¹ * band₂), fun φ X y hy => ?_, fun v hv => ?_, fun v y hv hy => ?_,
    fun y hy => ?_, fun a b => ?_⟩
  · have hmem : g⁻¹ * (y : BraidGroup (n + 1)) * g ∈
        ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆ := by
      rw [← Subgroup.map_subtype_commutator]
      refine ⟨conjPureHom g⁻¹ y, ?_, by simp⟩
      have := Subgroup.mem_map_of_mem (conjPureHom g⁻¹) hy
      rw [_root_.commutator_def, Subgroup.map_commutator] at this
      rw [_root_.commutator_def]
      exact Subgroup.commutator_mono le_top le_top this
    rw [← closureClass_conj ((X * y : pureBraidGroup (n + 1)) : BraidGroup (n + 1)) g,
      show g⁻¹ * ((X * y : pureBraidGroup (n + 1)) : BraidGroup (n + 1)) * g =
        g⁻¹ * X * g * (g⁻¹ * y * g) by rw [Subgroup.coe_mul]; group,
      closureClass_ring_hom _ _ hmem, ← closureClass_conj _ (ι g)⁻¹]
    congr 1
    · simp only [ringClasp, ← hband₁, ← hband₂, MonoidHom.comp_apply, Subgroup.coe_mul, map_mul,
        coe_conjPure, Subgroup.coe_inv, coe_pureInclusion, inclusion_inclusion, hι₂c, map_inv,
        ← hG, ← hι]
      group
    · funext x
      rw [Function.comp_apply, ← map_inv]
      induction x using Fin.lastCases with
      | last => rw [(toPerm_inclusion_apply hle _).2 _ (by simp)]; simp
      | cast x =>
        induction x using Fin.lastCases with
        | last => rw [(toPerm_inclusion_apply hle _).2 _ (by simp)]; simp
        | cast x =>
          rw [show toPerm (inclusion hle g⁻¹) x.castSucc.castSucc =
            (toPerm g⁻¹ x).castSucc.castSucc from (toPerm_inclusion_apply hle _).1 x]
          simp
  all_goals
    have hgv : ∀ j : Fin n, ∀ z, forgetStrand (p.succAbove j).castSucc.castSucc (conjPureHom (ι g) z) =
        conjPureHom (ι g) (forgetStrand j.castSucc.castSucc.castSucc z) := fun j z => by
      obtain ⟨g', hg'⟩ := exists_toLast_mul_fromLast_succAbove p j
      have h₀ : g * fromLast n j.castSucc = fromLast n (p.succAbove j) *
          inclusion n.le_succ g'⁻¹ := by
        rw [hg, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hg', mul_inv_cancel_right]
      obtain ⟨g₁, h₁⟩ := exists_inclusion_mul_fromLast h₀
      obtain ⟨g₂, h₂⟩ := exists_inclusion_mul_fromLast h₁
      rw [inclusion_inclusion] at h₂
      exact forgetStrand_conjPure h₂ z
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hv
    have hj := j.2
    rw [hgv, map_mul (forgetStrand _), map_inv (forgetStrand _), hb₁, hb₂,
      forgetStrand_standardBand, forgetStrand_standardBand,
      if_neg (by simp [Fin.ext_iff]; omega), if_neg (by simp [Fin.ext_iff]; omega)]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hv
    have hj := j.2
    have hGv : G * fromLast (n + 2) j = fromLast (n + 2) j *
        inclusion (n + 2).le_succ (natGen (n + 2) n * natGen (n + 2) (n - 1)) := by
      rw [hG, ringCarrier, mul_assoc, natGen_mul_fromLast (show (j : ℕ) < n by omega) (by omega),
        ← mul_assoc, natGen_mul_fromLast (show (j : ℕ) < n + 1 by omega) (by omega), mul_assoc,
        map_mul, inclusion_natGen _ (by omega), inclusion_natGen _ (by omega)]
      rfl
    have hG' : ∀ z, forgetStrand j.castSucc.castSucc.castSucc (conjPureHom G z) =
        conjPureHom G (forgetStrand j.castSucc.castSucc.castSucc z) :=
      forgetStrand_conjPure (g' := natGen (n + 2) n * natGen (n + 2) (n - 1))
        (by simpa only [Fin.val_castSucc] using hGv)
    simp only [MonoidHom.comp_apply]
    rw [hgv, hG', hι₂, MonoidHom.comp_apply, forgetStrand_pureInclusion,
      forgetStrand_pureInclusion, hg, inv_inv, forgetStrand_conjPure_toLast, hy]
  · have hR : ∀ z, forgetStrand (Fin.last (n + 2)) (conjPureHom (ι g) z) =
        conjPureHom (ι g) (forgetStrand (Fin.last (n + 2)) z) :=
      forgetStrand_conjPure (i := Fin.last (n + 2))
        (g' := inclusion (show n + 1 ≤ n + 2 by omega) g)
        (by simp [fromLast_of_le, ι, inclusion_inclusion])
    -- the carrier, up to clasps with the ring, passes the position `n` to the end
    set t := natGen (n + 3) (n + 1)
    set s := natGen (n + 3) n
    have hf : fromLast (n + 2) n = s * t := by
      rw [fromLast_succ (show n ≤ n + 1 by omega), fromLast_succ le_rfl, fromLast_of_le le_rfl,
        map_one, one_mul, inclusion_natGen _ (by omega)]
    obtain ⟨P₁, hP₁, hB₁⟩ : ∃ P : pureBraidGroup (n + 3), (P : BraidGroup (n + 3)) = t * s ^ 2 * t⁻¹
        ∧ forgetStrand (Fin.last (n + 2)) P = 1 := by
      refine ⟨standardBand (Fin.last (n + 2)) ⟨n, by simp⟩, ?_, by
        simp [forgetStrand_standardBand]⟩
      rw [coe_standardBand]
      show inclusion _ (lastLoop (n + 2) (Fin.last n).castSucc) = _
      rw [lastLoop_castSucc, lastLoop_last]
      simp [t, s, inclusion_natGen]
    have hGP : ∀ z, conjPureHom G z = P₁ * band₁ * conjPureHom (fromLast (n + 2) n)⁻¹ z *
        (P₁ * band₁)⁻¹ := fun z => by
      refine Subtype.ext ?_
      simp only [coe_conjPure, Subgroup.coe_mul, Subgroup.coe_inv, hP₁, hband₁, hf, hG,
        ringCarrier, t, s]
      group
    have hGn : ∀ z, forgetStrand (Fin.last (n + 2)) (conjPureHom (fromLast (n + 2) n)⁻¹ z) =
        conjPureHom (fromLast (n + 2) n)⁻¹ (forgetStrand (Fin.last n).castSucc.castSucc z) :=
      forgetStrand_conjPure (g' := 1) (by simp [fromLast_of_le])
    simp only [MonoidHom.comp_apply]
    rw [hR, hGP]
    simp only [map_mul (forgetStrand _), map_inv (forgetStrand _), hB₁, one_mul]
    rw [hGn, hι₂, MonoidHom.comp_apply,
      forgetStrand_pureInclusion, forgetStrand_pureInclusion, hg, inv_inv,
      forgetStrand_last_conjPure_toLast p hy, map_one, map_one, map_one, mul_one, mul_inv_cancel,
      map_one]
  · have hb : ∀ {a b : Fin (n + 3)} {P : pureBraidGroup (n + 3)}, IsBand a b P →
        IsBand (toPerm (ι g) a) (toPerm (ι g) b) (conjPureHom (ι g) P) := fun hP =>
      hP.conj_of_eq _ _ (by simp)
    rw [map_mul, map_inv, crossingCount_coe_mul, crossingCount_coe_inv,
      crossingCount_band (hb (isBand_standardBand _ _)),
      crossingCount_band (hb (isBand_standardBand _ _))]
    have h₁ : toPerm (ι g) (Fin.last (n + 1)).castSucc = (Fin.last (n + 1)).castSucc :=
      (toPerm_inclusion_apply hle g).2 _ (by simp)
    have h₂ : toPerm (ι g) (Fin.last (n + 2)) = Fin.last (n + 2) :=
      (toPerm_inclusion_apply hle g).2 _ (by simp)
    have h₀ : toPerm (ι g) ⟨n, by omega⟩ = p.castSucc.castSucc := by
      rw [show (⟨n, by omega⟩ : Fin (n + 3)) = (Fin.last n).castSucc.castSucc from rfl,
        show toPerm (ι g) (Fin.last n).castSucc.castSucc = (toPerm g (Fin.last n)).castSucc.castSucc
          from (toPerm_inclusion_apply hle g).1 _, hg, map_inv, Equiv.Perm.inv_def,
        (Equiv.symm_apply_eq _).2 (toPerm_toLast n p).symm]
    simp only [h₂, h₀]
    rw [show (⟨n + 1, by omega⟩ : Fin (n + 3)) = (Fin.last (n + 1)).castSucc from rfl, h₁]
    ring

end Canon.BraidGroup

end
