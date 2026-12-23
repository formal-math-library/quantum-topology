/-
The irreducible highest weight module of a character of a filtered Lie algebra.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reciprocity
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent

/-!
# Irreducible highest weight modules of filtered Lie algebras

Let a Lie algebra `L` have a filtration `Fil` by the integers, and let it be the sum of a
subalgebra `A` and of a subalgebra `P = H + N`, where `H` normalises `A` and `N`, the negative
part of the filtration lies in `N` and the non-positive part in `P`.  A character `χ` of `P`
which vanishes on `N` has an irreducible module with a generator `v` of character `χ`; it is
smooth for the filtration, its only vectors killed by `N` are the multiples of `v`, and `A` maps
it into a hyperplane which does not contain `v`.  The proof uses no basis of the enveloping
algebra.

## Main results

* `LieAlgebra.exists_irreducible_highestWeight`: the irreducible highest weight module.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

universe u v

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

namespace HighestWeight

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V)
  (Fil : ℤ → Submodule k L) (v : V)

/-- A vector is reached at level `p` from `v` by elements of positive filtration. -/
inductive Reached : ℤ → V → Prop
  | gen {p : ℤ} : 0 ≤ p → Reached p v
  | act {p q r : ℤ} {x : L} {w : V} : 1 ≤ q → x ∈ Fil q → Reached p w → p + q ≤ r →
      Reached r (ρ x w)

/-- The subspace of the vectors of level at most `p`. -/
def level (p : ℤ) : Submodule k V :=
  Submodule.span k {w | Reached ρ Fil v p w}

variable {ρ Fil v}

/-- Being reached is monotone in the level. -/
theorem Reached.mono {p r : ℤ} {w : V} (h : Reached ρ Fil v p w) (hr : p ≤ r) :
    Reached ρ Fil v r w := by
  cases h with
  | gen hp => exact .gen (hp.trans hr)
  | act hq hx hw hp => exact .act hq hx hw (hp.trans hr)

/-- Only non-negative levels are reached. -/
theorem Reached.nonneg {p : ℤ} {w : V} (h : Reached ρ Fil v p w) : 0 ≤ p := by
  induction h with
  | gen hp => exact hp
  | act hq _ _ hr ih => omega

/-- The levels increase. -/
theorem level_mono : Monotone (level ρ Fil v) := fun _ _ hpr =>
  Submodule.span_mono fun _ hw => hw.mono hpr

/-- The negative levels are zero. -/
theorem level_eq_bot {p : ℤ} (hp : p < 0) : level ρ Fil v p = ⊥ := by
  refine Submodule.span_eq_bot.2 fun w hw => ?_
  have := Reached.nonneg hw
  omega

/-- An element of filtration `q` maps the level `p` to the level `p + q`. -/
theorem apply_mem_level (hbr : ∀ {p q x y}, x ∈ Fil p → y ∈ Fil q → ⁅x, y⁆ ∈ Fil (p + q))
    (h0 : ∀ {q x}, q ≤ 0 → x ∈ Fil q → ρ x v ∈ Submodule.span k {v})
    (h1 : ∀ {q x}, q ≤ -1 → x ∈ Fil q → ρ x v = 0)
    {p q : ℤ} {x : L} {w : V} (hx : x ∈ Fil q) (hw : w ∈ level ρ Fil v p) :
    ρ x w ∈ level ρ Fil v (p + q) := by
  have up : ∀ {p q y w}, 1 ≤ q → y ∈ Fil q → w ∈ level ρ Fil v p →
      ρ y w ∈ level ρ Fil v (p + q) := by
    intro p q y w hq hy hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (.act hq hy hw le_rfl)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  suffices ∀ {p w}, Reached ρ Fil v p w → ∀ {q x}, x ∈ Fil q →
      ρ x w ∈ level ρ Fil v (p + q) by
    induction hw using Submodule.span_induction with
    | mem w hw => exact this hw hx
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  intro p w hw
  induction hw with
  | @gen p hp =>
    intro q x hx
    rcases le_or_gt 1 q with hq | hq
    · exact up hq hx (Submodule.subset_span (.gen hp))
    rcases le_or_gt 0 (p + q) with h | h
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h0 (by omega) hx)
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.gen h))
    · rw [h1 (by omega) hx]
      exact zero_mem _
  | @act p q r y w hq hy _ hr ih =>
    intro q' x hx
    have hcomm : ρ x (ρ y w) = ρ y (ρ x w) + ρ ⁅x, y⁆ w := by rw [rep_lie_apply]; abel
    rw [hcomm]
    refine add_mem (level_mono ?_ (up hq hy (ih hx))) (level_mono ?_ (ih (hbr hx hy)))
    all_goals omega

/-- If `v` is cyclic every vector has some non-negative level. -/
theorem exists_mem_level (hbr : ∀ {p q x y}, x ∈ Fil p → y ∈ Fil q → ⁅x, y⁆ ∈ Fil (p + q))
    (h0 : ∀ {q x}, q ≤ 0 → x ∈ Fil q → ρ x v ∈ Submodule.span k {v})
    (h1 : ∀ {q x}, q ≤ -1 → x ∈ Fil q → ρ x v = 0) (hexh : ∀ x, ∃ q, x ∈ Fil q)
    (hgen : ∀ S : Submodule k V, v ∈ S → (∀ x, ∀ w ∈ S, ρ x w ∈ S) → S = ⊤) (w : V) :
    ∃ p : ℕ, w ∈ level ρ Fil v p := by
  have hdir : Directed (· ≤ ·) fun p : ℕ => level ρ Fil v p :=
    (level_mono.comp Nat.mono_cast).directed_le
  have hS := hgen (⨆ p : ℕ, level ρ Fil v p)
    (Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (.gen (by simp)))) fun x w hw => by
      obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hw
      obtain ⟨q, hq⟩ := hexh x
      exact Submodule.mem_iSup_of_mem (p + q).toNat
        (level_mono (Int.self_le_toNat _) (apply_mem_level hbr h0 h1 hq hp))
  exact (Submodule.mem_iSup_of_directed _ hdir).1 (hS ▸ Submodule.mem_top)

end HighestWeight

open HighestWeight in
/-- The irreducible highest weight module of a character `χ` of `P = H + N`, where `L = A + P`:
it has a non-zero generator `v` of character `χ`, every vector is killed by a step of the
filtration, a vector killed by `N` is a multiple of `v`, and a linear form which is `1` at `v`
vanishes on the image of `A`. -/
theorem exists_irreducible_highestWeight (Fil : ℤ → Submodule k L)
    (hbr : ∀ {p q x y}, x ∈ Fil p → y ∈ Fil q → ⁅x, y⁆ ∈ Fil (p + q))
    (hexh : ∀ x, ∃ q, x ∈ Fil q) (A P : LieSubalgebra k L) (H N : Submodule k L)
    (χ : L →ₗ[k] k) (htop : ∀ x, ∃ a ∈ A, x - a ∈ P)
    (hP : ∀ p ∈ P, ∃ h ∈ H, p - h ∈ N) (hH : ∀ h ∈ H, h ∈ P) (hN : ∀ n ∈ N, n ∈ P)
    (hHA : ∀ h ∈ H, ∀ a ∈ A, ⁅h, a⁆ ∈ A) (hHN : ∀ h ∈ H, ∀ n ∈ N, ⁅h, n⁆ ∈ N)
    (hFil0 : ∀ {q x}, q ≤ 0 → x ∈ Fil q → x ∈ P)
    (hFil1 : ∀ {q x}, q ≤ -1 → x ∈ Fil q → x ∈ N) (hNFil : ∀ n ∈ N, n ∈ Fil (-1))
    (hχA : ∀ a ∈ A, χ a = 0) (hχN : ∀ n ∈ N, χ n = 0)
    (hχ : ∀ p ∈ P, ∀ q ∈ P, χ ⁅p, q⁆ = 0) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V)
      (ρ : L →ₗ⁅k⁆ Module.End k V) (v : V),
      (∀ p ∈ P, ρ p v = χ p • v) ∧
      (∀ S : Submodule k V, (∀ x, ∀ w ∈ S, ρ x w ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∀ S : Submodule k V, v ∈ S → (∀ a ∈ A, ∀ w ∈ S, ρ a w ∈ S) → S = ⊤) ∧
      (∀ w, ∃ q, ∀ x ∈ Fil q, ρ x w = 0) ∧
      (∀ w, (∀ n ∈ N, ρ n w = 0) → ∃ c : k, w = c • v) ∧
      ∃ ψ : V →ₗ[k] k, ψ v = 1 ∧ ∀ a ∈ A, ∀ w, ψ (ρ a w) = 0 := by
  obtain ⟨V, _, _, ρ, v, hv, hgenA, huniv⟩ := exists_induced_of_sup_eq_top A.incl P χ
    (fun x => by obtain ⟨a, ha, hp⟩ := htop x; exact ⟨⟨a, ha⟩, hp⟩) hχ
  obtain ⟨ψ, hψv, hψA'⟩ := huniv k (0 : A →ₗ⁅k⁆ Module.End k k) 1 fun b _ => by
    rw [LieSubalgebra.coe_incl, hχA b b.2]
    simp
  have hψA : ∀ a ∈ A, ∀ w, ψ (ρ a w) = 0 := fun a ha w => by
    simpa using hψA' ⟨a, ha⟩ w
  have hgen : ∀ S : Submodule k V, v ∈ S → (∀ x, ∀ w ∈ S, ρ x w ∈ S) → S = ⊤ :=
    fun S hS hstab => hgenA S hS fun a w hw => hstab _ w hw
  have hnv : ∀ n ∈ N, ρ n v = 0 := fun n hn => by rw [hv n (hN n hn), hχN n hn, zero_smul]
  -- the linear form is equivariant for `H`
  have hψH : ∀ h ∈ H, ∀ w, ψ (ρ h w) = χ h * ψ w := fun h hh w => by
    have := hgenA
      { carrier := {w | ψ (ρ h w) = χ h * ψ w}
        zero_mem' := by simp
        add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
          show _ = _
          rw [map_add, map_add, ha, hb, map_add, mul_add]
        smul_mem' := fun c a (ha : _ = _) => by
          show _ = _
          rw [map_smul, map_smul, ha, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm] }
      (show _ = _ by rw [hv h (hH h hh), map_smul, smul_eq_mul])
      (fun a w (_ : _ = _) => show _ = _ by
        rw [LieSubalgebra.coe_incl, hψA _ a.2, mul_zero, show ρ h (ρ (a : L) w) =
          ρ ⁅h, (a : L)⁆ w + ρ (a : L) (ρ h w) by rw [rep_lie_apply]; abel,
          map_add, hψA _ (hHA h hh _ a.2), hψA _ a.2, add_zero])
    exact (this ▸ Submodule.mem_top : w ∈ _)
  -- the largest invariant subspace in the hyperplane
  let R : Submodule k V :=
    sSup {S | (∀ x, ∀ w ∈ S, ρ x w ∈ S) ∧ S ≤ LinearMap.ker ψ}
  have hRstab : ∀ x, ∀ w ∈ R, ρ x w ∈ R := by
    intro x w hw
    refine (sSup_le fun S hS => ?_ : R ≤ R.comap (ρ x)) hw
    exact fun w hw => le_sSup hS (hS.1 x w hw)
  have hRψ : R ≤ LinearMap.ker ψ := sSup_le fun S hS => hS.2
  -- a vector killed by `N` modulo `R` at which the linear form vanishes lies in `R`
  let W : Submodule k V := LinearMap.ker ψ ⊓ ⨅ n ∈ N, R.comap (ρ n)
  have hsing : W ≤ R := by
    let T : Submodule k V :=
      sInf {S | W ≤ S ∧ R ≤ S ∧ ∀ a ∈ A, ∀ w ∈ S, ρ a w ∈ S}
    have hTA : ∀ a ∈ A, ∀ w ∈ T, ρ a w ∈ T := fun a ha w hw =>
      Submodule.mem_sInf.2 fun S hS => hS.2.2 a ha w (Submodule.mem_sInf.1 hw S hS)
    have hWT : W ≤ T := le_sInf fun S hS => hS.1
    have hRT : R ≤ T := le_sInf fun S hS => hS.2.1
    have hTψ : T ≤ LinearMap.ker ψ :=
      sInf_le ⟨inf_le_left, hRψ, fun a ha w _ => hψA a ha w⟩
    suffices T ≤ T ⊓ ⨅ x, T.comap (ρ x) from
      hWT.trans (le_sSup ⟨fun x w hw => (Submodule.mem_iInf _).1 (this hw).2 x, hTψ⟩)
    refine sInf_le ⟨fun w hw => ⟨hWT hw, (Submodule.mem_iInf _).2 fun x => ?_⟩,
      fun w hw => ⟨hRT hw, (Submodule.mem_iInf _).2 fun x => hRT (hRstab x w hw)⟩,
      fun a ha w hw => ⟨hTA a ha w hw.1, (Submodule.mem_iInf _).2 fun x => ?_⟩⟩
    · obtain ⟨a, ha, hp⟩ := htop x
      obtain ⟨h, hh, hn⟩ := hP _ hp
      have hn' : ρ (x - a - h) w ∈ R := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw.2 _) hn
      have hhw : ρ h w ∈ W := by
        refine ⟨?_, Submodule.mem_iInf _ |>.2 fun n => (Submodule.mem_iInf _).2 fun hn => ?_⟩
        · show ψ (ρ h w) = 0
          rw [hψH h hh, LinearMap.mem_ker.1 hw.1, mul_zero]
        · show ρ n (ρ h w) ∈ R
          rw [show ρ n (ρ h w) = ρ h (ρ n w) - ρ ⁅h, n⁆ w by rw [rep_lie_apply]; abel]
          exact sub_mem (hRstab h _ ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw.2 n) hn))
            ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw.2 _) (hHN h hh n hn))
      show ρ x w ∈ T
      rw [show x = a + h + (x - a - h) by abel, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply]
      exact add_mem (add_mem (hTA a ha w (hWT hw)) (hWT hhw)) (hRT hn')
    · show ρ x (ρ a w) ∈ T
      rw [show ρ x (ρ a w) = ρ a (ρ x w) + ρ ⁅x, a⁆ w by rw [rep_lie_apply]; abel]
      exact add_mem (hTA a ha _ ((Submodule.mem_iInf _).1 hw.2 x)) ((Submodule.mem_iInf _).1 hw.2 _)
  have hv0 : ∀ {q x}, q ≤ 0 → x ∈ Fil q → ρ x v ∈ Submodule.span k {v} := fun hq hx =>
    Submodule.mem_span_singleton.2 ⟨χ _, (hv _ (hFil0 hq hx)).symm⟩
  have hv1 : ∀ {q x}, q ≤ -1 → x ∈ Fil q → ρ x v = 0 := fun hq hx => hnv _ (hFil1 hq hx)
  have hlevel := exists_mem_level hbr hv0 hv1 hexh hgen
  -- a vector killed by `N` modulo `R` is a multiple of `v` modulo `R`
  have hmult : ∀ w, (∀ n ∈ N, ρ n w ∈ R) → w - ψ w • v ∈ R := fun w hw => by
    refine hsing ⟨?_, Submodule.mem_iInf _ |>.2 fun n => (Submodule.mem_iInf _).2 fun hn => ?_⟩
    · show ψ (w - ψ w • v) = 0
      rw [map_sub, map_smul, hψv, smul_eq_mul, mul_one, sub_self]
    · show ρ n (w - ψ w • v) ∈ R
      rw [map_sub, map_smul, hnv n hn, smul_zero, sub_zero]
      exact hw n hn
  let σ : L →ₗ⁅k⁆ Module.End k (V ⧸ R) :=
    { toFun := fun x => R.mapQ R (ρ x) fun w hw => hRstab x w hw
      map_add' := fun x y => by ext w; simp
      map_smul' := fun c x => by ext w; simp
      map_lie' := fun {x y} => by
        ext w
        simp [LieRing.of_associative_ring_bracket] }
  have hσ : ∀ x w, σ x (R.mkQ w) = R.mkQ (ρ x w) := fun x w => rfl
  refine ⟨V ⧸ R, inferInstance, inferInstance, σ, R.mkQ v, fun p hp => ?_, fun S hS => ?_,
    fun S hS hA => ?_, fun w => ?_, fun w hw => ?_, R.liftQ ψ hRψ, hψv, fun a ha w => ?_⟩
  · rw [hσ, hv p hp, map_smul]
  · refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective R w
    obtain ⟨p, hp⟩ := hlevel w
    induction p using Nat.strong_induction_on generalizing w with
    | _ p ih =>
      by_cases hall : ∀ n ∈ N, ρ n w ∈ R
      · have h : R.mkQ w = ψ w • R.mkQ v := by
          rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact hmult w hall
        rw [h] at hwS hw0
        have hvS : R.mkQ v ∈ S :=
          (Submodule.smul_mem_iff S (left_ne_zero_of_smul hw0)).1 hwS
        have hall' := hgen (S.comap R.mkQ) hvS fun x u hu => hS x _ hu
        refine eq_top_iff.2 fun u _ => ?_
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective R u
        exact (hall' ▸ Submodule.mem_top : u ∈ S.comap R.mkQ)
      · push Not at hall
        obtain ⟨n, hn, hnw⟩ := hall
        have hmem := apply_mem_level hbr hv0 hv1 (hNFil n hn) hp
        cases p with
        | zero =>
          rw [level_eq_bot (by simp)] at hmem
          rw [(Submodule.mem_bot k).1 hmem] at hnw
          exact absurd R.zero_mem hnw
        | succ p =>
          refine ih p (by omega) (ρ n w) (hS n _ hwS)
            (fun h => hnw ((Submodule.Quotient.mk_eq_zero R).1 h)) ?_
          exact level_mono (by simp) hmem
  · have hall' := hgenA (S.comap R.mkQ) hS fun a u hu => hA _ a.2 _ hu
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective R u
    exact (hall' ▸ Submodule.mem_top : u ∈ S.comap R.mkQ)
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective R w
    obtain ⟨p, hp⟩ := hlevel w
    refine ⟨-p - 1, fun x hx => ?_⟩
    have hmem := apply_mem_level hbr hv0 hv1 hx hp
    rw [level_eq_bot (by omega)] at hmem
    rw [hσ, (Submodule.mem_bot k).1 hmem, map_zero]
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective R w
    refine ⟨ψ w, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hmult w fun n hn => (Submodule.Quotient.mk_eq_zero R).1 (hw n hn)
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective R w
    exact hψA a ha w

end LieAlgebra
