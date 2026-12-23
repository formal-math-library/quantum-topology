import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Datum

/-!
# Links with collars of a constant width

The strata of a link do not depend on the times from the radial direction on, so their collars
hold up to one positive radial coordinate at all times.

## Main definitions

* `CobordismSingularities.Extend.IsWideLink X i x W`: collars of width `W`.

## Main results

* `CobordismSingularities.Extend.exists_isWideLink`: every link has them.
-/

open Set HigherBord

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ} (X : SingularityShape n k)

/-- Where a radial coordinate of a point of the link at `x` is less than `W`, the link is exactly
the product of its deeper stratum with the cones on the links there. -/
def IsWideLink (i : Fin k) (x : X.Label i.succ) (W : ℝ) : Prop :=
  ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1))
    (z : (X.truncate i i.isLt.le).Graph (j.castLE (Nat.succ_le_succ i'.isLt.le)) 0),
    z.1.1.1 (radialCoord i i') < W →
      (z ∈ X.link i x (j.castLE (Nat.succ_le_succ i'.isLt.le)) ↔
        z ∈ (X.truncate i i.isLt.le).coneGraph i' j (X.link i x i'.succ))

/-- A link with collars of some width has them of every smaller one. -/
theorem IsWideLink.mono {i : Fin k} {x : X.Label i.succ} {W W' : ℝ} (h : IsWideLink X i x W)
    (hle : W' ≤ W) : IsWideLink X i x W' := fun i' j z hz => h i' j z (lt_of_lt_of_le hz hle)

/-- A point of the link moved to another time. -/
private theorem setTime_mem_link {i : Fin k} {x : X.Label i.succ} (hx : X.IsLink i x)
    {j : Fin ((i : ℕ) + 1)} {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hz : z ∈ X.link i x j) {t : (Fin n → ℝ) × ExtSimplex 0}
    (ht : t ∈ boxFamily (linkIntervals n i))
    (hlt : ∀ d : Fin n, (d : ℕ) < i → t.1 d = z.1.1.2.1 d) :
    ((((z.1.1.1, t), z.1.2), z.2) : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈
      X.link i x j := by
  obtain ⟨t, s⟩ := t
  obtain rfl : s = z.1.1.2.2 := Subsingleton.elim _ _
  exact (hx.2 j z hz).2 t hlt ht

/-- **Every link has collars of a positive width.** -/
theorem exists_isWideLink {i : Fin k} {x : X.Label i.succ} (hx : X.IsLink i x) :
    ∃ W > (0 : ℝ), IsWideLink X i x W := by
  choose ε hc hpos hε using fun p : Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1) => hx.1.2.2 p.1 p.2 0
  let q : (Fin n → ℝ) × ExtSimplex 0 := (Collar.sliceTime n i, ExtSimplex.vertex 0)
  have hqbox : q ∈ boxFamily (linkIntervals n i) :=
    (Collar.mem_linkBox_iff i _ _).2 fun a => by
      simp only [Collar.sliceTime]
      split_ifs <;> norm_num
  have hlink : ∀ {j' : Fin ((i : ℕ) + 1)}
      {z : X.Graph (j'.castLE (Nat.succ_le_succ i.isLt.le)) 0}, z ∈ X.link i x j' →
      z.1.1.2 ∈ boxFamily (linkIntervals n i) ∧
        ∀ d : Fin n, (d : ℕ) < i → z.1.1.2.1 d = 1 / 2 := fun {j' z} h =>
    ⟨(hx.1.1 j').subset_box 0 h, fun d hd => ((hx.2 j' z h).1 d hd).1⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty
    fun o : Option (Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1)) => o.elim 1 fun p => ε p q,
    (Finset.lt_inf'_iff _).2 fun o _ => ?_, fun i' j z hz => ?_⟩
  · cases o with
    | none => exact one_pos
    | some p => exact hpos p q hqbox
  have hq : ∀ d : Fin n, (d : ℕ) < i → q.1 d = 1 / 2 := fun d hd => if_neg (Nat.ne_of_lt hd)
  have hlt : z.1.1.1 (radialCoord i i') < ε ⟨i', j⟩ q := hz.trans_le
    (Finset.inf'_le _ (Finset.mem_univ (some (⟨i', j⟩ : Σ m : Fin (i : ℕ), Fin ((m : ℕ) + 1)))))
  have key := hε ⟨i', j⟩ (((z.1.1.1, q), z.1.2), z.2) hlt
  constructor
  · intro h
    obtain ⟨hb, hh⟩ := hlink h
    obtain ⟨zS, hS, zE, hE, a, b, ha, h1, h2⟩ :=
      key.1 (setTime_mem_link X hx h hqbox fun d hd => (hq d hd).trans (hh d hd).symm)
    obtain ⟨-, hhS⟩ := hlink hS
    exact ⟨_, setTime_mem_link X hx hS hb fun d hd => (hh d hd).trans (hhS d hd).symm, zE, hE,
      a, b, ha, Prod.ext (congrArg Prod.fst h1 :) rfl, h2⟩
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2⟩
    obtain ⟨hb, hh⟩ := hlink hS
    have ht : z.1.1.2 = zS.1.1.2 := (congrArg Prod.snd h1 :)
    have h' := key.2 ⟨_, setTime_mem_link X hx hS hqbox
      (fun d hd => (hq d hd).trans (hh d hd).symm), zE, hE, a, b, ha,
        Prod.ext (congrArg Prod.fst h1 :) rfl, h2⟩
    exact setTime_mem_link X hx h' (t := z.1.1.2) (ht ▸ hb)
      fun d hd => (by rw [ht]; exact hh d hd : z.1.1.2.1 d = 1 / 2).trans (hq d hd).symm

end CobordismSingularities.Extend
