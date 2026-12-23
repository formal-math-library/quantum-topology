import Canon.Lemmas.BraidRep.SmallRank.CableDense
import Canon.Lemmas.JonesRep.Cable.FaceTower

/-!
# Universality of the cabled objects of small rank, from the coarse models

Let `V` be of Temperley–Lieb type at `r` with the family `W 1, …, W (r - 1)` in a unitary
braided fusion category. By `Canon/Lemmas/BraidRep/SmallRank/CableDense`, the member `W (m + 1)`
is braiding universal if the coarse model of `m` cabled strands, the face model on the graph
`Adm r m` with the local matrices `lastBlock r m`, is dense from some number of cables on and has
a sector with two walks. This file applies it to the three objects of small rank that are not
generators of Temperley–Lieb type.

* `two_le_card_cpath_three`: two walks of three steps with different middle vertices.
* `isBraidingUniversal_a15Half_two_of_dense`, `isBraidingUniversal_a17Half_two_of_dense`,
  `isBraidingUniversal_a17Half_three_of_dense`: the objects `β` of `(A₁, 5)_{1/2}` and `ω`, `ρ`
  of `(A₁, 7)_{1/2}` are braiding universal if the coarse models `(7, 2)`, `(9, 2)`, `(9, 3)` are
  dense from three cables on.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat JonesRep JonesRep.Cable
  Matrix

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

section SmallRank

/-- Two walks of three steps with different middle vertices: a sector of the coarse model at
three cables with the walks `(1, m + 1, x, ℓ)` and `(1, m + 1, y, ℓ)`, `x ≠ y`, has at least two
walks. -/
theorem two_le_card_cpath_three {r m ℓ x y : ℕ} (h1 : Adm r m 1 (m + 1))
    (hx : Adm r m (m + 1) x) (hxℓ : Adm r m x ℓ) (hy : Adm r m (m + 1) y) (hyℓ : Adm r m y ℓ)
    (hxy : x ≠ y) : 2 ≤ Fintype.card (CPath r m 3 ℓ) := by
  have key : ∀ z : ℕ, Adm r m (m + 1) z → Adm r m z ℓ →
      ∃ c : CPath r m 3 ℓ, c.vertex 2 = z := fun z hz hzℓ => by
    have hlt : ∀ a d : ℕ, Adm r m a d → d < r := fun a d had => by
      obtain ⟨-, -, -, -, h5, -, h7⟩ := had
      omega
    refine ⟨Face.Walk.ofFun (fun j => if j = 0 then 1 else if j = 1 then m + 1 else
      if j = 2 then z else ℓ) rfl rfl (fun j hj => ?_) (fun j hj => ?_), ?_⟩
    · interval_cases j
      · exact lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le m)) (hlt _ _ h1)
      · exact hlt _ _ h1
      · exact hlt _ _ hz
      · exact hlt _ _ hzℓ
    · interval_cases j
      · exact h1
      · exact hz
      · exact hzℓ
    · rw [Face.Walk.vertex_ofFun _ _ _ _ (by norm_num)]
      rfl
  obtain ⟨c, hc⟩ := key x hx hxℓ
  obtain ⟨c', hc'⟩ := key y hy hyℓ
  exact Fintype.one_lt_card_iff.2 ⟨c, c', fun e => hxy (by rw [← hc, ← hc', e])⟩

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 5)_{1/2}` the object
`β` is braiding universal, if the coarse model of two cabled strands at `r = 7` is dense from
three cables on. -/
theorem isBraidingUniversal_a15Half_two_of_dense {L : Fin 3 → C}
    (h : HasFusionRules ℂ FusionRules.a15Half L)
    (hd : ∀ n : ℕ, 3 ≤ n → Face.Dense 7 (Adm 7 2) (lastBlock 7 2) n) :
    IsBraidingUniversal (L 2) :=
  (isTLType_a15Half h).isBraidingUniversal_member_of_dense (m := 2) (by norm_num) (by norm_num)
    (by norm_num) 3 (by norm_num) hd ⟨3, 3, le_rfl, by norm_num, by norm_num, by norm_num,
      two_le_card_cpath_three (x := 1) (y := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 7)_{1/2}` the object
`ω` is braiding universal, if the coarse model of two cabled strands at `r = 9` is dense from
three cables on. -/
theorem isBraidingUniversal_a17Half_two_of_dense {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.a17Half L)
    (hd : ∀ n : ℕ, 3 ≤ n → Face.Dense 9 (Adm 9 2) (lastBlock 9 2) n) :
    IsBraidingUniversal (L 2) :=
  (isTLType_a17Half h).isBraidingUniversal_member_of_dense (m := 2) (by norm_num) (by norm_num)
    (by norm_num) 3 (by norm_num) hd ⟨3, 3, le_rfl, by norm_num, by norm_num, by norm_num,
      two_le_card_cpath_three (x := 1) (y := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

/-- In a unitary braided fusion category with the fusion rules of `(A₁, 7)_{1/2}` the object
`ρ` is braiding universal, if the coarse model of three cabled strands at `r = 9` is dense from
three cables on. -/
theorem isBraidingUniversal_a17Half_three_of_dense {L : Fin 4 → C}
    (h : HasFusionRules ℂ FusionRules.a17Half L)
    (hd : ∀ n : ℕ, 3 ≤ n → Face.Dense 9 (Adm 9 3) (lastBlock 9 3) n) :
    IsBraidingUniversal (L 3) :=
  (isTLType_a17Half h).isBraidingUniversal_member_of_dense (m := 3) (by norm_num) (by norm_num)
    (by norm_num) 3 (by norm_num) hd ⟨3, 4, le_rfl, by norm_num, by norm_num, by norm_num,
      two_le_card_cpath_three (x := 1) (y := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

end SmallRank

end BraidRep.SmallRank
