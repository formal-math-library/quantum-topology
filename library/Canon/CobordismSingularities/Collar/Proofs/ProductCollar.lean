import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Collar.Proofs.LinkDirection
import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Collar.Proofs.StandardEnd
import Canon.CobordismSingularities.Collar.Proofs.WallPart
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The collars of a product with a link

Let `x` be a label of the greatest codimension `k + 1` of a shape and `E` the link at `x`.  For a
framed bordism with free boundary with an exact collar, the products with the strata of `E`,
together with its wall, have the collars that the model asks for: against the greatest
codimension by the exact collar of the bordism, and against a lower codimension by that of the
link, whose width can be read at one time, the link being a cylinder.  Their coordinates are
those of the strata.

## Main results

* `CobordismSingularities.Collar.mem_linkProduct_iff_coneGraph_top`: the collar against the
  greatest codimension.
* `CobordismSingularities.Collar.exists_width_linkProduct`: the collars against lower
  codimensions, of one width for all bordisms.
* `CobordismSingularities.Collar.eq_zero_of_notMem_stratumCoords`: the supports.
-/

open Bundle HigherBord CobordismProgram.Fold
open CobordismSingularities.Test (wallTriple)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k K l : ℕ} {ι : ℕ → ℕ}

/-! ### The collar against the greatest codimension -/

variable (X : SingularityShape n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The label of the greatest codimension that a wall gets. -/
abbrev topLabel : WithDiscreteTopology (X.Label (Fin.last (k + 1))) := WithTopology.toTopology ⊥ x

/-- Within the width of an exact collar of a bordism with free boundary, its product with a
stratum of the link at `x` is the product of its wall, labelled `x`, with the cone on the link. -/
theorem mem_linkProduct_iff_coneGraph_top (hι : ι.Injective) (hι0 : ι 0 = 0)
    (h0L : ι 0 ∉ Set.range (linkCoord (k + 1) k))
    {GW : Set (FrGraph (n - (k + 1)) n l)} {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    {B : Set ((Fin n → ℝ) × ExtSimplex l)} (hB : GW ⊆ {z | z.1.1.2 ∈ B})
    (hpos : ∀ q ∈ B, 0 < ε q)
    (hG : ∀ z : FrGraph (n - (k + 1)) n l, z.1.1.2 ∈ B → z.1.1.1 0 < ε z.1.1.2 →
      (z ∈ GW ↔ 0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last _) ∧ wallTriple z ∈ GW))
    (j : Fin (k + 1)) {z : StratumGraph n j (X.Label (j.castLE (Nat.le_succ _))) l}
    (hz : z.1.1.1 (radialCoord (k + 1) k) < ε z.1.1.2) :
    z ∈ linkProduct ι (linkCoord (k + 1) k) k GW (X.link (Fin.last k) x j) ↔
      z ∈ X.coneGraph (Fin.last k) j (wallPart ι (topLabel X x) GW) := by
  have hr : radialCoord (k + 1) k = ι 0 := by rw [hι0]; exact Nat.sub_self _
  rw [hr] at hz
  refine (mem_linkProduct_iff_cone hι h0L hB hpos hG _ (topLabel X x)
    hz).trans ?_
  constructor
  · rintro ⟨zS, hS, zE, hE, r, b, hr', h1, h2, h3, h4⟩
    refine ⟨zS, hS, zE, ?_, r, b, hr', ?_, ?_, h3.trans (linkDirection_eq_slots ..).symm, h4⟩
    · obtain ⟨zW, -, -, -, -, -, hlab, -⟩ := hS
      rw [hlab]
      exact hE
    · rw [show radialCoord (k + 1) (Fin.last k) = ι 0 from hr]
      exact h1
    · rw [show radialCoord (k + 1) (Fin.last k) = ι 0 from hr]
      exact h2
  · rintro ⟨zS, hS, zE, hE, r, b, hr', h1, h2, h3, h4⟩
    refine ⟨zS, hS, zE, ?_, r, b, hr', ?_, ?_, h3.trans (linkDirection_eq_slots ..), h4⟩
    · obtain ⟨zW, -, -, -, -, -, hlab, -⟩ := hS
      rw [hlab] at hE
      exact hE
    · rw [show radialCoord (k + 1) (Fin.last k) = ι 0 from hr] at h1
      exact h1
    · rw [show radialCoord (k + 1) (Fin.last k) = ι 0 from hr] at h2
      exact h2

/-! ### The collars against lower codimensions -/

variable {X x}

/-- A point of a link, moved to the chosen time, is a point of the link. -/
theorem sliceTime_point_mem (hx : X.IsLink (Fin.last k) x) (j : Fin (k + 1))
    {z : StratumGraph n j (X.Label (j.castLE (Nat.le_succ _))) 0}
    (hz : z ∈ X.link (Fin.last k) x j) :
    ((((z.1.1.1, (sliceTime n k, z.1.1.2.2)), z.1.2), z.2) :
      StratumGraph n j (X.Label (j.castLE (Nat.le_succ _))) 0) ∈ X.link (Fin.last k) x j := by
  obtain ⟨he, ht⟩ := hx.2 j z hz
  refine ht (sliceTime n k) (fun d hd => ?_) (sliceTime_mem_box k _)
  rw [(he d hd).1]
  exact if_neg (ne_of_lt hd)

/-- Below the width of the link at the chosen time, the product with a stratum of the link is
the cone, in the coordinates of length `K`, on the link of the lower codimension over the product
with that stratum. -/
theorem exists_width_linkProduct (hx : X.IsLink (Fin.last k) x) (hK : k ≤ K)
    (hd : Disjoint (Set.range ι) (Set.range (linkCoord K k))) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℕ} {Z : Type}
      (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) n l))
      (z : StratumGraph n j (X.Label ((j.castLE (Nat.succ_le_succ i.castSucc.isLt.le)))) l),
      z.1.1.1 (radialCoord K i) < ε →
        (z ∈ linkProduct ι (linkCoord K k) k GW
            (X.link (Fin.last k) x (j.castLE (Nat.succ_le_succ i.isLt.le))) ↔
          ∃ zS ∈ linkProduct ι (linkCoord K k) k GW (X.link (Fin.last k) x i.succ),
            ∃ zE ∈ X.link i.castSucc zS.2.proj.ofTopology j, ∃ a b : ℝ, 0 ≤ a ∧
              z.1.1 = (Pi.single (radialCoord K i) a + linkEmb K i zE.1.1.1 + zS.1.1.1,
                zS.1.1.2) ∧
              z.1.2 = (Pi.single (radialCoord K i) b + linkEmb K i zE.1.2.1 + zS.1.2.1,
                zS.1.2.2) ∧
              zE.1.2.2 = linkDirection n i b zS.2.snd ∧ z.2 = zE.2) := by
  have hL := linkCoord_injective hK
  obtain ⟨δ, -, hpos, hδ⟩ := hx.1.2.2 i j 0
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨δ (sliceTime n k, s₀), hpos _ (sliceTime_mem_box k s₀), fun {m Z} GW z hz => ?_⟩
  have hkey := linkProduct_cone (ι := ι) (c := k) hL
    (linkCoord_injective (k := k) i.isLt.le) (radialCoord k i)
    GW (X.link (Fin.last k) x i.succ) (fun a => X.link i.castSucc a.ofTopology j)
    (fun b t => linkDirection n i b t.snd)
  rw [show linkCoord K k ∘ linkCoord k i = linkCoord K i from
    funext (linkCoord_linkCoord i.isLt hK), linkCoord_radialCoord i.isLt hK] at hkey
  refine Iff.trans ?_ (Set.ext_iff.1 hkey z)
  have hr : ∀ (zW : GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) n l) (v : ℕ → ℝ),
      z.1.1 = (push ι zW.1.1.1 + push (linkCoord K k) v, zW.1.1.2) →
      v (radialCoord k i) = z.1.1.1 (radialCoord K i) := by
    intro zW v h1
    rw [h1, ← linkCoord_radialCoord i.isLt hK, add_comm]
    exact (push_add_push_apply_left hL hd.symm _ _ _).symm
  constructor
  · rintro ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩
    let zE' : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ i.castSucc.isLt.le))) 0 :=
      (((zE.1.1.1, (sliceTime n k, zE.1.1.2.2)), zE.1.2), zE.2)
    refine ⟨zW, hW, zE', ?_, h1, h2, h3, h4⟩
    refine (hδ zE' ?_).1 (sliceTime_point_mem hx _ hE)
    show zE.1.1.1 (radialCoord k i) < δ (sliceTime n k, zE.1.1.2.2)
    rw [hr zW _ h1, extSimplex_zero_eq zE.1.1.2.2 s₀]
    exact hz
  · rintro ⟨zW, hW, zE, ⟨zS, hS, zL, hL', r, b, hr', hE1, hE2, hE3, hE4⟩, h1, h2, h3, h4⟩
    let zE' : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ i.castSucc.isLt.le))) 0 :=
      (((zE.1.1.1, (sliceTime n k, zE.1.1.2.2)), zE.1.2), zE.2)
    refine ⟨zW, hW, zE', ?_, h1, h2, h3, h4⟩
    refine (hδ zE' ?_).2 ⟨_, sliceTime_point_mem hx _ hS, zL, hL', r, b, hr', ?_, ?_, hE3, hE4⟩
    · show zE.1.1.1 (radialCoord k i) < δ (sliceTime n k, zE.1.1.2.2)
      rw [hr zW _ h1, extSimplex_zero_eq zE.1.1.2.2 s₀]
      exact hz
    · have hx1 : zE.1.1.1 = Pi.single (radialCoord k i) r + push (linkCoord k i) zL.1.1.1 +
          zS.1.1.1 := by rw [hE1]
      exact Prod.ext hx1 (Prod.ext rfl (extSimplex_zero_eq _ _))
    · exact hE2

/-! ### Supports -/

/-- The products with a link use only coordinates of their strata. -/
theorem eq_zero_of_notMem_stratumCoords (hx : X.IsLink (Fin.last k) x) (hK : k ≤ K)
    (j : Fin (k + 1)) (hι : ∀ q, ι q ∈ stratumCoords K j)
    {m : ℕ} {Z : Type} {GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) n l)}
    {z : StratumGraph n j (X.Label (j.castLE (Nat.le_succ _))) l}
    (hz : z ∈ linkProduct ι (linkCoord K k) k GW (X.link (Fin.last k) x j))
    {p : ℕ} (hp : p ∉ stratumCoords K j) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨zW, -, zE, hE, h1, h2, -, -⟩ := hz
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
  have hιp : p ∉ Set.range ι := fun ⟨q, hq⟩ => hp (hq ▸ hι q)
  have hv := hx.1.2.1 j 0 zE hE
  have hL : ∀ v : ℕ → ℝ, (∀ q ∉ stratumCoords k j, v q = 0) → push (linkCoord K k) v p = 0 :=
    fun v h => linkEmb_mem_stratumCoords hjk hK v h hp
  rw [h1, h2]
  exact ⟨by simp [push_apply_of_notMem hιp, hL _ fun q hq => (hv q hq).1],
    by simp [push_apply_of_notMem hιp, hL _ fun q hq => (hv q hq).2]⟩

/-- A wall uses only coordinates of the stratum of the greatest codimension. -/
theorem wallPart_eq_zero_of_notMem_stratumCoords (hι : ι.Injective)
    (hιsucc : ∀ p, ι (p + 1) ∈ stratumCoords (k + 1) (k + 1))
    {GW : Set (FrGraph (n - (k + 1)) n l)}
    {z : StratumGraph n (k + 1) (X.Label (Fin.last (k + 1))) l}
    (hz : z ∈ wallPart ι (topLabel X x) GW)
    {p : ℕ} (hp : p ∉ stratumCoords (k + 1) (k + 1)) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  refine eq_zero_of_mem_wallPart hι hz ?_
  by_cases h : p ∈ Set.range ι
  · obtain ⟨q, rfl⟩ := h
    rcases q with - | q
    · exact Or.inl rfl
    · exact absurd (hιsucc q) hp
  · exact Or.inr h

end CobordismSingularities.Collar
