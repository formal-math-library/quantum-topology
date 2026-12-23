import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.WideLinks
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The bands inside a wide link

Where the radial coordinate of codimension `i₀ + 1` of a point of a wide link of codimension
`i + 1` is small, the vectors of the link are the corners over its deeper stratum: this
coordinate and its component are free, and moving the point keeps the value.

## Main results

* `CobordismSingularities.Extend.exists_corner_of_lt`: the corner of a vector in the band.
* `CobordismSingularities.Extend.update_mem_link`: moving along the band keeps the value.
* `CobordismSingularities.Extend.update_mem_linkVectors`: the component is free in the band.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

/-- Replacing the coordinate of a sum whose other parts vanish there. -/
theorem update_of_eq_single_add {r : ℕ} {v w y : ℕ → ℝ} {a₀ : ℝ} (h : (v + w) r = 0)
    (hy : y = Pi.single r a₀ + v + w) (a : ℝ) : update y r a = Pi.single r a + v + w := by
  rw [hy, add_assoc, single_add_eq_update h, update_idem, ← single_add_eq_update h, add_assoc]

variable {n k : ℕ} (X : SingularityShape n k) {i₀ i : Fin k} {W : ℝ}

/-- The radial coordinate and component at a corner of a link. -/
theorem cornerPoint_eq_update {i i' : ℕ} {eS e : PointVector}
    (h : (productPoint i i' eS e).1 (radialCoord i i') = 0 ∧
      (productPoint i i' eS e).2 (radialCoord i i') = 0) (a b : ℝ) :
    cornerPoint i i' a b eS e =
      (update (productPoint i i' eS e).1 (radialCoord i i') a,
        update (productPoint i i' eS e).2 (radialCoord i i') b) :=
  Prod.ext (single_add_eq_update h.1 a) (single_add_eq_update h.2 b)

/-- The product of a deeper vector of a link with a shorter link has no radial part. -/
theorem productPoint_radialCoord (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i) {x : X.Label i.succ}
    {zS : (X.truncate i i.isLt.le).Graph (⟨i₀, hi⟩ : Fin (i : ℕ)).succ 0}
    (hS : zS ∈ X.link i x (⟨i₀, hi⟩ : Fin (i : ℕ)).succ) (e : PointVector) :
    (productPoint i i₀ (zS.1.1.1, zS.1.2.1) e).1 (radialCoord i i₀) = 0 ∧
      (productPoint i i₀ (zS.1.1.1, zS.1.2.1) e).2 (radialCoord i i₀) = 0 := by
  have hs := (hX i x).1.2.1 _ 0 zS hS (radialCoord i i₀)
    (radialCoord_notMem_stratumCoords hi (Nat.lt_succ_self _))
  have he : ∀ v, linkEmb (i : ℕ) i₀ v (radialCoord i i₀) = 0 :=
    linkEmb_eq_zero fun q => linkCoord_ne_radialCoord hi q
  constructor <;> simp only [productPoint, Pi.add_apply, he, zero_add]
  · exact hs.1
  · exact hs.2

variable {X}

/-- **The corner of a vector in the band.** -/
theorem exists_corner_of_lt (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)}
    {q : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i₀.isLt.le))).Total}
    (hw : IsWideLink X i q.1.2.2.proj.ofTopology W)
    (hq : q ∈ X.toStructured.link i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))))
    (hlt : q.1.1.1 (radialCoord i i₀) < W) :
    ∃ eS ∈ X.toStructured.link i (⟨i₀, hi⟩ : Fin (i : ℕ)).succ, ∃ (e : PointVector) (b : ℝ),
      0 ≤ q.1.1.1 (radialCoord i i₀) ∧ eS.1.2 = q.1.2 ∧
      (((q.1.2.2.proj, eS.1.1), e), productPoint i i₀ eS.1.1 e) ∈
        X.toStructured.linkWall i ⟨i₀, hi⟩ j ∧
      (eS.2.proj, e) ∈ X.toStructured.linkVectors i₀ j ∧
      (productPoint i i₀ eS.1.1 e).1 (radialCoord i i₀) = 0 ∧
      (productPoint i i₀ eS.1.1 e).2 (radialCoord i i₀) = 0 ∧
      q.1.1 = cornerPoint i i₀ (q.1.1.1 (radialCoord i i₀)) b eS.1.1 e ∧
      ∀ a : ℝ, 0 ≤ a → a < W →
        (((update q.1.1.1 (radialCoord i i₀) a, q.1.1.2), q.1.2), q.2) ∈
          X.toStructured.link i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) := by
  obtain ⟨z, hz, hv, hd, h2⟩ := hq
  have hz1 : z.1.1.1 = q.1.1.1 := congrArg Prod.fst hv
  obtain ⟨zS, hS, zE, hE, a₀, b₀, ha₀, e1, e2, e3, e4⟩ :=
    (hw ⟨i₀, hi⟩ j z (hz1.symm ▸ hlt)).1 hz
  have hpp := productPoint_radialCoord X hX hi hS (zE.1.1.1, zE.1.2.1)
  have hzpt : z.1.1.1 = Pi.single (radialCoord i i₀) a₀ +
      (productPoint i i₀ (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1)).1 :=
    (congrArg Prod.fst e1 :).trans (add_assoc _ _ _)
  have ha : a₀ = q.1.1.1 (radialCoord i i₀) := by
    rw [← hz1, hzpt, Pi.add_apply, Pi.single_eq_same, hpp.1, add_zero]
  refine ⟨(((zS.1.1.1, zS.1.2.1), q.1.2), zS.2),
    ⟨zS, hS, rfl, (congrArg Prod.snd e2).symm.trans hd, rfl⟩, (zE.1.1.1, zE.1.2.1), b₀,
    ha ▸ ha₀, rfl, ⟨zS, hS, rfl, zE, hE, rfl, rfl⟩,
    ⟨((((zE.1.1.1, zE.1.2.1), (b₀, zS.2)), zE.2)), ⟨zE, hE, rfl, e3, rfl⟩, rfl⟩,
    hpp.1, hpp.2, ?_, fun a h0 h1 => ?_⟩
  · refine hv.symm.trans (Prod.ext ?_ ((congrArg Prod.fst e2 :).trans (add_assoc _ _ _)))
    rw [← ha]
    exact hzpt
  · let z' : (X.truncate i i.isLt.le).Graph (j.castLE (Nat.succ_le_succ hi.le)) 0 :=
      (((update q.1.1.1 (radialCoord i i₀) a, z.1.1.2), z.1.2), z.2)
    have hz' : z' ∈ (X.truncate i i.isLt.le).coneGraph ⟨i₀, hi⟩ j
        (X.link i q.1.2.2.proj.ofTopology (⟨i₀, hi⟩ : Fin (i : ℕ)).succ) := by
      refine ⟨zS, hS, zE, hE, a, b₀, h0, Prod.ext ?_ (congrArg Prod.snd e1 :), e2, e3, e4⟩
      show update q.1.1.1 (radialCoord i i₀) a = _
      rw [← hz1]
      exact update_of_eq_single_add hpp.1 (congrArg Prod.fst e1 :) a
    refine ⟨z', (hw ⟨i₀, hi⟩ j z' ?_).2 hz', Prod.ext rfl (congrArg Prod.snd hv :), hd, h2⟩
    show update q.1.1.1 (radialCoord i i₀) a (radialCoord i i₀) < W
    rwa [update_self]

/-- Moving a point along the band keeps the vectors and the values. -/
theorem update_mem_link (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i) {j : Fin ((i₀ : ℕ) + 1)}
    {q : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i₀.isLt.le))).Total}
    (hw : IsWideLink X i q.1.2.2.proj.ofTopology W)
    (hq : q ∈ X.toStructured.link i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))))
    (hlt : q.1.1.1 (radialCoord i i₀) < W) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < W) :
    (((update q.1.1.1 (radialCoord i i₀) a, q.1.1.2), q.1.2), q.2) ∈
      X.toStructured.link i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) := by
  obtain ⟨_, -, _, _, -, -, -, -, -, -, -, h⟩ := exists_corner_of_lt hX hi hw hq hlt
  exact h a h0 h1

/-- In the band the coordinate and the component are free. -/
theorem update_mem_linkVectors (hX : ∀ i x, X.IsLink i x) (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)} {x : (X.toStructured.bundle i.succ).Base} {e : PointVector}
    (hw : IsWideLink X i x.ofTopology W)
    (he : (x, e) ∈ X.toStructured.linkVectors i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))))
    (hlt : e.1 (radialCoord i i₀) < W) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < W) (b : ℝ) :
    (x, (update e.1 (radialCoord i i₀) a, update e.2 (radialCoord i i₀) b)) ∈
      X.toStructured.linkVectors i (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) := by
  obtain ⟨⟨⟨e', bw⟩, v⟩, hq, he'⟩ := he
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he'
  obtain ⟨z, hz, hv, hd, -⟩ := hq
  have hz1 : z.1.1.1 = e'.1 := congrArg Prod.fst hv
  obtain ⟨zS, hS, zE, hE, a₀, b₀, -, e1, e2, -, -⟩ :=
    (hw ⟨i₀, hi⟩ j z (hz1.symm ▸ hlt)).1 hz
  have hpp := productPoint_radialCoord X hX hi hS (zE.1.1.1, zE.1.2.1)
  have hlink : ∀ d : Fin n, (d : ℕ) < i₀ → linkDirection n i₀ b zS.2.snd d = 0 :=
    fun d hd => CobordismSingularities.linkDirection_of_lt (i₀ : ℕ) b _ hd
  obtain ⟨v', hv'⟩ := (hX i₀ zS.2.proj.ofTopology
    ).exists_mem_vector hE _ hlink
  let z' : (X.truncate i i.isLt.le).Graph (j.castLE (Nat.succ_le_succ hi.le)) 0 :=
    (((update e'.1 (radialCoord i i₀) a, z.1.1.2),
      (update e'.2 (radialCoord i i₀) b, z.1.2.2)), ⟨zE.2.proj, v'⟩)
  have hz2 : z.1.2.1 = e'.2 := congrArg Prod.snd hv
  have hmem : z' ∈ X.link i bw.2.proj.ofTopology
      (j.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le))) := by
    refine (hw ⟨i₀, hi⟩ j z' ?_).2 ⟨zS, hS, _, hv', a, b, h0,
      Prod.ext ?_ (congrArg Prod.snd e1 :), Prod.ext ?_ (congrArg Prod.snd e2 :), rfl, rfl⟩
    · show update e'.1 (radialCoord i i₀) a (radialCoord i i₀) < W
      rwa [update_self]
    · show update e'.1 (radialCoord i i₀) a = _
      rw [← hz1]
      exact update_of_eq_single_add hpp.1 (congrArg Prod.fst e1 :) a
    · show update e'.2 (radialCoord i i₀) b = _
      rw [← hz2]
      exact update_of_eq_single_add hpp.2 (congrArg Prod.fst e2 :) b
  exact ⟨(((update e'.1 (radialCoord i i₀) a, update e'.2 (radialCoord i i₀) b), bw), _),
    ⟨z', hmem, rfl, hd, rfl⟩, rfl⟩

end CobordismSingularities.Extend
