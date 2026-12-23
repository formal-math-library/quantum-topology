import Canon.CobordismSingularities.Structured.Proofs.Extend.BandVectors
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedLinks

/-!
# Facts about moved vectors of walls and about the links of a framed shape

A vector of a wall moved along the radial coordinate is the sum of the two, and moving is
injective.  The links of the structured shape of a framed one are regular and lie in the
coordinates of their strata.

## Main results

* `CobordismSingularities.Extend.bandVector_eq`, `bandVector_injective`: moved vectors.
* `CobordismSingularities.Extend.stratumPart_bandVector`: the part of a moved vector along the
  stratum.
* `CobordismSingularities.Extend.bandVector_smul_add`: moving is linear over each point.
* `CobordismSingularities.Extend.isRegularLink_toStructured`: the links of a framed shape.
-/

open Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

section Band

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q q' : FamilyVector n l × PointVector} {a b a' b' : ℝ}

/-- A deeper radial coordinate belongs to the stratum. -/
theorem radialCoord_mem_stratumCoords {i i' : ℕ} (h : i < i') (hk : i' < k) :
    radialCoord k i' ∈ stratumCoords k (i + 1) :=
  Or.inl (by unfold radialCoord; omega)

/-- A moved vector of the wall, written with sums. -/
theorem bandVector_eq (hq : q ∈ wallSource p i j β) (a b : ℝ) :
    bandVector p i j β q a b =
      ((Pi.single (radialCoord k i) a + (wallFun p i j β q).1, q.1.1.2),
        (Pi.single (radialCoord k i) b + (wallFun p i j β q).2, q.1.2.2)) := by
  obtain ⟨-, -, h1, h2⟩ := wallFun_proj hq
  rw [single_add_eq_update h1, single_add_eq_update h2]
  rfl

/-- The part along the stratum of a moved vector is the vector of the stratum. -/
theorem stratumPart_bandVector (hq : q ∈ wallSource p i j β) (a b : ℝ) :
    stratumPart k i (bandVector p i j β q a b) = q.1 := by
  obtain ⟨h1, h2, -, -⟩ := wallFun_proj hq
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · rw [← h1]
    exact indicator_congr fun c hc => update_of_ne
      (fun h : c = radialCoord k i =>
        radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) (h ▸ hc)) _ _
  · rw [← h2]
    exact indicator_congr fun c hc => update_of_ne
      (fun h : c = radialCoord k i =>
        radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) (h ▸ hc)) _ _

/-- The point of the stratum under a point of a band is that of the source. -/
theorem stratumPoint_bandVector (hq : q ∈ wallSource p i j β) (a b : ℝ) :
    stratumPoint k i (bandVector p i j β q a b).1 = q.1.1 :=
  congrArg Prod.fst (stratumPart_bandVector hq a b)

/-- Moved by nothing a vector of the wall stays. -/
theorem bandVector_zero (hq : q ∈ wallSource p i j β) :
    bandVector p i j β q 0 0 = wallImage p i j β q := by
  rw [bandVector_eq hq]
  simp [wallImage]

/-- The coordinate of the band. -/
theorem bandVector_radial (q : FamilyVector n l × PointVector) (a b : ℝ) :
    (bandVector p i j β q a b).1.1 (radialCoord k i) = a ∧
      (bandVector p i j β q a b).2.1 (radialCoord k i) = b := by
  simp [bandVector, setCoord]

/-- Setting the coordinate of the band back gives the vector of the wall. -/
theorem setCoord_bandVector (q : FamilyVector n l × PointVector) (a b a' b' : ℝ) :
    setCoord (radialCoord k i) a' b' (bandVector p i j β q a b) = bandVector p i j β q a' b' := by
  simp [bandVector, setCoord, update_idem]

/-- Moving is injective. -/
theorem bandVector_injective (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j β)
    (h : bandVector p i j β q a b = bandVector p i j β q' a' b') : q = q' ∧ a = a' ∧ b = b' := by
  have ha := (bandVector_radial (p := p) (β := β) (i := i) (j := j) q a b)
  rw [h, (bandVector_radial q' a' b').1, (bandVector_radial q' a' b').2] at ha
  refine ⟨injOn_wallImage hq hq' ?_, ha.1.symm, ha.2.symm⟩
  rw [← bandVector_zero hq, ← bandVector_zero hq', ← setCoord_bandVector q a b,
    ← setCoord_bandVector q' a' b', h]

/-- The source of a vector at a point lies over one point. -/
theorem eq_of_bandVector_fst_eq (hreg : IsRegularLink X i j) (hq : q ∈ wallSource p i j β)
    (hq' : q' ∈ wallSource p i j β)
    (h : (bandVector p i j β q a b).1 = (bandVector p i j β q' a' b').1) :
    q.1.1 = q'.1.1 ∧ q.2.1 = q'.2.1 := by
  have h0 := zero_mem_wallSource hreg hq
  have h0' := zero_mem_wallSource hreg hq'
  have hz : (wallFun p i j β ((q.1.1, 0), (q.2.1, 0))).2 = 0 := by
    have := congrArg Prod.snd (wallFun_smul_add hreg h0 h0 rfl rfl 0 0).2
    simpa using this
  have hz' : (wallFun p i j β ((q'.1.1, 0), (q'.2.1, 0))).2 = 0 := by
    have := congrArg Prod.snd (wallFun_smul_add hreg h0' h0' rfl rfl 0 0).2
    simpa using this
  have e : (wallImage p i j β q).1 = (wallImage p i j β q').1 := by
    rw [← bandVector_zero hq, ← bandVector_zero hq', ← setCoord_bandVector q a b,
      ← setCoord_bandVector q' a' b']
    exact Prod.ext (congrArg (fun y : TotalInf n l => update y.1 (radialCoord k i) 0) h :)
      (congrArg (fun y : TotalInf n l => y.2) h :)
  have he := injOn_wallImage h0 h0' (Prod.ext (Prod.ext
    (((wallFun_fst_eq h0 hq rfl rfl).trans (congrArg Prod.fst e :)).trans
      (wallFun_fst_eq h0' hq' rfl rfl).symm) (congrArg Prod.snd e :))
    (Prod.ext (hz.trans hz'.symm) rfl))
  exact ⟨(congrArg (fun z : FamilyVector n l × PointVector => z.1.1) he :),
    (congrArg (fun z : FamilyVector n l × PointVector => z.2.1) he :)⟩

/-- The points of vectors in a band of one source point agree. -/
theorem bandVector_fst_eq (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j β)
    (h1 : q.1.1 = q'.1.1) (h2 : q.2.1 = q'.2.1) :
    (bandVector p i j β q a b).1 = (bandVector p i j β q' a b').1 :=
  Prod.ext (congrArg (fun v : ℕ → ℝ => update v (radialCoord k i) a)
      (wallFun_fst_eq hq hq' h1 h2) :)
    (congrArg (fun y : TotalInf n l => y.2) h1 :)

/-- **The vectors in a band at one point depend linearly on those of the source.** -/
theorem bandVector_smul_add (hreg : IsRegularLink X i j) (hq : q ∈ wallSource p i j β)
    (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1) (h2 : q.2.1 = q'.2.1) (c c' : ℝ) :
    ((q.1.1, c • q.1.2 + c' • q'.1.2), (q.2.1, c • q.2.2 + c' • q'.2.2)) ∈ wallSource p i j β ∧
      bandVector p i j β
          ((q.1.1, c • q.1.2 + c' • q'.1.2), (q.2.1, c • q.2.2 + c' • q'.2.2))
          a (c * b + c' * b') =
        ((bandVector p i j β q a b).1,
          c • (bandVector p i j β q a b).2 + c' • (bandVector p i j β q' a b').2) := by
  obtain ⟨h, he⟩ := wallFun_smul_add hreg hq hq' h1 h2 c c'
  refine ⟨h, ?_⟩
  have e2 := congrArg Prod.snd he
  refine Prod.ext (bandVector_fst_eq (b' := b) h hq rfl rfl) (Prod.ext ?_ rfl)
  funext r
  simp only [bandVector, setCoord, wallImage] at e2 ⊢
  rcases eq_or_ne r (radialCoord k i) with rfl | hr
  · simp
  · simp [hr, e2]

end Band

variable {n k : ℕ} {X : SingularityShape n k}

/-- The links of the structured shape of a framed one are regular. -/
theorem isRegularLink_toStructured (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) : IsRegularLink X.toStructured i j :=
  isRegularLink_of_isLinkFibre (i.isLt.trans_le hk)
    (SingularityShape.isLinkFibre_toStructured hX i) j

/-- The stratum of a link lies in the coordinates of its codimension. -/
theorem eq_zero_of_mem_link (hX : ∀ i x, X.IsLink i x) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {eS : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hS : eS ∈ X.toStructured.link i j) {r : ℕ} (hr : r ∉ stratumCoords i j) :
    eS.1.1.1 r = 0 ∧ eS.1.1.2 r = 0 := by
  obtain ⟨z, hz, he, -, -⟩ := hS
  rw [← he]
  exact (hX i _).1.2.1 j 0 z hz r hr

end CobordismSingularities.Extend
