import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Proofs.Excision.FactorSlice
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.CobordismSingularities.Proofs.Excision.StrataExt

/-!
# The strata of collar parts over a stratum of the link

A stratum of the link is the cylinder on the orthant of a compact symmetric manifold of positions.
In a collar part at `x` the stratum of that codimension is the product of the collar factor with
these positions: its points split, it contains with one point those with every position in the
link, and so its double is a product with the compact manifold.

## Main definitions

* `CobordismSingularities.Excision.linkPositions P`: the compact manifold of positions.

## Main results

* `CobordismSingularities.Excision.isFibrewiseSubmanifold_linkPositions`.
* `CobordismSingularities.Excision.exists_factor_of_mem_strata`: points split.
* `CobordismSingularities.Excision.exists_mem_strata_of_factor`: all positions occur.
* `CobordismSingularities.Excision.doublePart_split`, `doublePart_product`: the double.
-/

open Set Bundle Canon.Bordism
open CobordismSingularities.Collar (LinkPiece slots linkBack collarBack collarMove wallCoord
  collarMove_collarBack_add collarBack_collarMove_add linkBack_collarMove_add linkBack_fold
  collarBack_fold fold_collarMove_add)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {r h e : ℕ} {j : Fin (k + 1)}
  {x : X.Label (Fin.last k).succ}
  (P : LinkPiece (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
    (Bundle.Trivial
      (WithDiscreteTopology (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))))
      (EuclideanSpace ℝ (Fin (n - (j : ℕ))))) r h e (n - (k + 1)))

/-- The positions of the double of a stratum of a link. -/
def linkPositions : Set (Fin r → ℝ) :=
  Prod.fst '' P.toPBord.M

/-- A point without times over the point is given by its position. -/
theorem mem_linkPositions {v : Fin r → ℝ} {t : Fin 0 → ℝ} {s : HigherBord.ExtSimplex 0} :
    (v, t, s) ∈ P.toPBord.M ↔ v ∈ linkPositions P :=
  ⟨fun hv ↦ ⟨_, hv, rfl⟩, fun ⟨y, hy, hyv⟩ ↦ by
    have : y = (v, t, s) := Prod.ext hyv (Prod.ext (funext fun i ↦ i.elim0)
      ((HigherBord.ExtSimplex.eq_vertex_zero _).trans
        (HigherBord.ExtSimplex.eq_vertex_zero _).symm))
    exact this ▸ hy⟩

/-- The positions form a manifold. -/
theorem isFibrewiseSubmanifold_linkPositions :
    IsFibrewiseSubmanifold e {q : (Fin r → ℝ) × PUnit.{1} | q.1 ∈ linkPositions P} := by
  have hS : IsFibrewiseSubmanifold e (HigherBord.bundleSet P.toPBord.M) :=
    HigherBord.isFibrewiseSubmanifold_of_submersion P.toPBord.submersion
  let E : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin 0 → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦ (v, 0)
        map_add' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ i.elim0)
        map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ i.elim0)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Prod.ext rfl (funext fun i ↦ i.elim0) }
  have h := IsFibrewiseSubmanifold.preimage_continuousLinearEquiv
    (IsFibrewiseSubmanifold.preimage hS (f := fun _ : PUnit.{1} ↦ HigherBord.ExtSimplex.vertex 0)
      continuous_const) E
  convert h using 1
  exact Set.ext fun q ↦ (mem_linkPositions P).symm

/-- Positions with the same absolute radial coordinates occur together. -/
theorem linkPositions_of_abs {v : Fin r → ℝ} (hv : v ∈ linkPositions P) (w : Fin r → ℝ)
    (hle : ∀ q : Fin r, h ≤ (q : ℕ) → w q = v q) (habs : ∀ q : Fin r, |w q| = |v q|) :
    w ∈ linkPositions P := by
  obtain ⟨y, hy, rfl⟩ := hv
  exact (mem_linkPositions P).1 (mem_of_abs_eq P.isSymmetric hy w hle habs)

variable {S : Set ((Fin n → ℝ) × HigherBord.ExtSimplex 0)}
  (hP : X.link (Fin.last k) x j = P.graph k ∩ {z | z.1.1.2 ∈ S})

include hP

/-- A point of the stratum of a link has a position in the orthant. -/
theorem exists_position_of_mem_link {zE} (hE : zE ∈ X.link (Fin.last k) x j) :
    ∃ v ∈ linkPositions P, (∀ q : Fin r, (q : ℕ) < h → 0 ≤ v q) ∧
      zE.1.1.1 = extendByZero v := by
  rw [hP] at hE
  obtain ⟨⟨q, u, h₁, -⟩, -⟩ := hE
  exact ⟨q.1.1.1, ⟨_, q.2.1.1, rfl⟩, q.2.2, h₁⟩

/-- Every position in the orthant is one of the stratum of a link with points. -/
theorem exists_mem_link (hne : (X.link (Fin.last k) x j).Nonempty) {v : Fin r → ℝ}
    (hv : v ∈ linkPositions P) (hpos : ∀ q : Fin r, (q : ℕ) < h → 0 ≤ v q) :
    ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1.1 = extendByZero v := by
  obtain ⟨z₀, hz₀⟩ := hne
  rw [hP] at hz₀
  obtain ⟨y, hy, rfl⟩ := hv
  let q : Collar.orthantBundle P.toPBord.M h := ⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, hpos⟩
  refine ⟨(((HigherBord.extendZero r y.1, z₀.1.1.2), (HigherBord.extendZero r 0,
    slots k (0 : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))))), P.total q 0), ?_, rfl⟩
  rw [hP]
  exact ⟨⟨q, 0, rfl, rfl, rfl, rfl⟩, hz₀.2⟩

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {W : Set (Point n a.len × (Fin n → Ambient n))}
  (hW : ∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2)
  (hiff : ∀ z, codim z.2 ≤ k → (z ∈ strata σ β ↔ z ∈ productSet x W))

include hW hiff

/-- **Points split.** A point of the strata of the codimension of a stratum of the link is over a
point of the factor at a position in the link, with the vectors that these give. -/
theorem exists_factor_of_mem_strata {z : Point n a.len × ConfigValue X} (hz : z ∈ strata σ β)
    (hc : codim z.2 = j) :
    ∃ w ∈ W, ∃ zE ∈ X.link (Fin.last k) x j, ∃ v ∈ linkPositions P,
      (∀ q : Fin r, (q : ℕ) < h → 0 ≤ v q) ∧ zE.1.1.1 = extendByZero v ∧
      linkBack k z.1.1.1 = extendByZero v ∧ w.1.1.1 = collarMove k (collarBack k z.1.1.1) ∧
      w.1.1.2 = z.1.1.2 ∧ w.1.2 = z.1.2 ∧
      z.2.1.ofTopology = ⟨j.castSucc, zE.2.proj.ofTopology⟩ ∧
      ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
          IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ (z.2.2 d)
        else z.2.2 d = 0 := by
  obtain ⟨w, hw, j', zE, hE, h₁, h₂, h₃⟩ :=
    (hiff z (hc ▸ Nat.lt_succ_iff.1 j.isLt)).1 hz
  obtain rfl : j' = j := Fin.ext (by simpa [codim, h₂] using hc)
  obtain ⟨v, hv, hpos, hvE⟩ := exists_position_of_mem_link P hP hE
  have hz1 : z.1.1.1 = linkEmb (k + 1) k zE.1.1.1 + w.1.1.1 := by rw [h₁]
  have hlink : linkEmb (k + 1) k (linkBack k w.1.1.1) = 0 := funext fun p ↦ by
    by_cases hp : p ∈ range (linkCoord (k + 1) k)
    · obtain ⟨q, rfl⟩ := hp
      rw [linkEmb_apply_linkCoord k.le_succ]
      refine (hW w hw).1 _ fun hm ↦ ?_
      rw [← Collar.range_wallCoord, Collar.wallCoord_eq_collarCoord] at hm
      exact disjoint_left.1 (disjoint_collarCoord_linkCoord k) hm ⟨q, rfl⟩
    · exact linkEmb_eq_zero (fun q hq ↦ hp ⟨q, hq⟩) _
  have hw' : collarMove k (collarBack k w.1.1.1) = w.1.1.1 := by
    have := collarMove_collarBack_add (k := k) w.1.1.1
    rwa [hlink, add_zero] at this
  have hsupp : ∀ p ∉ stratumCoords (k + 1) k, collarBack k w.1.1.1 p = 0 := fun p hp ↦
    Collar.collarBack_eq_zero _ hp
  have hsum : z.1.1.1 = collarMove k (collarBack k w.1.1.1) + linkEmb (k + 1) k zE.1.1.1 := by
    rw [hw', hz1, add_comm]
  refine ⟨w, hw, zE, hE, v, hv, hpos, hvE, ?_, ?_, (by rw [h₁]), (by rw [h₁]), h₂, h₃⟩
  · rw [hsum, linkBack_collarMove_add, hvE]
  · rw [hsum, collarBack_collarMove_add hsupp, hw']

omit hW in
/-- **All positions occur.** The strata have over each point of the factor and each point of the
link a point with the vectors that these give. -/
theorem exists_mem_strata_of_factor (hk : k < n) {w : Point n a.len × (Fin n → Ambient n)}
    (hw : w ∈ W) {zE} (hE : zE ∈ X.link (Fin.last k) x j) :
    ∃ val : ConfigValue X, codim val = j ∧
      val.1.ofTopology = ⟨j.castSucc, zE.2.proj.ofTopology⟩ ∧
      (((((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2) : Point n a.len), val) :
        Point n a.len × ConfigValue X) ∈ strata σ β ∧
      ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
          IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ (val.2 d)
        else val.2 d = 0 := by
  have hP' : X.link (Fin.last k) x j = P.graph k ∩ {z | z.1.1 ∈ Prod.snd ⁻¹' S} := hP
  choose v hv _ using fun d : Fin (n - (j : ℕ)) ↦
    existsUnique_isLinkVector P hP' hk ⟨zE, hE, rfl⟩ w.2 d
  let val : ConfigValue X := (WithTopology.toTopology ⊥ ⟨j.castSucc, zE.2.proj.ofTopology⟩,
    fun d ↦ if hd : (d : ℕ) < n - (j : ℕ) then v ⟨d, hd⟩ else 0)
  have hval : ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
      IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ (val.2 d) else val.2 d = 0 := fun d ↦ by
    by_cases hd : (d : ℕ) < n - (j : ℕ)
    · simp only [val, dif_pos hd]
      exact hv ⟨d, hd⟩
    · simp [val, dif_neg hd]
  exact ⟨val, rfl, rfl, (hiff (((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2), val)
    (show (j : ℕ) ≤ k from Nat.lt_succ_iff.1 j.isLt)).2 ⟨w, hw, j, zE, hE, rfl, rfl, hval⟩, hval⟩

variable (hσ : IsConfigPart σ β) (hje : h = k - (j : ℕ))

include hσ hje

/-- **The double splits**: its link coordinates are positions. -/
theorem doublePart_split {p : Point n a.len} (hp : p ∈ doublePart σ β j) :
    ∃ v ∈ linkPositions P, p.1.1 ∘ linkCoord (k + 1) k = extendByZero v := by
  have hc := hσ.codim_place hp
  have hmem : (((((fold (k + 1 - j) p.1.1, p.1.2), p.2) : Point n a.len),
      doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩) :
        Point n a.len × ConfigValue X) ∈ strata σ β := by
    refine ⟨placePoint j p, hp, ?_⟩
    show _ = (((foldedCoord (placeCoord n j p.1.1)
      (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩), p.1.2), p.2), _)
    rw [foldedCoord, coordPart_placeCoord, hc]
    rfl
  obtain ⟨w, -, zE, -, v, hv, -, -, hvp, -⟩ :=
    exists_factor_of_mem_strata P hP hW hiff hmem hc
  simp only [linkBack_fold] at hvp
  have hcoord : ∀ q, fold (k - j) (linkBack k p.1.1) q = extendByZero v q := congrFun hvp
  refine ⟨fun i ↦ linkBack k p.1.1 i, linkPositions_of_abs P hv _ (fun i hi ↦ ?_) (fun i ↦ ?_),
    funext fun q ↦ ?_⟩
  · have := hcoord i
    simpa [fold, show ¬ (i : ℕ) < k - j by omega, extendByZero] using this
  · have := hcoord i
    simp only [extendByZero, dif_pos i.2, fold] at this
    rw [← this]
    split_ifs <;> simp
  · show linkBack k p.1.1 q = _
    by_cases hq : q < r
    · simp [extendByZero, hq]
    · have := hcoord q
      simp only [extendByZero, dif_neg hq, fold] at this ⊢
      split_ifs at this
      · exact abs_eq_zero.1 this
      · exact this

/-- **The double is a product**: with one point it contains those at all positions. -/
theorem doublePart_product (hk : k < n) {a₀ : ℕ → ℝ} {p : Point n a.len}
    (hp : p ∈ factorSet (wallCoord k) (linkCoord (k + 1) k) a₀ (doublePart σ β j))
    {v : Fin r → ℝ} (hv : v ∈ linkPositions P) :
    overPoint (wallCoord k) (linkCoord (k + 1) k) (extendByZero v) p ∈ doublePart σ β j := by
  have hj : (j : ℕ) ≤ n := by omega
  set q₀ := overPoint (wallCoord k) (linkCoord (k + 1) k) a₀ p
  have hp₀ : q₀ ∈ doublePart σ β j := hp
  have hc := hσ.codim_place hp₀
  have hmem : (((((fold (k + 1 - j) q₀.1.1, q₀.1.2), q₀.2) : Point n a.len),
      doubleValue σ j ⟨q₀, σ.family.mem_total_of_mem_part hp₀⟩) :
        Point n a.len × ConfigValue X) ∈ strata σ β := by
    refine ⟨placePoint j q₀, hp₀, ?_⟩
    show _ = (((foldedCoord (placeCoord n j q₀.1.1)
      (doubleValue σ j ⟨q₀, σ.family.mem_total_of_mem_part hp₀⟩), q₀.1.2), q₀.2), _)
    rw [foldedCoord, coordPart_placeCoord, hc]
    rfl
  obtain ⟨w, hw, zE₀, hE₀, -, -, -, -, -, hw₁, hwt, hws, -, -⟩ :=
    exists_factor_of_mem_strata P hP hW hiff hmem hc
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  set c := collarBack k q₀.1.1
  have hc' : ∀ q ∉ stratumCoords (k + 1) k, c q = 0 := fun q hq ↦ Collar.collarBack_eq_zero _ hq
  have hcp : collarMove k c = Collar.push (wallCoord k) p.1.1 := by
    have hcomp : q₀.1.1 ∘ wallCoord k = p.1.1 := funext fun q ↦ by
      show (Collar.push (wallCoord k) p.1.1 + Collar.push (linkCoord (k + 1) k) a₀)
        (wallCoord k q) = _
      rw [Pi.add_apply, Collar.push_apply (Collar.wallCoord_injective k),
        Collar.push_apply_of_notMem (Collar.wallCoord_eq_collarCoord k ▸
          disjoint_left.1 (disjoint_collarCoord_linkCoord k) ⟨q, rfl⟩), add_zero]
    show Collar.moveCoord _ _ (Collar.moveCoord _ _ q₀.1.1) = _
    rw [Collar.moveCoord, Collar.moveCoord,
      show Collar.push (Collar.bulkCoord k) (q₀.1.1 ∘ wallCoord k) ∘ Collar.bulkCoord k =
        q₀.1.1 ∘ wallCoord k from funext fun q ↦
          Collar.push_apply (Collar.bulkCoord_injective k) _ q, hcomp]
  -- the position folded into the orthant
  let v' : Fin r → ℝ := fun i ↦ if (i : ℕ) < h then |v i| else v i
  have hv' : v' ∈ linkPositions P := linkPositions_of_abs P hv v'
    (fun i hi ↦ if_neg (not_lt.2 hi)) fun i ↦ by simp only [v']; split_ifs <;> simp
  have hfv : fold (k - j) (extendByZero v) = extendByZero v' := funext fun q ↦ by
    by_cases hq : q < r <;> simp [fold, extendByZero, v', hq, hje]
  obtain ⟨zE, hE, hEv⟩ := exists_mem_link P hP ⟨zE₀, hE₀⟩ hv'
    fun i hi ↦ by simp [v', hi]
  obtain ⟨val, hval, -, hin, -⟩ := exists_mem_strata_of_factor P hP hiff hk hw hE
  have htarget : foldedCoord (X := X) (placeCoord n j
      (overPoint (wallCoord k) (linkCoord (k + 1) k) (extendByZero v) p).1.1) val =
        linkEmb (k + 1) k zE.1.1.1 + w.1.1.1 := by
    rw [foldedCoord, coordPart_placeCoord, hval]
    show fold (k + 1 - j) (Collar.push (wallCoord k) p.1.1 +
      linkEmb (k + 1) k (extendByZero v)) = _
    rw [← hcp, fold_collarMove_add hjk hc', hfv, ← hEv, hw₁, collarBack_fold hjk, add_comm]
  obtain ⟨hpart, -⟩ := hσ.exists_mem_of_strata
    (y := placeCoord n j (overPoint (wallCoord k) (linkCoord (k + 1) k) (extendByZero v) p).1.1)
    (t := p.1.2) (s := p.2) (v := val) (hval.symm ▸ isStandIn_placeCoord hj _) (by
      rw [htarget, show p.1.2 = w.1.1.2 from hwt.symm, show p.2 = w.1.2 from hws.symm]
      exact hin)
  exact hpart

end CobordismSingularities.Excision
