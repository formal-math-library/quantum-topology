import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Proofs.Excision.StandInFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkVectors
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# The strata given by an identification

An identification over a family of classes gives strata: the moved wall with its representatives
and the products of the moved stratum next to it with the links.  Their doubles are the moved
double of the wall and the sums of the moved double next to it with the offsets over it, so they
are families of bordisms.  With stand-ins they make one family, to which the vectors of all
representatives are tangent.

## Main definitions

* `CobordismSingularities.Collar.identifiedStrata σ ω β`: the strata.
* `CobordismSingularities.Collar.identifiedDouble σ ω β c`: their doubles.
* `CobordismSingularities.Collar.identifiedPart σ ω β`: their points with stand-ins.
* `CobordismSingularities.Collar.identifiedBordism`: the family of all parts.

## Main results

* `CobordismSingularities.Collar.identifiedDouble_eq_sumOver`: the doubles next to the links.
* `CobordismSingularities.Collar.isBordismFamilyOfDim_identifiedDouble`,
  `isBordismFamily_identifiedPart`: they are families of bordisms.
* `CobordismSingularities.Collar.frame_identifiedPart`: the vectors of the representatives.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (fold placePoint dropPoint liftVector IsStandIn coordPart
  standInPoints disjoint_standInPoints isBordismFamily_iUnion_standInPoints
  liftVector_mem_verticalTangent_standInPoints verticalTangent_apply_eq_zero linkEmb_eq_push)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep Walls IsWalls
  IsLinkData IsOver productSet mkValue mkValue_eq_iff foldedPoint boxComb boxCombₗ boxFrame
  padSMul map_boxComb codim codim_le_of_mem_productSet)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
  (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n)

/-- The strata given by an identification: the moved wall with its representatives and the
products of the moved stratum next to it with the links. -/
def identifiedStrata (β : Fin m) : Set (Point n a.len × ConfigValue X) :=
  {z | ∃ w ∈ identifiedReps σ ω β (k + 1), z.1 = w.1 ∧ z.2 = mkValue (Fin.last k).succ w.2} ∪
    productSet (Fin.last k) (identifiedReps σ ω β k)

/-- The double of the stratum `c` given by an identification. -/
def identifiedDouble (β : Fin m) (c : ℕ) : Set (Point n a.len) :=
  {q | ∃ v, (((fold (k + 1 - c) q.1.1, q.1.2), q.2), v) ∈ identifiedStrata σ ω β ∧ codim v = c}

/-- The points with stand-ins that fold to the strata given by an identification. -/
def identifiedPart (β : Fin m) : Set (Point n a.len) :=
  {p | ∃ v, IsStandIn n (codim v) p.1.1 ∧ foldedPoint p v ∈ identifiedStrata σ ω β}

variable {σ ω} {β : Fin m}

/-- A representative at a moved point comes from a folded point of the classes. -/
theorem exists_lift_of_mem_identifiedReps {c : ℕ}
    {w : Point n a.len × StratumRep X (Fin.last k).succ} (hw : w ∈ identifiedReps σ ω β c) :
    ∃ zS ∈ liftStrata σ β, Excision.codim zS.2.1 = c ∧
      w.1 = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) ∧
      w.2 = ⟨zS.2.2, moveFrame k zS.2.1.2,
        ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2⟩ := by
  obtain ⟨z, ⟨zS, hS, hc, h₁, h₂⟩, rfl⟩ := hw
  refine ⟨zS, hS, hc, h₁, ?_⟩
  dsimp only
  rw [h₁, h₂]

/-- A folded point of the classes, moved, has an identified representative. -/
theorem mem_identifiedReps_of_mem_liftStrata {c : ℕ}
    {zS : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hS : zS ∈ liftStrata σ β) (hc : Excision.codim zS.2.1 = c) :
    ((((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2), ⟨zS.2.2, moveFrame k zS.2.1.2,
        ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2⟩) :
      Point n a.len × StratumRep X (Fin.last k).succ) ∈ identifiedReps σ ω β c :=
  ⟨(((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2), (moveFrame k zS.2.1.2, zS.2.2)),
    ⟨zS, hS, hc, rfl, rfl⟩, rfl⟩

/-- A point given by an identification is of the greatest codimension or lies in a product. -/
theorem mem_identifiedStrata_codim {z : Point n a.len × ConfigValue X}
    (hz : z ∈ identifiedStrata σ ω β) :
    (codim z.2 = k + 1 ∧
        ∃ w ∈ identifiedReps σ ω β (k + 1), z.1 = w.1 ∧ z.2 = mkValue (Fin.last k).succ w.2) ∨
      (codim z.2 ≤ k ∧ z ∈ productSet (Fin.last k) (identifiedReps σ ω β k)) := by
  rcases hz with ⟨w, hw, h₁, h₂⟩ | h
  · exact Or.inl ⟨by rw [h₂]; rfl, w, hw, h₁, h₂⟩
  · exact Or.inr ⟨codim_le_of_mem_productSet h, h⟩

/-- The offsets over a point are the sequences supported at the coordinates of the link. -/
theorem linkEmb_linkBack_of_support {v : ℕ → ℝ}
    (hv : ∀ p ∉ range (linkCoord (k + 1) k), v p = 0) :
    linkEmb (k + 1) k (linkBack k v) = v := by
  funext p
  by_cases hp : p ∈ range (linkCoord (k + 1) k)
  · obtain ⟨q, rfl⟩ := hp
    exact linkEmb_apply_linkCoord k.le_succ _ q
  · rw [linkEmb_eq_zero fun q hq ↦ hp ⟨q, hq⟩, hv p hp]

/-! ### The products -/

variable (hσ : IsClassConfigPart σ β) (hω : IsIdentification σ ω)

include hσ hω

/-- A point of a product with its representative, taken apart. -/
theorem exists_of_mem_product (hn : k ≤ n) {j : Fin (k + 1)} {z : Point n a.len × ConfigValue X}
    (hz : z ∈ productSet (Fin.last k) (identifiedReps σ ω β k)) (hc : codim z.2 = j) :
    ∃ zS ∈ liftStrata σ β, Excision.codim zS.2.1 = k ∧ zS.1 ∈ classDouble σ β k ∧
      fold 1 zS.1.1.1 = zS.1.1.1 ∧
      ∃ e r, (e, r) ∈ X.link (Fin.last k) zS.2.2 j ∧ ∃ pt r',
        IsOver (⟨zS.2.2, moveFrame k zS.2.1.2,
          ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2⟩ :
            StratumRep X (Fin.last k).succ) e r pt r' ∧
        linkEmb (k + 1) k (linkBack k pt) = pt ∧
        fold (k - j) (linkBack k pt) = linkBack k pt ∧
        z.1 = ((collarMove k zS.1.1.1 + pt, zS.1.1.2), zS.1.2) ∧
        z.2 = mkValue (j.castLE (Nat.le_succ _)) r' := by
  obtain ⟨w, hw, j', e, r, hr, pt, r', hover, h₁, h₂⟩ := hz
  obtain ⟨zS, hS, hcS, hp, hrep⟩ := exists_lift_of_mem_identifiedReps hw
  obtain rfl : j' = j := Fin.ext (by rw [h₂] at hc; exact hc)
  rw [hrep] at hover hr
  obtain ⟨hwd, hpos⟩ := hσ.mem_classDouble_of_mem_liftStrata hn hS hcS
  have hrep' := mem_identifiedReps_of_mem_liftStrata (ω := ω) hS hcS
  have hpt := linkEmb_linkBack_of_support fun p hp ↦
    ((hω.walls β k _ hrep').support _ _ hover.offset p hp).1
  have hfold : fold (k + 1 - (j' : ℕ)) pt = pt := funext fun q ↦ by
    show (if q < k + 1 - (j' : ℕ) then |pt q| else pt q) = pt q
    split_ifs with hq
    · exact abs_of_nonneg (hω.nonneg β k _ hrep' _ _ hover.offset q hq)
    · rfl
  refine ⟨zS, hS, hcS, hwd, funext fun q ↦ ?_, e, r, hr, pt, r', hover, hpt, ?_, ?_, h₂⟩
  · show (if q < 1 then |zS.1.1.1 q| else zS.1.1.1 q) = _
    split_ifs with hq
    · exact abs_of_nonneg (hpos q (by omega))
    · rfl
  · rw [← linkBack_fold, hfold]
  · rw [h₁, hp]
    exact Prod.ext (Prod.ext (add_comm pt _) rfl) rfl

/-- **The double of a stratum next to the links is the sum of the moved double and the
offsets.** -/
theorem identifiedDouble_eq_sumOver (hn : k ≤ n) (j : Fin (k + 1)) {r : ℕ}
    (hr : ∀ z ∈ identifiedReps σ ω β k, ∀ w ∈ z.2.walls j, ∀ p, r ≤ p →
      w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) :
    identifiedDouble σ ω β j = sumOver (wallCoord k) (bulkCoord k) (linkCoord (k + 1) k)
      (offsetPairs σ ω β j r) := by
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  ext q
  constructor
  · rintro ⟨v, hv, hc⟩
    rcases mem_identifiedStrata_codim hv with ⟨hc', -⟩ | ⟨-, hprod⟩
    · change codim v = k + 1 at hc'
      omega
    obtain ⟨zS, hS, hcS, hwd, hfix, e, r₀, -, pt, r', hover, hpt, hptf, h₁, -⟩ :=
      exists_of_mem_product hσ hω hn hprod hc
    simp only [Prod.ext_iff] at h₁
    obtain ⟨⟨hpos, ht⟩, hs⟩ := h₁
    change fold (k + 1 - (j : ℕ)) q.1.1 = collarMove k zS.1.1.1 + pt at hpos
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, zS.1.1.1 p = 0 :=
      fun p hp ↦ hσ.classDouble_support hwd hp
    rw [← hpt] at hpos
    have hback : fold 1 (collarBack k q.1.1) = zS.1.1.1 := by
      rw [← collarBack_fold hjk, hpos, collarBack_collarMove_add hsupp]
    have hlink : fold (k - (j : ℕ)) (linkBack k q.1.1) = linkBack k pt := by
      rw [← linkBack_fold, hpos, linkBack_collarMove_add]
    have hrep := mem_identifiedReps_of_mem_liftStrata (ω := ω) hS hcS
    have hzero : ∀ p, r ≤ p → linkBack k q.1.1 p = 0 := fun p hp ↦ by
      have h0 : fold (k - (j : ℕ)) (linkBack k q.1.1) p = 0 := by
        rw [hlink]
        exact (hr _ hrep _ hover.offset p hp).1
      simp only [fold] at h0
      split_ifs at h0
      · exact abs_eq_zero.1 h0
      · exact h0
    have hext : extendZero r (fun p : Fin r ↦ linkBack k q.1.1 p) = linkBack k q.1.1 :=
      funext fun p ↦ by
        by_cases hp : p < r
        · simp [extendZero, hp]
        · simp [extendZero, hp, hzero p (not_lt.1 hp)]
    refine ⟨(((collarBack k q.1.1, q.1.2), q.2), fun p ↦ linkBack k q.1.1 p),
      ⟨?_, _, hrep, ?_, e, ?_⟩, ?_, rfl, rfl⟩
    · refine hσ.mem_classDouble_of_fold hn hwd ht hs ?_
      rw [show k + 1 - k = 1 by omega, hback, hfix]
    · exact Prod.ext (Prod.ext (by rw [← hback]) ht.symm) hs.symm
    · dsimp only
      rw [hext, hlink, hpt]
      exact hover.offset
    · dsimp only
      rw [hext, ← linkEmb_eq_push]
      exact (collarMove_collarBack_add q.1.1).symm
  · rintro ⟨x, ⟨hxd, z, hz, hzp, e, he⟩, hq, ht, hs⟩
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, x.1.1.1 p = 0 :=
      fun p hp ↦ hσ.classDouble_support hxd hp
    have hwalls := hω.walls β k z hz
    obtain ⟨r₀, hr₀, -⟩ := (hwalls.domain j e 0).1 ⟨_, he⟩
    have hex : ∀ d, ∃ V, ((e, r₀.vec d),
        (linkEmb (k + 1) k (fold (k - j) (extendZero r x.2)), V)) ∈ z.2.walls j := fun d ↦ by
      obtain ⟨⟨pt', V⟩, hV⟩ := (hwalls.domain j e (r₀.vec d)).2
        ⟨r₀, hr₀, Submodule.subset_span (mem_range_self d)⟩
      exact ⟨V, hwalls.point_eq j e _ _ _ _ _ _ hV he ▸ hV⟩
    choose V hV using hex
    let r' : StratumRep X (j.castLE (Nat.le_succ _)) :=
      ⟨r₀.frame, fun d ↦ (V d, 0) + boxComb ((Fin.last k).succ : ℕ) z.2.vec (r₀.vec d).2,
        Structured.Excision.compWalls z.2.walls e r₀⟩
    refine ⟨mkValue _ r', Or.inr ?_, rfl⟩
    refine ⟨z, hz, j, e, r₀, hr₀, _, r', ⟨he, rfl, fun d ↦ ⟨V d, hV d, rfl⟩, rfl⟩, ?_, rfl⟩
    rw [hzp, hq]
    refine Prod.ext (Prod.ext ?_ ht) hs
    show fold (k + 1 - (j : ℕ)) _ = _
    rw [← linkEmb_eq_push, add_comm (linkEmb (k + 1) k _)]
    exact fold_collarMove_add hjk hsupp _

/-- **The vectors at a point of a product** are independent, tangent to its double, and as many
as its dimension. -/
theorem frame_of_mem_product (hX : IsLinkData X) (hn : k < n) {j : Fin (k + 1)}
    {z : Point n a.len × ConfigValue X}
    (hz : z ∈ productSet (Fin.last k) (identifiedReps σ ω β k))
    {r : StratumRep X (j.castLE (Nat.le_succ _))}
    (hv : z.2 = mkValue (j.castLE (Nat.le_succ _)) r) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, r.vec d ∈ verticalTangent (identifiedDouble σ ω β j) z.1 ∧
        (n - (j : ℕ) ≤ d → r.vec d = 0) := by
  let _ : MulAction (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)
      (X.Frame (j.castLE (Nat.le_succ _))) := X.action (j.castLE (Nat.le_succ _))
  obtain ⟨zS, hS, hcS, hwd, hfix, e, r₀, hr₀, pt, r', hover₀, hpt, hptf, hz₁, hz₂⟩ :=
    exists_of_mem_product (j := j) hσ hω hn.le hz (by rw [hv]; rfl)
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (hv.symm.trans hz₂)
  have hrep := mem_identifiedReps_of_mem_liftStrata (ω := ω) hS hcS
  have hwalls := hω.walls β k _ hrep
  obtain ⟨r₁, hr₁, hover⟩ : ∃ r₁, (e, r₁) ∈ X.link (Fin.last k) zS.2.2 j ∧
      IsOver (⟨zS.2.2, moveFrame k zS.2.1.2,
        ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2⟩ :
          StratumRep X (Fin.last k).succ) e r₁ pt r :=
    ⟨_, X.smul_mem_link (Fin.last k) zS.2.2 j g e r₀ hr₀, hg ▸ hover₀.smul hwalls g⟩
  obtain ⟨s, hrsupp, hfam, htan⟩ := hω.family β j
  set v := zS.2.1
  obtain ⟨hli, hframe⟩ := hσ.frame_mem_liftStrata hn.le hS hcS
  have hsupp : ∀ p ∉ stratumCoords (k + 1) k, zS.1.1.1 p = 0 :=
    fun p hp ↦ hσ.classDouble_support hwd hp
  have hbox : ∀ b, boxComb ((Fin.last k).succ : ℕ) (moveFrame k v.2) b =
      moveVector n k (boxComb (k + 1) v.2 b) :=
    fun b ↦ map_boxComb (moveVector n k) v.2 b
  have hextV : ∀ {U : Ambient n} {pt' V : ℕ → ℝ},
      ((e, U), (pt', V)) ∈ ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2 j →
        extendZero s (fun q : Fin s ↦ linkBack k V q) = linkBack k V ∧
        extendZero s (fun q : Fin s ↦ linkBack k pt' q) = linkBack k pt' ∧
        linkEmb (k + 1) k (linkBack k V) = V := fun h ↦
    ⟨funext fun p ↦ by
      by_cases hp : p < s
      · simp [extendZero, hp]
      · rw [extendZero, dif_neg hp]
        exact ((hrsupp _ hrep _ h p (not_lt.1 hp)).2).symm,
    funext fun p ↦ by
      by_cases hp : p < s
      · simp [extendZero, hp]
      · rw [extendZero, dif_neg hp]
        exact ((hrsupp _ hrep _ h p (not_lt.1 hp)).1).symm,
    linkEmb_linkBack_of_support fun p hp ↦ (hwalls.support _ _ h p hp).2⟩
  obtain ⟨-, hextpt, -⟩ := hextV hover.offset
  set x : Point n a.len × (Fin s → ℝ) := (zS.1, fun q ↦ linkBack k pt q)
  have hx : x ∈ offsetPairs σ ω β j s := by
    refine ⟨hwd, _, hrep, by rw [hfix], e, ?_⟩
    dsimp only
    rw [hextpt, hptf, hpt]
    exact hover.offset
  refine ⟨?_, fun d ↦ ⟨?_, fun hd ↦ ?_⟩⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    obtain ⟨V, hV, hsum⟩ := hwalls.exists_sum
      (E := fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _)))
      hover.offset Finset.univ c
      (U := fun d : Fin (n - (j : ℕ)) ↦ r₁.vec (d.castLE (Nat.sub_le _ _)))
      (fun d _ ↦ hover.vec _)
    set U := ∑ d, c d • r₁.vec (d.castLE (Nat.sub_le _ _))
    set A := boxComb (k + 1) v.2 U.2
    have hA : A ∈ verticalTangent (classDouble σ β k) zS.1 := by
      refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
      unfold boxFrame
      split_ifs
      · exact (hframe _).1
      · exact (hframe _).1
      · exact Submodule.zero_mem _
    have hAsupp : ∀ p ∉ stratumCoords (k + 1) k, A.1 p = 0 := fun p hp ↦
      verticalTangent_apply_eq_zero (fun w hw ↦ hσ.classDouble_support hw hp) hwd hA
    have hsum' : (0 : Ambient n) = (V, 0) + moveVector n k A :=
      (hc.symm.trans hsum).trans (congrArg _ (hbox _))
    obtain ⟨h0, h0'⟩ := Prod.ext_iff.1 hsum'.symm
    have h0₁ : collarMove k A.1 + linkEmb (k + 1) k (linkBack k V) = 0 := by
      rw [(hextV hV).2.2, add_comm]
      exact h0
    have hA0 : A = 0 := by
      refine Prod.ext ?_ ((zero_add A.2).symm.trans h0')
      rw [← collarBack_collarMove_add hAsupp (linkBack k V), h0₁]
      exact push_zero (bulkCoord_injective k)
    have hV0 : V = 0 := by
      rw [← (hextV hV).2.2, ← linkBack_collarMove_add A.1 (linkBack k V), h0₁]
      exact push_zero (linkCoord_injective k.le_succ)
    have hU2 : U.2 = 0 := by
      refine eq_zero_of_boxComb_eq_zero hn hli ?_ hA0
      intro d hd
      show (LinearMap.snd ℝ _ _ U) d = 0
      simp only [U, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.snd_apply]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [hX.vec_snd_eq_zero hr₁ _ hd, smul_zero]
    have hU : U = 0 := congrArg Prod.snd (hwalls.injective j _ hV _ hover.offset
      (by rw [hV0]) hU2)
    exact Fintype.linearIndependent_iff.1 (hX.linearIndependent_vec hr₁) c hU
  · obtain ⟨V, hV, hd⟩ : ∃ V, ((e, r₁.vec d), (pt, V)) ∈
        ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2 j ∧
        r.vec d = (V, 0) + moveVector n k (boxComb (k + 1) v.2 (r₁.vec d).2) :=
      (hover.vec d).imp fun V h ↦ ⟨h.1, h.2.trans (congrArg _ (hbox _))⟩
    obtain ⟨hVe, -, hVs⟩ := hextV hV
    have hy := htan x hx v zS.2.2 hS hcS e (r₁.vec d) V (by
      dsimp only [x]
      rw [hextpt, hpt]
      exact hV)
    have hmem := mem_verticalTangent_sumOver (ι := wallCoord k) (κ := bulkCoord k)
      (L := linkCoord (k + 1) k) hfam (wallCoord_injective k) (bulkCoord_injective k)
      (linkCoord_injective k.le_succ) (disjoint_range_wallCoord k)
      (fun w hw q hq ↦ hσ.classDouble_support hw (range_bulkCoord k ▸ hq)) hx hy
      (v := 0) (Submodule.zero_mem _)
    rw [identifiedDouble_eq_sumOver hσ hω hn.le j hrsupp, hz₁, hd]
    rw [add_zero, ← linkEmb_eq_push, ← linkEmb_eq_push, hVe, hVs] at hmem
    dsimp only [x] at hmem
    rw [hextpt, hpt] at hmem
    rw [add_comm ((V, 0) : Ambient n)]
    convert hmem using 1
    · rfl
    · exact Prod.ext rfl (add_zero _)
  · obtain ⟨V, hV, hd'⟩ : ∃ V, ((e, r₁.vec d), (pt, V)) ∈
        ω ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2 j ∧
        r.vec d = (V, 0) + moveVector n k (boxComb (k + 1) v.2 (r₁.vec d).2) :=
      (hover.vec d).imp fun V h ↦ ⟨h.1, h.2.trans (congrArg _ (hbox _))⟩
    have hU : r₁.vec d = 0 := hX.vec_eq_zero _ _ _ _ _ hr₁ d hd
    rw [hU] at hV hd'
    have hV0 : V = 0 := (Prod.ext_iff.1 (hwalls.unique j _ hV _ hover.offset rfl)).2
    rw [hd', hV0]
    show (0 : Ambient n) + moveVector n k (boxCombₗ (k + 1) v.2 0) = 0
    rw [map_zero, map_zero, zero_add]

omit hω

/-! ### The wall -/

/-- The double of the greatest codimension is the moved double of the wall. -/
theorem identifiedDouble_top_eq_image (hn : k < n) :
    identifiedDouble σ ω β (k + 1) =
      (fun p : Point n a.len ↦ ((push (wallCoord k) (p.1.1 ∘ bulkCoord k), p.1.2), p.2)) ''
        classDouble σ β (k + 1) := by
  have hf : ∀ u : ℕ → ℝ, fold (k + 1 - (k + 1)) u = u := fun u ↦ by
    rw [Nat.sub_self]
    exact funext fun p ↦ if_neg p.not_lt_zero
  ext q
  constructor
  · rintro ⟨v, hv, hc⟩
    rcases mem_identifiedStrata_codim hv with ⟨-, w, hw, h₁, -⟩ | ⟨hc', -⟩
    · obtain ⟨zS, hS, hcS, hp, -⟩ := exists_lift_of_mem_identifiedReps hw
      refine ⟨zS.1, (hσ.mem_classDouble_of_mem_liftStrata hn hS hcS).1, ?_⟩
      rw [hp, hf] at h₁
      exact h₁.symm
    · change codim v ≤ k at hc'
      omega
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, u, hS, hc⟩ := hσ.exists_mem_liftStrata hw
    rw [hf] at hS
    refine ⟨mkValue (Fin.last k).succ _, Or.inl ⟨_,
      mem_identifiedReps_of_mem_liftStrata (ω := ω) hS hc, ?_, rfl⟩, rfl⟩
    rw [hf]
    rfl

/-- **The vectors at a point of the wall** are independent, tangent to its double, and as many as
its dimension. -/
theorem frame_of_mem_wall (hn : k < n) {z : Point n a.len × ConfigValue X}
    {w : Point n a.len × StratumRep X (Fin.last k).succ}
    (hw : w ∈ identifiedReps σ ω β (k + 1)) (hz : z.1 = w.1)
    (hz' : z.2 = mkValue (Fin.last k).succ w.2) {r : StratumRep X (Fin.last k).succ}
    (hv : z.2 = mkValue (Fin.last k).succ r) :
    LinearIndependent ℝ (fun d : Fin (n - (k + 1)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, r.vec d ∈ verticalTangent (identifiedDouble σ ω β (k + 1)) z.1 ∧
        (n - (k + 1) ≤ d → r.vec d = 0) := by
  obtain ⟨zS, hS, hcS, hp, hrep⟩ := exists_lift_of_mem_identifiedReps hw
  obtain ⟨g, rfl⟩ := mkValue_eq_iff.1 (hv.symm.trans hz')
  have hS' : (zS.1, (pointRotate g zS.2.1, g • zS.2.2)) ∈ liftStrata σ β := by
    obtain ⟨p, hp, hval, he⟩ := hS
    exact ⟨p, hp, hval.trans (classMk_pointRotate g zS.2.1 zS.2.2).symm, he⟩
  obtain ⟨hli, hd⟩ := hσ.frame_mem_liftStrata hn hS' ((codim_pointRotate g _).trans hcS)
  have hwd := (hσ.mem_classDouble_of_mem_liftStrata hn hS hcS).1
  have hvec : ∀ d, (g • w.2).vec d = moveVector n k ((pointRotate g zS.2.1).2 d) := fun d ↦ by
    rw [hrep]
    exact (congrFun (moveFrame_pointRotate g zS.2.1) d).symm
  have hsupp : ∀ p ∉ range (bulkCoord k), ∀ y ∈ classDouble σ β (k + 1), y.1.1 p = 0 := by
    intro p hp y hy
    refine hσ.classDouble_support hy fun h' ↦ hp ?_
    rw [range_bulkCoord]
    rcases h' with h' | ⟨h', hd⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h', (pow_dvd_pow 2 k.le_succ).trans hd⟩
  have hinj : ∀ x ∈ Submodule.span ℝ
      (range fun d : Fin (n - (k + 1)) ↦ (pointRotate g zS.2.1).2 (d.castLE (Nat.sub_le _ _))),
      moveVector n k x = 0 → x = 0 := fun x hx h0 ↦ by
    have hx' : x ∈ verticalTangent (classDouble σ β (k + 1)) zS.1 :=
      Submodule.span_le.2 (range_subset_iff.2 fun d ↦ (hd _).1) hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    refine Prod.ext ?_ h2
    rw [← collarBack_collarMove (v := x.1) fun p hp ↦ verticalTangent_apply_eq_zero
      (fun y hy ↦ hsupp p (range_bulkCoord k ▸ hp) y hy) hwd hx',
      show collarMove k x.1 = 0 from h1]
    exact push_zero (bulkCoord_injective k)
  refine ⟨?_, fun d ↦ ⟨?_, fun hdk ↦ ?_⟩⟩
  · simp only [hvec]
    exact hli.map (Submodule.disjoint_def.2 fun x hx h0 ↦ hinj x hx h0)
  · rw [hvec, identifiedDouble_top_eq_image hσ hn, hz, hp]
    exact mem_verticalTangent_image_push (κ := bulkCoord k) (wallCoord_injective k)
      (linkCoord_injective k.le_succ) (hd d).1
  · rw [hvec, (hd d).2 hdk, map_zero]

include hω

/-! ### The family -/

/-- **The doubles are families of bordisms.** -/
theorem isBordismFamilyOfDim_identifiedDouble (hn : k < n) {c : ℕ} (hc : c ≤ k + 1) :
    IsBordismFamilyOfDim (n - c) σ.family.intervals (identifiedDouble σ ω β c) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [identifiedDouble_top_eq_image hσ hn]
    refine isBordismFamilyOfDim_image_push (wallCoord_injective k)
      (linkCoord_injective k.le_succ) (hσ.isBordismFamilyOfDim_classDouble hn)
      (bulkCoord_injective k) (disjoint_range_wallCoord k) fun y hy p hp ↦
        hσ.classDouble_support hy fun h' ↦ hp ?_
    rw [range_bulkCoord]
    rcases h' with h' | ⟨h', hd⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h', (pow_dvd_pow 2 k.le_succ).trans hd⟩
  · obtain ⟨r, hr, hfam, -⟩ := hω.family β ⟨c, hc⟩
    have h := identifiedDouble_eq_sumOver hσ hω hn.le ⟨c, hc⟩ hr
    rw [h, show n - c = n - k + (k - c) by omega]
    exact isBordismFamilyOfDim_sumOver hfam (wallCoord_injective k) (bulkCoord_injective k)
      (linkCoord_injective k.le_succ) (disjoint_range_wallCoord k)
      (fun w hw q hq ↦ hσ.classDouble_support hw (range_bulkCoord k ▸ hq))
      (hσ.isBordismFamilyOfDim_classDouble hn.le)

omit hσ hω in
/-- The points with stand-ins are those of the doubles. -/
theorem identifiedPart_eq_iUnion (β : Fin m) :
    identifiedPart σ ω β =
      ⋃ c : Fin (k + 2), standInPoints n c (identifiedDouble σ ω β c) := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨v, hs, hv⟩
    exact ⟨v.1, hs, v, hv, rfl⟩
  · rintro ⟨c, hs, v, hv, hc⟩
    refine ⟨v, hc.symm ▸ hs, ?_⟩
    rw [← hc] at hv
    exact hv

/-- **The points with stand-ins form a family of bordisms.** -/
theorem isBordismFamily_identifiedPart (hn : k < n) :
    IsBordismFamily σ.family.intervals (identifiedPart σ ω β) := by
  rw [identifiedPart_eq_iUnion]
  exact isBordismFamily_iUnion_standInPoints Fin.val_injective (fun c ↦ by omega)
    fun c ↦ isBordismFamilyOfDim_identifiedDouble hσ hω hn (Nat.lt_succ_iff.1 c.isLt)

/-- The tangent vectors of a double lift to the family. -/
theorem liftVector_mem_verticalTangent_identifiedPart (hn : k < n) {c : ℕ} (hc : c ≤ k + 1)
    {p : Point n a.len} (hp : p ∈ standInPoints n c (identifiedDouble σ ω β c))
    {e : Ambient n} (he : e ∈ verticalTangent (identifiedDouble σ ω β c) (dropPoint p)) :
    liftVector e ∈ verticalTangent (identifiedPart σ ω β) p := by
  have hle := liftVector_mem_verticalTangent_standInPoints (show c ≤ n by omega)
    (isBordismFamilyOfDim_identifiedDouble hσ hω hn hc) hp he
  refine Submodule.span_mono (tangentConeAt_mono fun q hq ↦ ?_) hle
  show (q, p.2) ∈ identifiedPart σ ω β
  rw [identifiedPart_eq_iUnion]
  exact mem_iUnion.2 ⟨⟨c, by omega⟩, hq⟩

/-- **The vectors of the representatives** at points in the orthant are independent, tangent to
the family, and as many as the dimension of their stratum. -/
theorem frame_identifiedPart (hX : IsLinkData X) (hn : k < n) {p : Point n a.len}
    {v : ConfigValue X} (hs : IsStandIn n (codim v) p.1.1)
    (hv : foldedPoint p v ∈ identifiedStrata σ ω β)
    (hpos : ∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1 q) (j : Fin (k + 2))
    (r : StratumRep X j) (hr : v = mkValue j r) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector (r.vec d) ∈ verticalTangent (identifiedPart σ ω β) p ∧
        (n - (j : ℕ) ≤ d → r.vec d = 0) := by
  subst hr
  have hfold : (foldedPoint p (mkValue j r)).1 = dropPoint p := by
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    show (if q < k + 1 - (j : ℕ) then |coordPart n p.1.1 q| else coordPart n p.1.1 q) = _
    split_ifs with hq
    · exact abs_of_nonneg (hpos q hq)
    · rfl
  have hp : p ∈ standInPoints n j (identifiedDouble σ ω β j) := ⟨hs, _, hv, rfl⟩
  have hj : (j : ℕ) ≤ k + 1 := Nat.lt_succ_iff.1 j.isLt
  suffices h : LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦
      r.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, r.vec d ∈ verticalTangent (identifiedDouble σ ω β j)
        (foldedPoint p (mkValue j r)).1 ∧ (n - (j : ℕ) ≤ d → r.vec d = 0) from
    ⟨h.1, fun d ↦ ⟨liftVector_mem_verticalTangent_identifiedPart hσ hω hn hj hp
      (hfold ▸ (h.2 d).1), (h.2 d).2⟩⟩
  rcases mem_identifiedStrata_codim hv with ⟨hc, w, hw, h₁, h₂⟩ | ⟨hc, hprod⟩
  · obtain rfl : j = (Fin.last k).succ := Fin.ext hc
    exact frame_of_mem_wall hσ hn hw h₁ h₂ rfl
  · obtain ⟨j, rfl⟩ : ∃ i : Fin (k + 1), i.castLE (Nat.le_succ _) = j :=
      ⟨⟨j, Nat.lt_succ_of_le hc⟩, rfl⟩
    exact frame_of_mem_product hσ hω hX hn hprod rfl

omit hσ

/-- The double of a point given by an identification lies over the double of the classes. -/
theorem collarBack_mem_classDouble (hσ : IsClassConfigPart σ β) (hn : k < n) {c : ℕ}
    (hc : c ≤ k + 1) {q : Point n a.len} (hq : q ∈ identifiedDouble σ ω β c) :
    (((collarBack k q.1.1, q.1.2), q.2) : Point n a.len) ∈
      classDouble σ β (if c = k + 1 then k + 1 else k) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [identifiedDouble_top_eq_image hσ hn] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    rw [if_pos rfl]
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, w.1.1 p = 0 := fun p hp ↦
      hσ.classDouble_support hw fun h' ↦ hp (h'.elim (fun h' ↦ Or.inl (by omega))
        fun h' ↦ Or.inr ⟨h'.1, (pow_dvd_pow 2 k.le_succ).trans h'.2⟩)
    show ((collarBack k (collarMove k w.1.1), w.1.2), w.2) ∈ classDouble σ β (k + 1)
    rwa [collarBack_collarMove hsupp]
  · obtain ⟨r, hr, -⟩ := hω.family β ⟨c, hc⟩
    have h := identifiedDouble_eq_sumOver hσ hω hn.le ⟨c, hc⟩ hr
    obtain ⟨x, hx, hpos, ht, hs⟩ := h ▸ hq
    rw [if_neg hc.ne]
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, x.1.1.1 p = 0 :=
      fun p hp ↦ hσ.classDouble_support hx.1 hp
    have hback : collarBack k q.1.1 = x.1.1.1 := by
      rw [hpos]
      exact collarBack_collarMove_add hsupp _
    rw [hback, ht, hs]
    exact hx.1

/-- The parts given by an identification are disjoint. -/
theorem disjoint_identifiedPart (hσ : IsClassConfig σ) (hn : k < n) {β' : Fin m} (hne : β ≠ β') :
    Disjoint (identifiedPart σ ω β) (identifiedPart σ ω β') := by
  simp only [identifiedPart_eq_iUnion, disjoint_iUnion_left, disjoint_iUnion_right]
  intro c' c
  by_cases hcc : (c : ℕ) = c'
  · refine Set.disjoint_left.2 fun p hp hp' ↦ ?_
    have h := collarBack_mem_classDouble hω (hσ β) hn (Nat.lt_succ_iff.1 c.isLt) hp.2
    have h' := collarBack_mem_classDouble hω (hσ β') hn (Nat.lt_succ_iff.1 c'.isLt) hp'.2
    rw [← hcc] at h'
    exact Set.disjoint_left.1 (σ.family.disjoint hne) h h'
  · exact disjoint_standInPoints hcc _ _

/-- **The family of the parts given by an identification.** -/
def identifiedBordism (hn : k < n) (hσ : IsClassConfig σ) : BordismFamily n m K a.len where
  intervals := σ.family.intervals
  part := identifiedPart σ ω
  isBordismFamily β := isBordismFamily_identifiedPart (hσ β) hω hn
  disjoint _ _ hne := disjoint_identifiedPart hω hσ hn hne

end CobordismSingularities.Collar
