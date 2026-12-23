import Canon.CobordismSingularities.Reduction.Proofs.ConeCoord
import Canon.CobordismSingularities.Reduction.Proofs.StratumPath

/-!
# Bordisms with empty stratum of the greatest codimension

At every level the bordisms of length `k + 1` whose stratum of codimension `k + 1` is empty are
weakly equivalent to those of length `k`, by the map that puts `1` in the new radial coordinate:
the inverse puts this coordinate in front of the body coordinates that every stratum below may use.

## Main definitions

* `CobordismSingularities.Reduction.topEmptyPart X m K`: these bordisms, at a level.

## Main results

* `CobordismSingularities.Reduction.isWeakEquivalence_toTopEmpty`: the inclusion of the shorter
  length into this part is a weak equivalence.
* `CobordismSingularities.Reduction.isWeakEquivalence_of_isEmpty_top`: with no label in the
  greatest codimension it is one into all bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open CobordismSingularities.Collar (bulkBody bulkCoord)
open CobordismSingularities

noncomputable section

namespace CobordismSingularities.Reduction

variable {n k m l l' : ℕ} (X : SingularityShape n (k + 1))

/-- The shape of length `k` below. -/
abbrev belowShape : SingularityShape n k := X.truncate k (Nat.le_succ k)

/-- A codimension of length `k` in length `k + 1`. -/
abbrev upIndex (j : Fin (k + 1)) : Fin (k + 2) := j.castLE (Nat.le_succ (k + 1))

variable {X} {K : Fin n → ℕ}

/-- The stratum of the greatest codimension of a tuple is empty. -/
def TopEmpty (p : X.Tuple m K l) : Prop := ∀ β, p.1.2 (Fin.last (k + 1)) β = ∅

/-- A property of the strata holds if it holds in codimension `k + 1` and below. -/
theorem forall_fin_top {P : Fin (k + 2) → Prop} (htop : P (Fin.last (k + 1)))
    (hlow : ∀ j : Fin (k + 1), P (upIndex j)) : ∀ j, P j :=
  fun j => Fin.lastCases htop hlow j

/-- A point of a bordism with empty top stratum has positive radial coordinate of the greatest
codimension, bounded below over the boxes. -/
theorem exists_radial_lower {p : X.Tuple m K l} (hp : TopEmpty p) (j : Fin (k + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.1.1) ∧
      (∀ q ∈ boxFamily p.1.1, 0 < ε q) ∧
      ∀ z ∈ p.1.2 (upIndex j) β, ε z.1.1.2 ≤ z.1.1.1 0 := by
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 (Fin.last k) j β
  refine ⟨ε, hc, hpos, fun z hz => not_lt.1 fun hlt => ?_⟩
  have h0 : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := by simp [radialCoord]
  obtain ⟨zS, hS, -⟩ := (hε z (by rw [h0]; exact hlt)).1 hz
  exact (Set.eq_empty_iff_forall_notMem.1 (hp β)) zS hS

/-- A point of a bordism with empty top stratum has positive radial coordinate of the greatest
codimension. -/
theorem radial_pos {p : X.Tuple m K l} (hp : TopEmpty p) (j : Fin (k + 1)) {β : Fin m}
    {z : X.Graph (upIndex j) l} (hz : z ∈ p.1.2 (upIndex j) β) : 0 < z.1.1.1 0 := by
  obtain ⟨ε, -, hpos, hε⟩ := exists_radial_lower hp j β
  exact (hpos _ (p.subset_box _ β hz)).trans_le (hε z hz)

/-- Two sets that agree where a coordinate is small have images that agree there, under a map
that keeps this coordinate and the times and parameters. -/
theorem mem_image_iff_of_small {A B : Type*} {Φ : A → B} {S S' : Set A} (f : A → ℝ) (g : B → ℝ)
    (δ : A → ℝ) (δ' : B → ℝ) (hf : ∀ y, g (Φ y) = f y) (hδ : ∀ y, δ' (Φ y) = δ y)
    (h : ∀ y, f y < δ y → (y ∈ S ↔ y ∈ S')) {z : B} (hz : g z < δ' z) :
    z ∈ Φ '' S ↔ z ∈ Φ '' S' := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hf, hδ] at hz
    exact ⟨y, (h y hz).1 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hf, hδ] at hz
    exact ⟨y, (h y hz).2 hy, rfl⟩

/-! ### The three maps of tuples -/

/-- The bordisms with empty top stratum moved along the path of length `k + 1`. -/
theorem isTuple_pathTop {p : X.Tuple m K l} (hp : TopEmpty p) (w : Fin (l + 1) → ℝ) :
    X.IsTuple p.1.1 fun j β => enumTriple (bulkCoord k) w 1 '' p.1.2 j β := by
  refine ⟨forall_fin_top ?_ fun j => ?_, ⟨forall_fin_top ?_ fun j β => ?_,
    fun i j β => ?_⟩, p.2.links, p.2.length_le⟩
  · have h := p.2.1 (Fin.last (k + 1))
    rw [show p.1.2 (Fin.last (k + 1)) = fun _ => ∅ from funext hp] at h
    simpa [hp _] using h
  · refine isBundleStratum_pathPos (p.2.1 _) ?_ (fun β z hz => (radial_pos hp j hz).ne')
      (strictMono_bulkCoord k) rfl (fun i => ?_) w one_pos
    · show 0 < k + 1 - (j : ℕ)
      omega
    · show k + 1 - (j : ℕ) ≤ bulkBody k i + 1
      simp only [bulkBody]
      omega
  · intro β z hz
    simp [hp β] at hz
  · rintro _ ⟨z, hz, rfl⟩
    exact enumTriple_bulkCoord_support (Nat.lt_succ_iff.1 j.isLt) w 1 z (p.2.2.1 _ β z hz)
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨ε, hc, hpos, hε⟩ := exists_radial_lower hp j β
      refine ⟨fun q => min (ε q) 1, hc.inf continuousOn_const,
        fun q hq => lt_min (hpos q hq) one_pos, fun z hz => iff_of_false ?_ ?_⟩
      · rintro ⟨y, hy, rfl⟩
        refine not_le.2 hz ?_
        have h0 : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = bulkCoord k 0 :=
          (bulkCoord_zero k).symm
        show min (ε y.1.1.2) 1 ≤ enumPath (bulkCoord k) (ExtSimplex.stepTime w y.1.1.2.2) 1
          y.1.1.1 (radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ))
        rw [h0, enumPath_apply_zero (strictMono_bulkCoord k).injective]
        show _ ≤ (1 - ExtSimplex.stepTime w y.1.1.2.2) * y.1.1.1 0 + _
        have ht₀ : 0 ≤ ExtSimplex.stepTime w y.1.1.2.2 := Real.smoothTransition.nonneg _
        have ht₁ : ExtSimplex.stepTime w y.1.1.2.2 ≤ 1 := Real.smoothTransition.le_one _
        nlinarith [min_le_left (ε y.1.1.2) 1, min_le_right (ε y.1.1.2) 1, hε y hy,
          mul_le_mul_of_nonneg_left ((min_le_left (ε y.1.1.2) 1).trans (hε y hy))
            (sub_nonneg.2 ht₁)]
      · rintro ⟨zS, hS, -⟩
        simp [hp β] at hS
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i.castSucc j β
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      rw [coneGraph_enumTriple_top X i.castSucc i.isLt j]
      exact mem_image_iff_of_small (fun y => y.1.1.1 (radialCoord (k + 1) (i : ℕ)))
        (fun y => y.1.1.1 (radialCoord (k + 1) (i : ℕ)))
        (fun y => ε y.1.1.2) (fun y => ε y.1.1.2)
        (fun y => enumPath_apply_of_notMem (radialCoord_ne_bulkCoord i.isLt) _ _ _) (fun _ => rfl)
        hε hz

/-- The bordisms of length `k` moved along the path of length `k`. -/
theorem isTuple_pathBody {Y : SingularityShape n k} (p : Y.Tuple m K l) (w : Fin (l + 1) → ℝ) :
    Y.IsTuple p.1.1 fun j β => enumTriple (bulkBody k) w 1 '' p.1.2 j β := by
  refine ⟨fun j => isBundleStratum_path (p.2.1 j) (strictMono_bulkBody k) (fun i => ?_) w 1,
    ⟨fun j β => ?_, fun i j β => ?_⟩, p.2.links, p.2.length_le⟩
  · simp only [bulkBody]
    omega
  · rintro _ ⟨z, hz, rfl⟩
    exact enumTriple_bulkBody_support (Nat.lt_succ_iff.1 j.isLt) w 1 z (p.2.2.1 _ β z hz)
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    rw [coneGraph_enumTriple_body Y i j]
    exact mem_image_iff_of_small (fun y => y.1.1.1 (radialCoord k (i : ℕ)))
      (fun y => y.1.1.1 (radialCoord k (i : ℕ)))
      (fun y => ε y.1.1.2) (fun y => ε y.1.1.2)
      (fun y => enumPath_apply_of_notMem (radialCoord_ne_bulkBody i.isLt) _ _ _) (fun _ => rfl)
      hε hz

/-- The retraction of a bordism with empty top stratum is a bordism of length `k`. -/
theorem isTuple_retract {p : X.Tuple m K l} (hp : TopEmpty p) :
    (belowShape X).IsTuple p.1.1 fun j β => topRetract k '' p.1.2 (upIndex j) β := by
  refine ⟨fun j => ?_, ⟨fun j β => ?_, fun i j β => ?_⟩,
    fun i x => p.2.links (i.castLE (Nat.le_succ k)) x, (Nat.le_succ k).trans p.2.length_le⟩
  · have h := p.2.1 (upIndex j)
    rw [show k + 1 - ((upIndex j : Fin (k + 2)) : ℕ) = (k - (j : ℕ)) + 1 by
      show k + 1 - (j : ℕ) = _
      omega] at h
    exact isBundleStratum_down h (fun β z hz => (radial_pos hp j hz).ne') (strictMono_bulkCoord k)
      rfl
      (fun i => by
        show _ ≤ bulkBody k i + 1
        simp only [bulkBody]
        omega) 1
  · rintro _ ⟨z, hz, rfl⟩ q hq
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
    exact ⟨topTail_apply_eq_zero hj 1 (fun a ha => (p.2.2.1 (upIndex j) β z hz a ha).1) hq,
      topTail_apply_eq_zero hj 0 (fun a ha => (p.2.2.1 (upIndex j) β z hz a ha).2) hq⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 (i.castLE (Nat.le_succ k)) j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    refine Iff.trans ?_ (Set.ext_iff.1 (coneGraph_topRetract X i j _).symm z)
    refine mem_image_iff_of_small (fun y => y.1.1.1 (radialCoord (k + 1) (i : ℕ)))
      (fun y => y.1.1.1 (radialCoord k (i : ℕ)))
      (fun y => ε y.1.1.2) (fun y => ε y.1.1.2) (fun y => ?_) (fun _ => rfl) hε hz
    show enumShift (bulkCoord k) 1 y.1.1.1 (radialCoord k (i : ℕ) + 1) = _
    rw [← radialCoord_succ i.isLt, enumShift_apply_of_notMem (radialCoord_ne_bulkCoord i.isLt)]

/-! ### Naturality -/

/-- Restriction along maps of vertices commutes with the retraction. -/
theorem preimage_map_topRetract {F B : Type} {E : B → Type} (f : Fin (l' + 1) → Fin (l + 1))
    (A : Set (GraphInf F E n l)) :
    GraphInf.map f ⁻¹' (topRetract k '' A) = topRetract k '' (GraphInf.map f ⁻¹' A) := by
  refine (GraphInf.shift_injective (1 : ℝ)).image_injective ?_
  rw [← GraphInf.preimage_map_shift, image_shift_topRetract, image_shift_topRetract,
    preimage_map_enumTriple]
  rfl

section Levels

variable (X) (K : (Fin n → SimplexCategory)ᵒᵖ)

/-- The bordisms with empty top stratum, at a level. -/
def topEmptyPart (m : ℕ) : ((X.bord.obj m).obj K).Subcomplex where
  obj _ := {p | TopEmpty p}
  map f p hp β := by
    show GraphInf.map f.unop.toOrderHom ⁻¹' p.1.2 (Fin.last (k + 1)) β = ∅
    rw [show p.1.2 (Fin.last (k + 1)) β = ∅ from hp β, Set.preimage_empty]

variable {X K}

/-- Two simplices of a level with the same intervals and graphs are equal. -/
theorem level_ext {Y : SingularityShape n k} {L : SimplexCategoryᵒᵖ}
    {p q : ((Y.bord.obj m).obj K).obj L} (hI : p.1.1 = q.1.1)
    (hG : ∀ j β, p.1.2 j β = q.1.2 j β) : p = q :=
  Subtype.ext (Prod.ext hI (funext fun j => funext (hG j)))

/-- The retraction, on the levels. -/
def retractTopEmpty : (topEmptyPart X K m : SSet.{0}) ⟶ ((belowShape X).bord.obj m).obj K where
  app L := TypeCat.ofHom fun p =>
    ⟨(p.1.1.1, fun j β => topRetract k '' p.1.1.2 (upIndex j) β), isTuple_retract p.2⟩
  naturality L L' f := by
    ext p : 3
    exact level_ext rfl fun j β =>
      (preimage_map_topRetract f.unop.toOrderHom (p.1.1.2 (upIndex j) β)).symm

/-- A simplex with empty top stratum moved along the path. -/
def pathTopEmpty {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (p : (topEmptyPart X K m : SSet.{0}).obj L) : (topEmptyPart X K m : SSet.{0}).obj L :=
  ⟨⟨(p.1.1.1, fun j β => enumTriple (bulkCoord k) w 1 '' p.1.1.2 j β), isTuple_pathTop p.2 w⟩,
    fun β => by
      show enumTriple (bulkCoord k) w 1 '' p.1.1.2 (Fin.last (k + 1)) β = ∅
      rw [show p.1.1.2 (Fin.last (k + 1)) β = ∅ from p.2 β, Set.image_empty]⟩

/-- **The inclusion of the shorter length into the bordisms with empty top stratum is a weak
equivalence**: any map that keeps the intervals and shifts the graphs by `1`. -/
theorem isWeakEquivalence_toTopEmpty
    (ι : ((belowShape X).bord.obj m).obj K ⟶ (topEmptyPart X K m : SSet.{0}))
    (hI : ∀ L q, (ι.app L q).1.1.1 = q.1.1)
    (hG : ∀ L q j β, (ι.app L q).1.1.2 (upIndex j) β = GraphInf.shift 1 '' q.1.2 j β) :
    HigherCat.IsWeakEquivalence ι := by
  refine isWeakEquivalence_of_timed ι retractTopEmpty
    (fun L w q => ⟨(q.1.1, fun j β => enumTriple (bulkBody k) w 1 '' q.1.2 j β),
      isTuple_pathBody q w⟩)
    (fun f w q => level_ext rfl fun j β =>
      preimage_map_enumTriple f.unop.toOrderHom w 1 (q.1.2 j β))
    (fun L q => level_ext rfl fun j β => ?_) (fun L q => level_ext (hI L q).symm fun j β => ?_)
    (fun L w p => pathTopEmpty w p)
    (fun f w p => Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
      preimage_map_enumTriple f.unop.toOrderHom w 1 (p.1.1.2 j β)))))
    (fun L p => ?_) fun L p => ?_
  · show enumTriple (bulkBody k) (fun _ => 0) 1 '' q.1.2 j β = q.1.2 j β
    rw [show (enumTriple (bulkBody k) (fun _ => 0) 1 :
      (belowShape X).Graph j _ → (belowShape X).Graph j _) = id from funext (enumTriple_zero 1),
      Set.image_id]
  · show _ = topRetract k '' (ι.app L q).1.1.2 (upIndex j) β
    refine Eq.trans ?_ (congrArg (fun A => topRetract k '' A) (hG L q j β)).symm
    exact ((Set.image_image _ _ _).trans (Set.image_congr fun z _ => topRetract_shift z)).symm
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_)))
    show enumTriple (bulkCoord k) (fun _ => 0) 1 '' p.1.1.2 j β = p.1.1.2 j β
    rw [show (enumTriple (bulkCoord k) (fun _ => 0) 1 : X.Graph j _ → X.Graph j _) = id from
      funext (enumTriple_zero 1), Set.image_id]
  · refine Subtype.ext (Subtype.ext (Prod.ext (hI L (retractTopEmpty.app L p)).symm
      (funext (forall_fin_top ?_ ?_))))
    · funext β
      show enumTriple (bulkCoord k) (fun _ => 1) 1 '' p.1.1.2 (Fin.last (k + 1)) β = _
      rw [show p.1.1.2 (Fin.last (k + 1)) β = ∅ from p.2 β, Set.image_empty]
      exact ((ι.app L (retractTopEmpty.app L p)).2 β).symm
    · intro j
      funext β
      exact ((hG L (retractTopEmpty.app L p) j β).trans (image_shift_topRetract _)).symm

/-- **With no label in the greatest codimension the inclusion of the shorter length is a weak
equivalence at every level.** -/
theorem isWeakEquivalence_of_isEmpty_top (h : IsEmpty (X.Label (Fin.last (k + 1))))
    (ι : ((belowShape X).bord.obj m).obj K ⟶ (X.bord.obj m).obj K)
    (hI : ∀ L q, (ι.app L q).1.1 = q.1.1)
    (hG : ∀ L q j β, (ι.app L q).1.2 (upIndex j) β = GraphInf.shift 1 '' q.1.2 j β) :
    HigherCat.IsWeakEquivalence ι := by
  have htop : ∀ L (p : ((X.bord.obj m).obj K).obj L), p ∈ (topEmptyPart X K m).obj L :=
    fun L p β => Set.eq_empty_of_forall_notMem fun z _ => h.false z.2.proj.ofTopology
  let ι' : ((belowShape X).bord.obj m).obj K ⟶ (topEmptyPart X K m : SSet.{0}) :=
    SSet.Subcomplex.lift ι (by
      intro L p _
      exact htop L p)
  have hι : ι = ι' ≫ (topEmptyPart X K m).ι := rfl
  rw [hι]
  have : IsIso (topEmptyPart X K m).ι := by
    have htop' : topEmptyPart X K m = ⊤ := by
      ext L p
      exact iff_of_true (htop L p) trivial
    rw [htop']
    infer_instance
  exact (isWeakEquivalence_toTopEmpty ι' hI hG).comp (isWeakEquivalence_of_isIso _)

end Levels

end CobordismSingularities.Reduction
