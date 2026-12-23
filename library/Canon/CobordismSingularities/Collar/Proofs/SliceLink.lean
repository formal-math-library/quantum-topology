import Canon.CobordismSingularities.Collar.Proofs.Slice
import Canon.CobordismSingularities.Datum

/-!
# The strata of a link are the cylinders on their slices

A link is a cylinder in the directions from its radial one on, so each of its strata is the
cylinder on a closed double with a framed orthant, its slice at one time: the factor of the
products with framed bordisms along the collar.

## Main results

* `CobordismSingularities.Collar.exists_linkPiece_link`: a stratum of a link is the graph of a
  `LinkPiece`.
* `CobordismSingularities.Collar.mem_linkBox_iff`: the box of the intervals of a link.
* `CobordismSingularities.Collar.sliceTime_mem_box`: the time of the slices lies in it.
-/

open Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

/-- The box of the intervals of a link of codimension `i + 1` is the open unit interval, except
in the radial direction, where it is `(3/4, 1)`. -/
theorem mem_linkBox_iff (i : ℕ) (t : Fin n → ℝ) (s : ExtSimplex 0) :
    (t, s) ∈ boxFamily (linkIntervals n i) ↔
      ∀ a : Fin n, (if (a : ℕ) = i then 3 / 4 else 0) < t a ∧ t a < 1 := by
  refine forall_congr' fun a => and_congr (Eq.to_iff ?_) (Eq.to_iff ?_)
  · refine congrArg (· < t a) ?_
    unfold linkIntervals
    split_ifs with h h' h' <;> first | omega | simp [endIntervals, upperInterval,
      IntSimplex.unitFamily]
  · refine congrArg (t a < ·) ?_
    unfold linkIntervals
    split_ifs with h h'
    · simp [endIntervals, morphismIndex_of_lt h]
    · simp [upperInterval]
    · simp [IntSimplex.unitFamily]

/-- A time at which the strata of a link of codimension `i + 1` are sliced. -/
def sliceTime (n i : ℕ) : Fin n → ℝ := fun a => if (a : ℕ) = i then 7 / 8 else 1 / 2

/-- The time at which a link is sliced lies in its box. -/
theorem sliceTime_mem_box (i : ℕ) (s : ExtSimplex 0) :
    (sliceTime n i, s) ∈ boxFamily (linkIntervals n i) :=
  (mem_linkBox_iff i _ s).2 fun a => by
    unfold sliceTime
    split_ifs <;> norm_num

/-- A cylinder with a framed orthant, of a dimension written as a sum, gives a link piece. -/
theorem exists_linkPiece_cylinder {r N c m e h : ℕ} {K : Fin n → ℕ} (hN : N = e + (m + 1))
    (hdm : c + (m + 1) = n) {X F : Type} {E : X → Type} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] {D : PBordSimplex r N n K 0} {τ : Fin n → ℝ}
    (hD : IsCylinder D c τ) (hsym : IsSymmetric D.M h)
    {G : Set (GraphInf F E n 0)} (hG : IsFramedPart D h G)
    (hinv : ∀ z ∈ G, ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < c → t i = 1 / 2) →
      (t, z.1.1.2.2) ∈ boxFamily D.I → (((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) ∈ G) :
    ∃ P : LinkPiece F E (r + c) h e m, G = P.graph c ∩
      {z | (∀ i : Fin n, (i : ℕ) < c → z.1.1.2.1 i = 1 / 2) ∧ z.1.1.2 ∈ boxFamily D.I} := by
  subst hN
  exact hD.exists_linkPiece hdm hsym hG hinv

/-- **The slice of a link.**  The stratum `j` of a link of codimension `i + 1` is the cylinder, over
the times that are `1/2` before the direction `i` and lie in the box of the link, on a closed
double of dimension `i - j` with a framed orthant. -/
theorem exists_linkPiece_link (X : SingularityShape n k) (i : Fin k) (x : X.Label i.succ)
    (hx : X.IsLink i x) (hin : (i : ℕ) < n) (j : Fin ((i : ℕ) + 1)) :
    ∃ (r : ℕ) (P : LinkPiece (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial (WithDiscreteTopology (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))))
        (EuclideanSpace ℝ (Fin (n - j)))) r (i - j) (i - j) (n - (i + 1))),
      X.link i x j = P.graph i ∩
        {z | (∀ a : Fin n, (a : ℕ) < i → z.1.1.2.1 a = 1 / 2) ∧
          z.1.1.2 ∈ boxFamily (linkIntervals n i)} := by
  obtain ⟨⟨hstrata, -, -⟩, hcyl⟩ := hx
  obtain ⟨r, σ, -, hσ⟩ := hstrata j
  obtain ⟨hI, hsym, hG⟩ := hσ 0
  have hsym' : IsSymmetric (σ 0).M ((i : ℕ) - j) := hsym
  have hG' : IsFramedPart (σ 0) ((i : ℕ) - j) (X.link i x j) := hG
  have hinv : ∀ z ∈ X.link i x j, ∀ t : Fin n → ℝ,
      (∀ a : Fin n, (a : ℕ) < i → t a = 1 / 2) → (t, z.1.1.2.2) ∈ boxFamily (σ 0).I →
        (((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) ∈ X.link i x j := fun z hz t ht hbox =>
    (hcyl j z hz).2 t (fun a ha => (ht a ha).trans ((hcyl j z hz).1 a ha).1.symm) (hI ▸ hbox)
  have hD : IsCylinder (σ 0) i (sliceTime n i) := by
    refine isCylinder_of_isFramedPart hsym' hG' (fun z hz a ha => ((hcyl j z hz).1 a ha).1) hinv
      (fun a ha => if_neg (by omega)) (fun s => ?_) hin (fun s => ⟨0, ?_⟩)
    · rw [hI, mem_linkBox_iff]
      intro a
      unfold sliceTime
      split_ifs <;> norm_num
    · rw [hI]
      simp [linkIntervals, sliceTime, upperInterval]
      norm_num
  have hj := j.2
  obtain ⟨P, hP⟩ := exists_linkPiece_cylinder (e := (i : ℕ) - j) (m := n - ((i : ℕ) + 1))
    (by omega) (by omega) hD hsym' hG' hinv
  rw [hI] at hP
  exact ⟨r + i, P, hP⟩

end CobordismSingularities.Collar
