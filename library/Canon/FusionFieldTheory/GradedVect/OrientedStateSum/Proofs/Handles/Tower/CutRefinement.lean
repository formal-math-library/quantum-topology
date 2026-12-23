/-
Bordisms cut at two values of the second direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.InsertInterval
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps

/-!
# Cut refinements

A bordism with two intervals in each of the first two directions has, for two values of the second
coordinate between them over which its tangent vectors map onto the coordinates from the second on,
a refinement with four intervals there. It has the same graph, its long face is the bordism, and it
is determined by this face, so every map that keeps the intervals commutes with refinements.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.longCutFace`: the long face.
* `FusionFieldTheory.Handles.Tower.cutIntervals`: the intervals of the refinement.
* `FusionFieldTheory.Handles.Tower.exists_cutRefinement`: **the refinement.**
* `FusionFieldTheory.Handles.Tower.eq_of_map_cutFace`,
  `FusionFieldTheory.Handles.Tower.spatial_cutRefinement`: **it is unique**, so natural.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {m l : ℕ} {K : Fin m → SimplexCategory}

/-- The edge from the first to the last of four values. -/
def cutEdge : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe (0 : Fin 4) 3 (by decide)

/-- The long face of a refinement, between the outer intervals of the second direction. -/
def longCutFace (K : Fin m → SimplexCategory) :
    loopIndex 2 K ⟶ loopIndex 1 ((consFunctor m).obj (⦋3⦌, K)) :=
  loopIndexMap 1 ((consFunctor m).map ((cutEdge, 𝟙 K) :
    ((⦋1⦌, K) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋3⦌, K)))

/-- Two intervals with two intervals of radius `r` round `a` and `b` between them. -/
def cutInterval (I : IntSimplex 1 l) {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (h₀ : ∀ s, I.b 0 s ≤ a - r) (h₁ : ∀ s, b + r ≤ I.a 1 s) : IntSimplex 3 l where
  a j s := ![I.a 0 s, a - r, b - r, I.a 1 s] j
  b j s := ![I.b 0 s, a + r, b + r, I.b 1 s] j
  smooth_a j := by
    fin_cases j
    exacts [I.smooth_a 0, ExtSimplex.isSmooth_const _, ExtSimplex.isSmooth_const _, I.smooth_a 1]
  smooth_b j := by
    fin_cases j
    exacts [I.smooth_b 0, ExtSimplex.isSmooth_const _, ExtSimplex.isSmooth_const _, I.smooth_b 1]
  lt j s := by
    fin_cases j
    exacts [I.lt 0 s, show a - r < a + r by linarith, show b - r < b + r by linarith, I.lt 1 s]
  a_mono i j h s := (Fin.monotone_iff_le_succ.2 fun k => by
    fin_cases k
    exacts [show I.a 0 s ≤ a - r from (I.lt 0 s).le.trans (h₀ s), show a - r ≤ b - r by linarith,
      show b - r ≤ I.a 1 s by linarith [h₁ s]]) h
  b_mono i j h s := (Fin.monotone_iff_le_succ.2 fun k => by
    fin_cases k
    exacts [show I.b 0 s ≤ a + r by linarith [h₀ s], show a + r ≤ b + r by linarith,
      show b + r ≤ I.b 1 s from (h₁ s).trans (I.lt 1 s).le]) h

/-- The intervals of a refinement. -/
def cutIntervals (I : ∀ i, IntSimplex (loopIndex 2 K i).len l) {a b r : ℝ} (hr : 0 < r)
    (hab : a ≤ b) (h₀ : ∀ s, (I 1).b 0 s ≤ a - r)
    (h₁ : ∀ s, b + r ≤ (I 1).a (Fin.last _) s) :
    ∀ i, IntSimplex (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K)) i).len l :=
  Fin.cases (I 0) (Fin.cases (cutInterval (I 1) hr hab h₀ h₁) fun j => I j.succ.succ)

/-- Refinements of equal intervals are equal. -/
theorem cutIntervals_congr {I I' : ∀ i, IntSimplex (loopIndex 2 K i).len l} (h : I = I')
    {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b) (h₀ : ∀ s, (I 1).b 0 s ≤ a - r)
    (h₁ : ∀ s, b + r ≤ (I 1).a (Fin.last _) s) (h₀' : ∀ s, (I' 1).b 0 s ≤ a - r)
    (h₁' : ∀ s, b + r ≤ (I' 1).a (Fin.last _) s) :
    cutIntervals I hr hab h₀ h₁ = cutIntervals I' hr hab h₀' h₁' := by
  subst h
  rfl

variable {I : ∀ i, IntSimplex (loopIndex 2 K i).len l} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
  (h₀ : ∀ s, (I 1).b 0 s ≤ a - r) (h₁ : ∀ s, b + r ≤ (I 1).a (Fin.last _) s)

/-- The long face of the intervals of a refinement. -/
theorem reindex_cutIntervals :
    (fun i => (cutIntervals I hr hab h₀ h₁ i).reindex (longCutFace K i).toOrderHom) = I := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · rfl
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · change Fin 2 at j
      fin_cases j <;> rfl
  · rfl

/-- A refinement spans the same boxes. -/
theorem boxFamily_cutIntervals : boxFamily (cutIntervals I hr hab h₀ h₁) = boxFamily I := by
  ext q
  refine forall_congr' fun i => ?_
  refine Fin.cases Iff.rfl (fun i => Fin.cases ?_ (fun j => Iff.rfl) i) i
  exact Iff.rfl

/-- Restricting the intervals of a refinement refines the restricted intervals. -/
theorem spatial_cutIntervals {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (cutIntervals I hr hab h₀ h₁ i).spatial f) =
      cutIntervals (fun i => (I i).spatial f) hr hab (fun _ => h₀ _) fun _ => h₁ _ := by
  funext i
  refine Fin.cases rfl (fun i => Fin.cases ?_ (fun j => rfl) i) i
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · change Fin 4 at j
    fin_cases j <;> rfl

variable {n : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The refinement.** See the module's doc. -/
theorem exists_cutRefinement
    (p : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj (op (loopIndex 2 K))) _⦋l⦌)
    {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b) (h₀ : ∀ s, (p.1.1 1).b 0 s ≤ a - r)
    (h₁ : ∀ s, b + r ≤ (p.1.1 1).a (Fin.last _) s)
    (htan : ∀ y ∈ GraphInf.support F E (p.1.2 0), |y.2.1 1 - a| ≤ r ∨ |y.2.1 1 - b| ≤ r →
      ∀ v : Fin (m + 2) → ℝ, ∃ z ∈ p.1.2 0, z.1.1 = y ∧ ∀ i, 1 ≤ i → z.1.2.2 i = v i) :
    ∃ q : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj
        (op (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K))))) _⦋l⦌,
      q.1.1 = cutIntervals p.1.1 hr hab h₀ h₁ ∧ q.1.2 = p.1.2 ∧
      (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).map (longCutFace K).op).app (op ⦋l⦌) q = p := by
  obtain ⟨q, hq, hqp⟩ := exists_reindex_eq p (cutIntervals p.1.1 hr hab h₀ h₁)
    (fun i => (longCutFace K i).toOrderHom) (reindex_cutIntervals hr hab h₀ h₁)
    (boxFamily_cutIntervals hr hab h₀ h₁) (fun β i => by
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Fin.cases (fun j y _ ha hb => Or.inl ⟨j, ha, hb⟩) (fun i => Fin.cases
        (fun j y hy ha hb => ?_) (fun i j y _ ha hb => Or.inl ⟨j, ha, hb⟩) i) i
      change Fin 4 at j
      fin_cases j
      · exact Or.inl ⟨(0 : Fin 2), ha, hb⟩
      · exact Or.inr (htan y hy (Or.inl (abs_le.2
          ⟨by linarith [show a - r ≤ y.2.1 1 from ha],
            by linarith [show y.2.1 1 ≤ a + r from hb]⟩)))
      · exact Or.inr (htan y hy (Or.inr (abs_le.2
          ⟨by linarith [show b - r ≤ y.2.1 1 from ha],
            by linarith [show y.2.1 1 ≤ b + r from hb]⟩)))
      · exact Or.inl ⟨(1 : Fin 2), ha, hb⟩)
  exact ⟨q, congrArg Prod.fst hq, congrArg Prod.snd hq, hqp⟩

/-- **Refinements are unique**: two with the same intervals and the same long face are equal. -/
theorem eq_of_map_cutFace
    {q q' : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K))))) _⦋l⦌}
    (hI : q.1.1 = cutIntervals I hr hab h₀ h₁) (hI' : q'.1.1 = q.1.1)
    (h : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).map (longCutFace K).op).app (op ⦋l⦌) q =
      (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).map (longCutFace K).op).app (op ⦋l⦌) q') :
    q = q' := by
  refine Subtype.ext (Prod.ext hI'.symm (funext fun β => ?_))
  obtain ⟨⟨s, hs⟩, -⟩ := q.2
  obtain ⟨⟨s', hs'⟩, -⟩ := q'.2
  obtain ⟨σ, hσI, hσG⟩ := hs β
  obtain ⟨σ', hσI', hσG'⟩ := hs' β
  have hb : (boxFamily fun i => (q.1.1 i).reindex (longCutFace K i).toOrderHom) =
      boxFamily q.1.1 := by
    rw [hI, reindex_cutIntervals, boxFamily_cutIntervals]
  have hin : ∀ z ∈ q.1.2 β ∪ q'.1.2 β, z.1.1.2 ∈ boxFamily q.1.1 := by
    rintro z (hz | hz)
    · obtain ⟨⟨⟨x, u⟩, hu⟩, rfl⟩ := hσG ▸ hz
      exact hσI ▸ σ.subset_box x hu.1
    · obtain ⟨⟨⟨x, u⟩, hu⟩, rfl⟩ := hσG' ▸ hz
      exact hI' ▸ hσI' ▸ σ'.subset_box x hu.1
  have he : q.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
        (q.1.1 i).reindex (longCutFace K i).toOrderHom} =
      q'.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
        (q'.1.1 i).reindex (longCutFace K i).toOrderHom} :=
    congrFun (congrArg (fun t => t.1.2) h) β
  rw [hI', hb] at he
  exact (inter_eq_left.2 fun z hz => hin z (Or.inl hz)).symm.trans
    (he.trans (inter_eq_left.2 fun z hz => hin z (Or.inr hz)))

/-- The refinements of the faces of a family are the faces of its refinement. -/
theorem spatial_cutRefinement {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    {q : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K))))) _⦋l⦌}
    (hI : q.1.1 = cutIntervals I hr hab h₀ h₁)
    {q' : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K))))) _⦋l'⦌}
    (hI' : q'.1.1 = cutIntervals (fun i => (I i).spatial f) hr hab (fun _ => h₀ _) fun _ => h₁ _)
    (h : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).map (longCutFace K).op).app (op ⦋l'⦌) q' =
      StableStrTuple.spatial f
        ((((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).map (longCutFace K).op).app (op ⦋l⦌) q)) :
    StableStrTuple.spatial f q = q' := by
  have hs : (StableStrTuple.spatial f q).1.1 =
      cutIntervals (fun i => (I i).spatial f) hr hab (fun _ => h₀ _) fun _ => h₁ _ :=
    (congrArg (fun J i => (J i).spatial f) hI).trans (spatial_cutIntervals hr hab h₀ h₁ f)
  exact eq_of_map_cutFace hr hab _ _ hs (hI'.trans hs.symm) (Eq.trans
    (StableStrTuple.spatial_reindex f (fun i => (longCutFace K i).toOrderHom) q).symm h.symm)

/-- A refinement of a bordism avoiding the intervals of the first two directions avoids those of
the first. -/
theorem avoidsIntervals_cutRefinement
    {p : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj (op (loopIndex 2 K))) _⦋l⦌}
    (hp : AvoidsIntervals (k := 2) (m := m) p)
    {q : (((PBordStrGamma F E n (m + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor m).obj (⦋3⦌, K))))) _⦋l⦌}
    (hI : q.1.1 0 = p.1.1 0) (hG : q.1.2 = p.1.2) :
    AvoidsIntervals (k := 1) (m := m + 1) q := by
  intro y hy i hi j
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
  rw [hI]
  exact hp y (hG ▸ hy) 0 (Nat.two_pos) j

end FusionFieldTheory.Handles.Tower
