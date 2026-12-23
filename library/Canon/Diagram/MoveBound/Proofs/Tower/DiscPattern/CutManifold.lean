/-
The space cut along the discs of a pattern as a piecewise-linear manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Producer
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice
import Canon.Manifold3.Hierarchy.Proofs.StageSound
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The cut space as a piecewise-linear manifold

The space cut along the flat discs of a pattern is a finite union of polytopes. It is a
piecewise-linear manifold when it is a manifold, as it is beside numbers with a choice of sides
in a listed manifold.

## Main results

* `LowDimensionalTopology.Tower.isPLManifoldSet_cutComplement_of_manifold`.
* `LowDimensionalTopology.Tower.isPLManifoldSet_cutComplement`.
* `LowDimensionalTopology.Tower.CarriesPattern.eq_numbersPattern`: carrying numbers have the pattern.
* `LowDimensionalTopology.Tower.CarriesPattern.isPLManifoldSet`: so their cut space is piecewise linear.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Haken.Hierarchy Manifold3
open NormalSurfaces.Knottedness.Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The space cut along the discs carrying a pattern is piecewise linear once it is a manifold. -/
theorem isPLManifoldSet_cutComplement_of_manifold {n N : ℕ} {V : Fin n → Fin 4 → Fin N}
    {h : IsStageData V} {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ}
    (hx : IsLabelledNumbers V x)
    (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
    (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
    (hM : IsTopologicalManifoldWithBoundary 3 (cutComplement V x)) :
    IsPLManifoldSet 3 (cutComplement V x) := by
  classical
  have hspace := placedSpace_cutPos (P := P) hx hcount harc
  rw [← hspace] at hM ⊢
  set Q := h.simplicialComplex.cut P
  set pos := cutPos x P
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull
    (S := range fun d => (Finset.univ.filter fun e => Q.cellSetoid d e).image pos)
    (Set.finite_range _)
  have hU : IsSignClosed L (placedSpace Q pos) := by
    simpa [placedSpace] using IsSignClosed.biUnion (S := (univ : Set (Fin Q.size))) fun d _ => by
      simpa [cellBody, cellCorners] using hL _ ⟨d, rfl⟩
  have hb : Bornology.IsBounded (placedSpace Q pos) :=
    (isCompact_iUnion fun d => isCompact_cellBody).isBounded
  have hsp := hU.space_signComplex hb
  rw [← hsp] at hM ⊢
  exact isPLManifoldSet_of_isTopologicalManifoldWithBoundary (finite_faces_signComplex L _) hM

/-- **The space cut along two-sided numbers in a listed manifold is piecewise linear.** -/
theorem isPLManifoldSet_cutComplement {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t : Fin (tetraList d).length, ∃ σ : Equiv.Perm (Fin 4),
      ∀ b : Fin 4, (V t b : ℕ) = cornerLabel (tetraList d) t (σ b))
    {h : IsStageData V} {P : h.simplicialComplex.Pattern}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    (hcount : ∀ e : Fin h.simplicialComplex.size, P.count e + 1 = dartGaps x e)
    (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
    {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V x ν) :
    IsPLManifoldSet 3 (cutComplement V x) := by
  have := hX.1.t2Space
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  choose σ hσ using hV
  let V₀ : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1) := fun t a => V t ((σ t).symm a)
  have hV₀ : ∀ (t : Fin (tetraList d).length) (b : Fin 4),
      cornerLabel (tetraList d) t b = V₀ t b := fun t b => by simp [V₀, hσ]
  have hρ : ∀ t a, V₀ t a = V t ((σ t).symm a) := fun _ _ => rfl
  obtain ⟨x₀, ν₀, hx₀, hν₀, -, -, -, hcutEq, -⟩ :=
    exists_relabelledSides (ρ := fun t => (σ t).symm) hx hρ hν
  obtain ⟨-, horient, -⟩ := exists_flatStage hd hX hV₀ hx₀ hν₀
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hV₀ hx₀
  exact isPLManifoldSet_cutComplement_of_manifold hx hcount harc
    (hcutEq ▸ horient.1.of_homeomorph e)

/-- **Numbers carrying a pattern have it as their pattern.** In a face a disc crosses two sides,
each of them once, so its arc there is the only one. -/
theorem CarriesPattern.eq_numbersPattern {n N : ℕ} {V : Fin n → Fin 4 → Fin N}
    {h : IsStageData V}
    {Q : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ} (hC : CarriesPattern x Q) :
    Q = h.numbersPattern hC.1 := by
  classical
  obtain ⟨c, _, _, _, a, _, hne, hreg, _, _⟩ := Q
  obtain ⟨hx, hcount, harc⟩ := hC
  obtain rfl : c = h.edgePoints x := funext fun d => by
    have e₁ : c d + 1 =
        edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2) :=
      hcount d
    have e₂ := h.edgeGaps_dart x d
    omega
  refine PatternedComplex.Pattern.eq_of_count_eq rfl fun p p' e₁ e₂ => ?_
  obtain rfl : p = p' := PatternedComplex.Point.ext_val e₁ e₂
  dsimp only at harc hreg hne ⊢
  obtain ⟨k, j, hj, hdisc⟩ := harc p
  have hspot : ∀ q, h.pointSpot q = edgePoint (h.dartCoord q.1).2.1 (far (h.dartCoord q.1).2)
      ((q.2.1 + 1 : ℕ) / (h.edgePoints x q.1 + 1 : ℕ)) := fun q => by
    rw [IsStageData.pointSpot, h.edgeGaps_dart x]
    push_cast
    rfl
  have hp : h.pointDisc hx p = (k, j) :=
    h.pointDisc_eq hx hj (by rw [hspot]; exact hdisc p (by simp))
  set q := a p
  set z := (h.numbersPattern hx).arc p
  have htet : ∀ w : PatternedComplex.Point (h.edgePoints x),
      h.simplicialComplex.SameRegion p.1 w.1 → (h.dartCoord w.1).1 = (h.dartCoord p.1).1 :=
    fun w hw => (eq_of_sameRegion_simplicial hw).1
  have hq : h.pointDisc hx q = (k, j) :=
    h.pointDisc_eq hx (by rw [htet q (hreg p)]; exact hj)
      (by rw [htet q (hreg p), hspot]; exact hdisc q (by simp [q]))
  have hz : h.pointDisc hx z = (k, j) := (h.pointDisc_arc hx p).2.trans hp
  -- a disc meets an edge once, and only between separated ends
  have honce : ∀ u w : PatternedComplex.Point (h.edgePoints x), u.1 = w.1 →
      h.pointDisc hx u = h.pointDisc hx w → u = w := fun u w e he => by
    obtain ⟨d, i⟩ := u
    obtain ⟨d', i'⟩ := w
    dsimp only at e
    subst e
    have h₁ := (h.val_add_eq_of_pointDisc hx ⟨d, i⟩).2
    have h₂ := (h.val_add_eq_of_pointDisc hx ⟨d, i'⟩).2
    simp only [he] at h₁
    simp only at h₂
    have : (i.1 : ℝ) = i'.1 := by split_ifs at h₁ h₂ <;> linarith
    exact congrArg (Sigma.mk d) (Fin.ext (by exact_mod_cast this))
  have hqp : q.1 ≠ p.1 := fun e => hne p (honce q p e (hq.trans hp.symm))
  have hzp : z.1 ≠ p.1 := fun e =>
    (h.numbersPattern hx).arc_ne p (honce z p e (hz.trans hp.symm))
  suffices hqz : q.1 = z.1 by
    rw [honce q z hqz (hq.trans hz.symm)]
    exact ⟨rfl, rfl⟩
  by_contra hqz
  have hcoord : ∀ {w : PatternedComplex.Point (h.edgePoints x)}, h.pointDisc hx w = (k, j) →
      ((h.dartCoord w.1).2.1 ∈ separatedCorners k ↔
        far (h.dartCoord w.1).2 ∉ separatedCorners k) := fun {w} e => by
    have := (h.val_add_eq_of_pointDisc hx w).1
    rwa [e] at this
  have hinj : ∀ {w w' : PatternedComplex.Point (h.edgePoints x)},
      (h.dartCoord w.1).1 = (h.dartCoord p.1).1 → (h.dartCoord w'.1).1 = (h.dartCoord p.1).1 →
      (h.dartCoord w.1).2 = (h.dartCoord w'.1).2 → w.1 = w'.1 := fun e e' e'' =>
    (Simplicial.edgeDartEquiv n).injective (Prod.ext (e.trans e'.symm) e'')
  have tq := htet q (hreg p)
  have tz := htet z ((h.numbersPattern hx).sameRegion_arc p)
  have aq := (eq_of_sameRegion_simplicial (hreg p)).2
  have az := (eq_of_sameRegion_simplicial ((h.numbersPattern hx).sameRegion_arc p)).2
  have hthree : ∀ y y' y'' : Simplicial.EdgeDart, Simplicial.apex y' = Simplicial.apex y →
      Simplicial.apex y'' = Simplicial.apex y → y' ≠ y → y'' ≠ y → y' ≠ y'' →
      ∀ k : Fin 7,
      ¬ ((y.1 ∈ separatedCorners k ↔ far y ∉ separatedCorners k) ∧
        (y'.1 ∈ separatedCorners k ↔ far y' ∉ separatedCorners k) ∧
        (y''.1 ∈ separatedCorners k ↔ far y'' ∉ separatedCorners k)) := by
    decide +kernel
  exact hthree _ _ _ aq az (fun e => hqp (hinj tq rfl e)) (fun e => hzp (hinj tz rfl e))
    (fun e => hqz (hinj tq tz e)) k ⟨hcoord hp, hcoord hq, hcoord hz⟩

/-- Numbers carrying a two-sided pattern have a choice of sides. -/
theorem CarriesPattern.exists_isEdgeSideChoice {n N : ℕ} {V : Fin n → Fin 4 → Fin N}
    (hlink : IsEdgeLinked V) {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    {s : PatternedComplex.Point Q.count → Bool} (hs : Q.IsCoorientation s)
    {x : Fin n × Fin 10 → ℕ} (hC : CarriesPattern x Q) : ∃ ν, IsEdgeSideChoice V x ν := by
  obtain ⟨hx, hQ⟩ : ∃ hx, Q = h.numbersPattern hx := ⟨hC.1, hC.eq_numbersPattern⟩
  subst hQ
  obtain ⟨σ, hσ⟩ := h.exists_sideSign_eq hC.1 hs
  exact ⟨_, h.isEdgeSideChoice_of_sideSign hlink hC.1 (hσ ▸ hs)⟩

/-- **The cut space of numbers carrying a two-sided pattern is piecewise linear.** -/
theorem CarriesPattern.isPLManifoldSet {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t : Fin (tetraList d).length, ∃ σ : Equiv.Perm (Fin 4),
      ∀ b : Fin 4, (V t b : ℕ) = cornerLabel (tetraList d) t (σ b))
    (hlink : IsEdgeLinked V) {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    {s : PatternedComplex.Point Q.count → Bool} (hs : Q.IsCoorientation s)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hC : CarriesPattern x Q) :
    IsPLManifoldSet 3 (cutComplement V x) := by
  obtain ⟨ν, hν⟩ := hC.exists_isEdgeSideChoice hlink hs
  exact isPLManifoldSet_cutComplement hd hX hV hC.1 hC.2.1 hC.2.2 hν

end LowDimensionalTopology.Tower
