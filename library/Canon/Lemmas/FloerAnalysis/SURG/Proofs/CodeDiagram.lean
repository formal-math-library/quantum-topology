/-
A pointed diagram on a Riemann surface with the cell code of a combinatorial hat homology.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramExistence
import Canon.Lemmas.FloerAnalysis.SURG.CodePullback
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeSmoothing

/-!
# Diagrams with the code of a combinatorial hat homology

The combinatorial hat homology of a manifold is read off a topological diagram.  Smoothed, with a
complex structure on its surface, this is a pointed diagram of the manifold, of either
orientation, that is admissible and has the same code.  In genus zero the homology is a line.

## Main results

* `FloerAnalysis.Surgery.exists_pointedDiagram_of_isCellCode`: positive genus.
* `FloerAnalysis.Surgery.finrank_hatHomology_genus_zero`: genus zero.
* `FloerAnalysis.Surgery.exists_pointedDiagram_of_isHatHomology`: both cases together.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Diag (IsSmoothDiagram level exists_generic_complexStructure)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A diagram with a given code.**  A diagram of positive genus with an admissible cell code
gives an admissible singly pointed diagram of the manifold with the same code. -/
theorem exists_pointedDiagram_of_isCellCode (o : Manifold.Orientation (𝓡 3) M) {g m : ℕ}
    {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hadm : IsAdmissibleCode edge P) (hg : 0 < g) :
    ∃ (D : PointedDiagram) (e : g = D.d) (w' : D.Surface), D.k = 1 ∧ D.IsDiagramOf o ∧
      D.IsAdmissible ∧ (∀ i, D.w i = w') ∧
      IsCellCode (univ : Set D.Surface) (uncurry D.lower) (uncurry D.upper) w' edge
        (Fin.cast e ∘ circ) P := by
  have hu : ∀ u : Fin g → Circle → M, range (uncurry u) = ⋃ i, range (u i) := fun u => by
    ext; simp
  have hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i)) := by
    obtain ⟨-, -, -, -, -, -, -, ⟨hw, -⟩, -⟩ := id hcode
    rwa [hu, hu] at hw
  obtain ⟨X, i1, i2, i3, i4, i5, i6, oX, C, K₁, K₂, a', b', w', ι, h, hι, hr, ha, hb, hιw⟩ :=
    exists_isSmoothDiagram_of_isHeegaardDiagram o hd
      (fun p hp => exists_isCrossingChart_of_isCellCode hcode hp) hw
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  have hd' : 0 < g + 1 - 1 := by omega
  refine ⟨h.toPointedDiagram hoS hΦ hd', rfl, Φ.symm w', rfl,
    h.isDiagramOf hoS hΦ hd', ?_, fun i => ?_, ?_⟩
  · show Manifold3.IsAdmissibleDiagram (univ : Set S) (fun i => Φ.symm ∘ a' i)
      (fun j => Φ.symm ∘ b' j) (range (Φ.symm ∘ ![w']))
    have hw' : range (Φ.symm ∘ ![w']) = {Φ.symm w'} := by
      rw [range_comp, Matrix.range_cons, Matrix.range_empty, union_empty, image_singleton]
    rw [hw']
    refine isAdmissibleDiagram_of_isCellCode (circ := circ) (isCellCode_pullback
      (hι.comp Φ.toHomeomorph.isEmbedding) (by
        rw [range_comp, Φ.toHomeomorph.surjective.range_eq, image_univ, hr])
      (fun i => ?_) (fun i => ?_) ?_ hcode) hadm
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (a' i u)))).trans (ha i)
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (b' i u)))).trans (hb i)
    · exact (congrArg ι (Φ.apply_symm_apply w')).trans hιw
  · show Φ.symm (![w'] i) = Φ.symm w'
    fin_cases i
    rfl
  · refine isCellCode_pullback (hι.comp Φ.toHomeomorph.isEmbedding) (by
        rw [range_comp, Φ.toHomeomorph.surjective.range_eq, image_univ, hr])
      (fun i => ?_) (fun i => ?_) ?_ hcode
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (a' i u)))).trans (ha i)
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (b' i u)))).trans (hb i)
    · exact (congrArg ι (Φ.apply_symm_apply w')).trans hιw

/-- The homology of a code without circles is a line. -/
theorem finrank_hatHomology_genus_zero {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin 0} {P : Finset (Fin m × ZMod 4)} :
    finrank (ZMod 2) (hatHomology edge circ P) = 1 := by
  have : IsEmpty (Fin m) := ⟨fun p => (circ (p, false)).elim0⟩
  let _ : Unique {x : Finset (Fin m) // IsGenerator circ x} :=
    { default := ⟨∅, fun _ i => i.elim0⟩
      uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
  have hz : ∀ x y : Finset (Fin m), polygonCount edge P x y = 0 := fun x y => by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun F _ hF => ?_)
    rcases hF with ⟨-, -, -, -, -, -, d, -⟩ | ⟨-, -, -, -, -, -, d, -⟩ <;> exact isEmptyElim d
  have h0 : HeegaardFloer.hatDifferential edge circ P = 0 := LinearMap.ext fun v => funext fun y =>
    by simp [HeegaardFloer.hatDifferential, hz, Matrix.mulVec, dotProduct]
  have hbot : (LinearMap.range (HeegaardFloer.hatDifferential edge circ P)).submoduleOf
      (LinearMap.ker (HeegaardFloer.hatDifferential edge circ P)) = ⊥ := by
    simp [h0, Submodule.submoduleOf]
  refine (Submodule.quotEquivOfEqBot _ hbot).finrank_eq.trans ?_
  rw [h0, LinearMap.ker_zero, finrank_top, Module.finrank_pi]
  exact Fintype.card_unique

/-- **The combinatorial hat homology on a pointed diagram.**  The space `V` is a line and the
manifold has a splitting of genus zero, or the manifold with either orientation has an admissible
singly pointed diagram with an admissible code of bigons and squares whose homology is `V`. -/
theorem exists_pointedDiagram_of_isHatHomology (o : Manifold.Orientation (𝓡 3) M) {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology M V) :
    (finrank (ZMod 2) V = 1 ∧ ∃ H₁ H₂ : Set M, Manifold3.IsHeegaardSplitting 0 H₁ H₂) ∨
      ∃ (D : PointedDiagram) (m : ℕ) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
        (circ : Fin m × Bool → Fin D.d) (P : Finset (Fin m × ZMod 4)) (w : D.Surface),
        D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧ (∀ i, D.w i = w) ∧
        IsCellCode (univ : Set D.Surface) (uncurry D.lower) (uncurry D.upper) w edge circ P ∧
        HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P ∧
        Nonempty (V ≃ₗ[ZMod 2] hatHomology edge circ P) := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hcode, hbs, hadm, ⟨e⟩⟩ := hV
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Or.inl ⟨e.finrank_eq.trans finrank_hatHomology_genus_zero, H₁, H₂,
      hd.isHeegaardSplitting⟩
  · obtain ⟨D, hgd, w', hk, hDo, hA, hw', hc⟩ :=
      exists_pointedDiagram_of_isCellCode o hd hcode hadm hg
    subst hgd
    exact Or.inr ⟨D, m, edge, circ, P, w', hk, hDo, hA, hw', hc, hbs, hadm, ⟨e⟩⟩

end FloerAnalysis.Surgery

end
