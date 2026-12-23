/-
Lemmas only: the levels of a torus diagram that counts signed rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.TopLine
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.TorusLevels
import Canon.Lemmas.FloerAnalysis.Grid.HatComplexTilde

/-!
# The levels of the torus diagram

If the signed discs of the torus diagram of a grid of a knot are its empty rectangles, signed so
that squares anticommute, the levels there are the Alexander gradings up to a constant and their
groups are those of the complex of the decorations.

## Main results

* `FarFloer.Signs.HasRectangleCounts`: the signed rectangles.
* `FarFloer.Signs.exists_totalAlexander_add_eq`: levels against gradings.
* `FarFloer.Signs.exists_lineGroup_addEquiv_markCells`: the levels of the torus diagram.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP Finsupp
open _root_.Grid (Diagram SignAssignment EmptyRectB avoidingBoundary)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FarFloer.Signs

open Classical in
/-- For some data of the torus diagram every generic property is shared by a path on which every
system of orientations signs the empty rectangles so that squares anticommute and counts those
free of decorations. -/
def HasRectangleCounts {n : ℕ} (H : Diagram n) (hn : n ≠ 0) : Prop :=
  ∃ A : AnalyticData (Grid.torusDiagram H hn), ∀ {P}, A.HoldsForGenericPath P → ∃ J, P J ∧
    ∀ o : CoherentOrientation {J | A.IsPath J}
        (torus (range ∘ (Grid.torusDiagram H hn).lower))
        (torus (range ∘ (Grid.torusDiagram H hn).upper)),
      ∃ σ : EmptyRectB n → ℤˣ,
        (∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
          r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
          _root_.Grid.juxt r₁ r₂ = _root_.Grid.juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
          σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) ∧
        ∀ x y, o.signedCount J (Grid.gridGenerators n x) (Grid.gridGenerators n y)
            (IsBlockedClass (Grid.torusDiagram H hn) (Grid.blackPoints H)
              (Grid.gridGenerators n x) (Grid.gridGenerators n y)) =
          ∑ r ∈ Finset.univ.filter
            (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ r.rect.Avoids H.markCells), (σ r : ℤ)

/-- **A set of generators inside all.**  Where a matrix vanishes out of a set of generators, the
homology of the signed complex on the set is that of the whole matrix on the vectors supported
there. -/
theorem nonempty_quotient_addEquiv_supportedHomology {α : Type*} {C : Set α}
    (D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) (δ : (↥C →₀ ℤ) →ₗ[ℤ] (↥C →₀ ℤ))
    (hδ : ∀ v, D (v.mapDomain Subtype.val) = (δ v).mapDomain Subtype.val) :
    Nonempty ((↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) ≃+
      supportedHomology D C C) := by
  let ι : (↥C →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ Subtype.val
  have hinj : Injective ι := Finsupp.mapDomain_injective Subtype.val_injective
  have hrange : LinearMap.range ι = supported ℤ ℤ C := by
    rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported,
      image_univ, Subtype.range_coe]
  obtain ⟨E⟩ := _root_.Grid.nonempty_cyclesModBoundaries_map_equiv δ D ι hinj (fun v => hδ v) ⊤ ⊤
  rw [Submodule.map_top, hrange] at E
  refine ⟨AddEquiv.trans ?_ E.toAddEquiv⟩
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (inf_top_eq _).symm) (by
    ext v
    simp [Submodule.submoduleOf])).toAddEquiv

/-- On rigid joined diagrams two levels differ by a constant. -/
theorem exists_totalAlexander_add_eq {n : ℕ} (H : Diagram n) (hn : n ≠ 0)
    (hj : ClassesJoin (Grid.torusDiagram H hn) (Grid.blackPoints H))
    {L : (Grid.torusDiagram H hn).Generator → ℤ}
    (hL : (Grid.torusDiagram H hn).IsLevel (Grid.blackPoints H) L) :
    ∃ c : ℤ, ∀ x, L (Grid.gridGenerators n x) = H.totalAlexander x + c := by
  refine ⟨L (Grid.gridGenerators n 1) - H.totalAlexander 1, fun x => ?_⟩
  obtain ⟨φ, c, m, -, hw, hz, -⟩ := hj (Grid.gridGenerators n x) (Grid.gridGenerators n 1)
  have h1 := hL _ _ φ c m hw hz
  have h2 := Grid.isLevel_totalAlexander H hn _ _ φ c m hw hz
  have e : ∀ y, (H.totalAlexander ∘ (Grid.gridGenerators n).symm) (Grid.gridGenerators n y) =
      H.totalAlexander y := fun y => congrArg H.totalAlexander (Equiv.symm_apply_apply _ y)
  erw [e x, e 1] at h2
  omega

/-- The signed differential in coordinates. -/
theorem signedDifferential_single_one {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    [Finite ↥(Tα ∩ Tβ)] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ))
    (x y : ↥G) : o.signedDifferential J P G (single x 1) y = o.signedCount J x y (P x y) := by
  classical
  have := Fintype.ofFinite ↥G
  unfold CoherentOrientation.signedDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · simp
  · exact fun z _ hz => Finsupp.single_eq_of_ne hz.symm
  · simp

/-- A blocked class with a signed disc keeps the level. -/
theorem eq_of_signedCount_ne_zero {D : PointedDiagram} {z : Finset D.Surface}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {L : D.Generator → ℤ} (hL : D.IsLevel z L) {x y : D.Generator}
    (h : o.signedCount J x y (IsBlockedClass D z x y) ≠ 0) : L x = L y := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, IsBlockedClass D z x y φ := by
    by_contra hno
    exact h (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hb => hno ⟨φ, hb⟩)
  have := hL x y φ 0 (fun _ => 0) (fun i => (hφ.2.1 i 0).2 rfl)
    fun p hp => (hφ.2.2 p hp 0).2 rfl
  simpa [sub_eq_zero] using this

open Classical in
/-- **The levels of the torus diagram are those of the complex of the decorations.**  If the torus
diagram of a knot counts signed rectangles, every generic property is shared by a path on which,
for every system and every level, the groups of the levels are those of the complex of the
decorations in the Alexander gradings, shifted by a constant. -/
theorem exists_lineGroup_addEquiv_markCells {n : ℕ} (G : Diagram n) (hn : n ≠ 0)
    [Subsingleton G.Component] (hj : ClassesJoin (Grid.torusDiagram G hn) (Grid.blackPoints G))
    (hrect : HasRectangleCounts G hn) (S : SignAssignment n) :
    ∃ A : AnalyticData (Grid.torusDiagram G hn), ∀ {P}, A.HoldsForGenericPath P → ∃ J, P J ∧
      ∀ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ (Grid.torusDiagram G hn).lower))
          (torus (range ∘ (Grid.torusDiagram G hn).upper)))
        (L : (Grid.torusDiagram G hn).Generator → ℤ),
        (Grid.torusDiagram G hn).IsLevel (Grid.blackPoints G) L → ∃ c : ℤ, ∀ b : ℤ,
          Nonempty (lineGroup (Grid.torusDiagram G hn) (Grid.blackPoints G) o J L (b + c) ≃+
            supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
              {x | G.alexander x = fun _ => (b : ℚ)} {x | G.alexander x = fun _ => (b : ℚ)}) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨A, hA⟩ := hrect
  refine ⟨A, fun {P} hP => ?_⟩
  obtain ⟨J, hPJ, hJ⟩ := hA hP
  refine ⟨J, hPJ, fun o L hL => ?_⟩
  obtain ⟨σ, hσ, hcount⟩ := hJ o
  obtain ⟨c, hc⟩ := exists_totalAlexander_add_eq G hn hj hL
  refine ⟨c, fun b => ?_⟩
  have := (Grid.torusDiagram G hn).finite_generator
  let δ := o.signedDifferential J (IsBlockedClass (Grid.torusDiagram G hn) (Grid.blackPoints G))
  let Dall : ((Grid.torusDiagram G hn).Generator →₀ ℤ) →ₗ[ℤ]
      ((Grid.torusDiagram G hn).Generator →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x => Finsupp.equivFunOnFinite.symm fun y =>
      o.signedCount J x y (IsBlockedClass (Grid.torusDiagram G hn) (Grid.blackPoints G) x y)
  have hDall : ∀ x y, Dall (single x 1) y = o.signedCount J x y
      (IsBlockedClass (Grid.torusDiagram G hn) (Grid.blackPoints G) x y) := fun x y => by
    simp [Dall]
  have hgroup : ∀ b, Nonempty (lineGroup (Grid.torusDiagram G hn) (Grid.blackPoints G) o J L b ≃+
      supportedHomology Dall {p | L p = b} {p | L p = b}) := fun b =>
    nonempty_quotient_addEquiv_supportedHomology Dall (δ {p | L p = b}) fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [Finsupp.mapDomain_add, map_add, hp, hq]
      | single x r =>
        rw [Finsupp.mapDomain_single, show single x.1 r = r • single x.1 (1 : ℤ) by simp,
          show single x r = r • single x (1 : ℤ) by simp, map_smul, map_smul,
          Finsupp.mapDomain_smul]
        refine congrArg (r • ·) (Finsupp.ext fun y => ?_)
        rw [hDall]
        by_cases hy : L y = b
        · rw [show y = ((⟨y, hy⟩ : ↥{p | L p = b}) : _) from rfl,
            Finsupp.mapDomain_apply Subtype.val_injective]
          exact (signedDifferential_single_one o J _ _ x ⟨y, hy⟩).symm
        · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)]
          by_contra h
          exact hy ((eq_of_signedCount_ne_zero hL h).symm.trans x.2)
  exact ⟨(hgroup (b + c)).some.trans (nonempty_supportedHomology_addEquiv_markCells G S σ hσ
    (Grid.gridGenerators n) Dall (fun x y => (hDall _ _).trans (hcount x y)) L hc b).some.symm⟩

end FarFloer.Signs

end
