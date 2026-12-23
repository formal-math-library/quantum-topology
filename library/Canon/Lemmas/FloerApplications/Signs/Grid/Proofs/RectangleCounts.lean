/-
Lemmas only: the torus diagram of a grid counts signed rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.TopLine
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.TorusSigns
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.Grid.HatComplexTilde
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex

/-!
# Signed rectangles on the torus diagram

Near the complex structure every empty rectangle has one orbit of discs, and generic paths come
as near to it as one likes.  So if on generic paths the discs of index one have signs and the
signed broken pairs of the classes of index two cancel, then every generic property is shared by a
path on which each orientation signs the rectangles so that squares anticommute and counts the
rectangles without markings (Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1, with signs).

## Main results

* `FarFloer.Signs.exists_eventually_and_of_holdsForGenericPath`: generic paths near a path.
* `FarFloer.Signs.exists_rectangleCounts`: the signed rectangles.
-/

noncomputable section

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Grid
open Grid (EmptyRectB State juxt)
open scoped Manifold ContDiff Topology

namespace FarFloer.Signs

/-- Two properties of generic paths and one of all paths near the complex structure are shared. -/
theorem exists_eventually_and_of_holdsForGenericPath {D : PointedDiagram}
    (A : NearlySymmetricData D)
    {P P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hP : A.HoldsForGenericPath P) (hP' : A.HoldsForGenericPath P')
    {Q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : ∀ᶠ K in 𝓝[{K | A.IsPath K}]
      complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), Q K) :
    ∃ J, A.IsPath J ∧ P J ∧ P' J ∧ Q J := by
  obtain ⟨G, -, hd, hGP⟩ := A.holdsForGenericPath_forall
    (P := fun b : Bool => if b then P else P') fun b => by cases b <;> assumption
  obtain ⟨F, hF⟩ := A.exists_isNearlySymmetric
  have hp : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 A.metric
  let p₀ : nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F} :=
    ⟨complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), hp,
      fun _ _ => ⟨hF.1, hp⟩⟩
  have hcl : p₀ ∈ closure G := hd p₀
  have ht : Tendsto (Subtype.val : nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal
      A.metric {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F} → _) (𝓝 p₀) (𝓝[{K | A.IsPath K}] p₀.1) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto _,
      Eventually.of_forall fun J => J.2.1⟩
  have hev : ∀ᶠ J in 𝓝 p₀, Q J.1 := ht.eventually hQ
  obtain ⟨J, hJQ, hJG⟩ := mem_closure_iff_nhds.1 hcl _ hev
  exact ⟨J.1, J.2.1, by simpa using hGP J hJG true, by simpa using hGP J hJG false, hJQ⟩

variable {n : ℕ}

/-- A class is blocked at the markings when it has index one and vanishes on the cells of them. -/
theorem isBlockedClass_blackPoints_iff (G : _root_.Grid.Diagram n) (hn : n ≠ 0) {x y : State n}
    {φ : GridClass n x y} {f : AngleTorus → ℤ}
    (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f) :
    IsBlockedClass (torusDiagram G hn) (blackPoints G) (gridGenerators n x) (gridGenerators n y) φ ↔
      IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 ∧
        ∀ p ∈ G.markCells, cellValue n f p = 0 := by
  classical
  obtain ⟨μ, hμ, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (torusDiagram G hn).isCurveFamily_lower (torusDiagram G hn).isCurveFamily_upper
    (torusDiagram G hn).crosses φ
  have hcell : ∀ a b : Fin n, (∀ m, IsClassMultiplicity (range ∘ horizontal n) (range ∘ vertical n)
      (squareCentre n a b) φ m ↔ m = 0) ↔ cellValue n f (a, b) = 0 := fun a b =>
    ⟨fun h => (h _).1 ((hf _ (squareCentre_notMem a b) _).2 rfl),
      fun h m => (hf _ (squareCentre_notMem a b) m).trans (by
        rw [show f (squareCentre n a b) = 0 from h, eq_comm])⟩
  refine ⟨fun ⟨h1, hw, hz⟩ => ⟨h1 μ hμ ▸ hμ, fun p hp => ?_⟩, fun ⟨h1, h0⟩ => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := p
    rcases hp with h | h <;> dsimp only at h <;> subst h
    · exact (hcell a _).1 (hz _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
    · exact (hcell a _).1 (hw a)
  · exact fun ν hν => (huniq ν hν).trans (huniq 1 h1).symm
  · exact fun i => (hcell i (G.O i)).2 (h0 (i, G.O i) (Or.inr rfl))
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hcell i (G.X i)).2 (h0 (i, G.X i) (Or.inl rfl))

open Classical in
/-- **Signed rectangles on the torus diagram.**  If on generic paths the orbits of index one have
signs and the signed broken pairs of each class of index two between different states cancel, then
every generic property is shared by a path on which every orientation signs the empty rectangles
so that squares anticommute and counts those free of markings. -/
theorem exists_rectangleCounts (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    (A : AnalyticData (torusDiagram G hn))
    (hA : A.marked = (range fun a : Fin n × Fin n => squareCentre n a.1 a.2 : Set AngleTorus))
    (hgen : A.HoldsForGenericPath fun
        (J : ℝ → ∀ p : SymmetricProductSpace AngleTorus n,
          TangentSpace 𝓘(ℝ, Fin n → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) p) =>
      ∀ o : CoherentOrientation
          {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n) | A.IsPath J}
          (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)),
        (∀ (x y : State n) (φ : GridClass n x y),
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) φ 1 →
          ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ horizontal n))
              (torus (range ∘ vertical n))
              (gridGenerators n x : SymmetricProductSpace AngleTorus n) (gridGenerators n y) φ,
            o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O = 1 ∨
              o.diskSign (x := gridGenerators n x) (y := gridGenerators n y) J φ O = -1) ∧
        ∀ (x z : State n) (χ : GridClass n x z), x ≠ z →
          IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) χ 2 →
          ∑ᶠ t : {t : Σ y, GridClass n x y × GridClass n y z //
              IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) t.2.1 1 ∧
                IsMaslovIndex (range ∘ horizontal n) (range ∘ vertical n) t.2.2 1 ∧
                juxtapose t.2.1 t.2.2 = χ},
            classCount o J t.1.2.1 * classCount o J t.1.2.2 = 0)
    {P : (ℝ → ∀ p : SymmetricProductSpace (torusDiagram G hn).Surface (torusDiagram G hn).d,
      TangentSpace 𝓘(ℝ, Fin (torusDiagram G hn).d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (torusDiagram G hn).d → ℂ) p) → Prop}
    (hP : A.HoldsForGenericPath P) :
    ∃ J, P J ∧ ∀ o : CoherentOrientation {J | A.IsPath J}
        (torus (range ∘ (torusDiagram G hn).lower)) (torus (range ∘ (torusDiagram G hn).upper)),
      ∃ σ : EmptyRectB n → ℤˣ,
        (∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
          r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
          juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
          σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) ∧
        ∀ x y, o.signedCount J (gridGenerators n x) (gridGenerators n y)
            (IsBlockedClass (torusDiagram G hn) (blackPoints G)
              (gridGenerators n x) (gridGenerators n y)) =
          ∑ r ∈ Finset.univ.filter
            (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y ∧ r.rect.Avoids G.markCells),
            (σ r : ℤ) := by
  obtain ⟨J, hJ, hPJ, hg, hone⟩ := exists_eventually_and_of_holdsForGenericPath
    A.toNearlySymmetricData hP hgen (eventually_ncard_rectangle_eq_one G hn A hA)
  refine ⟨J, hPJ, fun o => ?_⟩
  obtain ⟨hsign, hpairs⟩ := hg o
  obtain ⟨σ, hσ, hcount⟩ := exists_rectangleSigns G hn (o := o) hJ hone hsign hpairs
  refine ⟨σ, hσ, fun x y => ?_⟩
  refine (hcount x y G.markCells _ fun φ f hf => isBlockedClass_blackPoints_iff G hn hf).trans ?_
  refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun _ _ => rfl
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact Iff.rfl

end FarFloer.Signs

end
