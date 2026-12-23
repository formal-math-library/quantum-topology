/-
Lemmas only: systems for the triangles of a move of a marked diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Systems for the triangles of a move

On the surface of a pointed diagram let three families of circles form the triple of a move.  Given
systems of the first two pairs for some data there, some systems with the same blocked counts carry
a system for triangles with one of the third pair, as soon as some systems for all tamed paths do.

## Main results

* `FarFloer.Signs.exists_triangleSystem_of_move`: the systems.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
  FloerAnalysis.Orientation FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section

variable {D : PointedDiagram} {z : Finset D.Surface} {A : AnalyticData D}

/-- The paths of the data are joined in them. -/
theorem exists_joiningPath_of_isPath
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ {J | A.IsPath J}) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧
        K 1 = J₁ := by
  obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
    (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
    hK0 _ (by norm_num), hK1 _ (by norm_num)⟩

/-- Systems that agree where the multiplicities at the basepoints are equal have equal blocked
counts. -/
theorem blockedDifferential_congr
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {o o' : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    (h : ∀ ⦃x y : D.Generator⦄
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (F : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F → (∀ i j, F (D.w i) = F (D.w j)) →
        HasSignRatio o o' φ 1)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    blockedDifferential z o' J = blockedDifferential z o J := by
  refine congrArg (linearCombination ℤ) (funext fun x => finsum_congr fun y => ?_)
  congr 1
  refine signedCount_congr J fun φ hφ => ?_
  obtain ⟨F, hF⟩ := exists_isDomain φ
  have h0 : ∀ i, F (D.w i) = 0 := fun i =>
    ((hF _ (D.w_notMem i) 0).1 ((hφ.2.1 i 0).2 rfl)).symm
  exact h φ F hF fun i j => by rw [h0 i, h0 j]

end

variable {D : PointedDiagram} {a b c : Fin D.d → Circle → D.Surface}

/-- **Systems for the triangles of a move.**  Let the circles of `c` be combinations of those of
`b` for all maps to the circle and the generators of these families be joined.  If some systems
for all tamed paths carry a system for triangles, then for all systems of the first two pairs some
with the same blocked counts do, with a system of the third pair. -/
theorem exists_triangleSystem_of_move (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hspan : ∀ i, ∃ m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, (hb.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace D.Surface D.d) y'))
    (Aab : AnalyticData (withCircles ha hb hab)) (Abc : AnalyticData (withCircles hb hc hbc))
    (Aac : AnalyticData (withCircles ha hc hac))
    {Oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
      (torus (range ∘ a)) (torus (range ∘ b))}
    {Obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
      (torus (range ∘ b)) (torus (range ∘ c))}
    {Oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
      (torus (range ∘ a)) (torus (range ∘ c))}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (O : TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G)
    (oab : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation {K | Aab.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
      (obc' : CoherentOrientation {K | Abc.IsPath K} (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation {K | Aac.IsPath K} (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ (z : Finset D.Surface) J, blockedDifferential (D := withCircles ha hb hab) z oab' J =
        blockedDifferential (D := withCircles ha hb hab) z oab J) ∧
      (∀ (z : Finset D.Surface) J, blockedDifferential (D := withCircles hb hc hbc) z obc' J =
        blockedDifferential (D := withCircles hb hc hbc) z obc J) ∧
      Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) := by
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    rcases Nat.lt_or_ge D.d 2 with h | h
    · have h1 : D.d = 1 := by have := D.d_pos; omega
      exact Or.inr ⟨h1, D.genus_le_one h1⟩
    · exact Or.inl h
  obtain ⟨oab', obc', oac, h₁, h₂, ho⟩ := exists_triangleSystem D.isOfType hd
    (withCircles ha hb hab).isCurveFamily_lower (withCircles ha hb hab).isCurveFamily_upper
    (withCircles hb hc hbc).isCurveFamily_upper hab hbc hac
    (withCircles ha hb hab).contMDiff_lower (withCircles ha hb hab).contMDiff_upper
    (withCircles hb hc hbc).contMDiff_upper hspan hjoined (p := D.w)
    (fun i => ⟨fun h => h.elim (ha.w_notMem i) (hb.w_notMem i),
      fun h => h.elim (hb.w_notMem i) (hc.w_notMem i)⟩)
    (fun q hq => (hb.component q hq).exists)
    (𝒥ab := {K | Aab.IsPath K}) (𝒥bc := {K | Abc.IsPath K}) (𝒥ac := {K | Aac.IsPath K})
    (fun _ h => isTamedPath_of_isPath h) (fun _ h => isTamedPath_of_isPath h)
    (fun _ h => isTamedPath_of_isPath h)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    Aab.toNearlySymmetricData.isPath_complexStructurePath
    Abc.toNearlySymmetricData.isPath_complexStructurePath O oab obc
  exact ⟨oab', obc', oac, fun _ J => blockedDifferential_congr h₁ J,
    fun _ J => blockedDifferential_congr h₂ J, ho⟩

end FarFloer.Signs

end
