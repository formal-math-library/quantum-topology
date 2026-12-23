/-
Lemmas only: signed triangle maps of a move from signed ends, base systems and one triangle each.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TranslateMaps

/-!
# The signed triangle maps of a move

On the triple of a move there are, in any two generic sets and near the complex structure, good
paths at which the corner of the move is a cycle of some system.  With systems for the triangles
there the blocked triangle map of a regular family commutes with the blocked differentials, has
its entries on non-negative triangles that vanish at both kinds of marked points, and a unit
wherever one triangle is counted (Ozsváth and Szabó, Theorem 8.12 and Section 7.3, with signs).

## Main results

* `FarFloer.Signs.HasNearTriangleCounts`: one triangle on each pair near the complex structure.
* `FarFloer.Signs.hasSignedTriangleMaps_of_triple`: the maps of a move.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.Orientation
open FarFloer.ContactIndependence
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
  {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hbc : CurveFamily.Crosses b c}
  {hac : CurveFamily.Crosses a c} {h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅}

/-- For paths near the complex structure every generic set holds a family with one blocked
triangle through `θ` on each pair of `R`. -/
def HasNearTriangleCounts (z : Finset D.Surface)
    (Δ : MultiAnalyticData (moveTriple ha hb hc hab hbc hac h3))
    (θ : SymmetricProductSpace D.Surface D.d)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop) :
    Prop :=
  ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
    ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) Δ.marked
          Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ (x : (withCircles ha hb hab).Generator)
          (x' : (withCircles ha hc hac).Generator), R x.1 x'.1 →
            {u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
                x.1 θ x'.1, IsBlockedTriangle (withCircles ha hc hac) z a b c ψ ∧
              u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ}.ncard = 1

/-- **Signed triangle maps of a move.**  On an admissible triple whose third family is spanned by
the second, with joined generators of the two, let `θ` be a cycle of some system at some path near
the complex structure of each generic set, and for paths near it let every generic set hold a
family with one blocked
triangle through `θ` on each pair of `R`.  With signed ends and base systems there are signed
triangle maps with units on `R`. -/
theorem hasSignedTriangleMaps_of_triple (hends : HasSignedEnds) (hbase : HasBaseTriangleSystems)
    (hadm : (moveTriple ha hb hc hab hbc hac h3).IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
    (hspan : ∀ i, ∃ m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, (hb.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace D.Surface D.d) y'))
    (θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop)
    (Δ : MultiAnalyticData (moveTriple ha hb hc hab hbc hac h3))
    (hcycle : ∀ Good : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
        Prop, (Δ.pairData 1 2 (by decide)).HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∃ J ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J ∧ Good J ∧
        ∃ o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d) | (Δ.pairData 1 2 (by decide)).IsPath J}
            (torus (range ∘ b)) (torus (range ∘ c)),
          blockedDifferential (D := withCircles hb hc hbc) z o J (single θ 1) = 0)
    (hcount : HasNearTriangleCounts z Δ θ.1 R) :
    HasSignedTriangleMaps z ha hb hc hab hac θ.1 R := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨O, hO, hcount⟩ := hcount
  refine ⟨Δ.pairData 0 2 (by decide), Δ.pairData 0 1 (by decide),
    fun Good Good' hG hG' Near Near' hnear hnear' => ?_⟩
  have hO' := Filter.inter_mem hO (Filter.inter_mem (eventually_nhdsWithin_iff.1 hnear)
    (eventually_nhdsWithin_iff.1 hnear'))
  -- good paths in the generic sets, with the cycle at the middle one
  let P : Fin 2 → ∀ i j : Fin 3, i < j →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop :=
    fun k i j hij J => match k with
      | 0 => Δ.IsGoodPath 4 i j hij.ne J
      | 1 => (i = 0 → j = 1 → Good' J) ∧ (i = 0 → j = 2 → Good J)
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO' P fun k i j hij => by
    fin_cases k
    · exact Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) hij.ne
        (hadm.pair hij.ne)
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      · obtain ⟨U, hU, hd, hUP⟩ := hG'
        exact ⟨U, hU, hd, fun J hJ => ⟨fun _ _ => hUP J hJ, fun _ e => absurd e (by decide)⟩⟩
      · obtain ⟨U, hU, hd, hUP⟩ := hG
        exact ⟨U, hU, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hUP J hJ⟩⟩
      · obtain ⟨U, hU, hd, -⟩ := HS.holdsForGenericPath_of_forall (Δ.pairData 1 2 (by decide))
          (P := fun _ => True) fun _ => trivial
        exact ⟨U, hU, hd, fun J _ => ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
  obtain ⟨⟨ho₁, -, hn₁⟩, hp₁, hP₁⟩ := hJ 0 1 (by decide)
  obtain ⟨⟨ho₃, hn₃, -⟩, hp₃, hP₃⟩ := hJ 0 2 (by decide)
  obtain ⟨J₂, ho₂, hp₂, hgood₂, obc, hobc⟩ := hcycle _
    (Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num)
      (show (1 : Fin 3) ≠ 2 by decide) (hadm.pair _)) O hO
  let L : Fin 3 → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) := fun i j => if i = 1 ∧ j = 2 then J₂ else J i j
  obtain ⟨K, hK, hone⟩ := hcount _ ho₁ _ ho₂ _ ho₃ hp₁ hp₂ hp₃ (Δ.IsRegularFamily 4 L 0 1 2)
    (holdsForGenericTriangleFamily_isRegularFamily Δ (J := L) (by decide) (by decide) (by decide)
      hp₁ hp₂ hp₃)
  obtain ⟨Oab, Obc, Oac, 𝒦, G, h𝒦, ⟨base⟩⟩ := hbase 3 _ Δ 0 1 2 (by decide) (by decide)
    (by decide) (L 0 1) (L 1 2) (L 0 2) hp₁ hp₂ hp₃
  obtain ⟨-, T, hT, hfam⟩ := id hK
  refine ⟨J 0 2, J 0 1, hp₃, hp₁, (hP₃ 1).2 rfl rfl, (hP₁ 1).1 rfl rfl, hn₃ hp₃, hn₁ hp₁,
    fun oab => ?_⟩
  obtain ⟨o₁, o₂, o₃, h₁, h₂, ⟨o⟩⟩ := exists_triangleSystem_of_move ha hb hc hab hbc hac hspan
    hjoined (Δ.pairData 0 1 (by decide)) (Δ.pairData 1 2 (by decide))
    (Δ.pairData 0 2 (by decide)) base oab obc
  obtain ⟨hcomm, hunit⟩ := blockedTriangleMap_of_regular Δ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) hends hadm (z := z) hz (J := L) (hP₁ 0) hgood₂ (hP₃ 0) hK o
    (h𝒦 T K hT hfam) (θ := θ) ((LinearMap.congr_fun (h₂ z (L 1 2)) _).trans hobc)
  have : Finite ↥(torus (range ∘ a) ∩ torus (range ∘ c)) :=
    (withCircles ha hc hac).finite_generator
  refine ⟨o₃, blockedTriangleMap (D := withCircles ha hc hac) (a := a) (b := b) (c := c)
    z o K θ, fun x x' hxx => ?_, h₁ z (J 0 1) ▸ hcomm,
    fun x x' hR => hunit x x' (hone x x' hR)⟩
  obtain ⟨ψ, ⟨hμ, hw, hψz⟩, u, hu⟩ := exists_triangle_of_blockedTriangleMap_ne_zero hxx
  obtain ⟨f, hf, hnn, hmult⟩ :=
    HS.exists_nonneg_domain_of_mem_triangleModuli Δ (i := 0) (j := 1) (l := 2) hfam hu
  have off : ∀ {p : D.Surface} {r : Fin D.d → Circle → D.Surface}, (∀ k, p ∉ range (r k)) →
      p ∉ circleSet r := fun h hp => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact h k hk
  refine ⟨ψ, f, (hμ 0).2 rfl,
    fun p h₁' h₂' h₃' => (hmult p (off h₁') (off h₂') (off h₃') _).2 rfl, hf, ?_, hnn⟩
  rintro v (⟨i, rfl⟩ | hv)
  · exact (hw i _).1 ((hmult _ (ha.w_notMem i) (hb.w_notMem i) (hc.w_notMem i) _).2 rfl)
  · exact (hψz v hv _).1 ((hmult v (hz v hv).1 (hz v hv).2.1 (hz v hv).2.2 _).2 rfl)

end FarFloer.Signs

end
