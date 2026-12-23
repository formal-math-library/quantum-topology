/-
Ends of rectangles at the vertices, from those at the two infinite ends of the turned frames.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEitherFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexReread

/-!
# Ends at the four vertices

The turn carries the readings at the vertex `m` of the turned rectangle to those at the vertex
`m + 1`, so the homeomorphism of the spaces of rectangles carries ends at the one to ends at the
other.  Each vertex is at the infinite end `i` in one turned frame and at `-i` in the frame before,
of dual heights, one of which is at least a fifth; so gluing at the infinite ends gives the ends at
all four vertices (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsGluedEnd.of_cofinal`, `FloerAnalysis.IsGluedEnd.comp_homeomorph`: changes of
  the neighbourhoods and of the space.
* `FloerAnalysis.turnMap_comp_vertexTurn`: the turn moves the readings on by one vertex.
* `FloerAnalysis.isGluedEnd_vertexEndSet_of_turned`: one turn.
* `FloerAnalysis.isGluedEnd_vertexEndSet_first` to `…_last`: the four vertices from their frames.
-/

open Complex Set Metric Filter Topology HeegaardFloer
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-! ### Changes of the neighbourhoods -/

/-- A family of open sets cofinal with the neighbourhoods of an end gives the end. -/
theorem IsGluedEnd.of_cofinal {M : Type*} [TopologicalSpace M] {N N' : ℝ → Set M}
    (h : IsGluedEnd N') (hopen : ∀ ε, IsOpen (N ε))
    (hmono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε')
    (h₁ : ∀ ε > 0, ∃ ε' > 0, N' ε' ⊆ N ε) (h₂ : ∀ ε > 0, ∃ ε' > 0, N ε' ⊆ N' ε) :
    IsGluedEnd N where
  isOpen := hopen
  mono := hmono
  no_limit p := by
    obtain ⟨ε, hε, hp⟩ := h.no_limit p
    obtain ⟨ε', hε', hsub⟩ := h₂ ε hε
    exact ⟨ε', hε', hp.mono fun u hu hu' => hu (hsub hu')⟩
  exists_length := by
    obtain ⟨L, ε₀, hε₀, hcont, hlarge, hex, ε₁, hε₁, hinj⟩ := h.exists_length
    obtain ⟨e₀, he₀, hsub₀⟩ := h₂ ε₀ hε₀
    obtain ⟨e₁, he₁, hsub₁⟩ := h₂ ε₁ hε₁
    refine ⟨L, e₀, he₀, hcont.mono hsub₀, fun T => ?_, fun ε hε => ?_, e₁, he₁, hinj.mono hsub₁⟩
    · obtain ⟨ε, hε, hT⟩ := hlarge T
      obtain ⟨e, he, hsub⟩ := h₂ ε hε
      exact ⟨e, he, fun u hu => hT u (hsub hu)⟩
    · obtain ⟨e, he, hsub⟩ := h₁ ε hε
      obtain ⟨T, hT⟩ := hex e he
      exact ⟨T, fun g hg => (hT g hg).imp fun u hu => ⟨hsub hu.1, hu.2⟩⟩

/-- An end passes to a homeomorphic space. -/
theorem IsGluedEnd.comp_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {N : ℝ → Set B} (h : IsGluedEnd N) (e : A ≃ₜ B) : IsGluedEnd fun ε => e ⁻¹' N ε where
  isOpen ε := (h.isOpen ε).preimage e.continuous
  mono hε hle := preimage_mono (h.mono hε hle)
  no_limit p := by
    obtain ⟨ε, hε, hp⟩ := h.no_limit (e p)
    exact ⟨ε, hε, e.continuous.continuousAt.eventually hp⟩
  exists_length := by
    obtain ⟨L, ε₀, hε₀, hcont, hlarge, hex, ε₁, hε₁, hinj⟩ := h.exists_length
    refine ⟨L ∘ e, ε₀, hε₀, hcont.comp e.continuous.continuousOn (mapsTo_preimage _ _),
      fun T => ?_, fun ε hε => ?_, ε₁, hε₁, hinj.comp e.injective.injOn (mapsTo_preimage _ _)⟩
    · exact (hlarge T).imp fun ε hT => ⟨hT.1, fun u hu => hT.2 _ hu⟩
    · obtain ⟨T, hT⟩ := hex ε hε
      refine ⟨T, fun g hg => ?_⟩
      obtain ⟨u, hu, hL⟩ := hT g hg
      obtain ⟨a, rfl⟩ := e.surjective u
      exact ⟨a, hu, hL⟩

/-- **The turn moves the readings on by one vertex.** -/
theorem turnMap_comp_vertexTurn (m : Fin 4) {h : ℝ} (hh : 0 < h) :
    (turnMap (dualHeight h)).comp (vertexTurn m (dualHeight h)) = vertexTurn (m + 1) h := by
  have h4 := turnMap_four (dualHeight_pos hh)
  rw [dualHeight_dualHeight hh] at h4
  have h4' := turnMap_four hh
  fin_cases m
  · simp [vertexTurn, dualHeight_dualHeight hh]
  · simp [vertexTurn, dualHeight_dualHeight hh]
  · simpa [vertexTurn, dualHeight_dualHeight hh, ContinuousMap.comp_assoc] using h4'
  · simp [vertexTurn]

/-! ### Ends under the turn -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [MetricSpace X]
  [ChartedSpace E X] {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Ta Tb Tc Td : Set X} {x y z v : X} {k : RectangleClass Ta Tb Tc Td x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {D : C(closedBall (0 : ℂ) 1, X)}

/-- The neighbourhoods at a vertex are open in a space of rectangles. -/
theorem isOpen_vertexEndSet (m : Fin 4) (h₀ : ℝ) (U : C(closedBall (0 : ℂ) 1, X)) (ε : ℝ) :
    IsOpen (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) m h₀ U D ε) :=
  (isOpen_lt (continuous_height.sub continuous_const).abs continuous_const).inter
    (isOpen_isNearVertex (continuous_vertexRectangle m) (fun s t => stripPointIn s t) _ _ ε)

/-- Near heights have near dual heights. -/
theorem exists_forall_abs_dualHeight_sub_lt {h₀ : ℝ} (hh₀ : 0 < h₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ h, |h - h₀| < ε' → |dualHeight h - dualHeight h₀| < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1
    (contDiffOn_dualHeight.continuousOn.continuousAt (Ioi_mem_nhds hh₀)) ε hε
  exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun h hh => hd (hh.trans_le (min_le_left _ _))⟩

/-- **An end at a vertex of the turned rectangle is one at the next vertex.** -/
theorem isGluedEnd_vertexEndSet_of_turned (m : Fin 4) (hq : 0 < q.1)
    (h : IsGluedEnd (vertexEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) m
      (turnPair q).1 (turnPair q).2 D)) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) (m + 1)
      q.1 q.2 D) := by
  have hread : ∀ (p : ℝ × C(closedBall (0 : ℂ) 1, X)), 0 < p.1 → ∀ s t,
      (turnPair p).2 (rectangleReading m (turnPair p).1 s t) =
        p.2 (rectangleReading (m + 1) p.1 s t) := fun p hp s t => by
    rw [rectangleReading, rectangleReading, ← turnMap_comp_vertexTurn m hp]
    rfl
  refine (h.comp_homeomorph (turnHomeomorph k)).of_cofinal (isOpen_vertexEndSet _ _ _)
    (fun hε hle => vertexEndSet_subset_vertexEndSet (m + 1) hε hle) (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨ε', hε', hle, hd⟩ := exists_forall_abs_dualHeight_sub_lt (dualHeight_pos hq) hε
    refine ⟨ε', hε', fun a ha => ⟨?_, ?_⟩⟩
    · have h1 : |dualHeight (dualHeight a.1.1) - dualHeight (dualHeight q.1)| < ε := hd _ ha.1
      rwa [dualHeight_dualHeight (height_pos_of_mem a), dualHeight_dualHeight hq] at h1
    · have h2 := ha.2.mono hε' hle
      simp only [coe_turnHomeomorph, hread _ (height_pos_of_mem a), hread _ hq] at h2
      exact h2
  · obtain ⟨ε', hε', hle, hd⟩ := exists_forall_abs_dualHeight_sub_lt hq hε
    refine ⟨ε', hε', fun a ha => ⟨hd _ ha.1, ?_⟩⟩
    simp only [coe_turnHomeomorph, hread _ (height_pos_of_mem a), hread _ hq]
    exact ha.2.mono hε' hle

/-- **An end at `-i` in the frame is one at the first vertex.** -/
theorem isGluedEnd_vertexEndSet_zero_of_frame {u : C(closedBall (0 : ℂ) 1, X)} (hq : 0 < q.1)
    (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 0))
    (h : IsGluedEnd (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) true
      q.1 q.2 u)) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 0
      q.1 q.2 (Duality.halfTurn u)) := by
  have hn : Duality.halfTurn u (vertexPoint 2) = q.2 (rectangleVertex q.1 0) := by
    refine (congrArg u (Subtype.ext ?_)).trans hnode
    simp [vertexPoint, Duality.negDisk]
  exact h.of_cofinal (isOpen_vertexEndSet _ _ _)
    (fun hε hle => vertexEndSet_subset_vertexEndSet 0 hε hle)
    (fun ε hε => exists_frameEndSet_subset_vertexEndSet hq hn hε)
    fun ε hε => exists_vertexEndSet_subset_frameEndSet hq hn hε

/-! ### The four vertices -/

variable {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The first vertex** is at `-i` in the frame and at `i` in the turned one. -/
theorem isGluedEnd_vertexEndSet_first (hq : 0 < q.1)
    (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 0))
    (hlow : 1 / 5 ≤ q.1 → IsGluedEnd (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2)
      (fun a => a.1.1) true q.1 q.2 u))
    (hhigh : 1 / 5 ≤ dualHeight q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) false
      (turnPair q).1 (turnPair q).2 (Duality.halfTurn u))) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 0
      q.1 q.2 (Duality.halfTurn u)) :=
  (fifth_le_or_fifth_le_dualHeight hq).elim
    (fun h => isGluedEnd_vertexEndSet_zero_of_frame hq hnode (hlow h))
    fun h => isGluedEnd_vertexEndSet_of_turned 3 hq (hhigh h)

/-- The vertices of a turned rectangle. -/
theorem turnPair_rectangleVertex (m : Fin 4) {p : ℝ × C(closedBall (0 : ℂ) 1, X)} (hp : 0 < p.1) :
    (turnPair p).2 (rectangleVertex (turnPair p).1 m) = p.2 (rectangleVertex p.1 (m + 1)) := by
  have hI : ((vertexPoint 0 : closedBall (0 : ℂ) 1) : ℂ) = I := by simp [vertexPoint]
  show p.2 (turnMap (dualHeight p.1) (rectangleVertex (dualHeight p.1) m)) = _
  rw [← vertexTurn_I m (dualHeight_pos hp) hI, ← vertexTurn_I (m + 1) hp hI,
    ← turnMap_comp_vertexTurn m hp]
  rfl

/-- **The second vertex** is at `-i` in the turned frame and at `i` in the one turned twice. -/
theorem isGluedEnd_vertexEndSet_second (hq : 0 < q.1)
    (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 1))
    (hlow : 1 / 5 ≤ q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) => b.1.2)
      (fun b => b.1.1) false (turnPair (turnPair q)).1 (turnPair (turnPair q)).2
      (Duality.halfTurn u)))
    (hhigh : 1 / 5 ≤ dualHeight q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) true
      (turnPair q).1 (turnPair q).2 u)) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 1
      q.1 q.2 (Duality.halfTurn u)) := by
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  refine isGluedEnd_vertexEndSet_of_turned 0 hq ((fifth_le_or_fifth_le_dualHeight hq).elim
    (fun h => ?_) fun h => ?_)
  · exact isGluedEnd_vertexEndSet_of_turned 3 h1 (hlow h)
  · exact isGluedEnd_vertexEndSet_zero_of_frame h1
      (hnode.trans (turnPair_rectangleVertex 0 hq).symm) (hhigh h)

/-- **The third vertex** is at `-i` in the frame turned twice and at `i` in the one turned three
times. -/
theorem isGluedEnd_vertexEndSet_third (hq : 0 < q.1)
    (hnode : u (vertexPoint 0) = q.2 (rectangleVertex q.1 2))
    (hlow : 1 / 5 ≤ q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) => b.1.2)
      (fun b => b.1.1) true (turnPair (turnPair q)).1 (turnPair (turnPair q)).2 u))
    (hhigh : 1 / 5 ≤ dualHeight q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass k)))) => b.1.2) (fun b => b.1.1) false
      (turnPair (turnPair (turnPair q))).1 (turnPair (turnPair (turnPair q))).2
      (Duality.halfTurn u))) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 2
      q.1 q.2 (Duality.halfTurn u)) := by
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  have h2 : 0 < (turnPair (turnPair q)).1 := dualHeight_pos h1
  refine isGluedEnd_vertexEndSet_of_turned 1 hq (isGluedEnd_vertexEndSet_of_turned 0 h1
    ((fifth_le_or_fifth_le_dualHeight hq).elim (fun h => ?_) fun h => ?_))
  · exact isGluedEnd_vertexEndSet_zero_of_frame h2 (hnode.trans
      ((turnPair_rectangleVertex 1 hq).symm.trans (turnPair_rectangleVertex 0 h1).symm)) (hlow h)
  · exact isGluedEnd_vertexEndSet_of_turned 3 h2 (hhigh h)

/-- **The last vertex** is at `i` in the frame and at `-i` in the one turned three times. -/
theorem isGluedEnd_vertexEndSet_last (hq : 0 < q.1)
    (hnode : u (vertexPoint 2) = q.2 (rectangleVertex q.1 3))
    (hlow : 1 / 5 ≤ q.1 → IsGluedEnd (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2)
      (fun a => a.1.1) false q.1 q.2 u))
    (hhigh : 1 / 5 ≤ dualHeight q.1 → IsGluedEnd (frameEndSet
      (fun b : ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass k)))) => b.1.2) (fun b => b.1.1) true
      (turnPair (turnPair (turnPair q))).1 (turnPair (turnPair (turnPair q))).2
      (Duality.halfTurn u))) :
    IsGluedEnd (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 3
      q.1 q.2 u) := by
  refine (fifth_le_or_fifth_le_dualHeight hq).elim (fun h => hlow h) fun h => ?_
  have h1 : 0 < (turnPair q).1 := dualHeight_pos hq
  have h2 : 0 < (turnPair (turnPair q)).1 := dualHeight_pos h1
  have h3 : 0 < (turnPair (turnPair (turnPair q))).1 := dualHeight_pos h2
  have e := isGluedEnd_vertexEndSet_zero_of_frame h3 ?_ (hhigh h)
  · rw [Duality.halfTurn_halfTurn] at e
    exact isGluedEnd_vertexEndSet_of_turned 2 hq
      (isGluedEnd_vertexEndSet_of_turned 1 h1 (isGluedEnd_vertexEndSet_of_turned 0 h2 e))
  · refine ((congrArg u (Subtype.ext ?_)).trans hnode).trans ((turnPair_rectangleVertex 2 hq).symm
      |>.trans ((turnPair_rectangleVertex 1 h1).symm.trans (turnPair_rectangleVertex 0 h2).symm))
    simp [vertexPoint, Duality.negDisk]

end FloerAnalysis
