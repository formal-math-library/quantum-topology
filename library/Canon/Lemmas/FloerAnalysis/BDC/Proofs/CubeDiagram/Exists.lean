import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeBeta
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeCut
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCarries
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCrosscut

/-!
# A system of kept squares gives one code for all resolutions

The cut squares of a system become strips of the code of a nice system, and crosscuts of the first
squares of the strips give, with the same choices, the same Heegaard diagrams as those of the
given squares.  So the code carries the double covers of all resolutions.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2
and Section 6.

## Main results

* `FloerAnalysis.BDC.exists_carriesResolutions_of_cubeSystem`: the code.
-/

noncomputable section

open Set Function Metric Manifold3 Diagram HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

/-- **A cube system gives a code that carries all resolutions.** -/
theorem exists_carriesResolutions_of_cubeSystem {E : PD} [Nonempty E.Crossing] (C : CubeSystem E) :
    ∃ (m g : ℕ) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
      (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
      (o : E.Crossing → Fin m × ZMod 4) (L k N : E.Crossing → ℕ),
      CarriesResolutions E hc P o L k N := by
  set H := C.diagram
  set K := C.squares
  obtain ⟨c, F, O, hkept, hbeta⟩ := K.exists_keeps K.cut
  obtain ⟨Y₀, _, _, ι₀, H₁, H₂, hd₀⟩ := C.isDiagram ∅ fun _ => false
  obtain ⟨a, b, w, m, edge, circ, P, pt, χ, arc, σ, ha, hb, hcode, hc, hgood, hadm, hmeet,
    hhand⟩ := K.exists_isSystemCode hkept (hbeta ∅ _ hd₀)
  choose o L k N hs h₁ h₂ using K.exists_strips hkept hcode hc hhand
  choose γ hR using fun x => exists_isResolution hcode.cells (hs x) hgood.sat
  have hcl : ∀ i, IsClosed (range fun u => uncurry a (i, u)) := fun i =>
    (isCompact_range (ha i).1.continuous).isClosed
  have hdisj : Pairwise fun i j => Disjoint (range fun u => uncurry a (i, u))
      (range fun u => uncurry a (j, u)) := fun i j hij => by
    show Disjoint (range (a i)) (range (a j))
    rw [(ha i).2, (ha j).2]
    exact H.alpha_disjoint hij
  -- the crossings of the strips on the circles of the squares
  have hpt₀ : ∀ x, pt (o x).1 = ((K.corner x).1 : H.surface) := fun x => by
    rw [← hcode.point (o x), h₁, (hkept.samePlaces _).1]
    rfl
  have hptk : ∀ x, pt (Gadget.pt hc (o x) (k x)) =
      ((K.frame.edgeStep false (K.corner x)).1 : H.surface) := fun x => by
    rw [← (hkept.samePlaces _).1, ← h₂ x]
    exact (hcode.point (Gadget.pos hc (o x) (k x))).symm
  have hcirc : ∀ x, circ ((o x).1, false) = K.circle x := fun x => by
    by_contra hne
    exact disjoint_left.1 (H.alpha_disjoint hne)
      ((ha _).2.subset (hcode.cells.readOff.circles (o x).1).1)
      ((hpt₀ x).symm ▸ K.corner_mem_circle x)
  have hkeptArc : ∀ x v, K.keptArc (γ x) x v =
      choicePart hc (o x) arc (L x) (k x) (1 / 2) (1 / 2) (!v) := fun x v => by
    have hL := (hs x).lt_right
    have hN := (hs x).one_le
    have hk' := (hs x).lt_left
    have e : H.curves.alpha (K.circle x) = range fun u => uncurry a (circ ((o x).1, false), u) := by
      rw [hcirc]
      exact (ha _).2.symm
    rw [CutSquares.keptArc, e]
    refine (hR x).connectedComponentIn_circle hcl hdisj ?_
    cases v
    · have := (hR x).pt_mem_choicePart (n := 0) (hs x).pos_pos
      rw [decide_eq_true (Or.inl rfl)] at this
      rw [cond_false, ← hpt₀ x]
      exact this
    · have := (hR x).pt_mem_choicePart (n := k x) (by omega)
      rw [decide_eq_false (by omega)] at this
      rw [cond_true, ← hptk x]
      exact this
  have hcuts := fun x => K.cut_mem_of_isResolution hkept hcode (hR x) (h₁ x) (h₂ x)
  have hmove : ∀ (S : Finset E.Crossing) (s : E.State) {Y : Type} [TopologicalSpace Y]
      [T2Space Y] {ι : H.surface → Y} {H₁ H₂ : Set Y},
      K.IsDiagram K.cut H.curves.beta S s ι H₁ H₂ → K.IsDiagram γ c.beta S s ι H₁ H₂ :=
    fun S s Y _ _ ι H₁ H₂ hd => K.isDiagram_of_cuts (fun x => (hR x).continuousOn)
      (fun x => (hR x).injOn) (fun x => (hcuts x).1) (fun x => (hcuts x).2.1)
      (fun x => (hcuts x).2.2) (hbeta S s hd)
  have hrb : ∀ i, c.beta i = range fun u => uncurry b (i, u) := fun i => (hb i).symm
  refine ⟨m, _, edge, circ, hc, P, o, L, k, N,
    carriesResolutions_of_isResolution (b := uncurry b) hR
      (fun x y e => K.circle_injective (by rw [← hcirc x, ← hcirc y]; exact e))
      hgood hadm hmeet hcl hdisj (K.resolved γ) (fun S s i hi => ?_) (fun S s x hx => ?_)
      (fun S s => ?_) fun S s R hres o' n Lk hLk => ?_⟩
  · rw [K.resolved_of_forall_ne fun x hx => hcirc x ▸ hi x hx]
    exact (ha i).2.symm
  · rw [hcirc, K.resolved_circle hx, hkeptArc]
  · obtain ⟨Y, _, _, ι, H₁, H₂, hd⟩ := C.isDiagram S s
    obtain ⟨hι, hr, a₀, b₀, hd', hra, hrb'⟩ := hmove S s hd
    exact ⟨Y, _, ‹T2Space Y›, ι, H₁, H₂, a₀, b₀, hι, hr, hd', hra, fun i => by rw [hrb', hrb]⟩
  · obtain ⟨Y, _, _, π, ι, H₁, H₂, hπ, hd⟩ := C.cover S s R hres o' Lk hLk
    obtain ⟨hι, hr, a₀, b₀, hd', hra, hrb'⟩ := hmove S s hd
    exact ⟨Y, _, ‹T2Space Y›, π, ι, H₁, H₂, a₀, b₀, hπ, hι, hr, hd', hra,
      fun i => by rw [hrb', hrb]⟩

end FloerAnalysis.BDC

end
