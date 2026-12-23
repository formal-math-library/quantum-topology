/-
The complex over states of a marked diagram from the graded cube of a larger diagram.
-/
import Canon.Lemmas.Diagram.FaceExtension.Dependent
import Canon.Lemmas.FloerAnalysis.BDC.CubeSquares
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.StateCubeFace
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.TwinFace

/-!
# The cube of the twins of an extended diagram

A marked diagram is a face of a connected diagram whose crossings vary and depend on each other,
and this diagram is a face of the diagram of its twins, whose crossings smoothed off the face as
a base state prescribes leave the marked diagram.  So if the diagrams without free circles carry
complexes over their states that are graded cubes, and the states with the bits of a base state
off such a face carry the hat Floer homology of the double covers branched along `B`, then the
marked diagram has a complex over states for `B`.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3.

## Main results

* `FloerAnalysis.BDC.hasStateCube_of_isGradedCube`.
-/

open Set Metric Manifold3 Diagram KhovanovB HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open Rigidity (IsGradedCube)
open CubeSquares (cubeMap cubeMap_eq)
open PD (Twins toggle)

universe u

variable {E₀ E : PD} (T : Twins E₀ E)

/-- The state of the face at a knob. -/
theorem state_faceModes_knob (s : E₀.State) (c : E₀.Crossing) (k : Fin 4) :
    T.state (Twins.faceModes s) (T.knob c k) =
      if k = 1 then s c else T.state (fun _ => 1) (T.knob c k) := by
  rw [T.state_knob, T.state_knob]
  unfold Twins.faceModes
  fin_cases k <;> rcases s c with _ | _ <;> decide

/-- The states of the face of twins, as an embedding of the states. -/
def faceEmbedding : E₀.State ↪o E.State :=
  OrderEmbedding.ofMapLEIff (fun s => T.state (Twins.faceModes s)) fun s t => by
    constructor
    · intro h c
      simpa [state_faceModes_knob] using h (T.knob c 1)
    · intro h e
      obtain ⟨⟨c, k⟩, rfl⟩ := T.knob_bijective.2 e
      change T.state _ (T.knob c k) ≤ T.state _ (T.knob c k)
      rw [state_faceModes_knob, state_faceModes_knob]
      split
      exacts [h c, le_rfl]

/-- The face is cut out by the bits of the base state off the knobs. -/
theorem image_faceEmbedding {D : PD} (F : PD.FaceMap D E₀) :
    faceEmbedding T '' range F.ext =
      {v | ∀ e, e ∉ range (fun c => T.knob (F.cr c) 1) → v e = T.state (fun _ => 1) e} := by
  ext v
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩ e he
    obtain ⟨⟨c, k⟩, rfl⟩ := T.knob_bijective.2 e
    change T.state (Twins.faceModes (F.ext s)) (T.knob c k) = T.state (fun _ => 1) (T.knob c k)
    rw [state_faceModes_knob]
    split_ifs with hk
    · subst hk
      have hc : c ∉ range F.cr := fun ⟨d, hd⟩ => he ⟨d, congrArg (T.knob · 1) hd⟩
      rw [F.ext_of_notMem s hc, T.state_knob]
      decide
    · rfl
  · intro hv
    refine ⟨F.ext fun c => v (T.knob (F.cr c) 1), ⟨_, rfl⟩, funext fun e => ?_⟩
    obtain ⟨⟨c, k⟩, rfl⟩ := T.knob_bijective.2 e
    change T.state (Twins.faceModes _) (T.knob c k) = v (T.knob c k)
    rw [state_faceModes_knob]
    have key : (k = 1 → c ∉ range F.cr) → v (T.knob c k) = T.state (fun _ => 1) (T.knob c k) := by
      refine fun h => hv _ fun ⟨d, hd⟩ => ?_
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.knob_bijective.1 (show
        Function.uncurry T.knob (F.cr d, 1) = Function.uncurry T.knob (c, k) from hd))
      exact h rfl ⟨d, rfl⟩
    split_ifs with hk
    · subst hk
      by_cases hc : c ∈ range F.cr
      · obtain ⟨d, rfl⟩ := hc
        rw [F.ext_cr]
      · rw [F.ext_of_notMem _ hc, key fun _ => hc, T.state_knob]
        decide
    · exact (key fun h => absurd h hk).symm

/-- The states of the face are a subcube. -/
theorem ordConnected_range_faceEmbedding : (range (faceEmbedding T)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ v ⟨h₁, h₂⟩
  refine ⟨fun c => v (T.knob c 1), funext fun e => ?_⟩
  obtain ⟨⟨c, k⟩, rfl⟩ := T.knob_bijective.2 e
  change T.state (Twins.faceModes _) (T.knob c k) = v (T.knob c k)
  rw [state_faceModes_knob]
  split_ifs with hk
  · rw [hk]
  · have h₁' : T.state (Twins.faceModes s) (T.knob c k) ≤ v (T.knob c k) := h₁ _
    have h₂' : v (T.knob c k) ≤ T.state (Twins.faceModes t) (T.knob c k) := h₂ _
    rw [state_faceModes_knob, if_neg hk] at h₁' h₂'
    exact le_antisymm h₁' h₂'

/-- An edge of the face is an edge. -/
theorem toggle_faceEmbedding {s : E₀.State} {c : E₀.Crossing} (hc : s c = false) :
    toggle (faceEmbedding T s) (T.knob c 1) = faceEmbedding T (toggle s c) :=
  T.toggle_state_faceModes hc

/-- **A complex over states from graded cubes.**  If every diagram without free circles, connected
and with a crossing, carries a complex over its states with the properties of a graded cube, in
which the states with the bits of a base state off a face that smooths to the diagram carry the
hat homology of the double covers branched along `B`, then the marked diagram has a complex over
states for `B`. -/
theorem hasStateCube_of_isGradedCube {D : PD} (p : D.Edge)
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hcube : ∀ E : PD, E.loops = 0 → E.IsConnected → 0 < E.numCrossings →
      ∃ (X : Type) (_ : Finite X) (pos : X → E.State)
        (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (hd : d ∘ₗ d = 0)
        (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
        (part : ∀ s, ℤ → Submodule (ZMod 2) (differentialHomology (CubeComplex.part pos d {s}))),
        IsGradedCube part (cubeMap hmono hd) ∧
        ∀ (cr : D.Crossing → E.Crossing) (base : E.State), PD.SmoothsTo E D cr base →
          ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
            (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsDoubleBranchedCover π B →
            IsHatHomology Y (differentialHomology
              (CubeComplex.part pos d {v | ∀ e, e ∉ range cr → v e = base e}))) :
    HasStateCube.{u} D p B := by
  obtain ⟨D₁, E₀, f, g, q, k₁, -, -, -, -, -, -, hq, -, hl, hconn, hv, hdep, -, hsf, hsg⟩ :=
    D.exists_faceExtension_dependent p
  obtain ⟨E, T, hlE, hjE, hknobs, hknob, hsT⟩ := E₀.exists_twins hv
  have hJ : ∀ a b, E₀.Joined a b := fun a b => E₀.joined_of_isConnected hconn a b
  have hconnE : E.IsConnected :=
    E.isConnected_of_joined (hlE.trans hl) (T.knob (g.cr k₁) 1) (hjE hJ)
  obtain ⟨X, _, pos, d, hd, hmono, part, hgr, hY⟩ :=
    hcube E (hlE.trans hl) hconnE (Fin.pos (T.knob (g.cr k₁) 1))
  obtain ⟨Ψ, hΨ⟩ := hgr.exists_reducedEquiv_face T hknobs hknob hl hJ hdep (hv (g.cr k₁))
    (E₀.edgeOf (g.cr q.1, q.2))
  have hstep : ∀ (s : E₀.State) (c : E₀.Crossing), s c = false →
      KhovanovPage.height E (faceEmbedding T (Function.update s c true)) =
        KhovanovPage.height E (faceEmbedding T s) + 1 := fun s c hc => by
    rw [← PD.toggle_of_false hc, ← toggle_faceEmbedding T hc]
    refine CubeSquares.height_toggle ?_
    change T.state _ (T.knob c 1) = false
    rw [state_faceModes_knob, if_pos rfl, hc]
  have hq' : ∀ s, E₀.dartCircle ((f.trans g).ext s) (g.cr q.1, q.2) =
      (f.trans g).circMap s (D.circleOf s p) := by
    intro s
    obtain ⟨a, ha⟩ := D.circleAt_surjective s (D.circleOf s p)
    have hs : (f.trans g).ext s = g.ext (f.ext s) := f.extState_comp g s
    have hpt : (f.trans g).pt a = g.pt (f.pt a) := by rcases a with d | l <;> rfl
    have e := congrArg (g.circMap (f.ext s)) (hq s)
    rw [← ha, f.circMap_circleAt, g.circMap_dartCircle, g.circMap_circleAt] at e
    rw [← ha, (f.trans g).circMap_circleAt, hpt]
    change E₀.circleAt _ (Sum.inl (g.cr q.1, q.2)) = _
    rw [hs]
    exact e
  have hsmooth : PD.SmoothsTo E D (fun c => T.knob ((f.trans g).cr c) 1) (T.state fun _ => 1) := by
    refine hsT.trans (hsg.trans hsf fun _ _ => rfl) fun e _ => ?_
    rw [T.state_knob]
    rfl
  have := ordConnected_range_faceEmbedding T
  refine hasStateCube_of_embedding (faceEmbedding T) (f.trans g) hq' hd hmono hstep
    (fun s => Ψ ((f.trans g).ext s)) (fun s c hc hh a y => ?_) fun Y _ _ π hπ => ?_
  · have hc' : (f.trans g).ext s ((f.trans g).cr c) = false := ((f.trans g).ext_cr s c).trans hc
    have key : ∀ t, t = toggle ((f.trans g).ext s) ((f.trans g).cr c) →
        ∀ (hh : KhovanovPage.height E (faceEmbedding T t) =
            KhovanovPage.height E (faceEmbedding T ((f.trans g).ext s)) + 1)
          (y : {y : ReducedState E₀ (E₀.edgeOf (g.cr q.1, q.2)) // y.1.state = t}),
          Ψ t (CubePage.edgeMap hmono KhovanovPage.height_strictMono hh hd a) y =
            ∑ x : {x : ReducedState E₀ (E₀.edgeOf (g.cr q.1, q.2)) //
                x.1.state = (f.trans g).ext s},
              Ψ ((f.trans g).ext s) a x *
                ((edgeIncidence mulCoeff comulCoeff E₀ ((f.trans g).cr c) x.1.1 y.1.1 : ℤ) :
                  ZMod 2) := by
      rintro t rfl hh y
      rw [← cubeMap_eq hmono hd hh]
      exact hΨ _ _ hc' a y
    exact key _ (by rw [PD.FaceMap.ext_update, PD.toggle_of_false hc']) hh y
  · rw [image_faceEmbedding]
    exact hY _ _ hsmooth Y π hπ

end FloerAnalysis.BDC

end
