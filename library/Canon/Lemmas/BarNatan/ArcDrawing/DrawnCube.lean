/-
The cube of a drawn tangle diagram lies over the abstract cube.
-/
import Canon.BarNatan.Bracket.DrawnBracket
import Canon.Lemmas.BarNatan.ArcDrawing.CrossingPoints
import Canon.Lemmas.BarNatan.ArcDrawing.Forget
import Canon.Lemmas.BarNatan.ArcDrawing.Saddle
import Canon.Lemmas.BarNatan.Assembly.PieceRenaming
import Canon.Lemmas.BarNatan.RenamingCoherence

/-!
# The cube of a drawn tangle diagram

If one forgets how the smoothings of a drawn tangle diagram lie in the disc and how the surfaces
between them lie in the cylinder, they become the smoothings and cobordisms of the abstract cube.

## Main definitions and results

* `RefinedNotions.isUnderlying_crossingSurface`: one crossing.
* `RefinedNotions.ArcPicture.stateIso`: the smoothings.
* `RefinedNotions.ArcPicture.forget_map_cobordism`: the surfaces between them.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions

/-- A square of renamings that ends in renamed cobordisms. -/
theorem comp_ofIso_trans_symm {k : ℕ} {O O' Q Q' R R' : Smoothing k} {a : O.Iso Q} {a' : O'.Iso Q'}
    {m : R.Iso Q} {m' : R'.Iso Q'} {M : Cobordism O O'} {N : Cobordism R R'}
    (h : (Cobordism.ofIso a).comp (N.transport m m') = M.comp (Cobordism.ofIso a')) :
    M.comp (Cobordism.ofIso (a'.trans m'.symm)) =
      (Cobordism.ofIso (a.trans m.symm)).comp N := by
  rw [← Cobordism.ofIso_trans, ← Cobordism.ofIso_trans, ← Cobordism.comp_assoc, ← h,
    Cobordism.comp_assoc, Cobordism.comp_assoc, Cobordism.ofIso_comp_eq_comp_ofIso m.symm m'.symm]
  rw [Cobordism.transport_transport, Smoothing.Iso.trans_symm, Smoothing.Iso.trans_symm,
    Cobordism.transport_refl]

/-- **The curve of a smoothing of a crossing** is that smoothing. -/
def crossingIso (o b : Bool) : (crossingSmoothing o b).Iso
    (smoothing (strictMono_arg_markedPoint 4) (isSmoothing_crossingCurve o b)) :=
  (nonempty_iso_smoothing_hyperbola _ re_markedPoint_four_pos_iff im_markedPoint_four_pos_iff
    (by rcases crossingParameter_eq_or o b with h | h <;> rw [h] <;> norm_num [abs_lt])
    (isSmoothing_crossingCurve o b) (by
      unfold crossingParameter
      split_ifs with h
      exacts [Or.inl ⟨by norm_num, h⟩, Or.inr ⟨by norm_num, h⟩])).some

/-- **The surface between two smoothings of a crossing** is the product cobordism or the saddle. -/
theorem isUnderlying_crossingSurface (o b b' : Bool) :
    IsUnderlying _ (isSmoothing_crossingCurve o b) (isSmoothing_crossingCurve o b')
      (crossingSurface o b b')
      ((crossingCob o b b').transport (crossingIso o b) (crossingIso o b')) := by
  rcases eq_or_ne b' b with rfl | h
  · have h : ∀ o b, crossingCob o b b = Cobordism.id (crossingSmoothing o b) := by decide
    rw [h, Cobordism.transport_id, crossingSurface_self]
    exact isUnderlying_curtain
  · obtain rfl : b' = !b := by
      revert b b'
      decide
    set c := crossingLevel o b !b with hc
    have hmono : Monotone fun t : ℝ => Real.smoothTransition (2 * t - 1 / 2) := fun x y h =>
      Real.smoothTransition.monotone (by linarith)
    have hm : Monotone c ∨ Antitone c := by
      have h : c = fun t => Real.smoothTransition (2 * t - 1 / 2) *
          (crossingParameter o b - crossingParameter o !b) + crossingParameter o !b :=
        funext (crossingLevel_eq o b !b)
      rw [h]
      exact (le_total 0 _).imp (fun h => (hmono.mul_const h).add_const _)
        fun h => (hmono.mul_const_of_nonpos h).add_const _
    have h0 : c 0 = crossingParameter o !b := crossingLevel_of_le _ _ _ (by norm_num)
    have h1 : c 1 = crossingParameter o b := crossingLevel_of_ge _ _ _ (by norm_num)
    have h01 : c 0 * c 1 ≤ 0 := by
      rw [h0, h1]
      cases o <;> cases b <;> norm_num [crossingParameter]
    have key : ∀ x y, c 0 = x → c 1 = y → ∀ (hS : IsSmoothing (range (markedPoint 4)) (hyperbola y))
        (hS' : IsSmoothing (range (markedPoint 4)) (hyperbola x)),
        IsCobordism (range (markedPoint 4)) (hyperbola x) (hyperbola y) (saddleSurface c) →
        ∀ (a : (crossingSmoothing o b).Iso (smoothing (strictMono_arg_markedPoint 4) hS))
          (a' : (crossingSmoothing o !b).Iso (smoothing (strictMono_arg_markedPoint 4) hS')),
        IsUnderlying _ hS hS' (saddleSurface c) ((crossingCob o b !b).transport a a') := by
      rintro _ _ rfl rfl hS hS' hC a a'
      exact isUnderlying_saddleSurface _ (contDiff_crossingLevel o b !b).continuous
        (abs_crossingLevel_lt o b !b) h01 (hm.imp (·.monotoneOn _) (·.antitoneOn _)) hC a a'
    exact key _ _ h0 h1 _ _ (isCobordism_crossingSurface o b !b) _ _

namespace ArcPicture

variable {k : ℕ} {p : Fin k → ℂ} {T : TangleDiagram k} {P : ArcPicture (fun _ : T.Crossing => 4) p}
  (hP : P.IsPictureOf T.arcs)

/-- **The smoothing of a drawn tangle diagram** in a state is the abstract one, with other names for
the loops. -/
def stateIso (σ : T.State) :
    (P.curveSmoothing fun c => isSmoothing_crossingCurve (T.oddOver c) (σ c)).Iso (T.smoothing σ) :=
  (placeIso hP _ T.isRegions.1).trans
    (T.arcs.mapIso fun c => crossingIso (T.oddOver c) (σ c)).symm

/-- **The surface between two smoothings** of a drawn tangle diagram is the abstract one. -/
theorem forget_map_cobordism (σ σ' : T.State) :
    (forget P.strictMono_arg rfl).map (P.cobordism T.oddOver σ σ') ≫
        Cob3.homMk (Cobordism.ofIso (stateIso hP σ')) =
      Cob3.homMk (Cobordism.ofIso (stateIso hP σ)) ≫ Cob3.homMk (T.cubeCob σ σ') := by
  refine comp_ofIso_trans_symm (Eq.trans (congrArg _ ?_) (ofIso_placeIso_comp_map hP T.isRegions.1
    (fun c => isCobordism_crossingSurface (T.oddOver c) (σ c) (σ' c))
    (fun c => isUnderlying_crossingSurface (T.oddOver c) (σ c) (σ' c))
    ((forget_map_homMk_eq_iff P.strictMono_arg rfl (S := P.smoothing T.oddOver σ)
      (S' := P.smoothing T.oddOver σ')).1 rfl)))
  exact (ArcDiagram.map_transport ..).symm

end ArcPicture

end RefinedNotions
