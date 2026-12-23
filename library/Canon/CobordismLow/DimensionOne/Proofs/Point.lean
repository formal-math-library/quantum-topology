import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# The point among the open bordisms

The positively framed point is the straight segment over the unit interval.  It has no compact
piece, and the restriction to topological simplices sends the point of the smooth model to it.

## Main results

* `CobordismLow.DimensionOne.openPoint`: the point as a vertex of the open bordisms.
* `CobordismLow.DimensionOne.toContBord_app_point`: it is the image of the point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

/-- The segment over the unit interval has no compact piece: its largest time in such a piece
would have neighbours with larger times. -/
theorem hasNoCompactPiece_point (l : ℕ) : HasNoCompactPiece (BordismFamily.point 1 l) := by
  intro s U hU hc
  by_contra hne
  obtain ⟨e, he, hmax⟩ := hc.exists_isMaxOn (Set.nonempty_iff_ne_empty.2 hne)
    (f := fun e : Canon.Bordism.Ambient 1 => e.2 0)
    ((continuous_apply 0).comp continuous_snd).continuousOn
  have hmem : ∀ x : Canon.Bordism.Ambient 1,
      x ∈ memberAt (BordismFamily.point 1 l) s ↔ x.1 = 0 ∧ ∀ i, x.2 i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun x => Set.ext_iff.1 BordismFamily.total_point (x, s)
  obtain ⟨he1, he2⟩ := (hmem e).1 he.2
  let γ : ℝ → Canon.Bordism.Ambient 1 := fun t => (0, fun _ => t)
  have hγ : Continuous γ := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hγe : γ (e.2 0) = e := Prod.ext he1.symm (funext fun i => by rw [Subsingleton.elim i 0])
  have hU' : U ∈ nhds (γ (e.2 0)) := hγe.symm ▸ hU.mem_nhds he.1
  have hnear : γ ⁻¹' U ∩ Set.Iio 1 ∈ nhds (e.2 0) :=
    Filter.inter_mem (hγ.continuousAt.preimage_mem_nhds hU') (Iio_mem_nhds (he2 0).2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnear
  have ht : e.2 0 + ε / 2 ∈ Metric.ball (e.2 0) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hle : e.2 0 + ε / 2 ≤ e.2 0 := hmax (a := γ (e.2 0 + ε / 2))
    ⟨(hball ht).1, (hmem _).2 ⟨rfl, fun _ => ⟨add_pos (he2 0).1 (half_pos hε), (hball ht).2⟩⟩⟩
  linarith

/-- The positively framed point, as a vertex of the open bordisms. -/
noncomputable def openPoint : (openBord.obj (Index.mk 1 0)) _⦋0⦌ :=
  ⟨Canon.PBordFr.point 1, hasNoCompactPiece_point 0⟩

/-- Restriction to topological simplices sends the point to the positively framed point. -/
theorem toContBord_app_point :
    (toContBord.app (Index.mk 1 0)).app (op ⦋0⦌) (PBordFrGamma.point 1) =
      (openBordι.app (Index.mk 1 0)).app (op ⦋0⦌) openPoint :=
  toOfDim_point 1

end CobordismLow.DimensionOne
