/-
Homeomorphisms that act trivially on the fundamental group, seen off a fixed point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Surface.ClosedOriented

/-!
# Trivial action on the fundamental group off a fixed point

Let a homeomorphism of a closed surface of genus at least two fix the point `p`, the point `x` and
a path between them, and act trivially on the fundamental group at `x`.  It is isotopic to the
identity, the track of `p` is null-homotopic as the fundamental group has trivial centre, so the
isotopy can fix `p`, and on the surface without `p` the homeomorphism acts by a conjugation.

## Main results

* `Surface.GenusTwo.exists_conj_of_mapOfEq_eq`
-/

open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)
open Homeomorph (IsotopicThrough fixing)

noncomputable section

namespace Surface.GenusTwo

/-- A homeomorphism of a closed surface of genus at least two that fixes a path from `x` to `p`
and acts trivially on the fundamental group at `x` acts by a conjugation on the fundamental group
at `x` of the surface without `p`. -/
theorem exists_conj_of_mapOfEq_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 2 ≤ g) (f : S ≃ₜ S) {p : S} (hp : f p = p)
    {x : ({p}ᶜ : Set S)} (hx : f x = x) (w : Path (x : S) p) (hw : ∀ t, f (w t) = w t)
    (h : ∀ a : FundamentalGroup S x, FundamentalGroup.mapOfEq (f : C(S, S)) hx a = a)
    (F : C(({p}ᶜ : Set S), ({p}ᶜ : Set S))) (hF : ∀ y, (F y : S) = f y) (hFx : F x = x) :
    ∃ d, ∀ c, FundamentalGroup.mapOfEq F hFx c = d * c * d⁻¹ := by
  -- `f` is isotopic to the identity
  have hinner : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl (x : S)).cast hx rfl) (FundamentalGroup.map (f : C(S, S)) x a) =
        MulAut.conj (1 : FundamentalGroup S x) a := fun a => by
    rw [map_one, MulAut.one_apply]
    refine Eq.trans ?_ (h a)
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    have key : ∀ (z : S) (e : z = x) (r : Path z z),
        (pathClass ((Path.refl (x : S)).cast e rfl).symm).trans
          ((pathClass r).trans (pathClass ((Path.refl (x : S)).cast e rfl))) =
        (pathClass r).cast e.symm e.symm := by
      rintro _ rfl r
      simp
    rw [show FundamentalGroup.map (f : C(S, S)) (x : S) (pathClass r) =
        fromPath (pathClass (r.map (f : C(S, S)).continuous)) from rfl,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, FundamentalGroup.mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact key _ hx _
  have hiso := Sg.isOfType.isotopicThrough_one_of_conj (by omega) f _ 1 hinner
  obtain ⟨K, hK, hKG, hK0, hK1, q, hq⟩ := Surface.exists_track_of_isotopicThrough_one hiso hp
  let H : ContinuousMap.Homotopy (ContinuousMap.id S) (f : C(S, S)) :=
    ⟨⟨fun z => K z.1 z.2, hK⟩, fun y => by simp [hK0], fun y => by simp [hK1]⟩
  let qx : Path (x : S) x := (H.evalAt (x : S)).cast rfl hx.symm
  -- the track of `x` is central, hence trivial
  have hcomm : fromPath (pathClass qx) ∈ Subgroup.center (FundamentalGroup S x) := by
    refine Subgroup.mem_center_iff.2 fun a => ?_
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    have hr : pathClass ((r.map (f : C(S, S)).continuous).cast hx.symm hx.symm) = pathClass r := by
      rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
      exact ((FundamentalGroup.mapOfEq_apply (f : C(S, S)) hx _).symm.trans (h (pathClass r)))
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    change (pathClass qx).trans (pathClass r) = (pathClass r).trans (pathClass qx)
    conv_lhs => rw [← hr]
    simp only [← Path.Homotopic.Quotient.mk_trans]
    obtain ⟨L⟩ := Path.Homotopic.map_trans_evalAt H r
    refine Path.Homotopic.Quotient.eq.2 ⟨((L.pathCast rfl hx.symm).cast ?_ ?_).symm⟩ <;>
      (ext t; simp [qx]; try rfl)
  rw [Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) (x : S), Subgroup.mem_bot] at hcomm
  -- so is the track of `p`
  have hqp : q.Homotopic (Path.refl p) := by
    have h1 : (qx.trans w).Homotopic w :=
      (Path.Homotopic.hcomp (Path.Homotopic.Quotient.eq.1
        (hcomm : pathClass qx = pathClass (Path.refl (x : S)))) (Path.Homotopic.refl w)).trans
        ⟨Path.Homotopy.reflTrans w⟩
    obtain ⟨L⟩ := Path.Homotopic.map_trans_evalAt H w
    obtain rfl : q = (H.evalAt p).cast rfl hp.symm := Path.ext (funext hq)
    have hwf : w.map (f : C(S, S)).continuous = w.cast hx hp := Path.ext (funext hw)
    have h2 : (w.trans ((H.evalAt p).cast rfl hp.symm)).Homotopic (qx.trans w) := by
      refine ⟨((L.cast rfl (congrArg _ hwf)).pathCast rfl hp.symm).cast ?_ ?_⟩
      · ext t; rfl
      · ext t; rfl
    have h4 := Path.Homotopic.Quotient.eq.2 (h2.trans h1)
    rw [Path.Homotopic.Quotient.mk_trans] at h4
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h5 := congrArg (fun c => (pathClass w.symm).trans c) h4
    simp only [← Path.Homotopic.Quotient.trans_assoc] at h5
    simpa using h5
  -- the isotopy can fix `p`
  have hfix : IsotopicThrough (fixing ({p} : Set S)) f 1 := by
    have := Surface.isotopicThrough_fixing_of_homotopic_tracks (o := Sg.orientation) (G := ⊤)
      le_top (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
      BoundarylessManifold.isInteriorPoint hK hKG hK0 (F' := fun _ => 1) continuous_snd
      (fun _ => Subgroup.one_mem _) rfl hq (p' := Path.refl p) (fun _ => rfl) hqp
    rwa [top_inf_eq, hK1] at this
  obtain ⟨M, hM0, hM1, hM⟩ := Homeomorph.isotopicThrough_iff.1 hfix
  choose L hL hLM using hM
  have hne : ∀ t, ∀ y : ({p}ᶜ : Set S), M (t, (y : S)) ∈ ({p}ᶜ : Set S) := fun t y h => y.2 <| by
    rw [← hLM t] at h
    exact (L t).injective ((h : L t y = p).trans ((hL t) p rfl).symm)
  have hhom : F.Homotopic (ContinuousMap.id _) :=
    ⟨⟨⟨fun z => ⟨M (z.1, (z.2 : S)), hne z.1 z.2⟩, (M.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun y => Subtype.ext ((hM0 y).trans (hF y).symm), fun y => Subtype.ext (hM1 y)⟩⟩
  obtain ⟨H'⟩ := hhom
  obtain ⟨d, hd⟩ := MapOfEq.exists_mapOfEq_eq_conj H' hFx rfl
  exact ⟨d, fun c => (hd c).trans (congrArg (fun e => d * e * d⁻¹) (MapOfEq.mapOfEq_id c))⟩

end Surface.GenusTwo

end
