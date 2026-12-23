import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation
import Canon.CobordismSingularities.Structured.Proofs.Extend.Sections
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.CommonFace
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Data

/-!
# The data of a stage extend from faces

Every flat bordism over a point has an approximation of the inverses of its walls, and compatible
approximations over the faces of a simplex extend to it: where two faces meet they agree, as the
points there come from a common simplex.

## Main results

* `CobordismSingularities.Extend.hasExtensions_stageProj`: the data extend.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ} {X : SingularityShape n k} {m : SegalGamma}
  {K : (Fin n → SimplexCategory)ᵒᵖ} {i : Fin k}
  {c : ∀ i : Fin k, (X.toStructured.bundle i.succ).Base → ℝ}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}

/-- The width of a bordism is positive. -/
theorem stageWidth_pos {m l : ℕ} {K : Fin n → ℕ} (hc : ∀ i x, 0 < c i x)
    (p : X.toStructured.Tuple m K l) : 0 < stageWidth X c p :=
  haveI : ∀ i : Fin k, DiscreteTopology (X.toStructured.bundle i.succ).Base := fun i =>
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))
  div_pos (tupleWidth_pos hc p) (pow_pos two_pos k)

/-- **The data of a stage extend from faces.** -/
theorem hasExtensions_stageProj (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    (hc : ∀ i x, 0 < c i x) : HasExtensions (stageProj X m K i c R) := by
  refine ⟨fun x => ?_, fun l x t ht hcompat => ?_⟩
  · obtain ⟨G, hG⟩ :=
      exists_wallApprox (i := i) R x.2 (stageWidth_pos hc x.1.1) x.1.2 hX hk
    exact ⟨⟨(x, G), hG⟩, rfl⟩
  have hp : ∀ a, (t a).1.1.1.1 = x.1.1.spatial a.succAbove := fun a =>
    congrArg (fun w => w.1.1) (ht a)
  have hGs : ∀ a, IsWallApprox X i R (stageWidth X c x.1.1) (x.1.1.spatial a.succAbove)
      (t a).1.2 := fun a => by
    have h := (t a).2
    rw [hp a] at h
    exact (congrArg (fun w => IsWallApprox X i R w (x.1.1.spatial a.succAbove) (t a).1.2)
      (stageWidth_spatial X c a.succAbove x.1.1)).mp h
  obtain ⟨G, hG, hface⟩ := exists_wallApprox_extension x.2 (stageWidth_pos hc x.1.1) x.1.2 hX hk
    hGs fun a b z z' he j β v => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    rcases exists_common_preimage h4 with ⟨rfl, h5⟩ | ⟨r, f, g, y, hfg, hy, hy'⟩
    · rw [show z = z' from Prod.ext h1 (Prod.ext h3 h5)]
    · have h : (t a).1.2 j β v (TotalInf.map f.toOrderHom (z.1, z.2.1, y)) =
          (t b).1.2 j β v (TotalInf.map g.toOrderHom (z.1, z.2.1, y)) :=
        congrArg (fun w => w.1.2 j β v (z.1, z.2.1, y)) (hcompat r f g a b hfg)
      rwa [show TotalInf.map f.toOrderHom (z.1, z.2.1, y) = z from Prod.ext rfl (Prod.ext rfl hy),
        show TotalInf.map g.toOrderHom (z.1, z.2.1, y) = z' from
          Prod.ext h1 (Prod.ext h3 hy')] at h
  refine ⟨⟨(x, G), hG⟩, rfl, fun a => Subtype.ext (Prod.ext (ht a).symm ?_)⟩
  funext j β v z
  exact hface a j β v z

end CobordismSingularities.Extend
