/-
Changing the margins of the tubes of a bottom-top tangle.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents

/-!
# Retubing

Only the open unit discs and the unit circles of the tubes enter the statement that a tangle
presents a cobordism.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.Presents.retube`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

namespace BottomTopTangle

variable {g f : ℕ} {T : BottomTopTangle g f}

/-- A tangle whose tubes have the same open discs and the same circles as those of `T` presents
what `T` presents. -/
theorem Presents.retube {M : Cobordism g f} (h : T.Presents M)
    (c : ArcIndex g f → C(TubeDomain, T.carrier))
    (hc : IsEmbedding fun p : ArcIndex g f × TubeDomain => c p.1 p.2)
    (h0 : ∀ a w, c a (0, w) = T.param (endPoint a false w))
    (h1 : ∀ a w, c a (1, w) = T.param (endPoint a true w))
    (hn : ∀ a t w, t ≠ 0 → t ≠ 1 → c a (t, w) ∉ TopManifold.manifoldBoundary 3 T.carrier)
    (hdisc : ∀ a, c a '' {p | ‖(p.2 : ℂ)‖ < 1} = T.tube a '' {p | ‖(p.2 : ℂ)‖ < 1})
    (hcirc : ∀ a p, ‖(p.2 : ℂ)‖ = 1 → c a p = T.tube a p) :
    ({ toCobordism := T.toCobordism, tube := c, isEmbedding_tube := hc, tube_zero := h0,
       tube_one := h1, tube_notMem := hn } : BottomTopTangle g f).Presents M := by
  let T' : BottomTopTangle g f :=
    { toCobordism := T.toCobordism, tube := c, isEmbedding_tube := hc, tube_zero := h0,
      tube_one := h1, tube_notMem := hn }
  show T'.Presents M
  have hext : T'.exterior = T.exterior := congrArg compl (iUnion_congr hdisc)
  have hcirc' : ∀ a, T'.tube a '' {p | ‖(p.2 : ℂ)‖ = 1} = T.tube a '' {p | ‖(p.2 : ℂ)‖ = 1} :=
    fun a => image_congr fun p hp => hcirc a p hp
  have hface : T'.dugFace true = T.dugFace true := by
    simp only [dugFace, hext, hcirc']
    rfl
  have hpar : ∀ a (t : I), (T'.parallel a t : T.carrier) = T.parallel a t := fun a t =>
    hcirc a _ norm_one
  have hround : ∀ a (t : I), (T'.endCircle a t : T.carrier) = T.endCircle a t := fun a t =>
    hcirc a _ (Circle.norm_coe _)
  have hlong : ∀ a (s : I), (T'.longitude a s : T.carrier) = T.longitude a s := fun a s => by
    simp only [longitude, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [rfl, hpar a _, rfl]
  have hmer : ∀ a (s : I), (T'.meridian a s : T.carrier) = T.meridian a s := fun a s => by
    simp only [meridian, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [rfl, hround a _, rfl]
  obtain ⟨j, hj, hrange, hside, hbot, htube, htop, hloop⟩ := h
  refine ⟨j, hj, hrange.trans hext.symm, hside, hbot, fun i t θ q hq => ?_, htop.trans hface.symm,
    fun i => ?_⟩
  · rw [htube i t θ q hq]
    exact (hcirc (.inr i) _ (Circle.norm_coe _)).symm
  · obtain ⟨hα, hβ⟩ := hloop i
    rw [hface, funext (hlong (.inl i)), funext (hmer (.inl i))]
    exact ⟨hα, hβ⟩

end BottomTopTangle

end FiniteTypeFoundations

end
