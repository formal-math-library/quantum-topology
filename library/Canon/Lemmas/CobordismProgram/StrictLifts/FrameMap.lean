import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace
import Canon.Lemmas.CobordismProgram.StrictLifts.Walls

/-!
# The isomorphisms of planes of a structured family

The bundle map to `θ*γ_d` of a structured family gives at each point of the family an isomorphism
of its vertical tangent space with the plane of a point of `X`.  This is a continuous map from the
space of the points of the family to the space of isomorphisms of planes, and the graph of the
family is given by it.

## Main definitions

* `CobordismProgram.StrictLifts.IsFrameAt G x e`: at `x` the bundle map is the inverse of `e`.

## Main results

* `CobordismProgram.StrictLifts.exists_frameMap`
-/

open Bundle CobordismProgram.Theta CobordismProgram.Topological HigherBord TopCat Topology
open FurtherTheorems.TangentialFibration

noncomputable section

namespace CobordismProgram.StrictLifts

variable {k l d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- Each sequence is the sequence of coordinates of a vector of `ℝ^∞ × ℝ^k`. -/
theorem place_surjective : Function.Surjective (place (k := k)) := fun w ↦
  ⟨(fun n ↦ w (n + k), fun i ↦ w i), funext fun n ↦ by
    unfold place
    split_ifs with h
    · rfl
    · exact congrArg w (Nat.sub_add_cancel (not_lt.1 h))⟩

/-- The point of `θ*γ_d` to which the inverse isomorphism of a frame sends a vector. -/
def framePoint (e : FrameSpace θ) (w : (frames θ e).1) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
  ⟨e.1.1, (frameEquiv θ e).symm w⟩

/-- At the point `x` the bundle map with the graph `G` is the inverse isomorphism of the
frame `e`. -/
def IsFrameAt (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l))
    (x : TotalInf k l) (e : FrameSpace θ) : Prop :=
  ∀ v t, ((x, v), t) ∈ G ↔ ∃ w : (frames θ e).1, ⇑w.1 = place v ∧ t = framePoint e w

variable {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}

/-- There is one frame of a bundle map at a point. -/
theorem IsFrameAt.unique {x : TotalInf k l} {e e' : FrameSpace θ} (h : IsFrameAt G x e)
    (h' : IsFrameAt G x e') : e = e' := by
  have key : ∀ {e e' : FrameSpace θ}, IsFrameAt G x e → IsFrameAt G x e' → ∀ w : (frames θ e).1,
      ∃ w' : (frames θ e').1, w'.1 = w.1 ∧ framePoint e w = framePoint e' w' :=
    fun h h' w ↦ by
      obtain ⟨v, hv⟩ := place_surjective (k := k) w.1
      obtain ⟨w', hw', e⟩ := (h' v _).1 ((h v _).2 ⟨w, hv.symm, rfl⟩)
      exact ⟨w', DFunLike.coe_injective (hw'.trans hv), e⟩
  have hV : frames θ e = frames θ e' := Subtype.ext <| le_antisymm
    (fun w hw ↦ by
      obtain ⟨w', rfl, -⟩ := key h h' ⟨w, hw⟩
      exact w'.2)
    fun w hw ↦ by
      obtain ⟨w', rfl, -⟩ := key h' h ⟨w, hw⟩
      exact w'.2
  refine frame_eq_of_inverseColumn (congrArg TotalSpace.proj (key h h' 0).choose_spec.2) hV
    (funext fun m ↦ ?_)
  obtain ⟨w', hw', e⟩ := key h h' ⟨projColumn (frames θ e) m, (projColumn_spec _ m).1⟩
  obtain rfl : w' = ⟨projColumn (frames θ e') m, (projColumn_spec _ m).1⟩ :=
    Subtype.ext (hw'.trans (congrArg (projColumn · m) hV))
  exact congrArg (fun t ↦ ⇑(TangentialFibre.vec t.snd)) e

variable {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}

/-- **The isomorphisms of planes of a structured family** form a continuous map from the space of
the points of the family to the space of isomorphisms of planes. -/
theorem exists_frameMap
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G) :
    ∃ g : C(Points G, FrameSpace θ), ∀ x, IsFrameAt G x.1 (g x) := by
  have key : ∀ x : Points G, ∃ (W : Set (Points G)) (g₀ : Points G → FrameSpace θ),
      IsOpen W ∧ x ∈ W ∧ ContinuousOn g₀ W ∧ ∀ y ∈ W, IsFrameAt G y.1 (g₀ y) := fun x ↦ by
    classical
    obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG, hMG, hGM⟩ := hG.exists_points x.1.2.2
    obtain ⟨b, L, hL, hLc⟩ := hM.exists_equiv hf
    let e (x : M) : FrameSpace θ := frameOf θ (b x) (θ (b x)) (hM.gaussMap x) rfl (L x).symm
    have he : Continuous e := continuous_frameOf b.continuous (fun _ ↦ rfl) hM.gaussMap.continuous
      (fun x ↦ (L x).symm) hLc
    let τ (y : Points G) : Total r k l := (fun i ↦ y.1.1 i, y.1.2)
    have hτ : Continuous τ := by fun_prop
    have hτM : ∀ y, y.1.2.2 ∈ U → τ y ∈ M ∧ (τ y).toInf = y.1 := fun y ↦ hGM y.1 y.2
    let g₀ (y : Points G) : FrameSpace θ :=
      if h : y.1.2.2 ∈ U then e ⟨τ y, (hτM y h).1⟩ else e ⟨τ x, (hτM x hs).1⟩
    have hg₀ : ∀ y (h : y.1.2.2 ∈ U), g₀ y = e ⟨τ y, (hτM y h).1⟩ := fun y h ↦ dif_pos h
    refine ⟨{y | y.1.2.2 ∈ U}, g₀, hU.preimage (by fun_prop), hs, ?_, fun y hy ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (he.comp ((hτ.comp continuous_subtype_val).subtype_mk fun y ↦ (hτM y.1 y.2).1)).congr
        fun y ↦ (hg₀ y.1 y.2).symm
    · obtain ⟨hm, hmy⟩ := hτM y hy
      have hfe : ∀ v (hv : v ∈ verticalSpace M (τ y)), f ⟨(τ y, v), hm, hv⟩ =
          framePoint (e ⟨τ y, hm⟩) ⟨placeFinite r k v, Submodule.mem_map_of_mem hv⟩ := fun v hv ↦ by
        refine ext_total (hL ⟨_, hm⟩ v hv).1 ((hL ⟨_, hm⟩ v hv).2.trans ?_)
        exact congrArg (fun L : (θ (b ⟨_, hm⟩)).1 ≃ₗ[ℝ] (hM.gaussMap ⟨_, hm⟩).1 ↦
          (L.symm ⟨placeFinite r k v, Submodule.mem_map_of_mem hv⟩ : ℕ →₀ ℝ))
            (frameEquiv_frameOf θ (b ⟨_, hm⟩) _ (L ⟨_, hm⟩).symm).symm
      rw [hg₀ y hy]
      refine fun v t ↦ ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨⟨⟨x', v'⟩, hx', hv'⟩, hq⟩ := hfG.superset ⟨h, hy⟩
        obtain rfl : x' = τ y :=
          Total.toInf_injective ((congrArg (fun z ↦ z.1.1) hq).trans hmy.symm)
        obtain rfl : _ = v := congrArg (fun z ↦ z.1.2) hq
        obtain rfl : _ = t := congrArg Prod.snd hq
        exact ⟨_, rfl, hfe v' hv'⟩
      · rintro ⟨⟨_, v', hv', rfl⟩, hv, rfl⟩
        obtain rfl : _ = v := place_injective hv
        rw [← hfe v' hv', ← hmy]
        exact (hfG.subset ⟨⟨(τ y, v'), hm, hv'⟩, rfl⟩).1
  choose W g₀ hW hxW hg₀ hWG using key
  refine ⟨⟨fun x ↦ g₀ x x, continuous_iff_continuousAt.2 fun x ↦ ?_⟩, fun x ↦ hWG x x (hxW x)⟩
  exact ((hg₀ x).continuousAt ((hW x).mem_nhds (hxW x))).congr (((hW x).eventually_mem (hxW x)).mono
    fun y hy ↦ (hWG x y hy).unique (hWG y y (hxW y)))

end CobordismProgram.StrictLifts
