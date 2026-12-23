/-
The homotopy from a singular simplex to the simplex that realises its edges.
-/
import Canon.Lemmas.EilenbergMacLane.Realization
import Mathlib.Topology.Connected.PathConnected

/-!
# Every singular simplex is homotopic to the realisation of its edges

In the situation of `EilenbergMacLane.exists_realization`, with `X` path connected, every singular
simplex of `X` is homotopic to the realisation of the labelling of its vertices by the transports
from its first vertex, by homotopies that restrict on the faces to the homotopies of the faces.

## Main results

* `EilenbergMacLane.exists_homotopy`: the homotopies.
-/

open CategoryTheory Simplicial Opposite Set unitInterval SingularSimplex stdSimplex
open SingularKan (map_succAbove_apply_self)

universe u v

namespace EilenbergMacLane

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {τ : PathTransport X G} {n : ℕ}

/-- The data needed to construct the homotopies in the next dimension: their two ends, and
agreement where two faces of the next dimension meet. -/
structure IsHomotopy (τ : PathTransport X G) (n : ℕ)
    (R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X))
    (H : C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X)) : Prop where
  /-- The homotopy starts at the simplex. -/
  zero : ∀ f y, H f (y, 0) = f y
  /-- The homotopy ends at the realisation of the edges of the simplex. -/
  one : ∀ f y, H f (y, 1) = R (fun k => τ.edgeValue (ofMap f) 0 k) y
  /-- The homotopies on the faces of a simplex of the next dimension agree. -/
  agree : ∀ (g : C(stdSimplex ℝ (Fin (n + 2)), X)) i j y y' s,
    stdSimplex.map (i : Fin (n + 2)).succAbove y = stdSimplex.map (j : Fin (n + 2)).succAbove y' →
      H (g.comp (faceInclusion i)) (y, s) = H (g.comp (faceInclusion j)) (y', s)

/-- The realisation of the edges of a face is the realisation of the labels that the simplex
gives to the face. -/
theorem realization_edgeValue_comp_faceInclusion
    {R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)} (hR : IsRealization τ n R)
    (g : C(stdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    R (fun k => τ.edgeValue (ofMap (g.comp (faceInclusion i))) 0 k) =
      R ((fun k => τ.edgeValue (ofMap g) 0 k) ∘ i.succAbove) := by
  rw [← hR.smul (τ.edgeValue (ofMap g) 0 (i.succAbove 0))]
  exact congrArg R (funext fun k => by
    rw [edgeValue_comp_faceInclusion, τ.edgeValue_mul, Function.comp_apply])

/-- Paths to the base point with trivial transport. -/
theorem exists_path_toFun_eq_one [PathConnectedSpace X] {x₀ : X}
    (hsurj : ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g) :
    ∀ x : X, ∃ p : Path x x₀, τ.toFun p = 1 := fun x => by
  let c := PathConnectedSpace.somePath x x₀
  obtain ⟨γ, hγ⟩ := hsurj (τ.toFun c)⁻¹
  exact ⟨c.trans γ, by rw [τ.map_trans, hγ, mul_inv_cancel]⟩

/-- The homotopy of a segment. -/
theorem exists_segment_homotopy (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y),
      τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
    {x₀ : X} {p : ∀ x : X, Path x x₀} (hp : ∀ x, τ.toFun (p x) = 1)
    (g r : C(stdSimplex ℝ (Fin 2), X)) (hr : ∀ k, r (stdSimplex.vertex k) = x₀)
    (he : τ.edgeValue (ofMap r) 0 1 = τ.edgeValue (ofMap g) 0 1) :
    ∃ h : C(stdSimplex ℝ (Fin 2) × I, X), (∀ y, h (y, 0) = g y) ∧ (∀ y, h (y, 1) = r y) ∧
      ∀ (i : Fin 2) y s, h (faceInclusion i y, s) = p (g (faceInclusion i y)) s := by
  have hval : ∀ (f : C(stdSimplex ℝ (Fin 2), X)) (y : stdSimplex ℝ (Fin 2)),
      f y = edgePath (ofMap f) ⟨y 1, coord_one_mem y⟩ := fun f y => by
    change _ = toMap (ofMap f) (stdSimplexHomeomorphUnitInterval.symm _)
    rw [toMap_ofMap]
    congr 1
    rw [eq_comm, Homeomorph.symm_apply_eq]
    rfl
  let a := g (stdSimplex.vertex 0)
  let b := g (stdSimplex.vertex 1)
  let bot : Path a b := (edgePath (ofMap g)).cast (by rw [toMap_ofMap]) (by rw [toMap_ofMap])
  let top : Path x₀ x₀ := (edgePath (ofMap r)).cast (by rw [toMap_ofMap, hr])
    (by rw [toMap_ofMap, hr])
  have hbot : τ.toFun bot = τ.edgeValue (ofMap g) 0 1 :=
    (edgeValue_eq_toFun τ bot (hval g)).symm
  have htop : τ.toFun top = τ.edgeValue (ofMap g) 0 1 :=
    ((edgeValue_eq_toFun τ top (hval r)).symm.trans he)
  have hh : (bot.trans (p b)).Homotopic ((p a).trans top) := hinj _ _ (by
    rw [τ.map_trans, τ.map_trans, hbot, htop, hp, hp, one_mul, mul_one])
  obtain ⟨G', hG0, hG1, hGl, hGr⟩ := Path.Homotopic.exists_square hh
  let u : C(stdSimplex ℝ (Fin 2), I) := ⟨fun y => ⟨y 1, coord_one_mem y⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩
  refine ⟨G'.comp (u.prodMap (ContinuousMap.id I)), fun y => (hG0 _).trans (hval g y).symm,
    fun y => (hG1 _).trans (hval r y).symm, fun i y s => ?_⟩
  rw [show y = stdSimplex.vertex 0 from Subsingleton.elim _ _]
  have hu : ∀ k : Fin 2, u (stdSimplex.vertex k) = if k = 1 then 1 else 0 := fun k => by
    fin_cases k <;> exact Subtype.ext (by simp [u])
  change G' (u (stdSimplex.map i.succAbove (stdSimplex.vertex 0)), s) =
    p (g (stdSimplex.map i.succAbove (stdSimplex.vertex 0))) s
  rw [stdSimplex.map_vertex, hu]
  fin_cases i
  · exact hGr s
  · exact hGl s

variable {R : (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)}
  {H : C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X)}

/-- One more dimension. -/
theorem exists_homotopy_succ
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x))
    {x₀ : X} {p : ∀ x : X, Path x x₀} (hp : ∀ x, τ.toFun (p x) = 1)
    {R' : (Fin (n + 2) → G) → C(stdSimplex ℝ (Fin (n + 2)), X)}
    (hR : IsRealization τ n R) (hR' : IsRealization τ (n + 1) R')
    (hface : ∀ v i, (R' v).comp (faceInclusion i) = R (v ∘ i.succAbove))
    (hH : IsHomotopy τ n R H) (h0 : n = 0 → ∀ f y s, H f (y, s) = p (f y) s) :
    ∃ H' : C(stdSimplex ℝ (Fin (n + 2)), X) → C(stdSimplex ℝ (Fin (n + 2)) × I, X),
      IsHomotopy τ (n + 1) R' H' ∧
        ∀ g i y s, H' g (faceInclusion i y, s) = H (g.comp (faceInclusion i)) (y, s) := by
  have key : ∀ g : C(stdSimplex ℝ (Fin (n + 2)), X), ∃ h : C(stdSimplex ℝ (Fin (n + 2)) × I, X),
      (∀ y, h (y, 0) = g y) ∧ (∀ y, h (y, 1) = R' (fun k => τ.edgeValue (ofMap g) 0 k) y) ∧
        ∀ i y s, h (faceInclusion i y, s) = H (g.comp (faceInclusion i)) (y, s) := by
    intro g
    rcases n with _ | n
    · have hends : ∀ k, R' (fun l => τ.edgeValue (ofMap g) 0 l) (stdSimplex.vertex k) = x₀ := by
        intro k
        -- an end of the top is the end of the homotopy of a vertex
        obtain ⟨i, rfl⟩ : ∃ i : Fin 2, i.succAbove 0 = k := by
          fin_cases k
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
        rw [← stdSimplex.map_vertex]
        change ((R' _).comp (faceInclusion i)) (stdSimplex.vertex 0) = x₀
        rw [hface, ← realization_edgeValue_comp_faceInclusion hR g i, ← hH.one, h0 rfl]
        exact (p _).target
      obtain ⟨h, hb, ht, hs⟩ := exists_segment_homotopy hinj hp g
        (R' fun k => τ.edgeValue (ofMap g) 0 k) hends
        (by rw [hR'.edge, τ.edgeValue_self, inv_one, one_mul])
      exact ⟨h, hb, ht, fun i y s =>
        (hs i y s).trans (h0 rfl (g.comp (faceInclusion i)) y s).symm⟩
    · let b : C(stdSimplex ℝ (Fin (n + 3)), X) := R' fun k => τ.edgeValue (ofMap g) 0 k
      obtain ⟨f, hs, hf0, hf1⟩ := exists_glue_prism_faces
        (fun i => H (g.comp (faceInclusion i))) g b (fun i j y y' s h => hH.agree g i j y y' s h)
        (fun i y => hH.zero _ y) (fun i y => by
          rw [hH.one, realization_edgeValue_comp_faceInclusion hR g i, ← hface]
          rfl)
      obtain ⟨h, hh⟩ := exists_extend_prism_boundary (k := n + 2) (by omega)
        (fun x => hπ x (n + 2) (by omega)) f
      exact ⟨h, fun y => (hh ⟨(y, 0), .inr (.inl rfl)⟩).trans (hf0 y),
        fun y => (hh ⟨(y, 1), .inr (.inr rfl)⟩).trans (hf1 y), fun i y s =>
        (hh ⟨(faceInclusion i y, s), .inl ⟨i, map_succAbove_apply_self i y⟩⟩).trans (hs i y s)⟩
  choose H' hzero hone hside using key
  refine ⟨H', ⟨hzero, hone, fun g i j y y' s h => ?_⟩, hside⟩
  refine agree_of_lower
    (ψ := fun c z => H (g.comp ⟨stdSimplex.map c, stdSimplex.continuous_map c⟩) (z, s))
    (φ := fun i y => H' (g.comp (faceInclusion i)) (y, s)) (fun i a z => ?_) h
  have hc : (g.comp (faceInclusion i)).comp (faceInclusion a) =
      g.comp ⟨stdSimplex.map (i.succAbove ∘ a.succAbove), stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext fun y => congrArg g (stdSimplex.map_comp_apply _ _ y)
  exact (hside _ a z s).trans (by rw [hc])

/-- **Every singular simplex is homotopic to the realisation of its edges**, by homotopies
compatible with faces. -/
theorem exists_homotopy [PathConnectedSpace X]
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
    {x₀ : X} (hsurj : ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g)
    (hπ : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x))
    {R : ∀ n, (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hR0 : ∀ v y, R 0 v y = x₀) (hR : ∀ n, IsRealization τ n (R n))
    (hface : ∀ n v i, (R (n + 1) v).comp (faceInclusion i) = R n (v ∘ i.succAbove)) :
    ∃ H : ∀ n, C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X),
      (∀ n, IsHomotopy τ n (R n) (H n)) ∧
        ∀ n g i y s, H (n + 1) g (faceInclusion i y, s) =
          H n (g.comp (faceInclusion i)) (y, s) := by
  choose p hp using exists_path_toFun_eq_one hsurj
  let H₀ : C(stdSimplex ℝ (Fin 1), X) → C(stdSimplex ℝ (Fin 1) × I, X) := fun f =>
    (p (f (stdSimplex.vertex 0))).toContinuousMap.comp ContinuousMap.snd
  have hH₀ : ∀ f y s, H₀ f (y, s) = p (f y) s := fun f y s => by
    rw [Subsingleton.elim y (stdSimplex.vertex 0)]
    rfl
  have base : IsHomotopy τ 0 (R 0) H₀ := by
    refine ⟨fun f y => ?_, fun f y => ?_, fun g i j y y' s h => ?_⟩
    · rw [hH₀]
      exact (p _).source
    · rw [hH₀, hR0]
      exact (p _).target
    · obtain rfl := eq_of_map_succAbove_eq_zero h
      rw [Subsingleton.elim y y']
  let data : ∀ n, {H : C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × I, X) //
      IsHomotopy τ n (R n) H ∧ (n = 0 → ∀ f y s, H f (y, s) = p (f y) s)} := fun n =>
    Nat.rec ⟨H₀, base, fun _ => hH₀⟩
      (fun n d => ⟨(exists_homotopy_succ hinj hπ hp (hR n) (hR (n + 1)) (hface n) d.2.1
          d.2.2).choose,
        (exists_homotopy_succ hinj hπ hp (hR n) (hR (n + 1)) (hface n) d.2.1
          d.2.2).choose_spec.1,
        fun h => absurd h (Nat.succ_ne_zero n)⟩) n
  exact ⟨fun n => (data n).1, fun n => (data n).2.1, fun n =>
    (exists_homotopy_succ hinj hπ hp (hR n) (hR (n + 1)) (hface n) (data n).2.1
      (data n).2.2).choose_spec.2⟩

end EilenbergMacLane
