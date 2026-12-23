/-
A collared surface is built by collar-gluings from its interior and the collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Collar
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Slit
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Gluing the boundary collar to the interior

A surface with finitely many charts onto the whole half-plane that cover its boundary is
homeomorphic to itself with a collar attached, so it is a collar-gluing of its interior and the
product of the boundary with a half-open interval.

## Main results

* `FactorizationHomology.IsCollarBuilt.of_boundary`
-/

universe u v

open Set TopologicalSpace Topology Canon Canon.OpenCollarExtension

noncomputable section

namespace FactorizationHomology

section Curve

/-- The bounding line of the half-plane is a line. -/
def boundaryLine : {p : EuclideanHalfSpace 2 // p.1 0 = 0} ≃ₜ ℝ where
  toFun p := p.1.1 1
  invFun t := ⟨⟨t • EuclideanSpace.single 1 (1 : ℝ), by simp⟩, by simp⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · simpa using p.2.symm
    · simp
  right_inv t := by simp
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
    (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (by fun_prop) fun t => by simp) fun t => by simp

variable {M : Type v} [TopologicalSpace M]

/-- The boundary points in a chart onto the whole half-plane form an open line of the boundary. -/
theorem nonempty_homeomorph_boundary_inter
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (he : e.target = univ) :
    Nonempty ((Subtype.val ⁻¹' e.source : Set (Canon.manifoldBoundary 2 M)) ≃ₜ ℝ) := by
  have hsymm : Continuous e.symm := continuousOn_univ.1 (he ▸ e.continuousOn_symm)
  have hmem : ∀ p, e.symm p ∈ e.source := fun p => e.map_target (he ▸ mem_univ p)
  have hiff : ∀ {x}, x ∈ e.source → (x ∈ Canon.manifoldBoundary 2 M ↔ (e x).1 0 = 0) := fun hx =>
    (OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx).trans mem_manifoldBoundary_halfSpace_iff
  have hb : ∀ p : {p : EuclideanHalfSpace 2 // p.1 0 = 0},
      e.symm p.1 ∈ Canon.manifoldBoundary 2 M := fun p => by
    rw [hiff (hmem _), e.right_inv (he ▸ mem_univ _)]
    exact p.2
  have h0 : ∀ x : (Subtype.val ⁻¹' e.source : Set (Canon.manifoldBoundary 2 M)),
      (e x.1.1).1 0 = 0 := fun x => (hiff x.2).1 x.1.2
  refine ⟨Homeomorph.trans
    { toFun := fun x => ⟨e x.1.1, h0 x⟩
      invFun := fun p : {p : EuclideanHalfSpace 2 // p.1 0 = 0} =>
        ⟨⟨e.symm p.1, hb p⟩, hmem p.1⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (e.left_inv x.2))
      right_inv := fun p => Subtype.ext (e.right_inv (he ▸ mem_univ _))
      continuous_toFun := Continuous.subtype_mk (e.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (hsymm.comp continuous_subtype_val) _) _ } boundaryLine⟩

/-- The boundary of a surface covered by charts onto the half-plane is a curve without end
points. -/
theorem isManifoldWithCorners_one_boundary [T2Space M] [ParacompactSpace M] {ι : Type*}
    (e : ι → OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (he : ∀ i, (e i).target = univ)
    (hcov : Canon.manifoldBoundary 2 M ⊆ ⋃ i, (e i).source) :
    IsManifoldWithCorners 1 (Canon.manifoldBoundary 2 M) := by
  refine ⟨inferInstance,
    Canon.isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.paracompactSpace, fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
  obtain ⟨φ⟩ := nonempty_homeomorph_boundary_inter (e i) (he i)
  let L : ℝ ≃ₜ (Fin 0 → NNReal) × (Fin 1 → ℝ) :=
    { toFun := fun t => (fun j => j.elim0, fun _ => t)
      invFun := fun p => p.2 0
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (funext fun j => j.elim0)
        (funext fun j => congrArg p.2 (Subsingleton.elim 0 j))
      continuous_toFun := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
      continuous_invFun := (continuous_apply 0).comp continuous_snd }
  have hopen : IsOpen (Subtype.val ⁻¹' (e i).source : Set (Canon.manifoldBoundary 2 M)) :=
    (e i).open_source.preimage continuous_subtype_val
  have : Nonempty (Subtype.val ⁻¹' (e i).source : Set (Canon.manifoldBoundary 2 M)) := ⟨⟨x, hi⟩⟩
  exact ⟨0, 1, (hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    (φ.trans L).toOpenPartialHomeomorph, rfl, by simp [hi]⟩

end Curve

namespace IsCollarBuilt

variable {s : Bool} {M : Type v} [TopologicalSpace M]

/-- A surface in which finitely many charts onto the half-plane cover the boundary is built by
collar-gluings when its interior and the products of its boundary with the line and with the
half-open interval are. -/
theorem of_boundary [T2Space M] [ParacompactSpace M] (h : IsTopologicalManifoldWithBoundary 2 M)
    {ι : Type*} [Fintype ι] (e : ι → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : ∀ i, (e i).target = univ) (hcov : Canon.manifoldBoundary 2 M ⊆ ⋃ i, (e i).source)
    (hint : IsCollarBuilt.{u} s (Canon.manifoldInterior 2 M))
    (hline : IsCollarBuilt.{u} s (Canon.manifoldBoundary 2 M × ℝ))
    (hhalf : IsCollarBuilt.{u} s (Canon.manifoldBoundary 2 M × NNReal)) :
    IsCollarBuilt.{u} s M := by
  obtain ⟨Φ, hΦ⟩ := Collaring.exists_homeomorph_below_one h e he hcov
  refine IsCollarBuilt.congr ?_ Φ.symm
  let B := below 2 (fun _ : M => (1 : ℝ))
  have ht : ∀ z : B, z.1.1.2 ∈ Icc (0 : ℝ) 1 := fun z => by
    refine ⟨?_, z.2⟩
    rcases z.1.2 with h0 | ⟨-, h0⟩
    exacts [h0.ge, h0]
  let f : C(B, ℝ) := ⟨fun z => 2 * z.1.1.2 - 1, by fun_prop⟩
  have hf : ∀ z, f z ∈ Icc (-1 : ℝ) 1 := fun z => by
    obtain ⟨h₀, h₁⟩ := ht z
    change 2 * z.1.1.2 - 1 ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith
  have hbd : ∀ z : B, 0 < z.1.1.2 → z.1.1.1 ∈ Canon.manifoldBoundary 2 M := fun z hz => by
    rcases z.1.2 with h0 | ⟨hz', -⟩
    exacts [absurd h0 hz.ne', hz']
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hpos : ∀ q : {z : B // f z ∈ Ioo (-1 : ℝ) 1}, 0 < q.1.1.1.2 := fun q => by
    have := q.2.1
    change -1 < 2 * q.1.1.1.2 - 1 at this
    linarith
  have hψI : ∀ t : ℝ, 0 < ((ψ t : ℝ) + 1) / 2 ∧ ((ψ t : ℝ) + 1) / 2 ≤ 1 := fun t => by
    obtain ⟨h₀, h₁⟩ := (ψ t).2
    constructor <;> linarith
  let back : Canon.manifoldBoundary 2 M × ℝ → B := fun q =>
    ⟨⟨(q.1.1, ((ψ q.2 : ℝ) + 1) / 2), Or.inr ⟨q.1.2, (hψI q.2).1.le⟩⟩, (hψI q.2).2⟩
  have hback : ∀ q, f (back q) = ψ q.2 := fun q => by
    change 2 * (((ψ q.2 : ℝ) + 1) / 2) - 1 = _
    ring
  have hψc : Continuous fun t => (ψ t : ℝ) :=
    continuous_subtype_val.comp ψ.toHomeomorph.continuous
  have hbackc : Continuous back :=
    Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
  have hbackI : ∀ q, f (back q) ∈ Ioo (-1 : ℝ) 1 := fun q => by
    rw [hback]
    exact (ψ q.2).2
  let g : {z : B // f z ∈ Ioo (-1 : ℝ) 1} ≃ₜ Canon.manifoldBoundary 2 M × ℝ :=
    { toFun := fun q => (⟨q.1.1.1.1, hbd _ (hpos q)⟩, ψ.symm ⟨f q.1, q.2⟩)
      invFun := fun q => ⟨back q, hbackI q⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
        change ((ψ (ψ.symm _) : ℝ) + 1) / 2 = q.1.1.1.2
        rw [ψ.apply_symm_apply]
        change (2 * q.1.1.1.2 - 1 + 1) / 2 = _
        ring
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext rfl) ?_
        rw [ψ.symm_apply_eq]
        exact Subtype.ext (hback q)
      continuous_toFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
        (ψ.symm.toHomeomorph.continuous.comp
          (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _))
      continuous_invFun := Continuous.subtype_mk hbackc hbackI }
  refine of_gluing f hf (isManifoldWithCorners_one_boundary e he hcov) g ψ
    (fun q => by change f q.1 = (ψ (ψ.symm _) : ℝ); rw [ψ.apply_symm_apply]) ?_ ?_ hline
  · have hlt : ∀ x, x ∈ Canon.manifoldInterior 2 M ↔ f (Φ x) < 1 := fun x => by
      change _ ↔ 2 * (Φ x).1.1.2 - 1 < 1
      have h₁ := (ht (Φ x)).2
      constructor
      · intro hx
        have hne : (Φ x).1.1.2 ≠ 1 := fun h' => (hΦ x).1 h' hx
        linarith [lt_of_le_of_ne h₁ hne]
      · intro hx
        by_contra hx'
        linarith [(hΦ x).2 hx']
    exact hint.congr (Φ.subtype hlt)
  · let sh : NNReal → ℝ := fun r => 1 / (1 + (r : ℝ))
    have hsh : ∀ r, 0 < sh r ∧ sh r ≤ 1 := fun r =>
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [r.coe_nonneg])⟩
    have hr : ∀ z : {z : B // -1 < f z}, 0 < z.1.1.1.2 := fun z => by
      have := z.2
      change -1 < 2 * z.1.1.1.2 - 1 at this
      linarith
    have hinv : ∀ z : {z : B // -1 < f z}, 0 ≤ 1 / z.1.1.1.2 - 1 := fun z => by
      rw [sub_nonneg, le_div_iff₀ (hr z), one_mul]
      exact (ht z.1).2
    have hmem : ∀ q : Canon.manifoldBoundary 2 M × NNReal, -1 < f
        ⟨⟨(q.1.1, sh q.2), Or.inr ⟨q.1.2, (hsh q.2).1.le⟩⟩, (hsh q.2).2⟩ := fun q => by
      change -1 < 2 * sh q.2 - 1
      linarith [(hsh q.2).1]
    exact hhalf.congr
      { toFun := fun q => ⟨_, hmem q⟩
        invFun := fun z => (⟨z.1.1.1.1, hbd _ (hr z)⟩, ⟨_, hinv z⟩)
        left_inv := fun q => by
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          change 1 / (1 / (1 + (q.2 : ℝ))) - 1 = q.2
          rw [one_div_one_div, add_sub_cancel_left]
        right_inv := fun z => by
          refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
          change 1 / (1 + (1 / z.1.1.1.2 - 1)) = _
          rw [add_sub_cancel, one_div_one_div]
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).prodMk (Continuous.div continuous_const
            (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
            fun q => (add_pos_of_pos_of_nonneg one_pos q.2.coe_nonneg).ne')) _) _) _
        continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
          (Continuous.subtype_mk ((Continuous.div continuous_const (by fun_prop)
            fun z => (hr z).ne').sub continuous_const) _) }

end IsCollarBuilt

end FactorizationHomology
