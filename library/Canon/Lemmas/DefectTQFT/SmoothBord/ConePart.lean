/-
The cone over a triangulated sphere as an open part of a complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Triangulation
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.SmoothBord.ConeEmbedding
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.RaisedPart
import Canon.Lemmas.DefectTQFT.SmoothBord.RayCharts
import Canon.Lemmas.OrientedStratified.MarkedCircle
import Canon.Lemmas.OrientedStratified.ModelsTopOriented

/-!
# Cones as open parts of a complex

If the link of a vertex, with all orientations reversed, triangulates a decorated sphere, then the
cone over this sphere is a small neighbourhood of the vertex.

## Main results

* `DefectTQFT.StratifiedComplex.isOpenPart_cone`
* `DefectTQFT.StratifiedComplex.exists_isOpenPart_cone`
-/

open Set Topology OrientedStratified SignedModel
open FurtherTheory.PointDefects (raise)
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {m : ℕ} {L : Fin (m + 2) → Type u} {P : StratifiedComplex L 0} {v : ℕ} {y : L 0}
  {M : Decorated fullSpace (fun i : Fin (m + 1) => L i.succ) (UnitSphere m)}

/-- If a decorated sphere is the link of a vertex with all orientations reversed, then the cone over
it is an open part of the complex, its half lines being the rays from the vertex. -/
theorem isOpenPart_cone (hv : P.label {v} = some ⟨0, y⟩) (hM : M.IsTopOriented)
    (hS : M.IsSphereOriented) {φ : UnitSphere m → (P.link v).Space}
    (hφ : (P.link v).reverse.IsOpenPart M.toStratification (Decorated.raise ∘ M.label) φ)
    {ρ : ℝ → ℝ} (hρ : ∀ t, 0 < deriv ρ t) (h01 : ∀ t, ρ t ∈ Ioo 0 1) {f : Euc (m + 1) → P.Space}
    (hf : IsOpenEmbedding f) (hf0 : (f 0).1 = Pi.single v 1)
    (hfφ : ∀ z (h : z ≠ 0), (f z).1 = ray v (ρ (Real.log ‖z‖)) (φ (direction z h)).1) :
    P.IsOpenPart (M.cone y (P.orient {v})).toStratification (M.cone y (P.orient {v})).label f := by
  let T := M.cone y (P.orient {v})
  have hl (z) : P.labelAt (f z) = some (T.label z) := by
    by_cases hz : z = 0
    · subst hz
      rw [labelAt, support_eq_singleton hf0, hv]
      exact congrArg some (show T.label 0 = _ from dif_pos rfl).symm
    · exact (labelAt_ray _ (h01 _).1 (h01 _).2 _ (hfφ z hz)).trans ((hφ.labelAt_eq _).trans
        (congrArg some (show T.label z = _ from dif_neg hz).symm))
  have hst {j : ℕ} {e : OpenPartialHomeomorph (T.stratum j) (SignedModel (fullSpace j))}
      (he : e ∈ (T.strataAtlas j).charts) : P.IsOriented (fun y : T.stratum j => f y) e := by
    cases j with
    | zero =>
      intro s hs _ z hz hzs _
      have hz0 : f z = f 0 := congrArg f z.2.1
      obtain rfl : {v} = s :=
        (support_eq_singleton ((congrArg Subtype.val hz0).trans hf0)).symm.trans hzs
      refine ⟨id, ?_, .of_forall fun _ => Subsingleton.elim _ _⟩
      have hsub : Subsingleton (T.stratum 0) := ⟨fun x y =>
        Subtype.ext ((mem_singleton_iff.1 x.2.1).trans (mem_singleton_iff.1 y.2.1).symm)⟩
      rw [MarkedCircle.sign_of_mem_signAtlas _ he hz, Int.units_mul_self]
      exact hasLocalDegree_id _
    | succ j =>
      let ψ := coneStratumHomeomorph M.skeleton j
      let Φ (p : M.stratum j × (univ : Set ℝ)) : P.Space := f (ψ.symm p)
      have hΦ (p) : (Φ p).1 = ray v (ρ p.2) (φ p.1).1 := by
        have h1 := hfφ _ (exp_smul_ne_zero p.2.1 p.1.1)
        rw [direction_exp_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
          Real.abs_exp, Real.log_exp] at h1
        exact h1
      refine isOriented_of_isIsoAt smoothGroupoid_le_degreeGroupoid he fun z _ =>
        ⟨_, _, _, Φ, ψ, fun e' he' => .of_compatible fun w _ => ?_,
          MaximalAtlas.isIsoAt_comap _ _ ψ.isLocalHomeomorph z,
          .of_forall fun z => congrArg (f ∘ Subtype.val) (ψ.symm_apply_apply z)⟩
      obtain ⟨e, he, hw⟩ := (M.strataAtlas j).exists_mem_source w.1
      refine ⟨MaximalAtlas.prodChart univ e, ⟨⟨hw, trivial⟩, trivial⟩,
        isOriented_ray (hφ.isOriented_stratum he) (fun z x hx => ?_) hρ h01
          (hf.continuous.comp (continuous_subtype_val.comp ψ.symm.continuous)) hΦ,
        smoothGroupoid_le_degreeGroupoid (MaximalAtlas.compatible _ e' he' _
          (MaximalAtlas.prodChart_mem_prod _ _ he))⟩
      obtain ⟨x', hx', hxj⟩ := hφ.mem_stratum_iff.1 z.2
      obtain rfl := Option.some_inj.1 (hx.symm.trans hx')
      exact hxj.le
  refine ⟨hf, hl, fun z => ⟨_, rfl, T.mem_stratum z⟩,
    isOriented_of_isTopOriented rfl (Stratification.IsTopOriented.cone hS hM _) hf.continuous
      (fun z ⟨w, hw, hwm⟩ => ?_) fun _ => hst, hst⟩
  obtain rfl := Option.some_inj.1 (hw.symm.trans (hl z))
  have h1 := T.mem_stratum z
  rwa [hwm] at h1

/-- A vertex in a stratum of index `0` whose link, with all orientations reversed, triangulates a
decorated sphere has arbitrarily small neighbourhoods that are the cone over that sphere. -/
theorem exists_isOpenPart_cone (hv : P.label {v} = some ⟨0, y⟩)
    {Q : StratifiedComplex (fun i : Fin (m + 1) => L i.succ) 0}
    (e : Iso (P.link v) (raise Q).reverse) {h : Q.Space ≃ₜ UnitSphere m}
    (hQ : Q.IsDecoratedTriangulation M h) (hM : M.IsTopOriented) (hS : M.IsSphereOriented) {δ : ℝ}
    (hδ : 0 < δ) : ∃ f : Euc (m + 1) → P.Space, (∀ z, 1 - δ < (f z).1 v) ∧
      (f 0).1 = Pi.single v 1 ∧
      P.IsOpenPart (M.cone y (P.orient {v})).toStratification
        (M.cone y (P.orient {v})).label f := by
  have E : Iso (raise Q) (P.link v).reverse :=
    Iso.symm (reverse_reverse_eq (raise Q) ▸ e.reverse)
  have hφ := (hQ.isOpenPart rfl hM fun x => ⟨_, rfl, M.mem_stratum x⟩).raise.comp_iso rfl E
  obtain ⟨ρ, f, hρ, h01, hf, hfv, hf0, hfφ⟩ := exists_coneEmbedding (mem_faces.2 (hv ▸ rfl))
    (h.symm.trans ((raiseSpace Q).trans E.toHomeomorph)) hδ
  exact ⟨f, hfv, hf0, isOpenPart_cone hv hM hS hφ hρ h01 hf hf0 hfφ⟩

end DefectTQFT.StratifiedComplex
