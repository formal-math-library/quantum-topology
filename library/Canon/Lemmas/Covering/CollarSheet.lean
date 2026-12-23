/-
The sheet of a covering over a cut-open base, and the lift of the collar between two sheets.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Mathlib.Topology.Homotopy.Lifting

/-!
# A sheet over the cut-open base and the lifted collar

Let `p : E → X` be a covering on which the integers act with quotient `X`, let `j` map a space `Y`
to `X`, and let `U` be a path connected part of `Y` over the images of whose loops `p` has trivial
monodromy, with two maps `ip`, `im` of a connected space `B` into `U` joined by a homotopy `Φ` in
`Y`, the collar.  There is a lift `s` of `j` over `U`, and the lift of the collar that starts at
`s ∘ ip` ends at a single translate `k +ᵥ s ∘ im`, where `k` is the monodromy of the image of any
loop that crosses the collar once.

## Main results

* `IsAddQuotientCoveringMap.exists_section_of_monodromy_eq`: the section.
* `IsAddQuotientCoveringMap.exists_collar_lift`: the lifted collar.
-/

open Topology unitInterval

namespace IsAddQuotientCoveringMap

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (j : C(Y, X)) {U : Set Y}

/-- Over a path connected, locally path connected subset whose loops act trivially on a point of
the fibre there is a section through this point. -/
theorem exists_section_of_monodromy_eq [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (u₀ : U) (e : p ⁻¹' {j (u₀ : Y)})
    (htriv : ∀ γ : Path u₀ u₀, hp.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk ((γ.map continuous_subtype_val).map j.continuous)) e = e) :
    ∃ s : C(U, E), (∀ u, p (s u) = j u) ∧ s u₀ = e := by
  let f : C(U, X) := j.comp ⟨Subtype.val, continuous_subtype_val⟩
  have he : p (e : E) = f u₀ := e.2
  obtain ⟨s, ⟨hs0, hs⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := f) he (by
      rintro _ ⟨γ, rfl⟩
      induction γ using Quotient.inductionOn with | _ γ =>
      let L := hp.isCoveringMap.liftPath ((γ.map continuous_subtype_val).map j.continuous) (e : E)
        (((γ.map continuous_subtype_val).map j.continuous).source.trans e.2.symm)
      have hend : L 1 = (e : E) := congrArg Subtype.val (htriv γ)
      let Γ : Path (e : E) (e : E) :=
        ⟨L, hp.isCoveringMap.liftPath_zero .., hend⟩
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg Quotient.mk'' ?_
      ext t
      exact congrFun (hp.isCoveringMap.liftPath_lifts _ _
        (((γ.map continuous_subtype_val).map j.continuous).source.trans e.2.symm)) t)
  exact ⟨s, fun u => congrFun hs u, hs0⟩

/-- **The lifted collar.**  With a lift `s` of `j` over `U`, the lift of the collar from `1` down
to `-1` that starts at `s ∘ ip` ends at one translate `k +ᵥ s ∘ im`, and the monodromy of the
image of the crossing loop at `s u₀` is the translation by `k`. -/
theorem exists_collar_lift {B : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    {Φ : B × ℝ → Y} (hΦ : Continuous Φ) (ip im : C(B, U)) (hip : ∀ b, (ip b : Y) = Φ (b, 1))
    (him : ∀ b, (im b : Y) = Φ (b, -1)) (s : C(U, E)) (hs : ∀ u, p (s u) = j u) {u₀ : U} (b₀ : B)
    (δp : Path u₀ (ip b₀)) (δm : Path u₀ (im b₀)) :
    ∃ (k : ℤ) (G : C(I × B, E)), (∀ x : I × B, p (G x) = j (Φ (x.2, 1 - 2 * (x.1 : ℝ)))) ∧
      (∀ b, G (0, b) = s (ip b)) ∧ (∀ b, G (1, b) = k +ᵥ s (im b)) ∧
      (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk
        ((VanKampen.crossLoop hΦ ip im hip him δp δm).map j.continuous)) ⟨s u₀, hs u₀⟩ : E) =
          k +ᵥ s u₀ := by
  let H : C(I × B, X) := ⟨fun x => j (Φ (x.2, 1 - 2 * (x.1 : ℝ))), by fun_prop⟩
  have H0 : ∀ b, H (0, b) = p (s (ip b)) := fun b => by
    rw [hs, hip]
    show j (Φ (b, 1 - 2 * ((0 : I) : ℝ))) = _
    simp
  let G := hp.isCoveringMap.liftHomotopy H (s.comp ip) H0
  have hG : ∀ x, p (G x) = j (Φ (x.2, 1 - 2 * (x.1 : ℝ))) := fun x =>
    congrFun (hp.isCoveringMap.liftHomotopy_lifts H (s.comp ip) H0) x
  have hG0 : ∀ b, G (0, b) = s (ip b) := hp.isCoveringMap.liftHomotopy_zero H (s.comp ip) H0
  have hG1 : ∀ b, p (G (1, b)) = p (s (im b)) := fun b => by
    rw [hG, hs, him]
    norm_num
  obtain ⟨k, hk⟩ := (hp.apply_eq_iff_mem_orbit.1 (hG1 b₀))
  replace hk : k +ᵥ s (im b₀) = G (1, b₀) := hk
  have hcont : Continuous fun e : E => k +ᵥ e := hp.continuous_const_vadd k
  have hG1' : ∀ b, G (1, b) = k +ᵥ s (im b) := fun b => by
    refine congrFun (hp.isCoveringMap.eq_of_comp_eq (G.continuous.comp (by fun_prop))
      (hcont.comp (s.continuous.comp im.continuous)) (funext fun b => ?_) b₀ hk.symm) b
    simp only [Function.comp_apply, hG1, hp.map_vadd]
  refine ⟨k, G, hG, hG0, hG1', ?_⟩
  let Γv : Path (s (ip b₀)) (k +ᵥ s (im b₀)) :=
    { toFun := fun t => G (t, b₀)
      continuous_toFun := by fun_prop
      source' := hG0 b₀
      target' := hG1' b₀ }
  let Γ : Path (s u₀) (k +ᵥ s u₀) :=
    (δp.map s.continuous).trans (Γv.trans (δm.map (hcont.comp s.continuous)).symm)
  have hend : p (k +ᵥ s u₀) = j (u₀ : Y) := by rw [hp.map_vadd, hs]
  refine congrArg Subtype.val
    (hp.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨_, hend⟩) (Path.Homotopic.Quotient.mk Γ) ?_)
  refine congrArg Quotient.mk'' ?_
  ext t
  show p (Γ t) = j (VanKampen.crossLoop hΦ ip im hip him δp δm t)
  simp only [VanKampen.crossLoop, Γ, Path.trans_apply, Path.map_coe, Path.cast_coe,
    Path.symm_apply, Function.comp_apply]
  split_ifs
  · exact hs _
  · show p (G (_, b₀)) = _
    rw [hG, VanKampen.vertPath_apply, VanKampen.linePath_apply]
    congr 3
    ring
  · rw [hp.map_vadd]
    exact hs _

end IsAddQuotientCoveringMap
