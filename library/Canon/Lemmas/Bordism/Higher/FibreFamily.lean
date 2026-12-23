import Canon.Lemmas.Bordism.Higher.IntervalFibre
import Canon.Lemmas.Bordism.Higher.StableSlab

/-!
# Families of fibres over an interval

Over a closed range of heights inside an interval of a family cut along one direction the height has
no critical values. So a field tangent to the family of speed one in height moves the fibres into
one another.

## Main results

* `HigherBord.PBordSimplex.exists_fibreFlow`: a flow that moves the fibres into one another.
-/

open Set Filter Topology Function
open scoped ContDiff Manifold

noncomputable section

namespace HigherBord.PBordSimplex

variable {r n : ℕ} {k : Fin (1 + 0) → ℕ} (σ : PBordSimplex r n (1 + 0) k 0)

/-- Over heights inside an interval there is a flow that keeps the family and moves a point to every
other height in the time that is the difference of the heights. -/
theorem exists_fibreFlow (j : Fin (k 0 + 1)) {u v : ℝ} (huv : Icc u v ⊆
    Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0))) :
    ∃ Θ : ℝ → Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0,
      ContDiff ℝ ∞ (fun p : ℝ × Ambient r (1 + 0) 0 => Θ p.1 p.2) ∧ (∀ e, Θ 0 e = e) ∧
      (∀ s t e, Θ (s + t) e = Θ s (Θ t e)) ∧
      ∀ e ∈ Total.toAmbient '' σ.M, e.2.1 0 ∈ Icc u v → ∀ t ∈ Icc u v,
        Θ (t - e.2.1 0) e ∈ Total.toAmbient '' σ.M ∧ (Θ (t - e.2.1 0) e).2.1 0 = t := by
  obtain ⟨L, hL, hLA⟩ := σ.exists_unitHeightField j
  set a := (σ.I 0).a j (ExtSimplex.vertex 0)
  set b := (σ.I 0).b j (ExtSimplex.vertex 0)
  set A : Set (Ambient r (1 + 0) 0) := Total.toAmbient '' σ.M
  set O : Set (Ambient r (1 + 0) 0) := {e | e.2.1 0 ∈ Ioo a b}
  set C : Set (Ambient r (1 + 0) 0) := {e ∈ A | e.2.1 0 ∈ Icc u v}
  have hC : IsCompact C := σ.isCompact_heightPart j huv
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop)
  obtain ⟨K₁, hK₁, hCK₁, hK₁O⟩ := exists_compact_between hC hO fun e he => huv he.2
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hK₁ hO hK₁O
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, Ambient r (1 + 0) 0) (n := ⊤) isOpen_interior
      hK₁.isClosed hK₁₂
  have hts : tsupport χ ⊆ K₂ :=
    closure_minimal (hχsupp ▸ interior_subset) hK₂.isClosed
  let X : Ambient r (1 + 0) 0 → Ambient r (1 + 0) 0 := fun e => χ e • L e 1
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun e => by
    by_cases he : e ∈ tsupport χ
    · exact hχs.contDiff.contDiffAt.smul
        ((hL.contDiffAt (hO.mem_nhds (hK₂O (hts he)))).clm_apply contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : Ambient r (1 + 0) 0))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds he] with w hw
      simp [X, image_eq_zero_of_notMem_tsupport hw]
  have hXc : HasCompactSupport X :=
    HasCompactSupport.of_support_subset_isCompact hK₂ fun e he =>
      hts (subset_tsupport χ fun h => he (by simp [X, h]))
  have htan : ∀ e ∈ A, IsTangent A e (X e) := fun e he c F hF => by
    by_cases h : χ e = 0
    · simp [X, h]
    · simp [X, (hLA e he (hK₂O (hts (subset_tsupport χ h)))).1 c F hF]
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘadd, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  refine ⟨Θ, hΘs, hΘ0, hΘadd, fun e he hue t ht => ?_⟩
  set w := t - e.2.1 0
  have hspeed : ∀ e₁ ∈ A, e₁.2.1 0 ∈ Icc u v →
      ∀ᶠ e' in 𝓝 e₁, e' ∈ A → ((w • X) e').2.1 0 = w := fun e₁ he₁ h₁ => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hCK₁ ⟨he₁, h₁⟩)] with e' he' heA
    simp [X, (hχone e').1 he', (hLA e' heA (hK₁O he')).2]
  have h := σ.mem_of_heightField (X := w • X) (g := fun _ => w) (contDiff_const.smul hXs)
    (fun e he c F hF => by simp [htan e he c F hF]) hC hspeed (K' := 0) (LipschitzWith.const w)
    (φ := fun s t => t + s * w)
    (fun s t => by simpa using ((hasDerivAt_id s).mul_const w).const_add t) (fun t => by simp)
    (γ := fun s => Θ (s * w) e)
    (fun s => by
      simpa [Function.comp_def] using (hΘ (s * w) e).scomp s ((hasDerivAt_id s).mul_const w))
    (by rwa [zero_mul, hΘ0]) (by rwa [zero_mul, hΘ0]) (fun s hs => ?_) 1
    (right_mem_Icc.2 zero_le_one)
  · rw [one_mul, zero_mul, hΘ0, add_sub_cancel] at h
    exact h
  · rw [zero_mul, hΘ0]
    exact (convex_Icc u v).add_smul_sub_mem hue ht hs

/-- The points of the family at a height, in the space of the family and in `ℝ^∞`. -/
theorem mem_toAmbient_image_iff {t : ℝ} {w : Fin r → ℝ} :
    (w, (fun _ => t), (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ Total.toAmbient '' σ.M ↔
      extendZero r w ∈ levelFibre t (ExtSimplex.vertex 0) (Total.toInf '' σ.M) := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h1 : x.1 = w := congrArg Prod.fst h
    have h2 : x.2.1 = fun _ => t := congrArg (fun e : Ambient r (1 + 0) 0 => e.2.1) h
    exact ⟨x, hx, Prod.ext (congrArg (extendZero r) h1) (Prod.ext h2 (ExtSimplex.eq_vertex_zero _))⟩
  · rintro ⟨x, hx, h⟩
    have h2 : x.2.1 = fun _ => t := congrArg (fun e : TotalInf (1 + 0) 0 => e.2.1) h
    exact ⟨x, hx, Prod.ext (extendZero_injective r (congrArg Prod.fst h))
      (Prod.ext h2 (congrArg Subtype.val (ExtSimplex.eq_vertex_zero x.2.2)))⟩

/-- A point of the family is given by its height and its component in `ℝ^r`. -/
theorem eq_of_mem_toAmbient_image {e : Ambient r (1 + 0) 0} (he : e ∈ Total.toAmbient '' σ.M) :
    e = (e.1, (fun _ => e.2.1 0), (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  obtain ⟨x, -, rfl⟩ := he
  exact Prod.ext rfl (Prod.ext (funext fun i => congrArg x.2.1 (Subsingleton.elim (α := Fin 1) i 0))
    (congrArg Subtype.val (ExtSimplex.eq_vertex_zero x.2.2)))

end HigherBord.PBordSimplex

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)

variable {k r : ℕ} {K : Fin (1 + 0) → ℕ} (σ : PBordSimplex r (1 + k) (1 + 0) K 0)
  {M : ClosedManifold k}

/-- **Fibres move smoothly**: a closed manifold embedded as the fibre over one height inside an
interval is embedded as the fibres over the heights near it, by maps that depend smoothly on the
height. -/
theorem PBordSimplex.exists_fibreFamily (j : Fin (K 0 + 1)) {u v c : ℝ} (huv : Icc u v ⊆
    Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (hc : c ∈ Icc u v) {i : M.carrier → ℕ → ℝ}
    (hi : IsStablyPlaced (levelFibre c (ExtSimplex.vertex 0) (Total.toInf '' σ.M)) i) :
    ∃ e : ℝ → M.carrier → Fin r → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞ (fun y : ℝ × M.carrier => e y.1 y.2) ∧
      (∀ x, extendZero r (e c x) = i x) ∧ ∀ t ∈ Icc u v, IsPlaced
        {w | extendZero r w ∈ levelFibre t (ExtSimplex.vertex 0) (Total.toInf '' σ.M)} (e t) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, hΘA⟩ := σ.exists_fibreFlow j huv
  obtain ⟨e₀, ⟨⟨he₀, he₀i, he₀d⟩, he₀r⟩, hei⟩ := hi.exists_isPlaced (R := r) <| by
    rintro _ ⟨x, -, hx⟩
    exact ⟨x.1, congrArg Prod.fst hx⟩
  let P : ℝ → (Fin r → ℝ) → Ambient r (1 + 0) 0 := fun t w =>
    (w, (fun _ => t), (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  have hP : ∀ t, ContDiff ℝ ∞ (P t) := fun t => by fun_prop
  have hmem : ∀ x, P c (e₀ x) ∈ Total.toAmbient '' σ.M := fun x =>
    σ.mem_toAmbient_image_iff.2 (he₀r.subset (mem_range_self x))
  let e : ℝ → M.carrier → Fin r → ℝ := fun t x => (Θ (t - c) (P c (e₀ x))).1
  have he : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞
      (fun y : ℝ × M.carrier => e y.1 y.2) :=
    (contDiff_fst.comp hΘ).contMDiff.comp (((contDiff_id.sub contDiff_const).contMDiff.comp
      contMDiff_fst).prodMk_space ((hP c).contMDiff.comp (he₀.comp contMDiff_snd)))
  have hk : ∀ t ∈ Icc u v, ∀ x, Θ (t - c) (P c (e₀ x)) ∈ Total.toAmbient '' σ.M ∧
      Θ (t - c) (P c (e₀ x)) = P t (e t x) := fun t ht x => by
    obtain ⟨h1, h2⟩ := hΘA _ (hmem x) hc t ht
    refine ⟨h1, (σ.eq_of_mem_toAmbient_image h1).trans ?_⟩
    exact congrArg (fun s => P s (e t x)) h2
  have hback : ∀ t ∈ Icc u v, ∀ x, (Θ (c - t) (P t (e t x))).1 = e₀ x := fun t ht x => by
    rw [← (hk t ht x).2, ← hΘadd, sub_add_sub_cancel, sub_self, hΘ0]
  refine ⟨e, he, fun x => ?_, fun t ht => ⟨⟨?_, fun x y h => he₀i ?_, fun x => ?_⟩, ?_⟩⟩
  · show extendZero r (Θ (c - c) (P c (e₀ x))).1 = i x
    rw [sub_self, hΘ0]
    exact hei x
  · exact he.comp (contMDiff_const.prodMk contMDiff_id)
  · rw [← hback t ht x, ← hback t ht y, h]
  · exact injective_mfderiv_of_comp_eq (he.comp (contMDiff_const.prodMk contMDiff_id))
      (contDiff_fst.comp (hΘ.comp (contDiff_const.prodMk (hP t)))) (hback t ht) (he₀d x)
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun w hw => ?_
    · obtain ⟨h1, h2⟩ := hk t ht x
      exact σ.mem_toAmbient_image_iff.1 (h2 ▸ h1 :)
    · obtain ⟨h1, h2⟩ := hΘA _ (σ.mem_toAmbient_image_iff.2 hw) ht c hc
      have h3 := σ.eq_of_mem_toAmbient_image h1
      rw [h2] at h3
      rw [h3] at h1
      obtain ⟨x, hx⟩ := he₀r.superset (σ.mem_toAmbient_image_iff.1 h1)
      refine ⟨x, ?_⟩
      show (Θ (t - c) (P c (e₀ x))).1 = w
      rw [hx]
      refine (congrArg (fun z => (Θ (t - c) z).1) h3.symm).trans ?_
      rw [← hΘadd, sub_add_sub_cancel, sub_self, hΘ0]

end HigherBord
