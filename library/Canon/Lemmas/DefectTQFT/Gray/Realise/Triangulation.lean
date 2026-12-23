/-
Complexes of triangulated pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Semilinear
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkVolume
import Canon.Lemmas.DefectTQFT.Bord.Subdivision
import Canon.Lemmas.FurtherNotions.ChartOrientation

/-!
# Complexes of triangulated pictures

A finite simplicial complex in space on whose open simplices the mark and the normal vectors of a
picture are constant is a decorated complex with a chart on the picture, provided that no simplex
exceeds the dimension of its stratum and that the orientation value of a simplex that is top in
its stratum does not vanish. A semilinear picture on a semilinear set has such complexes.

## Main results

* `DefectTQFT.exists_subcomplex_space_eq`: the subcomplex filling a set of whole open simplices.
* `DefectTQFT.exists_subcomplex_of_isSemilinear`: a complex with a given space on whose open
  simplices a semilinear function is constant.
* `DefectTQFT.exists_chart_of_triangulation`: the decorated complex and its chart.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

section Subcomplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}

/-- A closed set inside the space of a finite complex whose open simplices lie in it or miss it
is the space of the subcomplex of the simplices inside it. -/
theorem exists_subcomplex_space_eq (T₀ : Geometry.SimplicialComplex ℝ E) (hfin : T₀.faces.Finite)
    {S : Set E} (hclosed : IsClosed S) (hST : S ⊆ T₀.space)
    (hconst : ∀ σ ∈ T₀.faces, ∀ w w' : E → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) →
      ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 → ((∑ v ∈ σ, w v • v) ∈ S ↔ (∑ v ∈ σ, w' v • v) ∈ S)) :
    ∃ T : Geometry.SimplicialComplex ℝ E,
      (∀ σ, σ ∈ T.faces ↔ σ ∈ T₀.faces ∧ convexHull ℝ (σ : Set E) ⊆ S) ∧
      T.faces.Finite ∧ T.space = S := by
  classical
  have hmem : ∀ σ ∈ T₀.faces, ∀ w : E → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
      ((∑ v ∈ σ, w v • v) ∈ S ↔ convexHull ℝ (σ : Set E) ⊆ S) := by
    intro σ hσ w hw hw1
    refine ⟨fun hS' => ?_, fun h => h (mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩)⟩
    intro x hx
    obtain ⟨b, hb0, hb1, rfl⟩ := mem_convexHull'.1 hx
    -- the point is a limit of means with positive weights
    have hlim : Filter.Tendsto (fun t : ℝ => ∑ v ∈ σ, ((1 - t) * b v + t * w v) • v)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ v ∈ σ, b v • v)) := by
      refine ((by fun_prop : Continuous fun t : ℝ => ∑ v ∈ σ, ((1 - t) * b v + t * w v) • v
        ).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine hclosed.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hpos : ∀ v ∈ σ, 0 < (1 - t) * b v + t * w v := fun v hv => by
      have := hb0 v hv
      have := mul_pos ht.1 (hw v hv)
      nlinarith [ht.2]
    exact (hconst σ hσ _ w hpos hw (by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hb1, hw1]; ring) hw1).2 hS'
  let faces : Set (Finset E) := {σ | σ ∈ T₀.faces ∧ convexHull ℝ (σ : Set E) ⊆ S}
  let T : Geometry.SimplicialComplex ℝ E :=
    { faces := faces
      indep := fun h => T₀.indep h.1
      isRelLowerSet_faces := fun σ hσ => ⟨T₀.nonempty_of_mem_faces hσ.1, fun τ hτσ hτ =>
        ⟨T₀.down_closed hσ.1 hτσ hτ,
          (convexHull_mono (Finset.coe_subset.2 hτσ)).trans hσ.2⟩⟩
      inter_subset_convexHull := fun h h' => T₀.inter_subset_convexHull h.1 h'.1 }
  refine ⟨T, fun σ => Iff.rfl, hfin.subset fun σ hσ => hσ.1, ?_⟩
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ hσ => hσ.2) fun x hx => ?_
  have hx0 := hST hx
  rw [Geometry.SimplicialComplex.mem_space_iff] at hx0
  obtain ⟨σ, hσ, hxσ⟩ := hx0
  obtain ⟨b, hb0, hb1, rfl⟩ := mem_convexHull'.1 hxσ
  set τ := σ.filter fun v => b v ≠ 0
  have hsum : ∑ v ∈ τ, b v = 1 := by rwa [sum_filter_ne_zero]
  have hτne : τ.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.1 h] at hsum
  have hτ : τ ∈ T₀.faces := T₀.down_closed hσ (filter_subset _ _) hτne
  have hpt : ∑ v ∈ τ, b v • v = ∑ v ∈ σ, b v • v := by
    refine sum_filter_of_ne fun v _ hv => ?_
    intro h
    exact hv (by rw [h, zero_smul])
  have hpos : ∀ v ∈ τ, 0 < b v := fun v hv =>
    (hb0 v (mem_of_mem_filter v hv)).lt_of_ne' (mem_filter.1 hv).2
  rw [← hpt] at hx ⊢
  have hsub := (hmem τ hτ b hpos hsum).1 hx
  exact Geometry.SimplicialComplex.convexHull_subset_space (K := T) ⟨hτ, hsub⟩
    (mem_convexHull'.2 ⟨b, fun v hv => (hpos v hv).le, hsum, rfl⟩)

/-- A semilinear set inside the space of a finite complex is the space of a finite complex on
whose open simplices a given semilinear function is constant. -/
theorem exists_subcomplex_of_isSemilinear {f : E → α} (hf : IsSemilinear f) {S : Set E}
    (hS : IsSemilinear fun x => x ∈ S) (hclosed : IsClosed S)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = S ∧
      ∀ σ ∈ T.faces, ∀ w w' : E → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) →
        ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
        f (∑ v ∈ σ, w v • v) = f (∑ v ∈ σ, w' v • v) := by
  classical
  obtain ⟨T₀, hfin, hsp, -, hconst⟩ := (hS.map₂ hf Prod.mk).exists_subdivision K hK
  obtain ⟨T, hT, hTfin, hTS⟩ := exists_subcomplex_space_eq T₀ hfin hclosed (hsp.symm ▸ hSK)
    fun σ hσ w w' hw hw' h1 h1' =>
      Iff.of_eq (congrArg Prod.fst (hconst σ hσ w w' hw hw' h1 h1'))
  exact ⟨T, hTfin, hTS, fun σ hσ w w' hw hw' h1 h1' =>
    congrArg Prod.snd (hconst σ ((hT σ).1 hσ).1 w w' hw hw' h1 h1')⟩

end Subcomplex

variable {L : Fin 4 → Type u} {c : ℕ}

/-- A finite complex in space on whose open simplices the mark and the normal vectors are
constant gives a decorated complex with a chart on the picture. The vertices are numbers, `g`
puts them in space. -/
theorem exists_chart_of_triangulation (T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (hfin : T.faces.Finite) (μ : (Fin 3 → ℝ) → Mark L) (ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ))
    (hconst : ∀ σ ∈ T.faces, ∀ w w' : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) →
      (∀ v ∈ σ, 0 < w' v) → ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
      μ (∑ v ∈ σ, w v • v) = μ (∑ v ∈ σ, w' v • v) ∧
        ν (∑ v ∈ σ, w v • v) = ν (∑ v ∈ σ, w' v • v))
    (hdim : ∀ σ ∈ T.faces,
      σ.card + c ≤ (μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum.1 + 1)
    (hne : ∀ σ ∈ T.faces, ∀ (k : ℕ) (q : Fin k → Fin 3 → ℝ), Function.Injective q →
      univ.image q = σ → k + c = (μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum.1 + 1 →
      markVolume μ ν k q ≠ 0) :
    ∃ (P : StratifiedComplex L c) (g : ℕ → Fin 3 → ℝ) (φ : P.PictureIso T.space μ ν),
      (∀ s ∈ P.faces, Set.InjOn g s ∧ s.image g ∈ T.faces) ∧
      (∀ σ ∈ T.faces, ∃ s ∈ P.faces, s.image g = σ) ∧
      (∀ x, (φ.toHomeomorph x).1 = evalAt P g x) ∧
      ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k), P.IsTop s →
        0 < ((P.orient s : ℤ) : ℝ) * markVolume μ ν k fun a => g (s.orderEmbOfFin hs a) := by
  classical
  have hcentre : ∀ σ ∈ T.faces, ∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
      μ (∑ v ∈ σ, w v • v) = μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v) ∧
        ν (∑ v ∈ σ, w v • v) = ν (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v) := fun σ hσ w hw hw1 => by
    have hc : 0 < (σ.card : ℝ) := by exact_mod_cast card_pos.2 (T.nonempty_of_mem_faces hσ)
    exact hconst σ hσ w (fun _ => (σ.card : ℝ)⁻¹) hw (fun _ _ => inv_pos.2 hc) hw1
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
  -- the value of a tuple of means of a listing of a simplex
  have hmean : ∀ (k : ℕ) (q : Fin (k + 1) → Fin 3 → ℝ), Function.Injective q →
      univ.image q ∈ T.faces → ∀ W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, (∀ i, ∑ j, W i j = 1) →
      (∀ b, 0 < ∑ i, ((k : ℝ) + 1)⁻¹ * W i b) →
      markVolume μ ν (k + 1) (fun i => ∑ j, W i j • q j) = W.det * markVolume μ ν (k + 1) q := by
    intro k q hq hσ W hW hpos
    have hwt : ∀ e : Fin (k + 1) → ℝ, (∀ b, 0 < e b) → ∑ b, e b = 1 →
        μ (∑ b, e b • q b) = μ (∑ v ∈ univ.image q, ((univ.image q).card : ℝ)⁻¹ • v) ∧
          ν (∑ b, e b • q b) = ν (∑ v ∈ univ.image q, ((univ.image q).card : ℝ)⁻¹ • v) := by
      intro e he he1
      have hinv : ∀ b, Function.invFun q (q b) = b := Function.leftInverse_invFun hq
      have h := hcentre _ hσ (fun v => e (Function.invFun q v)) (fun v _ => he _)
        (by rw [sum_image fun a _ b _ h => hq h]; simpa only [hinv] using he1)
      rw [sum_image fun a _ b _ h => hq h] at h
      simpa only [hinv] using h
    have he : ∑ b : Fin (k + 1), ∑ i, ((k : ℝ) + 1)⁻¹ * W i b = 1 := by
      rw [sum_comm]
      simp only [← mul_sum, hW, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    have hcomb : ∑ i, ((k : ℝ) + 1)⁻¹ • ∑ j, W i j • q j =
        ∑ b, (∑ i, ((k : ℝ) + 1)⁻¹ * W i b) • q b := by
      simp only [smul_sum, smul_smul, sum_smul]
      exact sum_comm
    obtain ⟨h1, h2⟩ := hwt _ hpos he
    obtain ⟨h3, h4⟩ := hwt (fun _ => ((k : ℝ) + 1)⁻¹) (fun _ => by positivity) (by simp; field_simp)
    simp only [markVolume]
    rw [hcomb, h1, h2, ← h3, ← h4, det_eq_det_differences W hW]
    simp only [sum_smul_differences W hW]
    exact Mark.orientValue_linearChange _
      (Matrix.of fun a j : Fin k => W a.succ j.succ - W 0 j.succ) (fun j => q j.succ - q 0) _
  obtain ⟨P, g, C, hg, hfaces, honto, hC, hor⟩ :=
    exists_spaceChart_of_simplicialComplex (c := c) T hfin (markLabel μ) (markVolume μ ν)
      (fun k q W σ hσ hσq hσc hW hW0 => by
        rcases k with _ | k
        · simp [markVolume]
        subst hσq
        refine hmean k q (fun a b hab => ?_) hσ W hW fun b =>
          Finset.sum_pos (fun i _ => mul_pos (by positivity) (hW0 i b)) univ_nonempty
        exact Finset.card_image_iff.1 (hσc.trans (card_univ.trans (Fintype.card_fin _)).symm)
          (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab)
      (fun σ hσ => ⟨(μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum, hdim σ hσ, fun w hw hw1 => by
          rw [markLabel, (hcentre σ hσ w hw hw1).1],
        fun hc q hq hqm => hne σ hσ _ q hq (eq_of_subset_of_card_le
          (image_subset_iff.2 fun a _ => hqm a)
          (by rw [card_image_of_injective _ hq, card_univ, Fintype.card_fin])) hc⟩)
  refine ⟨P, g, .ofBarycentres C.toHomeomorph C.isPL C.labelAt_eq ?_,
    fun s hs => ⟨hg.mono (coe_subset_vertices hs), hfaces s hs⟩, honto, hC, hor⟩
  intro s k hs p hsT hps _ hdet x hx
  rw [hC, hC]
  have hsf : s ∈ P.faces := hsT.mem_faces
  have hinj : Function.Injective fun a => g (s.orderEmbOfFin hs a) := fun a b h =>
    (s.orderEmbOfFin hs).injective
      (hg (coe_subset_vertices hsf (orderEmbOfFin_mem s hs a))
        (coe_subset_vertices hsf (orderEmbOfFin_mem s hs b)) h)
  have himg : (univ.image fun a => g (s.orderEmbOfFin hs a)) ∈ T.faces := by
    rw [show (fun a => g (s.orderEmbOfFin hs a)) = g ∘ s.orderEmbOfFin hs from rfl,
      ← image_image, image_orderEmbOfFin_univ]
    exact hfaces s hsf
  set W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a j => (p a).1 (s.orderEmbOfFin hs j) with hW
  have hrow : ∀ y : P.Space, P.support y.1 ⊆ s → ∑ j, y.1 (s.orderEmbOfFin hs j) = 1 ∧
      evalAt P g y = ∑ j, y.1 (s.orderEmbOfFin hs j) • g (s.orderEmbOfFin hs j) := fun y hy => by
    constructor
    · rw [← sum_eq_one P y (subset_vertexFinset hsf) hy]
      conv_rhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
      rfl
    · rw [evalAt_eq_sum P g y (subset_vertexFinset hsf) hy]
      conv_lhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
      rfl
  have hxs : P.support x.1 = s := support_eq_of_pos hps hdet (fun _ => by positivity) hx
  have hmix : ∀ b, ∑ i, ((k : ℝ) + 1)⁻¹ * W i b = x.1 (s.orderEmbOfFin hs b) := fun b => by
    rw [hx, Finset.sum_apply]
    rfl
  have hval := hmean k (fun a => g (s.orderEmbOfFin hs a)) hinj himg W
    (fun a => (hrow (p a) (hps a)).1) fun b => by
      rw [hmix]
      exact (x.2.1 _).lt_of_ne'
        ((ne_zero_iff_mem_support x _).2 (hxs.symm ▸ orderEmbOfFin_mem s hs b))
  simp only [markVolume] at hval
  have hcomb : ∑ i, ((k : ℝ) + 1)⁻¹ • ∑ j, W i j • g (s.orderEmbOfFin hs j) = evalAt P g x := by
    rw [(hrow x hxs.le).2]
    simp only [smul_sum, smul_smul, ← hmix, sum_smul]
    exact sum_comm
  rw [hcomb] at hval
  simp only [hC, (hrow (p _) (hps _)).2]
  change 0 < _ * _ * (μ (evalAt P g x)).orientValue ((List.ofFn fun a : Fin k =>
    (∑ j, W a.succ j • g (s.orderEmbOfFin hs j)) - ∑ j, W 0 j • g (s.orderEmbOfFin hs j)) ++ _)
  rw [hval]
  calc (0 : ℝ) < W.det * W.det * (((P.orient s : ℤ) : ℝ) *
        markVolume μ ν (k + 1) fun a => g (s.orderEmbOfFin hs a)) :=
        mul_pos (mul_self_pos.2 (show W.det ≠ 0 from hdet)) (hor s (k + 1) hs hsT)
    _ = _ := by
      simp only [markVolume, frameDet, hW]
      ring

end DefectTQFT

end
