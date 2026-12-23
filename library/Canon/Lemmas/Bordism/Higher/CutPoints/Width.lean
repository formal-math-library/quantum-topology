import Canon.Lemmas.Bordism.Higher.CutPoints.Wide
import Canon.Lemmas.Bordism.Higher.HalfBoxImage
import Canon.Lemmas.Bordism.Higher.TangentField

/-!
# Manifolds cut transversally are so in a neighbourhood of the cut points

A smooth family of closed framed manifolds that is cut transversally at its cut points is cut
transversally within some distance of them, as long as the parameters stay in a compact set.  Over
the box spanned by the cut points the manifolds are bounded.  The reason is that surjectivity of a
linear map on the vertical tangent spaces is an open condition, and the family is proper.

## Main results

* `HigherBord.eventually_surjective_verticalSpace`: the condition is open.
* `HigherBord.eventually_surjective_of_cut`: one distance serves a compact set of parameters.
* `HigherBord.CutData.IsClosed.eventually_wide`: the same for the graphs of framed manifolds.
* `HigherBord.CutData.IsContinuation.eventually_wideAtWall`: the same at the boundary.
-/

open Bundle CobordismProgram CobordismProgram.Fold Filter Set Topology
open scoped ContDiff

namespace HigherBord

section Family

variable {r n d l c : ℕ} {M : Set (Total r d l)}

/-- **Surjectivity on the vertical tangent spaces is an open condition**: if a linear map is onto
on the vertical tangent vectors at a point of a family submersed onto the simplex, it is so at the
nearby points of the family. -/
theorem eventually_surjective_verticalSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hM : ∀ x ∈ M, IsSubmersiveOnAt c (Total.toAmbient '' M)
      (simplexProj r d l) (simplexDirection l) x.toAmbient)
    (P : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] V) {x : Total r d l} (hx : x ∈ M)
    (hP : ∀ w, ∃ v ∈ verticalSpace M x, P v = w) :
    ∀ᶠ y in 𝓝 x, y ∈ M → ∀ w, ∃ v ∈ verticalSpace M y, P v = w := by
  let Q : Ambient r d l →L[ℝ] V × (Fin (l + 1) → ℝ) :=
    (P.comp ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hT : ∀ y ∈ Total.toAmbient '' M, ∀ e, IsTangent (Total.toAmbient '' M) y e →
      Q e ∈ Submodule.prod (⊤ : Submodule ℝ V) (simplexDirection l) := by
    rintro _ ⟨y, hy, rfl⟩ e he
    obtain ⟨-, k, F, -, hF, hmaps, -⟩ := hM y hy
    exact ⟨trivial, hmaps e (he k F hF)⟩
  have hQ : IsSubmersiveOnAt c (Total.toAmbient '' M)
      (Q : Ambient r d l →ₗ[ℝ] V × (Fin (l + 1) → ℝ))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
    obtain ⟨hxM, k, F, hk, hF, hmaps, honto⟩ := hM x hx
    refine ⟨hxM, k, F, hk, hF, fun e he => ⟨trivial, hmaps e he⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hew⟩ := honto w.2 hw.2
    obtain ⟨v, hv, hvw⟩ := hP (w.1 - P (e.1, e.2.1))
    have hv' : fderiv ℝ F x.toAmbient ((v.1, v.2, 0) : Ambient r d l) = 0 :=
      (mem_tangentSpace_iff.1 hv) k F hF
    refine ⟨(v.1, v.2, 0) + e, by rw [map_add, hv', he, add_zero], Prod.ext ?_ ?_⟩
    · show P (v.1 + e.1, v.2 + e.2.1) = w.1
      rw [← Prod.mk_add_mk, map_add, hvw, sub_add_cancel]
    · show 0 + e.2.2 = w.2
      rw [zero_add]
      exact hew
  obtain ⟨L, U, hU, hxU, -, hL⟩ := hQ.exists_tangent_lift hT
    (W := fun _ => ContinuousLinearMap.inl ℝ V (Fin (l + 1) → ℝ))
    (.of_forall fun _ => contDiffAt_const) fun _ v => ⟨trivial, Submodule.zero_mem _⟩
  have hc : Continuous (Total.toAmbient : Total r d l → Ambient r d l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  filter_upwards [hc.continuousAt.eventually (hU.mem_nhds hxU)] with y hy hyM w
  obtain ⟨htan, hLw⟩ := hL _ hy ⟨y, hyM, rfl⟩ w
  have h2 : (L y.toAmbient w).2.2 = 0 := congrArg Prod.snd hLw
  refine ⟨((L y.toAmbient w).1, (L y.toAmbient w).2.1), mem_tangentSpace_iff.2 fun k F hF => ?_,
    congrArg Prod.fst hLw⟩
  have h3 : ((L y.toAmbient w).1, (L y.toAmbient w).2.1, (0 : Fin (l + 1) → ℝ)) =
      L y.toAmbient w := Prod.ext rfl (Prod.ext rfl h2.symm)
  show fderiv ℝ F y.toAmbient ((L y.toAmbient w).1, (L y.toAmbient w).2.1, 0) = 0
  rw [h3]
  exact htan k F hF

variable {k : Fin d → ℕ} {Ω : Set ((Fin d → ℝ) × ExtSimplex l)} {K : Set (ExtSimplex l)}

/-- The cut points depend continuously on the parameter. -/
theorem CutSimplex.continuous_t {k : ℕ} (t : CutSimplex k l) (j : Fin (k + 1)) :
    Continuous (t.t j) := by
  obtain ⟨G, hG, hGt⟩ := t.smooth_t j
  exact (hG.continuous.comp continuous_subtype_val).congr hGt

/-- The closed boxes over a compact set of parameters lie in a compact set. -/
theorem exists_isCompact_closedBox (t : ∀ i : Fin d, CutSimplex (k i) l) (hK : IsCompact K)
    (C : ℝ) : ∃ B : Set (Fin d → ℝ), IsCompact B ∧
      ∀ ε ≤ C, ∀ q ∈ closedBox ε t, q.2 ∈ K → q ∈ B ×ˢ K := by
  choose a ha using fun i => hK.bddBelow_image ((t i).continuous_t 0).continuousOn
  choose b hb using fun i => hK.bddAbove_image ((t i).continuous_t (Fin.last (k i))).continuousOn
  refine ⟨Icc (fun i => a i - C) fun i => b i + C, isCompact_Icc, fun ε hε q hq hqK =>
    ⟨⟨fun i => ?_, fun i => ?_⟩, hqK⟩⟩
  · have := ha i ⟨_, hqK, rfl⟩
    have := (hq i).1
    show a i - C ≤ q.1 i
    linarith
  · have := hb i ⟨_, hqK, rfl⟩
    have := (hq i).2
    show q.1 i ≤ b i + C
    linarith

/-- **A family cut transversally is so near the cut points over a compact set of parameters**: if a
linear map is onto on the vertical tangent vectors at the points of a closed set `C` that lie on a
cut, it is so within some distance of the cut, inside the closed box. -/
theorem eventually_surjective_of_cut {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hM : IsFamily n Ω M) {C : Set (Total r d l)} (hC : IsClosed C)
    (P : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] V) (t : ∀ i : Fin d, CutSimplex (k i) l) (i : Fin d)
    (hP : ∀ x ∈ M, x ∈ C → AtCut t i x.2 → ∀ w, ∃ v ∈ verticalSpace M x, P v = w)
    (hK : IsCompact K) (hKΩ : Prod.snd ⁻¹' K ⊆ Ω) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ M, x ∈ C → x.2.2 ∈ K → NearCut ε t i x.2 →
      ∀ w, ∃ v ∈ verticalSpace M x, P v = w := by
  by_contra hcon
  obtain ⟨ε, hε, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hε₀ : Tendsto ε atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  push Not at hcon
  choose x hxM hxC hxK hxi w hw using hcon
  choose hbox j hj using hxi
  -- the points stay over a compact set
  obtain ⟨c, hc⟩ := hε₀.bddAbove_range
  obtain ⟨B, hB, hBq⟩ := exists_isCompact_closedBox t hK c
  obtain ⟨y, hy, φ, hφ, hφy⟩ := (hM.isCompact_inter _ (fun q hq => hKΩ hq.2)
    (hB.prod hK)).tendsto_subseq (x := x) fun n => ⟨hxM n, hBq _ (hc ⟨n, rfl⟩) _ (hbox n) (hxK n)⟩
  -- one of the cut points occurs infinitely often
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∃ᶠ n in atTop, j (φ n) = j₀ := by
    by_contra! h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn _ rfl
  have hyC : y ∈ C := hC.mem_of_tendsto hφy (.of_forall fun n => hxC _)
  have hlim : Tendsto (fun n => |(x (φ n)).2.1 i - (t i).t j₀ (x (φ n)).2.2| - ε (φ n)) atTop
      (𝓝 (|y.2.1 i - (t i).t j₀ y.2.2| - 0)) := by
    have hcont : Continuous fun x : Total r d l => |x.2.1 i - (t i).t j₀ x.2.2| := by
      have := (t i).continuous_t j₀
      fun_prop
    exact ((hcont.tendsto y).comp hφy).sub (hε₀.comp hφ.tendsto_atTop)
  have h0 : |y.2.1 i - (t i).t j₀ y.2.2| - 0 ≤ 0 :=
    le_of_tendsto_of_frequently hlim (hj₀.mono fun n hn => by
      have := hj (φ n)
      rw [hn] at this
      linarith)
  have hcut : AtCut t i y.2 := ⟨j₀, sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))⟩
  obtain ⟨n, hn⟩ := (hφy.eventually (eventually_surjective_verticalSpace hM.submersion P hy.1
    (hP y hy.1 hyC hcut))).exists
  obtain ⟨v, hv, hvw⟩ := hn (hxM _) (w _)
  exact hw _ v hv hvw

end Family

section Graph

variable {n d l m r : ℕ} {k : Fin d → ℕ} {K : Set (ExtSimplex l)}

/-- Over a compact set of parameters a structured family is a family `M` in one euclidean space,
whose vertical vectors are those of its graph. -/
theorem exists_isFamily_of_isCompact {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {e : ℕ} {G : Set (GraphInf F E d l)}
    (h : IsStructuredFamily F E e univ G) (hK : IsCompact K) :
    ∃ (Ω : Set ((Fin d → ℝ) × ExtSimplex l)) (r : ℕ) (M : Set (Total r d l)),
      Prod.snd ⁻¹' K ⊆ Ω ∧ IsFamily e Ω M ∧
        (∀ z ∈ G, z.1.1.2.2 ∈ K → ∃ x ∈ M, x.toInf = z.1.1) ∧
          ∀ x ∈ M, ∀ p : (ℕ → ℝ) × (Fin d → ℝ) → Prop,
            (∃ z ∈ G, z.1.1 = x.toInf ∧ p z.1.2) ↔
              ∃ v ∈ verticalSpace M x, p (extendZero r v.1, v.2) := by
  obtain ⟨U, -, hKU, r, M, f, hM, -, hG⟩ := h.exists_of_isCompact isOpen_univ hK
  have hG' : ∀ z, z ∈ bundleGraph f ↔ z ∈ G ∧ z.1.1.2.2 ∈ U := fun z => by
    rw [hG]
    rfl
  refine ⟨univ ∩ Prod.snd ⁻¹' U, r, M, fun x hx => ⟨trivial, hKU hx⟩, hM, fun z hz hzK => ?_,
    fun x hx p => ?_⟩
  · obtain ⟨q, rfl⟩ := (hG' z).2 ⟨hz, hKU hzK⟩
    exact ⟨q.1.1, q.2.1, rfl⟩
  · constructor
    · rintro ⟨z, hz, hzx, hp⟩
      obtain ⟨q, rfl⟩ := (hG' z).2 ⟨hz, by
        rw [hzx]
        exact (hM.mem_domain x hx).2⟩
      obtain rfl : q.1.1 = x := Total.toInf_injective hzx
      exact ⟨q.1.2, q.2.2, hp⟩
    · rintro ⟨v, hv, hp⟩
      let q : verticalBundle M := ⟨(x, v), hx, hv⟩
      exact ⟨_, ((hG' _).1 ⟨q, rfl⟩).1, rfl, hp⟩

/-- The first coordinate in `ℝ^∞`. -/
theorem extendZero_apply_zero (r : ℕ) (v : Fin r → ℝ) : extendZero r v 0 = firstCoord r v := by
  unfold extendZero firstCoord
  split_ifs <;> rfl

/-- The coordinates of a vector from `i` on. -/
noncomputable def coordsFrom (r : ℕ) (i : Fin d) :
    (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ({i' : Fin d // i ≤ i'} → ℝ) :=
  (ContinuousLinearMap.pi fun i' => ContinuousLinearMap.proj i'.1).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- The first coordinate in `ℝ^∞` of a vector and its coordinates from `i` on. -/
noncomputable def wallCoordsFrom (r : ℕ) (i : Fin d) :
    (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ × ({i' : Fin d // i ≤ i'} → ℝ) :=
  ((firstCoord r).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod (coordsFrom r i)

/-- Submersivity at a cut, on a subspace of vertical vectors. -/
theorem surjective_coordsFrom_iff {i : Fin d} {V : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ))} :
    (∀ w, ∃ v ∈ V, coordsFrom r i v = w) ↔
      ∀ u : Fin d → ℝ, ∃ v ∈ V, ∀ i', i ≤ i' → v.2 i' = u i' := by
  constructor
  · intro h u
    obtain ⟨v, hv, hvu⟩ := h fun i' => u i'.1
    exact ⟨v, hv, fun i' hi => congrFun hvu ⟨i', hi⟩⟩
  · intro h w
    obtain ⟨v, hv, hvw⟩ := h fun i' => if hi : i ≤ i' then w ⟨i', hi⟩ else 0
    exact ⟨v, hv, funext fun i' => (hvw i'.1 i'.2).trans (dif_pos i'.2)⟩

/-- Crossing the hyperplane inside a cut, on a subspace of vertical vectors. -/
theorem surjective_wallCoordsFrom_iff {i : Fin d} {V : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ))} :
    (∀ w, ∃ v ∈ V, wallCoordsFrom r i v = w) ↔ (∀ w, ∃ v ∈ V, coordsFrom r i v = w) ∧
      ∃ v ∈ V, firstCoord r v.1 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0 := by
  constructor
  · refine fun h => ⟨fun w => ?_, ?_⟩
    · obtain ⟨v, hv, hvw⟩ := h (0, w)
      exact ⟨v, hv, congrArg Prod.snd hvw⟩
    · obtain ⟨v, hv, hvw⟩ := h (1, 0)
      exact ⟨v, hv, (congrArg Prod.fst hvw).trans_ne one_ne_zero,
        fun i' hi => congrFun (congrArg Prod.snd hvw) ⟨i', hi⟩⟩
  · rintro ⟨h, v₀, hv₀, hne, h0⟩ w
    obtain ⟨v, hv, hvw⟩ := h w.2
    refine ⟨v + ((w.1 - firstCoord r v.1) / firstCoord r v₀.1) • v₀,
      V.add_mem hv (V.smul_mem _ hv₀), Prod.ext ?_ ?_⟩
    · show firstCoord r (v.1 + ((w.1 - firstCoord r v.1) / firstCoord r v₀.1) • v₀.1) = w.1
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, add_sub_cancel]
    · funext i'
      show v.2 i'.1 + (w.1 - firstCoord r v.1) / firstCoord r v₀.1 * v₀.2 i'.1 = w.2 i'
      rw [h0 i'.1 i'.2, mul_zero, add_zero]
      exact congrFun hvw i'

namespace CutData

variable {p q : CutData n d m k l}

/-- **Closed manifolds are cut transversally near their cut points**, within one distance for a
compact set of parameters. -/
theorem IsClosed.eventually_wide (h : q.IsClosed) (hK : IsCompact K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ β i, ∀ z ∈ q.graph β, z.1.1.2.2 ∈ K → NearCut ε q.cut i z.1.1.2 →
      GraphInf.IsCutAt (q.graph β) i z.1.1 := by
  refine eventually_all.2 fun β => eventually_all.2 fun i => ?_
  obtain ⟨Ω, r, M, hKΩ, hM, hGM, hMG⟩ := exists_isFamily_of_isCompact (h.isFamily β) hK
  have key : ∀ x ∈ M, GraphInf.IsCutAt (q.graph β) i x.toInf ↔
      ∀ w, ∃ v ∈ verticalSpace M x, coordsFrom r i v = w := fun x hx => by
    rw [surjective_coordsFrom_iff]
    exact forall_congr' fun u => hMG x hx fun v => ∀ i', i ≤ i' → v.2 i' = u i'
  filter_upwards [eventually_surjective_of_cut hM isClosed_univ (coordsFrom r i) q.cut i
    (fun x hx _ hi => (key x hx).1 (by
      obtain ⟨z, hz, hzx, -⟩ := (hMG x hx fun _ => True).2 ⟨0, Submodule.zero_mem _, trivial⟩
      have := h.isCutAt β i z hz
      rw [hzx] at this
      exact this hi)) hK hKΩ] with ε hε z hz hzK hi
  obtain ⟨x, hx, hxz⟩ := hGM z hz hzK
  rw [← hxz] at hzK hi ⊢
  exact (key x hx).2 (hε x hx trivial hzK hi)

/-- **Closed manifolds that cross the hyperplane inside the cuts do so near the cut points**, within
one distance for a compact set of parameters. -/
theorem IsContinuation.eventually_wideAtWall (h : q.IsContinuation p) (hK : IsCompact K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ β i, ∀ z ∈ q.graph β, z.1.1.1 0 = 0 → z.1.1.2.2 ∈ K →
      NearCut ε q.cut i z.1.1.2 → GraphInf.IsCrossingAt (q.graph β) i z.1.1 := by
  refine eventually_all.2 fun β => eventually_all.2 fun i => ?_
  obtain ⟨Ω, r, M, hKΩ, hM, hGM, hMG⟩ := exists_isFamily_of_isCompact (h.isClosed.isFamily β) hK
  have key : ∀ x ∈ M, (GraphInf.IsCutAt (q.graph β) i x.toInf ∧
      GraphInf.IsCrossingAt (q.graph β) i x.toInf) ↔
        ∀ w, ∃ v ∈ verticalSpace M x, wallCoordsFrom r i v = w := fun x hx => by
    rw [surjective_wallCoordsFrom_iff, surjective_coordsFrom_iff]
    refine and_congr (forall_congr' fun u => hMG x hx fun v => ∀ i', i ≤ i' → v.2 i' = u i') ?_
    simp only [← extendZero_apply_zero]
    exact hMG x hx fun v => v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0
  have hC : _root_.IsClosed {x : Total r d l | firstCoord r x.1 = 0} :=
    isClosed_eq ((firstCoord r).continuous_of_finiteDimensional.comp continuous_fst)
      continuous_const
  filter_upwards [eventually_surjective_of_cut hM hC (wallCoordsFrom r i) q.cut i
    (fun x hx hx0 hi => (key x hx).1 (by
      obtain ⟨z, hz, hzx, -⟩ := (hMG x hx fun _ => True).2 ⟨0, Submodule.zero_mem _, trivial⟩
      have h1 := h.isClosed.isCutAt β i z hz
      have h2 := h.isCrossingAt β i z hz
      rw [hzx] at h1 h2
      exact ⟨h1 hi, h2 ((extendZero_apply_zero r x.1).trans hx0) hi⟩)) hK hKΩ]
    with ε hε z hz h0 hzK hi
  obtain ⟨x, hx, hxz⟩ := hGM z hz hzK
  rw [← hxz] at h0 hzK hi ⊢
  exact ((key x hx).2 (hε x hx ((extendZero_apply_zero r x.1).symm.trans h0) hzK hi)).2

/-- **Closed manifolds are bounded over the box** for a compact set of parameters. -/
theorem IsClosed.exists_bound (h : q.IsClosed) (hK : IsCompact K) (c : ℝ) :
    ∃ C : ℝ, ∀ β, ∀ z ∈ q.graph β, z.1.1.2.2 ∈ K → ∀ ε ≤ c, z.1.1.2 ∈ closedBox ε q.cut →
      ∀ a, |z.1.1.1 a| ≤ C := by
  obtain ⟨B, hB, hBq⟩ := exists_isCompact_closedBox q.cut hK c
  have hC : ∀ β, ∃ C : ℝ, ∀ z ∈ q.graph β, z.1.1.2.2 ∈ K → ∀ ε ≤ c,
      z.1.1.2 ∈ closedBox ε q.cut → ∀ a, |z.1.1.1 a| ≤ C := fun β => by
    obtain ⟨Ω, r, M, hKΩ, hM, hGM, -⟩ := exists_isFamily_of_isCompact (h.isFamily β) hK
    obtain ⟨C, hC⟩ := ((hM.isCompact_inter _ (fun q hq => hKΩ hq.2) (hB.prod hK)).image
      continuous_fst).isBounded.exists_norm_le
    refine ⟨C, fun z hz hzK ε hε hbox a => ?_⟩
    obtain ⟨x, hx, hxz⟩ := hGM z hz hzK
    rw [← hxz] at hzK hbox ⊢
    have hxC : ‖x.1‖ ≤ C := hC x.1 ⟨x, ⟨hx, hBq ε hε x.2 hbox hzK⟩, rfl⟩
    show |extendZero r x.1 a| ≤ C
    unfold extendZero
    split_ifs with ha
    · exact (norm_le_pi_norm x.1 ⟨a, ha⟩).trans hxC
    · rw [abs_zero]
      exact (norm_nonneg _).trans hxC
  choose C hC using hC
  obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
  exact ⟨C', fun β z hz hzK ε hε hbox a => (hC β z hz hzK ε hε hbox a).trans (hC' ⟨β, rfl⟩)⟩

end CutData

end Graph

end HigherBord
