/-
Embeddings that keep the cuts of families of manifolds.
-/
import Canon.Lemmas.Bordism.Higher.StructuredImage
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CutDomain

/-!
# Embeddings that keep the cuts

An embedding of the part over an open set of times and parameters which maps it to itself and keeps
the cut coordinates carries families of structured bordisms with these cuts to such families.

## Main definition and results

* `HigherBord.IsCutEmbedding`: the embeddings.
* `HigherBord.IsCutEmbedding.hasEquationAt`: the preimages of families of manifolds.
* `HigherBord.IsCutEmbedding.exists_strSimplex`: the images of families of structured bordisms.
-/

open Bundle Set Function Filter Topology
open CobordismSingularities.Looping
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l : ℕ}

/-- The map of vertical vectors depends continuously on the point. -/
theorem continuous_imageVec {Ψ : Ambient r d l → Ambient r d l} (hΨ : ContDiff ℝ ∞ Ψ) :
    Continuous (imageVec Ψ) :=
  continuous_const.clm_comp (((hΨ.continuous_fderiv (by simp)).comp
    Total.continuous_toAmbient).clm_comp continuous_const)

/-- The map `Ψ` is an **embedding of the part over** `D` that keeps the coordinates of the simplex
and the cut coordinates. It moves the points by a bounded distance. -/
structure IsCutEmbedding (D : CutDomain d l) (Ψ : Ambient r d l → Ambient r d l) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  simplex (e) : (Ψ e).2.2 = e.2.2
  exists_norm_sub_le : ∃ C, ∀ e, ‖Ψ e - e‖ ≤ C
  mem_base (x : Total r d l) : x.2 ∈ D.base → (imagePoint Ψ x).2 ∈ D.base
  exists_isCompact (R : ℝ) (K) : K ⊆ D.base → IsCompact K → ∃ K' ⊆ D.base, IsCompact K' ∧
    ∀ x : Total r d l, ‖x.1‖ ≤ R → (imagePoint Ψ x).2 ∈ K → x.2 ∈ K'
  injective_fderiv (x : Total r d l) : x.2 ∈ D.base → Injective (fderiv ℝ Ψ x.toAmbient)
  injOn : InjOn (imagePoint Ψ) {x | x.2 ∈ D.base}
  cut (x : Total r d l) (j) : j ∈ D.dirs x.2 ∨ j ∈ D.dirs (imagePoint Ψ x).2 →
    (imagePoint Ψ x).2.1 j = x.2.1 j

namespace IsCutEmbedding

variable {D : CutDomain d l} {Ψ : Ambient r d l → Ambient r d l}

/-- The same directions are cut at a point and at its image. -/
theorem dirs_imagePoint (h : IsCutEmbedding D Ψ) (x : Total r d l) :
    D.dirs (imagePoint Ψ x).2 = D.dirs x.2 := by
  ext j
  refine ⟨fun ⟨i, hi, hix⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, hix⟩ => ⟨i, hi, ?_⟩⟩
  · rw [← h.cut x i (.inr ⟨i, le_rfl, hix⟩)]
    exact hix
  · rw [h.cut x i (.inl ⟨i, le_rfl, hix⟩)]
    exact hix

/-- A set is bounded if its image lies in a bounded set. -/
theorem isBounded (h : IsCutEmbedding D Ψ) {M M' : Set (Total r d l)}
    (hM : Bornology.IsBounded (Prod.fst '' M)) (hM' : ∀ x ∈ M', imagePoint Ψ x ∈ M) :
    Bornology.IsBounded (Prod.fst '' M') := by
  obtain ⟨C, hC⟩ := h.exists_norm_sub_le
  obtain ⟨R, hR⟩ := hM.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := 0) (r := C + R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (norm_fst_le _).trans (hC (Total.toAmbient x))
  exact mem_closedBall_zero_iff.2 ((norm_le_norm_sub_add _ (imagePoint Ψ x).1).trans
    (add_le_add ((norm_sub_rev _ _).trans_le h1)
      (mem_closedBall_zero_iff.1 (hR ⟨_, hM' x hx, rfl⟩))))

/-- On the vectors over a given vector of the simplex the derivative permutes the values of the cut
coordinates. -/
theorem exists_equiv_fderiv (h : IsCutEmbedding D Ψ) {x : Total r d l} (hx : x.2 ∈ D.base)
    {v : Fin (l + 1) → ℝ} (hv : ∑ c, v c = 0) :
    ∃ e : (D.dirs x.2 → ℝ) ≃ (D.dirs x.2 → ℝ), ∀ w : Ambient r d l, w.2.2 = v →
      (fun j : D.dirs x.2 => (fderiv ℝ Ψ x.toAmbient w).2.1 j) = e fun j => w.2.1 j := by
  by_cases hc : ∃ i, (x.2.1 i, x.2.2) ∈ D.cut i
  · obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {i | _} hc
    have hJ (j) : j ∈ D.dirs x.2 ↔ i ≤ j :=
      ⟨fun ⟨i', hi', hx'⟩ => (not_lt.1 (hmin i' hx')).trans hi', fun hj => ⟨i, hj, hi⟩⟩
    obtain ⟨g, ⟨A, hA, hAg⟩, hgx, hg⟩ := D.exists_isSmooth i _ hi
    obtain ⟨p, hp⟩ : ∃ p, fderiv ℝ A x.2.2.1 = p := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, fderiv ℝ Ψ x.toAmbient = L := ⟨_, rfl⟩
    have hLΨ : HasFDerivAt Ψ L x.toAmbient :=
      hL ▸ (h.contDiff.differentiable (by simp) _).hasFDerivAt
    have hLs (w) : (L w).2.2 = w.2.2 := hL ▸ fderiv_simplexCoord h.contDiff h.simplex _ w
    -- on the cut the coordinates from `i` on do not change
    have h1 (w : Ambient r d l) (hw : ∑ c, w.2.2 c = 0) (hwi : w.2.1 i = p w.2.2) {j} (hj : i ≤ j) :
        (L w).2.1 j = w.2.1 j := by
      let s (t : ℝ) : ExtSimplex l := ⟨x.2.2.1 + t • w.2.2, by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw, ExtSimplex.sum_eq_one]⟩
      let z (t : ℝ) : Total r d l :=
        (x.1 + t • w.1, update (x.2.1 + t • w.2.1) i (A (s t).1), s t)
      have hline {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) :
          HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
      have hAx : A x.2.2.1 = x.2.1 i := (hAg x.2.2).trans hgx
      have hz0 : (z 0).toAmbient = x.toAmbient := by
        simp [z, s, Total.toAmbient, hAx]
      have hz : HasDerivAt (fun t => (z t).toAmbient) w 0 := by
        refine (hline x.1 w.1).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.2 fun j => ?_)
          (hline x.2.2.1 w.2.2))
        rcases eq_or_ne j i with rfl | hj
        · have h2 : HasDerivAt (fun t : ℝ => A (x.2.2.1 + t • w.2.2)) (p w.2.2) 0 :=
            hp ▸ (hA.differentiable (by simp) x.2.2.1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
              (hline x.2.2.1 w.2.2) (by simp)
          simpa [z, s, Total.toAmbient, hwi] using h2
        · simpa [z, Total.toAmbient, hj] using hline (x.2.1 j) (w.2.1 j)
      have h2 := hLΨ.comp_hasDerivAt_of_eq (0 : ℝ) hz hz0.symm
      refine (hasDerivAt_pi.1 h2.snd.fst j).unique ((hasDerivAt_pi.1 hz.snd.fst
        j).congr_of_eventuallyEq (.of_forall fun t => h.cut (z t) j (.inl ⟨i, hj, ?_⟩)))
      simpa [z, hAg] using hg (s t)
    obtain ⟨b, hb⟩ : ∃ b : Fin d → ℝ, (L (0, Pi.single i 1, 0)).2.1 - Pi.single i 1 = b := ⟨_, rfl⟩
    have h2 (w : Ambient r d l) (hw : ∑ c, w.2.2 c = 0) {j} (hj : i ≤ j) :
        (L w).2.1 j = w.2.1 j + (w.2.1 i - p w.2.2) * b j := by
      have h3 := h1 (w - (w.2.1 i - p w.2.2) • (0, Pi.single i 1, 0)) (by simpa using hw)
        (by simp) hj
      simp only [map_sub, map_smul] at h3
      simp [← hb] at h3 ⊢
      linear_combination h3
    have h3 : 1 + b i ≠ 0 := fun h0 => by
      obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap)
        (hL ▸ h.injective_fderiv x hx) (0, Pi.single i 1, 0)
      have h4 : w.2.2 = 0 := (hLs w).symm.trans (congrArg (fun w => w.2.2) hw)
      have h5 := (h2 w (by simp [h4]) le_rfl).symm.trans (congrArg (fun w => w.2.1 i) hw)
      simp [h4] at h5
      exact one_ne_zero (h5.symm.trans (by linear_combination (w.2.1 i) * h0))
    refine ⟨⟨fun t j => t j + (t ⟨i, (hJ i).2 le_rfl⟩ - p v) * b j,
      fun t j => t j - (t ⟨i, (hJ i).2 le_rfl⟩ - p v) / (1 + b i) * b j,
        fun t => funext fun j => ?_, fun t => funext fun j => ?_⟩, fun w hw => funext fun j => ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · exact hL ▸ hw ▸ h2 w (hw ▸ hv) ((hJ j).1 j.2)
  · have : IsEmpty (D.dirs x.2) := ⟨fun ⟨j, i, hi⟩ => hc ⟨i, hi.2⟩⟩
    exact ⟨.refl _, fun _ _ => Subsingleton.elim _ _⟩

/-- The preimage of a set with equations has equations, and its vertical tangent spaces are the
preimages of those of the set. -/
theorem hasEquationAt (h : IsCutEmbedding D Ψ) {M M' : Set (Total r d l)} {x : Total r d l}
    (hx : x.2 ∈ D.base) (hM : ∀ᶠ y in 𝓝 x, y ∈ M' ↔ imagePoint Ψ y ∈ M)
    (hx' : HasEquationAt n (D.dirs (imagePoint Ψ x).2) M (imagePoint Ψ x)) :
    HasEquationAt n (D.dirs x.2) M' x ∧ (x ∈ M' → ∀ a, a ∈ verticalSpace M' x ↔
      imageVec Ψ x a ∈ verticalSpace M (imagePoint Ψ x)) := by
  classical
  rw [h.dirs_imagePoint] at hx'
  obtain ⟨c, G, hc, hG, h1, h2⟩ := hx'
  have hs := toAmbient_imagePoint h.simplex
  rw [hs] at hG h1 h2
  obtain ⟨hGs, hGx, U, hU, hxU, hMU⟩ := id hG
  rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at hM
  obtain ⟨V, hVs, hV, hxV⟩ := _root_.eventually_nhds_iff.1 hM
  have hsurj : Surjective (fderiv ℝ Ψ x.toAmbient) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ Ψ x.toAmbient).toLinearMap)
      (h.injective_fderiv x hx)
  have hD (e) : fderiv ℝ (G ∘ Ψ) x.toAmbient e = fderiv ℝ G (Ψ x.toAmbient)
      (fderiv ℝ Ψ x.toAmbient e) := by
    rw [fderiv_comp _ (hGs.differentiable (by simp) _) (h.contDiff.differentiable (by simp) _)]
    rfl
  have hG' : IsLocalEquation (Total.toAmbient '' M') x.toAmbient (G ∘ Ψ) := by
    refine ⟨hGs.comp h.contDiff, fun u => ?_, Ψ ⁻¹' U ∩ V,
      (hU.preimage h.contDiff.continuous).inter hV, ⟨hxU, hxV⟩, Set.ext fun e =>
        and_congr_left fun he => ⟨?_, fun h0 => ?_⟩⟩
    · obtain ⟨w, rfl⟩ := hGx u
      obtain ⟨e, rfl⟩ := hsurj w
      exact ⟨e, hD e⟩
    · rintro ⟨y, hy, rfl⟩
      exact ((Set.ext_iff.1 hMU (Ψ y.toAmbient)).1
        ⟨⟨imagePoint Ψ y, (hVs _ he.2 y rfl).1 hy, hs y⟩, he.1⟩).1
    · obtain ⟨⟨z, hz, hze⟩, -⟩ := (Set.ext_iff.1 hMU (Ψ e)).2 ⟨h0, he.1⟩
      have h3 : Total.toAmbient (e.1, e.2.1, z.2.2) = e := Prod.ext rfl (Prod.ext rfl
        ((congrArg (fun w => w.2.2) hze).trans (h.simplex e)))
      refine ⟨_, (hVs e he.2 _ h3).2 ?_, h3⟩
      exact Total.toAmbient_injective ((hs _).trans ((congrArg Ψ h3).trans hze.symm)) ▸ hz
  refine ⟨⟨c, _, hc, hG', fun e he => ?_, fun t v hv => ?_⟩, fun hxM a => ?_⟩
  · have h3 := h1 _ ((hD e).symm.trans he)
    rwa [fderiv_simplexCoord h.contDiff h.simplex] at h3
  · obtain ⟨E, hE⟩ := h.exists_equiv_fderiv hx hv
    obtain ⟨w, hw, hwv, hwt⟩ := h2 (fun j => if hj : j ∈ D.dirs x.2 then E (fun j => t j) ⟨j, hj⟩
      else 0) v hv
    obtain ⟨e, rfl⟩ := hsurj w
    have h3 : e.2.2 = v := (fderiv_simplexCoord h.contDiff h.simplex _ e).symm.trans hwv
    have h4 := E.injective ((hE e h3).symm.trans
      (funext fun j => (hwt j j.2).trans (dif_pos j.2)))
    exact ⟨e, (hD e).trans hw, h3, fun j hj => congrFun h4 ⟨j, hj⟩⟩
  · unfold verticalSpace
    rw [Submodule.mem_comap, Submodule.mem_comap, hs, tangentSpace_eq_ker hG' ⟨x, hxM, rfl⟩,
      tangentSpace_eq_ker hG ⟨imagePoint Ψ x, (hVs _ hxV x rfl).1 hxM, hs x⟩]
    refine Eq.congr ((hD _).trans (congrArg _ (Prod.ext rfl (Prod.ext rfl ?_)))) rfl
    exact fderiv_simplexCoord h.contDiff h.simplex _ _

/-- The map keeps bounded sets of times, and so does its inverse. -/
theorem exists_isCompact_snd (h : IsCutEmbedding D Ψ) {K : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hK : IsCompact K) : ∃ K', IsCompact K' ∧ ∀ x : Total r d l,
      (x.2 ∈ K → (imagePoint Ψ x).2 ∈ K') ∧ ((imagePoint Ψ x).2 ∈ K → x.2 ∈ K') := by
  obtain ⟨C, hC⟩ := h.exists_norm_sub_le
  have hC' (x : Total r d l) : ‖(imagePoint Ψ x).2.1 - x.2.1‖ ≤ C :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (hC x.toAmbient))
  refine ⟨(fun q : (Fin d → ℝ) × ((Fin d → ℝ) × ExtSimplex l) => (q.2.1 + q.1, q.2.2)) ''
    (Metric.closedBall 0 C ×ˢ K), ((isCompact_closedBall 0 C).prod hK).image (by fun_prop),
      fun x => ⟨fun hx => ⟨((imagePoint Ψ x).2.1 - x.2.1, x.2), ⟨?_, hx⟩, ?_⟩,
        fun hx => ⟨(x.2.1 - (imagePoint Ψ x).2.1, (imagePoint Ψ x).2), ⟨?_, hx⟩, ?_⟩⟩⟩
  · exact mem_closedBall_zero_iff.2 (hC' x)
  · exact Prod.ext (add_sub_cancel _ _) rfl
  · exact mem_closedBall_zero_iff.2 ((norm_sub_rev _ _).trans_le (hC' x))
  · exact Prod.ext (add_sub_cancel _ _) rfl

/-- The vertical vectors of a family of manifolds are sent to vectors with all values of the cut
coordinates. -/
theorem exists_mem_verticalSpace (h : IsCutEmbedding D Ψ) {M : Set (Total r d l)} {x : Total r d l}
    (hx : x.2 ∈ D.base) (hxM : x ∈ M) (hM : HasEquationAt n (D.dirs x.2) M x) (u : Fin d → ℝ) :
    ∃ a ∈ verticalSpace M x, ∀ j ∈ D.dirs x.2, (imageVec Ψ x a).2 j = u j := by
  classical
  obtain ⟨E, hE⟩ := h.exists_equiv_fderiv hx (v := 0) (by simp)
  obtain ⟨c, F, -, hF, -, h2⟩ := hM
  obtain ⟨⟨e, t, v⟩, he, hev, het⟩ := h2 (fun j => if hj : j ∈ D.dirs x.2 then
    E.symm (fun j => u j) ⟨j, hj⟩ else 0) 0 (by simp)
  obtain rfl : v = 0 := hev
  refine ⟨(e, t), ?_, fun j hj => ?_⟩
  · rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF ⟨x, hxM, rfl⟩]
    exact he
  · have h3 := (hE (e, t, 0) rfl).trans ((congrArg E (funext fun j =>
      (het j j.2).trans (dif_pos j.2))).trans (E.apply_symm_apply _))
    exact congrFun h3 ⟨j, hj⟩

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **The image of a family of structured bordisms** under an embedding that keeps its boxes and
cuts is such a family. -/
theorem exists_strSimplex {k : Fin d → ℕ} {σ : StrSimplex F E r n d k l}
    (h : IsCutEmbedding (boxDomain σ.I) Ψ) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧ τ.M = imagePoint Ψ '' σ.M ∧
      τ.graphInf = range fun q : verticalBundle σ.M => (((imagePoint Ψ q.1.1).toInf,
        (extendZero r (imageVec Ψ q.1.1 q.1.2).1, (imageVec Ψ q.1.1 q.1.2).2)), σ.total q) := by
  classical
  obtain ⟨R, hR⟩ := σ.isBounded.subset_closedBall 0
  have hR' (x) (hx : x ∈ σ.M) : ‖x.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨x, hx, rfl⟩)
  -- the map of the graph space
  let Φ (z : GraphInf F E d l) : GraphInf F E d l :=
    (((imagePoint Ψ (fun i => z.1.1.1 i, z.1.1.2)).toInf,
      (extendZero r (imageVec Ψ (fun i => z.1.1.1 i, z.1.1.2) (fun i => z.1.2.1 i, z.1.2.2)).1,
        (imageVec Ψ (fun i => z.1.1.1 i, z.1.1.2) (fun i => z.1.2.1 i, z.1.2.2)).2)), z.2)
  have hΦ (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)) (v : TotalSpace F E) :
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) = (((imagePoint Ψ x).toInf,
        (extendZero r (imageVec Ψ x u).1, (imageVec Ψ x u).2)), v) := by
    have h1 (v : Fin r → ℝ) : (fun i : Fin r => extendZero r v i) = v :=
      funext fun i => by simp [extendZero]
    simp only [Φ, Total.toInf, h1]
  have hbdd : Bornology.IsBounded (Prod.fst '' (imagePoint Ψ '' σ.M)) := by
    obtain ⟨C, hC⟩ := h.exists_norm_sub_le
    refine (Metric.isBounded_closedBall (x := 0) (r := C + R)).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 ((norm_le_norm_sub_add _ x.1).trans
      (add_le_add ((norm_fst_le _).trans (hC x.toAmbient)) (hR' x hx)))
  have hproper (K) (hK : K ⊆ boxFamily σ.I) (hKc : IsCompact K) :
      IsCompact (σ.M ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)) := by
    obtain ⟨K', hK', hKc', h1⟩ := h.exists_isCompact R K hK hKc
    convert (σ.proper K' hK' hKc').inter_right ((hKc.isClosed.preimage continuous_snd).preimage
      (continuous_imagePoint h.contDiff)) using 1
    exact Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, h1 x (hR' x hx.1) hx.2⟩, hx.2⟩,
      fun hx => ⟨hx.1.1, hx.2⟩⟩
  obtain ⟨τ, hτ, hM, hG⟩ := exists_strSimplex_image σ (P := σ.M) isOpen_univ (inter_univ _).symm
    h.contDiff h.simplex (h.injOn.mono σ.subset_box)
    (fun x hx => h.injective_fderiv x (σ.subset_box x hx)) σ.I
    (fun x hx => h.mem_base x (σ.subset_box x hx)) hbdd hproper (fun i j x hx ha hb => by
      have hi (j' : Fin d) (hj' : i ≤ j') : j' ∈ (boxDomain σ.I).dirs x.2 :=
        h.dirs_imagePoint x ▸ ⟨i, hj', mem_iUnion.2 ⟨j, ha, hb⟩⟩
      obtain ⟨c, G, hc, hG, h1, h2⟩ := σ.hasEquationAt hx
      have hs (e) := fderiv_simplexCoord h.contDiff h.simplex x.toAmbient e
      refine ⟨⟨x, hx, rfl⟩, c, G, hc, hG, fun e he => ⟨trivial, (mem_simplexDirection _).2 ?_⟩,
        fun w hw => ?_⟩
      · exact (Finset.sum_congr rfl fun j _ => congrFun (hs e) j).trans (h1 e he)
      · have hw2 := (mem_simplexDirection _).1 hw.2
        obtain ⟨E, hE⟩ := h.exists_equiv_fderiv (σ.subset_box x hx) hw2
        obtain ⟨e, he, hev, het⟩ := h2 (fun j => if hj : j ∈ (boxDomain σ.I).dirs x.2 then
          E.symm (fun j => if h : i ≤ j then w.1 ⟨j, h⟩ else 0) ⟨j, hj⟩ else 0) w.2 hw2
        have h3 := (hE e hev).trans ((congrArg E (funext fun j =>
          (het j j.2).trans (dif_pos j.2))).trans (E.apply_symm_apply _))
        exact ⟨e, he, Prod.ext (funext fun j => (congrFun h3 ⟨j, hi j j.2⟩).trans (dif_pos j.2))
          ((hs e).trans hev)⟩) Φ fun x _ u _ => hΦ x u
  refine ⟨τ, hτ, hM, hG.trans (Set.ext fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨_, ⟨⟨q, rfl⟩, -⟩, rfl⟩
    exact ⟨q, (hΦ _ _ _).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨⟨q, rfl⟩, ⟨q.1.1, q.2.1, rfl⟩⟩, hΦ _ _ _⟩

end IsCutEmbedding

end HigherBord

end
