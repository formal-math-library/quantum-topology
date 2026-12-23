import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.CobordismSingularities.Structured.Proofs.Excision.StructureVectors

/-!
# Frames and their preimages on the double of a stratum with structure

The double of a stratum with a structure in a bundle is read from its graph as in the framed case.
Its label moves continuously with the point, and over a continuous family of frames at the labels
the preimages move continuously.

## Main results

* `CobordismSingularities.Structured.Excision.exists_bundleDouble`: one double for all parts.
* `CobordismSingularities.Structured.Excision.exists_label`: the label on the double.
* `CobordismSingularities.Structured.Excision.continuous_vec`: preimages move continuously.
-/

open Bundle Filter Set HigherBord Canon Canon.Bordism
open CobordismSingularities.Excision (fold foldPre foldPoint foldPoint_mem graphPoints
  toInf_foldPoint continuous_foldPoint toInf_image_eq_foldPre_orthant)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {r n j c l m : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {σ : PBordSimplex r (n - j) n K l}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-! ### The double -/

/-- The points of a graph are those of the double in the orthant. -/
theorem graphPoints_eq_orthant (hG : IsBundleGraph σ c G) :
    graphPoints G = Total.toInf '' {x ∈ σ.M | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p} := by
  obtain ⟨F, -, -, rfl⟩ := hG
  ext q
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p.1.1, ⟨p.2.1.1, p.2.2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩, rfl⟩, rfl⟩

/-- The double is read from the graph. -/
theorem toInf_image_eq_foldPre (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G) :
    Total.toInf '' σ.M = foldPre c (graphPoints G) := by
  rw [graphPoints_eq_orthant hG]
  exact toInf_image_eq_foldPre_orthant hsym

/-- The points of a graph are in the orthant. -/
theorem nonneg_of_mem_graphPoints (hG : IsBundleGraph σ c G) {q : TotalInf n l}
    (hq : q ∈ graphPoints G) : ∀ p < c, 0 ≤ q.1 p := by
  rw [graphPoints_eq_orthant hG] at hq
  obtain ⟨x, ⟨-, hpos⟩, rfl⟩ := hq
  intro p hp
  show 0 ≤ extendZero r x.1 p
  simp only [extendZero]
  split_ifs with hpr
  exacts [hpos ⟨p, hpr⟩ hp, le_rfl]

/-- The parts of a stratum are together the orthant of one double. -/
theorem exists_bundleDouble {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) :
    ∃ (r : ℕ) (τ : PBordSimplex r (n - j) n K l), τ.I = I ∧ IsWallSymmetric τ.M c ∧
      IsBundleGraph τ c (⋃ β, G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  obtain ⟨τ, hI, hM⟩ := PBordSimplex.exists_iUnion I σ (fun β ↦ (hσ β).1) hdisj
  refine ⟨r, τ, hI, fun x hx p hp ↦ ?_,
    IsBundleGraph.iUnion σ (fun β ↦ (hσ β).1) hdisj τ hM G fun β ↦ (hσ β).2.2⟩
  rw [hM] at hx ⊢
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨β, (hσ β).2.1 x hβ p hp⟩

/-- Different parts of a stratum have different points. -/
theorem disjoint_graphPoints {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) :
    Pairwise (Function.onFun Disjoint fun β ↦ graphPoints (G β)) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  intro β γ hne
  show Disjoint (graphPoints (G β)) (graphPoints (G γ))
  rw [graphPoints_eq_orthant (hσ β).2.2, graphPoints_eq_orthant (hσ γ).2.2,
    Set.disjoint_image_iff Total.toInf_injective]
  exact (hdisj hne).mono (sep_subset _ _) (sep_subset _ _)

/-! ### The preimages -/

variable {q : TotalInf n l} {α : OrthonormalFrameB (n - j) E}
  {v : Fin n → Canon.Bordism.Ambient n}

/-- The preimages of a frame are vertical vectors of the double. -/
theorem IsVecAt.exists_vertical (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v)
    {x : Total r n l} (hx : x.toInf = q) (d : Fin n) :
    ∃ w ∈ verticalSpace σ.M x, v d = inclVec n r w := by
  by_cases hd : (d : ℕ) < n - j
  · have hmem := h.apply_mem ⟨d, hd⟩
    obtain ⟨F, -, -, rfl⟩ := hG
    obtain ⟨p, hp⟩ := hmem
    obtain rfl : p.1.1 = x :=
      Total.toInf_injective ((congrArg (fun z ↦ z.1.1) hp :).trans hx.symm)
    exact ⟨p.1.2, p.2.1.2, (congrArg (fun z ↦ z.1.2) hp :).symm.trans (inclVec_apply _).symm⟩
  · have h0 := h.2 d
    rw [dif_neg hd] at h0
    exact ⟨0, Submodule.zero_mem _, h0.trans (map_zero _).symm⟩

/-- A label at each point of the double, moving continuously. -/
theorem exists_label [TopologicalSpace B] [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]
    (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G) :
    ∃ a : σ.M → B, Continuous a ∧
      ∀ x, ∃ z ∈ G, z.1.1 = (foldPoint c x.1).toInf ∧ z.2.proj = a x := by
  obtain ⟨F, hF, -, rfl⟩ := hG
  let q₀ : σ.M → cornerBundle σ.M c := fun x ↦
    ⟨(foldPoint c x.1, 0), ⟨(foldPoint_mem hsym x.2).1, Submodule.zero_mem _⟩,
      (foldPoint_mem hsym x.2).2⟩
  refine ⟨fun x ↦ (F (q₀ x)).proj,
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n - j))) E).comp (hF.comp ?_),
    fun x ↦ ⟨_, ⟨q₀ x, rfl⟩, rfl, rfl⟩⟩
  exact (((continuous_foldPoint c).comp continuous_subtype_val).prodMk
    continuous_const).subtype_mk _

variable [TopologicalSpace B] [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - j))) E]

/-- A section of the vertical vectors over the orthant whose image under the structure moves
continuously is continuous. -/
theorem continuous_preimage_structure {F : cornerBundle σ.M c →
      TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E} (hF : Continuous F)
    (hlin : ∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
      ∃ (a : B) (e : verticalSpace σ.M x ≃ₗ[ℝ] E a),
        ∀ q : cornerBundle σ.M c, ∀ hq : q.1.1 = x, F q = ⟨a, e ⟨q.1.2, hq ▸ q.2.1.2⟩⟩)
    {P : Type*} [TopologicalSpace P] (g : P → Total r n l) (hg : Continuous g)
    (f : P → (Fin r → ℝ) × (Fin n → ℝ)) (hf : ∀ p, (g p, f p) ∈ cornerBundle σ.M c)
    (w : P → TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E) (hw : Continuous w)
    (hfw : ∀ p, F ⟨_, hf p⟩ = w p) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 ↦ ?_
  let t : P → ℝ := fun p ↦ (max 1 ‖f p‖)⁻¹
  let u : P → (Fin r → ℝ) × (Fin n → ℝ) := fun p ↦ t p • f p
  have ht0 : ∀ p, 0 < t p := fun p ↦ inv_pos.2 (one_pos.trans_le (le_max_left _ _))
  have ht1 : ∀ p, t p ≤ 1 := fun p ↦ inv_le_one_of_one_le₀ (le_max_left _ _)
  have hnorm : ∀ p, max ‖u p‖ (t p) = 1 := fun p ↦ by
    have h : max ‖u p‖ (t p) = t p * max 1 ‖f p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 p),
        mul_max_of_nonneg _ _ (ht0 p).le, mul_one, max_comm]
    exact h.trans (inv_mul_cancel₀ (ne_of_gt (one_pos.trans_le (le_max_left _ _))))
  have hK := (isCompact_closedBall (0 : (Fin r → ℝ) × (Fin n → ℝ)) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨⟨us, ts⟩, -, hlim⟩ := hK.ultrafilter_le_nhds (𝒰.map fun p ↦ (u p, t p)) (by
    rw [Ultrafilter.coe_map]
    refine le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun p ↦ ⟨?_, (ht0 p).le, ht1 p⟩))
    exact mem_closedBall_zero_iff.2 ((le_max_left _ _).trans (hnorm p).le))
  have hu : Tendsto u 𝒰 (𝓝 us) := (continuous_fst.tendsto (us, ts)).comp hlim
  have ht : Tendsto t 𝒰 (𝓝 ts) := (continuous_snd.tendsto (us, ts)).comp hlim
  have hg₀ : Tendsto g 𝒰 (𝓝 (g p₀)) := (hg.tendsto p₀).mono_left h𝒰
  have hus : us ∈ verticalSpace σ.M (g p₀) :=
    σ.mem_verticalSpace_of_tendsto (hf p₀).1.1 hg₀ (Eventually.of_forall fun p ↦ (hf p).1.1)
      (Eventually.of_forall fun p ↦ Submodule.smul_mem _ _ (hf p).1.2) hu
  -- the images of the rescaled vectors, in a trivialisation at the label of `p₀`
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n - j))) E (w p₀).proj
  have h₀ : (w p₀).proj ∈ T.baseSet := mem_baseSet_trivializationAt _ _ _
  let G₀ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E → EuclideanSpace ℝ (Fin (n - j)) :=
    fun z ↦ (T z).2
  have hG₀ : ∀ z : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E, z.proj ∈ T.baseSet →
      ContinuousAt G₀ z := fun z hz ↦
    (T.continuousAt (T.mem_source.2 hz)).snd
  let q' : P → cornerBundle σ.M c := fun p ↦
    ⟨(g p, u p), ⟨(hf p).1.1, Submodule.smul_mem _ _ (hf p).1.2⟩, (hf p).2⟩
  let qs : cornerBundle σ.M c := ⟨(g p₀, us), ⟨(hf p₀).1.1, hus⟩, (hf p₀).2⟩
  have hFu : ∀ p, (w p).proj ∈ T.baseSet → G₀ (F (q' p)) = t p • G₀ (w p) := fun p hp ↦ by
    obtain ⟨a, e, he⟩ := hlin (g p) (hf p).1.1 (hf p).2
    have hwp := (hfw p).symm.trans (he ⟨_, hf p⟩ rfl)
    rw [hwp] at hp ⊢
    rw [he (q' p) rfl]
    show (T ⟨a, e ⟨t p • f p, _⟩⟩).2 = t p • (T ⟨a, e ⟨f p, _⟩⟩).2
    rw [← (T.linear ℝ hp).map_smul (t p) (e ⟨f p, _⟩), ← map_smul]
    rfl
  obtain ⟨a, e, hFe⟩ := hlin (g p₀) (hf p₀).1.1 (hf p₀).2
  have hw₀ := (hfw p₀).symm.trans (hFe ⟨_, hf p₀⟩ rfl)
  have hqs : (F qs).proj ∈ T.baseSet := by
    rw [hw₀] at h₀
    rw [hFe qs rfl]
    exact h₀
  have hev : ∀ᶠ p in (𝒰 : Filter P), (w p).proj ∈ T.baseSet :=
    h𝒰 (((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n - j))) E).comp hw).continuousAt
      (T.open_baseSet.mem_nhds h₀))
  have hlimF : G₀ (F qs) = ts • G₀ (w p₀) := tendsto_nhds_unique
    ((((hG₀ _ hqs).comp (hF.continuousAt (x := qs))).tendsto.comp
      (tendsto_subtype_rng.2 (hg₀.prodMk_nhds hu))).congr' (hev.mono hFu))
    (ht.smul (((hG₀ _ h₀).tendsto.comp (hw.tendsto p₀)).mono_left h𝒰))
  have hus' : us = ts • f p₀ := by
    rw [hw₀] at h₀
    rw [hFe qs rfl, hw₀] at hlimF
    simp only [G₀] at hlimF
    rw [← (T.linear ℝ h₀).map_smul ts, ← map_smul] at hlimF
    have he : ⟨us, hus⟩ = ts • (⟨f p₀, (hf p₀).1.2⟩ : verticalSpace σ.M (g p₀)) :=
      e.injective ((T.continuousLinearEquivAt ℝ a h₀).injective (by
        show (T ⟨a, _⟩).2 = (T ⟨a, _⟩).2
        exact hlimF))
    exact congrArg Subtype.val he
  have hts : ts ≠ 0 := fun h0 ↦ by
    have h := tendsto_nhds_unique (hu.norm.max ht)
      (tendsto_const_nhds.congr fun p ↦ (hnorm p).symm)
    simp [hus', h0] at h
  have := (ht.inv₀ hts).smul hu
  rw [hus', smul_smul, inv_mul_cancel₀ hts, one_smul] at this
  exact this.congr fun p ↦ by simp [u, smul_smul, inv_mul_cancel₀ (ht0 p).ne']

/-- **Preimages move continuously** with the point and the frame. -/
theorem continuous_vec (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G) {P : Type*}
    [TopologicalSpace P] {x : P → σ.M} (hx : Continuous x) {α : P → OrthonormalFrameB (n - j) E}
    (hα : Continuous α) {v : P → Fin n → Canon.Bordism.Ambient n}
    (hv : ∀ p, IsVecAt G (foldPoint c (x p).1).toInf (α p) (v p)) : Continuous v := by
  choose f hf hfv using fun p d ↦ (hv p).exists_vertical hG rfl d
  have hincl : Continuous (inclVec n r) := (Canon.Bordism.inclLinear n r).continuous
  refine continuous_pi fun d ↦ ?_
  suffices h : Continuous fun p ↦ f p d from (hincl.comp h).congr fun p ↦ (hfv p d).symm
  by_cases hd : (d : ℕ) < n - j
  · obtain ⟨F, hF, hlin, rfl⟩ := hG
    refine continuous_preimage_structure hF hlin (fun p ↦ foldPoint c (x p).1)
      ((continuous_foldPoint c).comp (continuous_subtype_val.comp hx)) _
      (fun p ↦ ⟨⟨(foldPoint_mem hsym (x p).2).1, hf p d⟩, (foldPoint_mem hsym (x p).2).2⟩) _
      ((OrthonormalFrameB.continuous_basis_apply (⟨d, hd⟩ : Fin (n - j))).comp hα) fun p ↦ ?_
    obtain ⟨q, hq⟩ := (hv p).apply_mem ⟨d, hd⟩
    refine Eq.trans ?_ (congrArg Prod.snd hq :)
    refine congrArg F (Subtype.ext (Prod.ext ?_ ?_))
    · exact Total.toInf_injective (congrArg (fun z ↦ z.1.1) hq :).symm
    · refine (Canon.Bordism.projLinear_inclLinear _).symm.trans
        (Eq.trans ?_ (Canon.Bordism.projLinear_inclLinear _))
      refine congrArg (Canon.Bordism.projLinear n r) ?_
      exact (hfv p d).symm.trans
        ((congrArg (fun z ↦ z.1.2) hq :).symm.trans (inclVec_apply _).symm)
  · have h0 : ∀ p, f p d = 0 := fun p ↦ by
      have h := (hv p).2 d
      rw [dif_neg hd, hfv p d] at h
      have h' := congrArg (Canon.Bordism.projLinear n r) h
      simpa [inclVec, Canon.Bordism.projLinear_inclLinear] using h'
    simp only [h0]
    exact continuous_const

end CobordismSingularities.Structured.Excision
