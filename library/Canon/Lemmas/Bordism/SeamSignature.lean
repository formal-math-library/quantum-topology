/-
Two bounding 4-manifolds which glue to a boundary have the same signature.
-/
import Canon.Lemmas.Bordism.SeamBicollarEmbedding
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Lemmas.Duality.Oriented.RelativeInertia
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Novikov additivity and Thom's theorem for two bounding 4-manifolds

A bounding 4-manifold `W`, carried by `j` into a closed oriented 4-manifold `V` openly and with
its orientation on the interior, has as signature the signature of the intersection form of `V`
on the classes with compact support in the image of the interior.  If two bounding manifolds `W`,
`W'` fill `V`, the second with the opposite orientation, and `V` bounds, the sum of the two
pieces contains its orthogonal and the form has a Lagrangian subspace, so the two signatures
agree.

## Main results

* `BordismB.Bounding.signature_eq_sigPos_sub_sigNeg`.
* `BordismB.Bounding.signature_eq_of_seam`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology

noncomputable section

/-- A local diffeomorphism on an open set carries its open subsets to open sets. -/
theorem IsLocalDiffeomorphAt.isOpen_image_of_forall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {n : WithTop ℕ∞} {f : M → N} {A : Set M} (hA : IsOpen A)
    (hf : ∀ x ∈ A, IsLocalDiffeomorphAt I J n f x) : IsOpen (f '' A) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hA) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.2, hΦ hy.1⟩

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The dimension of the model of a bounding manifold. -/
theorem finrank_model [Module ℝ E] [Module.Finite ℝ E] {n : ℕ} (hE : finrank ℝ E = n) :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = n + 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, hE, add_comm]

variable {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V}

/-- **The signature of a bounding manifold inside a closed manifold.** -/
theorem signature_eq_sigPos_sub_sigNeg (hE : finrank ℝ E = 3)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v)
    (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)
    (oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier)
    (j : C(W.carrier, V)) (hj : Injective j)
    (hjd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j w ∧
      oW.PreservesAt oV j w)
    {s : ℤ} (hs : Manifold.IsSignature 1 oW s) :
    s = (sigPos ((Oriented.selfPairing hO (k := 1 + 1) rfl).toQuadraticMap.restrict
          (classesIn (j '' W.core) (1 + 1))) : ℤ) -
        sigNeg ((Oriented.selfPairing hO (k := 1 + 1) rfl).toQuadraticMap.restrict
          (classesIn (j '' W.core) (1 + 1))) := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  let S : Set W.carrier := ((𝓡∂ 1).prod I).boundary W.carrier
  have hSdef : S = ((𝓡∂ 1).prod I).boundary W.carrier := rfl
  have hS : IsClosed S := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hc := W.isOpenEmbedding_collar
  -- the collar and its deformation onto the boundary
  set T : Set (EuclideanHalfSpace 1 × P) := {p | Manifold.halfLineCoord p.1 < 1}
  have hT : IsOpen T := isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
    continuous_const
  set N := W.collar '' T
  have hN : IsOpen N := hc.isOpenMap _ hT
  have hSN : S ⊆ N := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := (W.boundary_eq.le hw)
    have hp' : Manifold.halfLineCoord p.1 = 0 := hp
    exact ⟨p, show Manifold.halfLineCoord p.1 < 1 by rw [hp']; exact zero_lt_one, rfl⟩
  let e : T ≃ₜ N := hc.isEmbedding.homeomorphImage T
  have hGT : ∀ q : unitInterval × T,
      (Manifold.halfLineMk ((1 - (q.1 : ℝ)) * Manifold.halfLineCoord q.2.1.1), q.2.1.2) ∈ T := by
    intro q
    have h1 : (1 - (q.1 : ℝ)) ≤ 1 := by linarith [q.1.2.1]
    have h2 : 0 ≤ 1 - (q.1 : ℝ) := by linarith [q.1.2.2]
    have h3 := Manifold.halfLineCoord_nonneg q.2.1.1
    show Manifold.halfLineCoord _ < 1
    rw [Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg h2 h3)]
    exact (mul_le_of_le_one_left h3 h1).trans_lt q.2.2
  let G : C(unitInterval × T, T) :=
    ⟨fun q => ⟨_, hGT q⟩,
      (((Manifold.continuous_halfLineMk.comp ((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).mul (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk hGT)⟩
  let Hm : C(unitInterval × N, N) :=
    (e : C(T, N)).comp (G.comp ((ContinuousMap.id unitInterval).prodMap (e.symm : C(N, T))))
  have hval : ∀ (τ : unitInterval) (p : T), (Hm (τ, e p) : W.carrier) =
      W.collar (Manifold.halfLineMk ((1 - (τ : ℝ)) * Manifold.halfLineCoord p.1.1), p.1.2) :=
    fun τ p => by
      show W.collar ((G (τ, e.symm (e p))) : EuclideanHalfSpace 1 × P) = _
      rw [e.symm_apply_apply]
      rfl
  have h0 : ∀ x, Hm (0, x) = x := fun x => by
    obtain ⟨p, rfl⟩ := e.surjective x
    refine Subtype.ext ((hval 0 p).trans ?_)
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, Manifold.halfLineMk_coord]
    rfl
  have h1 : ∀ x, (Hm (1, x) : W.carrier) ∈ S := fun x => by
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [hval, hSdef, W.collar_mem_boundary_iff]
    simp
  have h1S : ∀ x : N, (x : W.carrier) ∈ S → Hm (1, x) = x := fun x hx => by
    obtain ⟨⟨⟨t, y⟩, ht⟩, rfl⟩ := e.surjective x
    have ht0 : Manifold.halfLineCoord t = 0 := (W.collar_mem_boundary_iff t y).1 hx
    refine Subtype.ext ((hval 1 _).trans ?_)
    show W.collar _ = W.collar (t, y)
    simp only [Set.Icc.coe_one, sub_self, zero_mul]
    rw [← ht0, Manifold.halfLineMk_coord]
  -- homology of finite type
  have := W.compactSpace_boundary
  have hemb : Topology.IsEmbedding fun x : P => W.collar (Manifold.halfLineMk 0, x) :=
    hc.isEmbedding.comp (isEmbedding_prodMkRight _)
  have : T2Space P := hemb.t2Space
  have hrange : range (fun x : P => W.collar (Manifold.halfLineMk 0, x)) = S := by
    ext w
    rw [hSdef, W.boundary_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(Manifold.halfLineMk 0, x), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      have ht' : Manifold.halfLineCoord t = 0 := ht
      exact ⟨x, by show W.collar _ = _; rw [← ht', Manifold.halfLineMk_coord]⟩
  obtain ⟨NW, hNW⟩ := exists_isHomologyFinite_of_compactSpace ((𝓡∂ 1).prod I) W.carrier
  obtain ⟨NP, hNP⟩ := exists_isHomologyFinite_of_compactSpace I P
  obtain ⟨G', hfg, hG', hgen⟩ := exists_fg_relativeCycles (S := S) (m := 1) hNW
    (hNP.of_homeomorph (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)))
  have hjo : IsOpen (j '' Sᶜ) :=
    IsLocalDiffeomorphAt.isOpen_image_of_forall hS.isOpen_compl fun w hw => (hjd w hw).1
  -- the image of the fundamental cycle
  have hzO : ∀ x ∈ j '' Sᶜ, Manifold.IsLocalCycleAt oV (singularChainPush 4 j z) x := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ((𝓡∂ 1).prod I).IsInteriorPoint w :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
    exact Manifold.IsLocalCycleAt.push (finrank_model hE) j hw' (hV _)
      ((hjd w hw).1.mdifferentiableAt (by simp)) (hjd w hw).2 (fun y hy => hj hy)
      (hz.2.2 w hw')
  obtain ⟨hp', hn'⟩ := Oriented.sigPos_eq_sigPos_restrict_classesIn hO (by norm_num) rfl hfg hG'
    hgen hS hN hSN Hm h0 h1 h1S j hj hjo hz.2.1 hzO Q hQ
  rw [hp', hn']

variable {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'} {W} {W' : Bounding I P' o'}

/-- **Invariance of the signature.**  If `W`, and `W'` with the opposite orientation, fill along a
seam a closed manifold `V` which bounds a manifold to which locally constant functions extend,
they have the same signature. -/
theorem signature_eq_of_seam (hE : finrank ℝ E = 3) (φ : P ≃ₜ P')
    (k : C(W.carrier, V)) (k' : C(W'.carrier, V)) (hki : Injective k) (hki' : Injective k')
    (hcov : range k ∪ range k' = univ)
    (hagree : ∀ a b, k a = k' b ↔ ∃ y : P, a = W.collar (Manifold.halfLineMk 0, y) ∧
      b = W'.collar (Manifold.halfLineMk 0, φ y))
    (hkd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k w ∧
      W.orientation.PreservesAt oV k w)
    (hkd' : ∀ w ∈ W'.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k' w ∧
      (-W'.orientation).PreservesAt oV k' w)
    (hseam : ∀ x : P, 𝓝 (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' (0, x)) ≤
      map (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k') (𝓝 (0, x)))
    (Z : Bounding ((𝓡∂ 1).prod I) V oV)
    (hext : ∀ μ : V → ℚ, IsLocallyConstant μ → ∃ ν : Z.carrier → ℚ, IsLocallyConstant ν ∧
      ∀ v, ν (Z.collar (Manifold.halfLineMk 0, v)) = μ v)
    {s s' : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s = s' := by
  classical
  have hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v := Z.isInteriorPoint_boundary
  have hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x :=
    Manifold.isOrientation_isLocalCycleAt oV (finrank_model hE) (by norm_num) hV
  -- the Lagrangian subspace from the bounding manifold of `V`
  let M : TopologicalSpace.Opens Z.carrier := ⟨Z.core,
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  have hM : ∀ x : M, ((𝓡∂ 1).prod ((𝓡∂ 1).prod I)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have hO' : IsOrientation fun (z : singularChain M (4 + 1)) x =>
      Manifold.IsLocalCycleAt (Z.orientation.restrictOpens M) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (finrank_model (finrank_model hE)) (by norm_num) hM
  let β : C(ℝ × V, M) := ⟨fun p => ⟨Z.collar (Manifold.halfLineMk (Real.exp p.1), p.2),
      Z.collar_mem_core (Real.exp_pos _) _⟩,
    (Z.isOpenEmbedding_collar.continuous.comp ((Manifold.continuous_halfLineMk.comp
      (Real.continuous_exp.comp continuous_fst)).prodMk continuous_snd)).subtype_mk _⟩
  have hexp : ∀ p : ℝ × V, Manifold.halfLineCoord (Manifold.halfLineMk (Real.exp p.1)) =
      Real.exp p.1 := fun p => Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have himg : ∀ A : Set ℝ, β '' (A ×ˢ univ) =
      Subtype.val ⁻¹' (Z.collar '' {q | Manifold.halfLineCoord q.1 ∈ Real.exp '' A}) := by
    intro A
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨_, ⟨p.1, hp, (hexp p).symm⟩, rfl⟩
    · rintro ⟨⟨q, v⟩, ⟨t, ht, htq⟩, hx⟩
      refine ⟨(t, v), ⟨ht, mem_univ _⟩, Subtype.ext ?_⟩
      show Z.collar (Manifold.halfLineMk (Real.exp t), v) = x.1
      rw [htq, Manifold.halfLineMk_coord]
      exact hx
  have hβ : Topology.IsOpenEmbedding β := by
    refine .of_continuous_injective_isOpenMap β.continuous (fun p q h => ?_) fun G hG => ?_
    · have h' := Prod.ext_iff.1 (Z.injective_collar (congrArg Subtype.val h))
      refine Prod.ext (Real.exp_injective ?_) h'.2
      rw [← hexp p, ← hexp q]
      exact congrArg _ h'.1
    · have hT : IsOpen {q : EuclideanHalfSpace 1 × V | 0 < Manifold.halfLineCoord q.1 ∧
          (Real.log (Manifold.halfLineCoord q.1), q.2) ∈ G} := by
        refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const
          (Manifold.continuous_halfLineCoord.comp continuous_fst)) hG
        refine ContinuousOn.prodMk (Real.continuousOn_log.comp
          (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousOn fun q hq => ?_)
          continuous_snd.continuousOn
        exact (show (0 : ℝ) < _ from hq).ne'
      convert (Z.isOpenEmbedding_collar.isOpenMap _ hT).preimage continuous_subtype_val using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> rw [hexp]
        · exact Real.exp_pos _
        · rwa [Real.log_exp]
      · rintro ⟨⟨q, v⟩, ⟨hq, hqG⟩, hx⟩
        refine ⟨_, hqG, Subtype.ext ?_⟩
        show Z.collar (Manifold.halfLineMk (Real.exp _), v) = x.1
        rw [Real.exp_log hq, Manifold.halfLineMk_coord]
        exact hx
  have hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)) := fun a => by
    rw [himg]
    have heq : Subtype.val ⁻¹' (Z.collar '' {q | Manifold.halfLineCoord q.1 ∈ Real.exp '' Iic a}) =
        (Subtype.val ⁻¹' (Z.collar '' {q | Manifold.halfLineCoord q.1 ≤ Real.exp a}) : Set M) := by
      refine subset_antisymm (preimage_mono (image_mono fun q hq => ?_)) fun x hx => ?_
      · obtain ⟨t, ht, htq⟩ := hq
        rw [mem_ofPred_eq, ← htq]
        exact Real.exp_le_exp.2 ht
      · obtain ⟨⟨q, v⟩, hq, hx'⟩ := hx
        have hpos : 0 < Manifold.halfLineCoord q :=
          (Manifold.halfLineCoord_nonneg q).lt_of_ne fun h =>
            x.2 (hx' ▸ (Z.collar_mem_boundary_iff q v).2 h.symm)
        exact ⟨(q, v), ⟨_, (Real.log_le_iff_le_exp hpos).2 hq, Real.exp_log hpos⟩, hx'⟩
    rw [heq]
    exact (Manifold.isClosed_image_halfLineCoord_le Z.isOpenEmbedding_collar.continuous _).preimage
      continuous_subtype_val
  have hcpt : IsCompact (End.band β)ᶜ := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert ((Z.isOpenEmbedding_collar.isOpenMap {q | Manifold.halfLineCoord q.1 < 1}
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const)).isClosed_compl.isCompact) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨⟨q, v⟩, hq, hx⟩
      refine hy ?_
      rw [End.band, himg]
      refine ⟨(q, v), ⟨Real.log (Manifold.halfLineCoord q), ?_, ?_⟩, hx⟩
      · have hpos : 0 < Manifold.halfLineCoord q :=
          (Manifold.halfLineCoord_nonneg q).lt_of_ne fun h =>
            y.2 (hx ▸ (Z.collar_mem_boundary_iff q v).2 h.symm)
        exact Real.log_neg hpos hq
      · exact Real.exp_log ((Manifold.halfLineCoord_nonneg q).lt_of_ne fun h =>
          y.2 (hx ▸ (Z.collar_mem_boundary_iff q v).2 h.symm))
    · intro hx
      have hxM : x ∈ M := fun hb => by
        obtain ⟨p, hp, rfl⟩ := Z.boundary_eq.le hb
        have hp' : Manifold.halfLineCoord p.1 = 0 := hp
        exact hx ⟨p, show Manifold.halfLineCoord p.1 < 1 by rw [hp']; exact zero_lt_one, rfl⟩
      refine ⟨⟨x, hxM⟩, fun hy => hx ?_, rfl⟩
      rw [End.band, himg] at hy
      obtain ⟨q, ⟨t, ht, htq⟩, hq⟩ := hy
      refine ⟨q, ?_, hq⟩
      rw [mem_ofPred_eq, ← htq]
      exact Real.exp_lt_one_iff.2 ht
  have hext' : ∀ μ : V → ℚ, IsLocallyConstant μ →
      ∃ ν : M → ℚ, IsLocallyConstant ν ∧ ∀ v, ν (β (-1, v)) = μ v := fun μ hμ => by
    obtain ⟨ν, hν, hνμ⟩ := hext μ hμ
    refine ⟨ν ∘ Subtype.val, hν.comp_continuous continuous_subtype_val, fun v => ?_⟩
    rw [← hνμ v]
    exact (hν.comp_continuous (Z.isOpenEmbedding_collar.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const))).apply_eq_of_isPreconnected
        isPreconnected_univ (mem_univ _) (mem_univ _)
  have hk4 : (1 + 1) + (1 + 1) = 4 := rfl
  have hL := End.orthogonal_restrictionClasses hβ hO hO' (by norm_num) hk4 even_two
    hclosed hcpt hext'
  -- the two pieces and the seam
  set U := k '' W.core
  set U' := k' '' W'.core
  have hopen : ∀ A ⊆ W.core, IsOpen A → IsOpen (k '' A) := fun A hA hAo =>
    IsLocalDiffeomorphAt.isOpen_image_of_forall hAo fun w hw => (hkd w (hA hw)).1
  have hopen' : ∀ A ⊆ W'.core, IsOpen A → IsOpen (k' '' A) := fun A hA hAo =>
    IsLocalDiffeomorphAt.isOpen_image_of_forall hAo fun w hw => (hkd' w (hA hw)).1
  have hU : IsOpen U := hopen _ subset_rfl
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  have hU' : IsOpen U' := hopen' _ subset_rfl
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  set b := seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k'
  have hb : Topology.IsOpenEmbedding b := isOpenEmbedding_seamBicollar W W' φ k k' k.continuous
    k'.continuous hki hki' hagree hopen hopen' hseam
  have hb0 : ∀ x, b (0, x) = k (W.collar (Manifold.halfLineMk 0, x)) := fun x => by
    show seamBicollar _ _ _ _ _ = _
    rw [seamBicollar, if_pos le_rfl, neg_zero]
  have hdisj : Disjoint U U' := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨c, -, hc⟩
    obtain ⟨y, rfl, -⟩ := (hagree a c).1 hc.symm
    exact ha ((W.collar_mem_boundary_iff _ y).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  have hcov' : U ∪ U' ∪ range b = univ := by
    refine eq_univ_of_forall fun v => ?_
    rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · by_cases ha : a ∈ W.core
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · obtain ⟨⟨t, x⟩, ht, rfl⟩ := W.boundary_eq.le (not_not.1 ha)
        have ht' : Manifold.halfLineCoord t = 0 := ht
        refine Or.inr ⟨(0, x), (hb0 x).trans ?_⟩
        rw [← ht', Manifold.halfLineMk_coord]
    · by_cases ha : a ∈ W'.core
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · obtain ⟨⟨t, x⟩, ht, rfl⟩ := W'.boundary_eq.le (not_not.1 ha)
        have ht' : Manifold.halfLineCoord t = 0 := ht
        refine Or.inr ⟨(0, φ.symm x), (hb0 _).trans ?_⟩
        rw [(hagree _ _).2 ⟨φ.symm x, rfl, rfl⟩, φ.apply_symm_apply, ← ht',
          Manifold.halfLineMk_coord]
  have horth := Oriented.orthogonal_classesIn_le hO (by norm_num) hk4 even_two hU hU'
    hb.isOpen_range hcov' hdisj fun f hf hfU _ => by
      refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c hc hdc => ?_
      obtain ⟨c₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ⟨b, hb.continuous⟩)
        hb.isEmbedding hc
      have hdc₀ : singularChainBoundary (ℝ × P) (1 + 1) c₀ = 0 := by
        refine singularChainPush_injective _ (f := ⟨b, hb.continuous⟩) hb.injective ?_
        rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
      let Hb : C(unitInterval × (ℝ × P), V) :=
        ⟨fun q => b ((1 - (q.1 : ℝ)) * q.2.1 + (q.1 : ℝ) * (-1), q.2.2),
          hb.continuous.comp (by fun_prop)⟩
      have e0 : homotopySlice Hb 0 = ⟨b, hb.continuous⟩ := ContinuousMap.ext fun q => by
        show b ((1 - ((0 : unitInterval) : ℝ)) * q.1 + ((0 : unitInterval) : ℝ) * (-1), q.2) = b q
        simp
      rw [← e0, ← linearCombination_singularChainPush_eq_of_homotopy Hb (fun q => mem_univ _)
        (by rw [cocyclesOn_univ]; exact hf) hdc₀]
      refine linearCombination_eq_zero_of_mem_coboundariesOn hfU ?_ ?_
      · refine singularChainPush_mem_singularChainsIn _ _ (S := univ) (T := U) (fun q _ => ?_)
          ((mem_singularChainsIn_iff c₀).2 fun _ _ _ => mem_univ _)
        refine ⟨W.collar (Manifold.halfLineMk 1, q.2), W.collar_mem_core one_pos _, ?_⟩
        show _ = b ((1 - ((1 : unitInterval) : ℝ)) * q.1 + ((1 : unitInterval) : ℝ) * (-1), q.2)
        simp [b, seamBicollar]
      · rw [singularChainBoundary_singularChainPush, hdc₀, map_zero]
  -- the two signatures
  have h₁ := W.signature_eq_sigPos_sub_sigNeg hE hV hO W.orientation k hki hkd hs
  have hneg : Manifold.IsSignature 1 (-W'.orientation) (-s') := hs'.neg_orientation
  have h₂ := W'.signature_eq_sigPos_sub_sigNeg hE hV hO (-W'.orientation) k' hki' hkd' hneg
  have := Oriented.finiteDimensional_middle hO (by norm_num) hk4
  obtain ⟨hp, hn⟩ := LinearMap.BilinForm.sigPos_restrict_sup _
    (Oriented.selfPairing_isSymm hO hk4 even_two) _ _
    fun x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO hk4 hU' hdisj hx hy
  have hzero := LinearMap.BilinForm.sigPos_eq_sigNeg_restrict _
    (Oriented.selfPairing_isSymm hO hk4 even_two)
    (Oriented.selfPairing_nondegenerate hO (by norm_num) hk4 even_two) _ _ hL horth
  rw [hp, hn] at hzero
  have hzero' := congrArg (Nat.cast : ℕ → ℤ) hzero
  push_cast at hzero'
  simp only [U, U'] at hzero'
  linarith

end BordismB.Bounding
