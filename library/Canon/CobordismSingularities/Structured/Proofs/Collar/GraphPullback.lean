import Canon.CobordismSingularities.Structured.Proofs.Collar.GraphOver
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubmersedImage

/-!
# Pullbacks of manifolds over a fibrewise submanifold

A fibrewise submanifold of pairs which submerses onto a fibrewise submanifold of the first
coordinates is given by graphs over it.  Pulled back along a map smooth along the fibres it is
again one, whose tangent pairs are those that go to tangent pairs.

## Main results

* `CobordismSingularities.Collar.hasGraphAt_of_submersion`: submersions are given by graphs.
* `CobordismSingularities.Collar.HasGraphAt.comap`: graphs pull back.
* `CobordismSingularities.Collar.isFibrewiseSubmanifold_pullbackOver`: the pullback.
-/

open Filter Function Module Set Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

universe u

variable {E E' F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P P' : Type*} [TopologicalSpace P]
  [TopologicalSpace P'] {d d' e : ℕ}

/-- The second coordinates of the vectors over zero have the codimension of the projection. -/
theorem finrank_comap_inr_add (T : Submodule ℝ (E × F)) :
    finrank ℝ (T.comap (LinearMap.inr ℝ E F)) + finrank ℝ (T.map (LinearMap.fst ℝ E F)) =
      finrank ℝ T := by
  let φ : T →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp T.subtype
  let ψ : T.comap (LinearMap.inr ℝ E F) ≃ₗ[ℝ] LinearMap.ker φ :=
    { toFun := fun f ↦ ⟨⟨((0 : E), (f : F)), f.2⟩, rfl⟩
      map_add' := fun f g ↦ Subtype.ext (Subtype.ext (by simp))
      map_smul' := fun c f ↦ Subtype.ext (Subtype.ext (by simp))
      invFun := fun x ↦ ⟨(x.1 : E × F).2, by
        have h : ((0 : E), (x.1 : E × F).2) = (x.1 : E × F) := Prod.ext x.2.symm rfl
        show ((0 : E), (x.1 : E × F).2) ∈ T
        rw [h]
        exact x.1.2⟩
      left_inv := fun f ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl)) }
  rw [ψ.finrank_eq, ← φ.finrank_range_add_finrank_ker, add_comm, LinearMap.range_comp,
    Submodule.range_subtype]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TopologicalSpace P] in
/-- Tangent vectors of a set of pairs project to tangent vectors of a set containing its first
coordinates. -/
theorem map_fst_fibreSpan_le {M : Set (E × P)} {K : Set ((E × F) × P)}
    (hsub : ∀ q ∈ K, (q.1.1, q.2) ∈ M) (q : (E × F) × P) :
    (fibreSpan K q).map (LinearMap.fst ℝ E F) ≤ fibreSpan M (q.1.1, q.2) :=
  Submodule.map_le_iff_le_comap.2 <| Submodule.span_le.2 fun _ hv ↦ Submodule.subset_span <|
    mapsTo_tangentConeAt (ContinuousLinearMap.fst ℝ E F) (fun _ hx ↦ hsub _ hx) q.1 hv

variable {M : Set (E × P)} {K : Set ((E × F) × P)}

/-- Where a fibrewise submanifold of pairs submerses onto the base, the vertical tangent vectors
have the dimension of the difference. -/
theorem finrank_vertical (hM : IsFibrewiseSubmanifold d M)
    (hK : IsFibrewiseSubmanifold (d + e) K) (hsub : ∀ q ∈ K, (q.1.1, q.2) ∈ M)
    {p : (E × F) × P} (hp : p ∈ K)
    (hlift : ∀ v ∈ fibreSpan M (p.1.1, p.2), ∃ y ∈ fibreSpan K p, y.1 = v) :
    finrank ℝ ((fibreSpan K p).comap (LinearMap.inr ℝ E F)) = e := by
  have hmap : (fibreSpan K p).map (LinearMap.fst ℝ E F) = fibreSpan M (p.1.1, p.2) :=
    le_antisymm (map_fst_fibreSpan_le hsub p) fun v hv ↦ hlift v hv
  have h := finrank_comap_inr_add (fibreSpan K p)
  rw [hmap, hK.finrank_span_tangentConeAt hp,
    hM.finrank_span_tangentConeAt (p := (p.1.1, p.2)) (hsub p hp)] at h
  omega

/-- **Submersions are given by graphs.** -/
theorem hasGraphAt_of_submersion (hM : IsFibrewiseSubmanifold d M)
    (hK : IsFibrewiseSubmanifold (d + e) K) (hsub : ∀ q ∈ K, (q.1.1, q.2) ∈ M)
    {p : (E × F) × P} (hp : p ∈ K)
    (hlift : ∀ v ∈ fibreSpan M (p.1.1, p.2), ∃ y ∈ fibreSpan K p, y.1 = v) :
    HasGraphAt e M K p := by
  set T₀ := fibreSpan M (p.1.1, p.2)
  obtain ⟨π₀', hπ₀'⟩ := LinearMap.exists_leftInverse_of_injective T₀.subtype T₀.ker_subtype
  let π₀ : E →L[ℝ] T₀ := π₀'.toContinuousLinearMap
  have hπ₀ : ∀ x : T₀, π₀ x = x := fun x ↦ DFunLike.congr_fun hπ₀' x
  obtain ⟨O₀, W₀, σ₀, -, hW₀, hpW₀, -, -, huniq₀⟩ :=
    hM.exists_graph (p := (p.1.1, p.2)) (hsub p hp) rfl π₀ hπ₀
  let τ : E × F →L[ℝ] T₀ := π₀.comp (ContinuousLinearMap.fst ℝ E F)
  obtain ⟨π, hπ, hπτ⟩ := exists_projection_preserving (fibreSpan K p) τ fun w ↦ by
    obtain ⟨y, hy, hyw⟩ := hlift w w.2
    exact ⟨y, hy, by show π₀ y.1 = w; rw [hyw, hπ₀]⟩
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hK.exists_graph hp rfl π hπ
  set T := (fibreSpan K p).comap (LinearMap.inr ℝ E F)
  have hzero : ∀ f : F, (π ((0 : E), f) : E × F).1 = 0 := fun f ↦ by
    have h₁ : τ (π ((0 : E), f) : E × F) = 0 := by
      rw [hπτ]
      exact map_zero π₀
    have hm : (π ((0 : E), f) : E × F).1 ∈ T₀ :=
      map_fst_fibreSpan_le hsub p ⟨_, (π ((0 : E), f)).2, rfl⟩
    have h₂ : π₀ (π ((0 : E), f) : E × F).1 = 0 := h₁
    rw [show π₀ (π ((0 : E), f) : E × F).1 = ⟨_, hm⟩ from hπ₀ ⟨_, hm⟩] at h₂
    exact congrArg Subtype.val h₂
  let πF : F →L[ℝ] T :=
    ((ContinuousLinearMap.snd ℝ E F).comp ((fibreSpan K p).subtypeL.comp
      (π.comp (ContinuousLinearMap.inr ℝ E F)))).codRestrict T fun f ↦ by
        show ((0 : E), (π ((0 : E), f) : E × F).2) ∈ fibreSpan K p
        rw [show ((0 : E), (π ((0 : E), f) : E × F).2) = (π ((0 : E), f) : E × F) from
          Prod.ext (hzero f).symm rfl]
        exact (π ((0 : E), f)).2
  have hπF : ∀ t : T, πF t = t := fun t ↦ Subtype.ext <| by
    show (π ((0 : E), (t : F)) : E × F).2 = t
    exact congrArg (fun z : fibreSpan K p ↦ (z : E × F).2) (hπ ⟨_, t.2⟩)
  have hmove : ∀ a f, π (a, (πF f : F)) = π (a, f) := fun a f ↦ by
    have h : π ((0 : E), (πF f : F)) = π ((0 : E), f) := by
      rw [show ((0 : E), (πF f : F)) = (π ((0 : E), f) : E × F) from Prod.ext (hzero f).symm rfl,
        hπ]
    rw [show (a, (πF f : F)) = (a, (0 : F)) + ((0 : E), (πF f : F)) by simp, map_add, h, ← map_add]
    simp
  let i : E × T →L[ℝ] fibreSpan K p :=
    π.comp ((ContinuousLinearMap.id ℝ E).prodMap T.subtypeL)
  let raw : (E × T) × P → F := fun q ↦ (σ (i q.1, q.2)).2
  let O' : Set ((E × T) × P) := (fun q ↦ (i q.1, q.2)) ⁻¹' O
  let W₁ : Set ((E × F) × P) := W ∩ (fun q ↦ (π q.1, q.2)) ⁻¹' O
  let W' : Set ((E × F) × P) := W₁ ∩ (fun q ↦ ((q.1.1, q.2), ((σ (π q.1, q.2)).1, q.2))) ⁻¹'
    (W₀ ×ˢ W₀)
  have hW₁ : IsOpen W₁ := hW.inter (hO.preimage (by fun_prop))
  have hW' : IsOpen W' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hW₁ (hW₀.prod hW₀)
    refine (Continuous.continuousOn (by fun_prop)).prodMk ?_
    exact ((continuous_fst.comp_continuousOn ((hσ.continuousOn).comp
      (Continuous.continuousOn (by fun_prop)) fun q hq ↦ hq.2)).prodMk
        continuous_snd.continuousOn)
  obtain ⟨hpO, hpσ⟩ := huniq p hpW hp
  refine ⟨T, πF, O', W', fun q ↦ raw q + ((q.1.2 : F) - (πF (raw q) : F)),
    finrank_vertical hM hK hsub hp hlift, hπF, hO.preimage (by fun_prop), hW',
    ⟨⟨hpW, hpO⟩, hpW₀, ?_⟩, ?_, fun y _ ↦ ?_, fun q hq hqM ↦ ?_⟩
  · show ((σ (π p.1, p.2)).1, p.2) ∈ W₀
    rw [hpσ]
    exact hpW₀
  · have hraw : IsSmoothAlongFibres raw O' :=
      (hσ.comp_left (ContinuousLinearMap.snd ℝ E F)).comp_right hO i
    have ht : IsSmoothAlongFibres (fun q : (E × T) × P ↦ (q.1.2 : F)) O' :=
      IsSmoothAlongFibres.of_contDiff (g := fun a : E × T ↦ (a.2 : F))
        (T.subtypeL.comp (ContinuousLinearMap.snd ℝ E T)).contDiff
    have h := hraw.add (ht.add (hraw.comp_left (-(T.subtypeL.comp πF))))
    convert h using 1
    funext q
    simp [sub_eq_add_neg]
  · simp [hπF]
  · obtain ⟨⟨hqW, hqO⟩, hqW₀, hσW₀⟩ := hq
    have hi : i (q.1.1, πF q.1.2) = π q.1 := hmove q.1.1 q.1.2
    refine ⟨show (i (q.1.1, πF q.1.2), q.2) ∈ O by rw [hi]; exact hqO, ?_⟩
    show q ∈ K ↔ (σ (i (q.1.1, πF q.1.2), q.2)).2 + ((πF q.1.2 : F) -
      (πF (σ (i (q.1.1, πF q.1.2), q.2)).2 : F)) = q.1.2
    rw [hi]
    obtain ⟨hy, hyπ⟩ := hval _ hqO
    constructor
    · intro hqK
      rw [(huniq q hqW hqK).2]
      abel
    · intro he
      set y := σ (π q.1, q.2)
      have hbase : y.1 = q.1.1 := by
        have h₁ : π₀ y.1 = π₀ q.1.1 := by
          have h := hπτ y
          rw [hyπ, hπτ] at h
          exact h.symm
        have h₂ := (huniq₀ (q.1.1, q.2) hqW₀ hqM).2
        have h₃ := (huniq₀ (y.1, q.2) hσW₀ (hsub _ hy)).2
        simp only [h₁] at h₃
        exact h₃.symm.trans h₂
      have hv : πF y.2 = πF q.1.2 := by
        have h₁ : π y = π q.1 := hyπ
        have h₂ : π ((0 : E), y.2) = π ((0 : E), q.1.2) := by
          rw [show ((0 : E), y.2) = y - (y.1, (0 : F)) by ext <;> simp,
            show ((0 : E), q.1.2) = q.1 - (q.1.1, (0 : F)) by ext <;> simp, map_sub, map_sub, h₁,
            hbase]
        exact Subtype.ext (congrArg (fun z : fibreSpan K p ↦ (z : E × F).2) h₂)
      rw [hv, sub_self, add_zero] at he
      rwa [show q = (y, q.2) from Prod.ext (Prod.ext hbase.symm he.symm) rfl]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] in
/-- **Graphs pull back.** -/
theorem HasGraphAt.comap {M' : Set (E' × P')} {K' : Set ((E' × F) × P')} {f : E' × P' → E}
    {g : P' → P} {U : Set (E' × P')} (hg : Continuous g) (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) (hfM : ∀ x ∈ U, x ∈ M' → (f x, g x.2) ∈ M)
    (hK' : ∀ q, (q.1.1, q.2) ∈ U →
      (q ∈ K' ↔ (q.1.1, q.2) ∈ M' ∧ ((f (q.1.1, q.2), q.1.2), g q.2) ∈ K))
    {p : (E' × F) × P'} (hp : (p.1.1, p.2) ∈ U)
    (h : HasGraphAt e M K ((f (p.1.1, p.2), p.1.2), g p.2)) : HasGraphAt e M' K' p := by
  obtain ⟨T, π, O, W, σ, hT, hπ, hO, hW, hpW, hσ, hsec, hiff⟩ := h
  let G : (E' × T) × P' → E × T := fun q ↦ (f (q.1.1, q.2), q.1.2)
  have hU' : IsOpen {q : (E' × T) × P' | (q.1.1, q.2) ∈ U} := hU.preimage (by fun_prop)
  have hG : IsSmoothAlongFibres G {q | (q.1.1, q.2) ∈ U} :=
    ((hf.comp_right hU (ContinuousLinearMap.fst ℝ E' T)).comp_left
      (ContinuousLinearMap.inl ℝ E T)).add
        (IsSmoothAlongFibres.of_contDiff (g := fun a : E' × T ↦ ((0 : E), a.2))
          (contDiff_const.prodMk contDiff_snd)) |> fun h ↦ h.congr hU' fun q _ ↦ by simp [G]
  set O' : Set ((E' × T) × P') := {q | (q.1.1, q.2) ∈ U} ∩ (fun q ↦ (G q, g q.2)) ⁻¹' O
  have hO' : IsOpen O' :=
    (hG.continuousOn.prodMk (hg.comp continuous_snd).continuousOn).isOpen_inter_preimage hU' hO
  set W' : Set ((E' × F) × P') := {q | (q.1.1, q.2) ∈ U} ∩
    (fun q ↦ ((f (q.1.1, q.2), q.1.2), g q.2)) ⁻¹' W
  have hW' : IsOpen W' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (hU.preimage (by fun_prop)) hW
    exact ((hf.continuousOn.comp (f := fun q : (E' × F) × P' ↦ (q.1.1, q.2))
      (Continuous.continuousOn (by fun_prop)) fun q hq ↦ hq).prodMk
      (Continuous.continuousOn (by fun_prop))).prodMk (hg.comp continuous_snd).continuousOn
  have hσ' : IsSmoothAlongFibres (fun q ↦ σ (G q, g q.2)) O' :=
    (hσ.pullback hg).comp (hG.mono inter_subset_left) hO'
      (hO.preimage (by fun_prop)) fun q hq ↦ hq.2
  refine ⟨T, π, O', W', fun q ↦ σ (G q, g q.2), hT, hπ, hO', hW', ⟨hp, hpW⟩, hσ',
    fun y hy ↦ hsec _ hy.2, fun q hq hqM ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hiff _ hq.2 (hfM _ hq.1 hqM)
  refine ⟨⟨hq.1, h₁⟩, (hK' q hq.1).trans ⟨fun h ↦ h₂.1 h.2, fun h ↦ ⟨hqM, h₂.2 h⟩⟩⟩

/-- **Pullbacks over the base.** The pairs over `M'` which go to pairs of `K` form a fibrewise
submanifold, and its tangent pairs are those which go to tangent pairs. -/
theorem isFibrewiseSubmanifold_pullbackOver (hM : IsFibrewiseSubmanifold d M)
    (hK : IsFibrewiseSubmanifold (d + e) K) (hsub : ∀ q ∈ K, (q.1.1, q.2) ∈ M)
    (hlift : ∀ p ∈ K, ∀ v ∈ fibreSpan M (p.1.1, p.2), ∃ y ∈ fibreSpan K p, y.1 = v)
    {M' : Set (E' × P')} (hM' : IsFibrewiseSubmanifold d' M') {f : E' × P' → E} {g : P' → P}
    {U : Set (E' × P')} (hg : Continuous g) (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hM'U : M' ⊆ U) (hfM : ∀ x ∈ M', (f x, g x.2) ∈ M) :
    let K' : Set ((E' × F) × P') :=
      {q | (q.1.1, q.2) ∈ M' ∧ ((f (q.1.1, q.2), q.1.2), g q.2) ∈ K}
    IsFibrewiseSubmanifold (d' + e) K' ∧
      ∀ q ∈ K', (∀ v ∈ fibreSpan M' (q.1.1, q.2), ∃ y ∈ fibreSpan K' q, y.1 = v) ∧
        ∀ v ∈ fibreSpan M' (q.1.1, q.2), ∀ w,
          (fibreDeriv f (q.1.1, q.2) v, w) ∈ fibreSpan K ((f (q.1.1, q.2), q.1.2), g q.2) →
            (v, w) ∈ fibreSpan K' q := by
  intro K'
  obtain ⟨hfam, hl⟩ := isFibrewiseSubmanifold_graphOver (e := e) hM' (K := K') (fun q hq ↦ hq.1)
    fun q hq ↦ (hasGraphAt_of_submersion hM hK hsub hq.2 (hlift _ hq.2)).comap hg hU hf
      (fun x _ ↦ hfM x) (fun _ _ ↦ Iff.rfl) (hM'U hq.1)
  refine ⟨hfam, fun q hq ↦ ⟨hl q hq, fun v hv w hw ↦ ?_⟩⟩
  set q₀ : (E × F) × P := ((f (q.1.1, q.2), q.1.2), g q.2)
  set D : E' × F →L[ℝ] E × F :=
    (fibreDeriv f (q.1.1, q.2)).prodMap (ContinuousLinearMap.id ℝ F)
  have hmap : ∀ y ∈ fibreSpan K' q, D y ∈ fibreSpan K q₀ := by
    refine fun y hy ↦ (Submodule.span_le (p := (fibreSpan K q₀).comap D.toLinearMap)).2
      (fun z hz ↦ Submodule.subset_span ?_) hy
    exact (((hf.hasFDerivAt (hM'U hq.1)).prodMap q.1
      (hasFDerivAt_id q.1.2)).hasFDerivWithinAt).mapsTo_tangent_cone hz |> fun h ↦
        tangentConeAt_mono (image_subset_iff.2 fun x hx ↦ hx.2) h
  obtain ⟨y, hy, rfl⟩ := hl q hq v hv
  have hle : (fibreSpan K' q).comap (LinearMap.inr ℝ E' F) ≤
      (fibreSpan K q₀).comap (LinearMap.inr ℝ E F) := fun z hz ↦ by
    simpa [D] using hmap _ hz
  have heq := Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [finrank_vertical hM' hfam (fun x hx ↦ hx.1) hq (hl q hq),
      finrank_vertical hM hK hsub hq.2 (hlift _ hq.2)]
  have hdiff : w - y.2 ∈ (fibreSpan K' q).comap (LinearMap.inr ℝ E' F) := by
    rw [heq]
    show ((0 : E), w - y.2) ∈ fibreSpan K q₀
    rw [show ((0 : E), w - y.2) = (fibreDeriv f (q.1.1, q.2) y.1, w) - D y by ext <;> simp [D]]
    exact Submodule.sub_mem _ hw (hmap y hy)
  rw [show (y.1, w) = y + ((0 : E'), w - y.2) by ext <;> simp]
  exact Submodule.add_mem _ hy hdiff

end CobordismSingularities.Collar
