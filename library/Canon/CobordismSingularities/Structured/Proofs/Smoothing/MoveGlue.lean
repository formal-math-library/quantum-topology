import Canon.CobordismSingularities.Structured.Proofs.Excision.WallExtension
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveImage
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveOps
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Mathlib.Topology.TietzeExtension

/-!
# Moves glue over finite closed covers

Moves over finitely many closed sets of parameters which agree on the doubles over the common
parameters are one move over the union.  The maps of the pieces are given near the doubles only;
composed with the foot on the doubles along the normals and cut off, they become one smooth
family.

## Main results

* `exists_isOpen_forall_doublePoints`: near a parameter the doubles lie in finitely many
  coordinates.
* `exists_isMove_iUnion`: the gluing.
-/

open Set Filter HigherBord Canon.Bordism CobordismSingularities.Product
open scoped ContDiff Manifold Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {u : ExtSimplex l → X.topBundle.Base}

/-- Near a parameter the doubles of all strata lie in finitely many coordinates. -/
theorem exists_isOpen_forall_doublePoints (hu : Continuous u) (s₀ : ExtSimplex l) :
    ∃ (U : Set (ExtSimplex l)) (M : ℕ), IsOpen U ∧ s₀ ∈ U ∧ k ≤ M ∧
      ∀ s ∈ U, ∀ j, ∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e' := by
  obtain ⟨V, r, -, hV, hxV, -, htriv, -⟩ := (X.isLinkBundle (Fin.last k)).2.2.2 (u s₀)
  refine ⟨u ⁻¹' V, max k r, hV.preimage hu, hxV, le_max_left _ _, fun s hs j e he ↦ ?_⟩
  obtain ⟨h, g, -, -, hinv, ψ, -, hψ⟩ := htriv j
  obtain ⟨hg, hhg⟩ := (hinv (u s) hs).2 _ he
  obtain ⟨a, b, -, hab⟩ := hψ (u s) hs _ hg
  rw [hhg] at hab
  refine ⟨fun p ↦ e p, funext fun p ↦ ?_⟩
  by_cases hp : p < max k r
  · simp [extendZero, hp]
  · have h0 := congrFun (congrArg Prod.fst hab) p
    have hpr : ¬ p < r := fun h ↦ hp (h.trans_le (le_max_right _ _))
    have hpk : ¬ p < k - (j : ℕ) := fun h ↦
      hp ((h.trans_le (Nat.sub_le _ _)).trans_le (le_max_left _ _))
    simp only [extendZero, foldSeq, dif_neg hpr, if_neg hpk] at h0
    simpa [extendZero, hp] using h0

variable {C : Set (ExtSimplex l)} {N : ℕ}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- Near a parameter a move is given by a smooth family in any number of coordinates, wherever
the doubles lie in them. -/
theorem IsMove.exists_family (h : IsMove X u C N σ) (j : Fin (k + 1)) {s₀ : ExtSimplex l}
    (hs₀ : s₀ ∈ C) (M : ℕ) :
    ∃ (U : Set (ExtSimplex l)) (Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily (U ∩ C) Ψ ∧
        ∀ s ∈ U ∩ C, ∀ e, extendZero M e ∈ doublePoints X j (u s) →
          σ j s (extendZero M e) = extendZero N (Ψ s e) ∧
            ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ
              {e' | extendZero M e' ∈ doublePoints X j (u s)} e),
              fderiv ℝ (Ψ s) e v = 0 → v = 0 := by
  obtain ⟨U, hU, hsU, r, Ψ, -, hΨ, hr⟩ := h.smooth j s₀ hs₀
  set P := padTo M r with hP
  refine ⟨U, fun s e ↦ Ψ s (P e), hU, hsU,
    hΨ.comp (IsSmoothFamily.of_contDiff P.contDiff), fun s hs e he ↦ ?_⟩
  have hpad : ∀ e', extendZero M e' ∈ doublePoints X j (u s) →
      extendZero r (P e') = extendZero M e' := fun e' he' ↦ by
    obtain ⟨a, ha⟩ := (hr s hs).1 _ he'
    refine extendZero_padTo fun p hp ↦ ?_
    rw [ha]
    exact dif_neg hp.not_gt
  obtain ⟨hv, hinj⟩ := (hr s hs).2 (P e) (by rw [hpad e he]; exact he)
  rw [hpad e he] at hv
  refine ⟨hv, fun v hv' hd ↦ ?_⟩
  set T := {e' | extendZero M e' ∈ doublePoints X j (u s)}
  have hto : Submodule.span ℝ (tangentConeAt ℝ T e) ≤ (Submodule.span ℝ (tangentConeAt ℝ
      {e' | extendZero r e' ∈ doublePoints X j (u s)} (P e))).comap P.toLinearMap :=
    Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (tangentConeAt_mono
      (by rintro _ ⟨e', he', rfl⟩
          show extendZero r (P e') ∈ doublePoints X j (u s)
          rw [hpad e' he']
          exact he')
      (P.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  let R := (padTo r M).comp P
  have hfix : ∀ e' ∈ T, R e' = e' := fun e' he' ↦ extendZero_injective M (by
    show extendZero M (padTo r M (P e')) = _
    rw [extendZero_padTo fun p hp ↦ by rw [hpad e' he']; exact dif_neg hp.not_gt, hpad e' he'])
  have hR : R v = v :=
    LinearMap.eqOn_span (f := R.toLinearMap) (g := LinearMap.id)
      ((R.hasFDerivAt.hasFDerivWithinAt.congr (fun e' he' ↦ (hfix e' he').symm)
        (hfix e he).symm).unique_on (hasFDerivWithinAt_id e T)) hv'
  have hz : P v = 0 := hinj _ (hto hv') (by
    have hd' := ((((hΨ.1 s hs).differentiable (by simp)) (P e)).hasFDerivAt.comp e
      P.hasFDerivAt).fderiv
    change fderiv ℝ (Ψ s ∘ P) e v = 0 at hd
    rwa [hd'] at hd)
  rw [← hR]
  show padTo r M (P v) = 0
  rw [hz, map_zero]

/-- Near a parameter the doubles have a retraction along their normals, on one open set of
points with a cut-off which is one near all of them. -/
theorem exists_retraction (hA : HasBandedDoubles X u) (j : Fin (k + 1)) {M : ℕ} (hkM : k ≤ M)
    {U₁ : Set (ExtSimplex l)} (hU₁ : IsOpen U₁)
    (hM : ∀ s ∈ U₁, ∀ j, ∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e')
    {s₀ : ExtSimplex l} (hs₀ : s₀ ∈ U₁) :
    ∃ (U : Set (ExtSimplex l)) (W : Set (Fin M → ℝ)) (θ : (Fin M → ℝ) → ℝ)
      (p : ExtSimplex l → (Fin M → ℝ) → (Fin M → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ U ⊆ U₁ ∧ IsOpen W ∧ ContDiff ℝ ∞ θ ∧ tsupport θ ⊆ W ∧
      IsSmoothAlongFibres (fun q : (Fin M → ℝ) × ExtSimplex l ↦ p q.2 q.1) (W ×ˢ U) ∧
      ∀ s ∈ U, (∀ e ∈ W, extendZero M (p s e) ∈ doublePoints X j (u s)) ∧
        ∀ e, extendZero M e ∈ doublePoints X j (u s) →
          (∀ᶠ y in 𝓝 e, θ y = 1) ∧ p s e = e ∧ ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ
            {e' | extendZero M e' ∈ doublePoints X j (u s)} e), fderiv ℝ (p s) e v = v := by
  set ch := ExtSimplex.chart l
  let D : Set (Fin l → ℝ) := ch.symm ⁻¹' U₁
  have hD : IsOpen D := hU₁.preimage ch.symm.continuous
  have hyD : ch s₀ ∈ D := by simpa [D] using hs₀
  obtain ⟨εA, hT⟩ := hA M hkM D hD fun y hy ↦ hM _ hy
  set T := doubleFamily X u M D j
  have hβ : ∀ v : Fin M → ℝ, v ≠ 0 → 0 < dotForm M v v :=
    (standardCoords (k := k) hkM ∅ fun _ h ↦ h.elim).form_pos
  obtain ⟨g, W₀, hg, -⟩ := exists_normalDefect (n := k - (j : ℕ)) hβ (hT.submanifold j)
  -- the double over the parameter and a tube about it
  let F₀ : Set (Fin M → ℝ) := {e | (e, ch s₀) ∈ T}
  have hF₀ : IsCompact F₀ := by
    have heq : F₀ = Prod.fst '' (T ∩ Prod.snd ⁻¹' {ch s₀}) := by
      refine Subset.antisymm (fun e he ↦ ⟨(e, ch s₀), ⟨he, rfl⟩, rfl⟩) ?_
      rintro _ ⟨⟨e, y⟩, ⟨hq, rfl⟩, rfl⟩
      exact hq
    rw [heq]
    exact (hT.compact j {ch s₀} (singleton_subset_iff.2 hyD) isCompact_singleton).image
      continuous_fst
  obtain ⟨W, V, hW, hV, hFW, hyV, hWV⟩ := generalized_tube_lemma hF₀ isCompact_singleton hg.isOpen
    (fun q hq ↦ hg.subset (show (q.1, q.2) ∈ T from by
      rw [show q.2 = ch s₀ from hq.2]
      exact hq.1))
  obtain ⟨L, hL, hFL, hLW⟩ := exists_compact_between hF₀ hW hFW
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Fin M → ℝ)
    (n := (⊤ : ℕ∞)) hF₀.isClosed hFL
  obtain ⟨W₁, hW₁, hFW₁, hθW₁⟩ := mem_nhdsSet_iff_exists.1 hθ1
  -- nearby doubles stay where the cut-off is one
  obtain ⟨K, hK, hyK, hKD⟩ := exists_compact_subset (hD.inter hV) ⟨hyD, hyV rfl⟩
  let B : Set (Fin l → ℝ) := Prod.snd '' ((T ∩ Prod.snd ⁻¹' K) \ (Prod.fst ⁻¹' W₁))
  have hB : IsClosed B := (((hT.compact j K (hKD.trans inter_subset_left) hK).diff
    (hW₁.preimage continuous_fst)).image continuous_snd).isClosed
  have hyB : ch s₀ ∉ B := by
    rintro ⟨⟨e, y⟩, ⟨⟨he, -⟩, hn⟩, rfl⟩
    exact hn (hFW₁ he)
  let U : Set (ExtSimplex l) := ch ⁻¹' (interior K \ B)
  have hUD : ∀ s ∈ U, ch s ∈ D ∧ ch s ∈ V := fun s hs ↦ hKD (interior_subset hs.1)
  have hUT : ∀ s ∈ U, ∀ e, ((e, ch s) ∈ T ↔ extendZero M e ∈ doublePoints X j (u s)) :=
    fun s hs e ↦ by
      show ch s ∈ D ∧ extendZero M e ∈ doublePoints X j (u (ch.symm (ch s))) ↔ _
      rw [Homeomorph.symm_apply_apply]
      exact ⟨And.right, fun he ↦ ⟨(hUD s hs).1, he⟩⟩
  have hchW : ∀ s ∈ U, ∀ e ∈ W, (e, ch s) ∈ W₀ := fun s hs e he ↦ hWV ⟨he, (hUD s hs).2⟩
  refine ⟨U, W, θ, fun s e ↦ e - g (e, ch s), (isOpen_interior.sdiff hB).preimage ch.continuous,
    ⟨hyK, hyB⟩, fun s hs ↦ by simpa [D] using (hUD s hs).1, hW,
    contMDiff_iff_contDiff.1 θ.contMDiff,
    (closure_minimal (fun x hx ↦ by_contra fun hxL ↦ Function.mem_support.1 hx (hθ0 x hxL))
      hL.isClosed).trans hLW, ?_, fun s hs ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
  · exact ((IsSmoothAlongFibres.of_contDiff (g := fun e : Fin M → ℝ ↦ e) contDiff_id).add
      (((hg.isSmoothAlongFibres.pullback ch.continuous).mono (V := W ×ˢ U)
        fun q hq ↦ hchW q.2 hq.2 q.1 hq.1).comp_left
          (-ContinuousLinearMap.id ℝ (Fin M → ℝ)))).congr
        (hW.prod ((isOpen_interior.sdiff hB).preimage ch.continuous))
        fun q _ ↦ by simp [sub_eq_add_neg]
  · exact (hUT s hs _).1 (hg.foot_mem _ (hchW s hs e he))
  · have heT : (e, ch s) ∈ T := (hUT s hs e).2 he
    have heW₁ : e ∈ W₁ := by_contra fun hn ↦
      hs.2 ⟨(e, ch s), ⟨⟨heT, show ch s ∈ K from interior_subset hs.1⟩, hn⟩, rfl⟩
    refine ⟨eventually_of_mem (hW₁.mem_nhds heW₁) hθW₁, by simp [hg.eq_zero _ heT], fun v hv ↦ ?_⟩
    have hd : HasFDerivAt (fun y ↦ y - g (y, ch s))
        (ContinuousLinearMap.id ℝ _ - fibreDeriv g (e, ch s)) e :=
      (hasFDerivAt_id e).sub (hg.isSmoothAlongFibres.hasFDerivAt (hg.subset heT))
    have hker : v ∈ LinearMap.ker (fibreDeriv g (e, ch s)).toLinearMap := by
      rw [(hg.fibreDeriv_spec heT).2, show {e' | (e', ch s) ∈ T} =
        {e' | extendZero M e' ∈ doublePoints X j (u s)} from Set.ext fun e' ↦ hUT s hs e']
      exact hv
    rw [hd.fderiv]
    simp [show fibreDeriv g (e, ch s) v = 0 from hker]

/-- Near a parameter moves over finitely many closed sets, which agree on the doubles, are given
by one smooth family. -/
theorem exists_family_iUnion (hu : Continuous u) (hA : HasBandedDoubles X u) {ι : Type} [Finite ι]
    {C : ι → Set (ExtSimplex l)} (hC : ∀ c, IsClosed (C c))
    (h : ∀ c, IsMove X u (C c) N σ) (j : Fin (k + 1)) (s₀ : ExtSimplex l) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
      ∃ (M : ℕ) (Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ)), k ≤ M ∧
        IsSmoothFamily (U ∩ ⋃ c, C c) Ψ ∧ ∀ s ∈ U ∩ ⋃ c, C c,
          (∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e') ∧
          ∀ e, extendZero M e ∈ doublePoints X j (u s) →
            σ j s (extendZero M e) = extendZero N (Ψ s e) ∧
              ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ
                {e' | extendZero M e' ∈ doublePoints X j (u s)} e),
                fderiv ℝ (Ψ s) e v = 0 → v = 0 := by
  classical
  obtain ⟨U₀, M, hU₀, hsU₀, hkM, hM⟩ := exists_isOpen_forall_doublePoints (X := X) hu s₀
  let ι' := {c // s₀ ∈ C c}
  choose Uc Ψc hUc hsUc hΨc hvc using
    fun c : ι' ↦ IsMove.exists_family (h c.1) j c.2 M
  let U₁ : Set (ExtSimplex l) :=
    U₀ ∩ (⋂ c, Uc c) ∩ ⋂ c : {c // s₀ ∉ C c}, (C c.1)ᶜ
  have hU₁ : IsOpen U₁ := (hU₀.inter (isOpen_iInter_of_finite hUc)).inter
    (isOpen_iInter_of_finite fun c ↦ (hC c.1).isOpen_compl)
  obtain ⟨U, W, θ, p, hU, hsU, hUU₁, hW, hθ, hsupp, hp, hspec⟩ :=
    exists_retraction hA j hkM hU₁ (fun s hs ↦ hM s hs.1.1)
      (show s₀ ∈ U₁ from ⟨⟨hsU₀, mem_iInter.2 hsUc⟩, mem_iInter.2 fun c ↦ c.2⟩)
  -- the pieces through the parameter
  let A := ↥(U ∩ ⋃ c, C c)
  let C' : ι' → Set A := fun c ↦ Subtype.val ⁻¹' C c.1
  have hcov : ∀ a : A, ∃ c, a ∈ C' c := fun a ↦ by
    obtain ⟨c, hc⟩ := mem_iUnion.1 a.2.2
    exact ⟨⟨c, by_contra fun hn ↦ mem_iInter.1 (hUU₁ a.2.1).2 ⟨c, hn⟩ hc⟩, hc⟩
  have hmemc : ∀ c (a : A), a ∈ C' c → (a : ExtSimplex l) ∈ Uc c ∩ C c.1 := fun c a ha ↦
    ⟨mem_iInter.1 (hUU₁ a.2.1).1.2 c, ha⟩
  choose sel hsel using hcov
  let Tf : A → Set (Fin M → ℝ) := fun a ↦ {e | extendZero M e ∈ doublePoints X j (u a.1)}
  let Lv : A → Set ((Fin M → ℝ) × (Fin M → ℝ)) := fun a ↦
    {z | z.1 ∈ Tf a ∧ z.2 ∈ Submodule.span ℝ (tangentConeAt ℝ (Tf a) z.1)}
  let o : A → (Fin M → ℝ) × (Fin M → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun a z ↦
    (Ψc (sel a) a z.1, fderiv ℝ (Ψc (sel a) a) z.1 z.2)
  have hrep : ∀ c, ∀ a ∈ (univ : Set A), a ∈ C' c → ∀ z ∈ Lv a,
      (Ψc c a z.1, fderiv ℝ (Ψc c a) z.1 z.2) = o a z := by
    rintro c a - ha ⟨e, v⟩ ⟨he, hv⟩
    have heq : ∀ e' ∈ Tf a, Ψc c a e' = Ψc (sel a) a e' := fun e' he' ↦
      extendZero_injective N ((hvc c _ (hmemc c a ha) e' he').1.symm.trans
        (hvc _ _ (hmemc _ a (hsel a)) e' he').1)
    have hd : ∀ c, a ∈ C' c → HasFDerivWithinAt (Ψc c a) (fderiv ℝ (Ψc c a) e) (Tf a) e :=
      fun c ha ↦ ((((hΨc c).1 _ (hmemc c a ha)).differentiable (by simp)) e).hasFDerivAt
        |>.hasFDerivWithinAt
    refine Prod.ext (heq e he) ?_
    exact LinearMap.eqOn_span (f := (fderiv ℝ (Ψc c a) e).toLinearMap)
      (g := (fderiv ℝ (Ψc (sel a) a) e).toLinearMap)
      ((hd c ha).unique_on ((hd _ (hsel a)).congr heq (heq e he))) hv
  have hpA : IsSmoothAlongFibres (fun q : (Fin M → ℝ) × A ↦ p q.2 q.1) (W ×ˢ univ) :=
    (hp.pullback (P' := A) (g := Subtype.val) continuous_subtype_val).mono
      fun q hq ↦ ⟨hq.1, q.2.2.1⟩
  obtain ⟨Φ, hΦ, hval⟩ := exists_isSmoothFamily_of_projections (T := Unit) (D := univ) (L := Lv)
    (o := o) (C := C') (fun c ↦ (hC c.1).preimage continuous_subtype_val) continuous_id
    (fun a ↦ mem_univ _) (fun _ _ ↦ rfl) (fun a _ ↦ ⟨sel a, hsel a⟩)
    (fun c ↦ (hΨc c).comp_param continuous_subtype_val.continuousOn fun a ha ↦ hmemc c a ha)
    hrep (W := fun _ ↦ W) (fun _ ↦ hW) (θ := fun _ ↦ θ) (fun _ ↦ hθ) (fun _ ↦ hsupp)
    (p := fun _ a ↦ p a) (fun _ ↦ hpA)
    (fun _ a _ e he ↦ ⟨0, (hspec a a.2.1).1 e he, zero_mem _⟩)
    (fun a _ z hz ↦ by simpa using ((hspec a a.2.1).2 z.1 hz.1).1)
    (fun _ ↦ 0) (by
      rintro a - ⟨e, v⟩ ⟨he, hv⟩ ⟨⟩ -
      obtain ⟨-, hpe, hpd⟩ := (hspec a a.2.1).2 e he
      simp only [hpe, hpd v hv]
      exact ⟨⟨he, hv⟩, by simp⟩)
  let Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ) := fun s ↦
    if hs : s ∈ U ∩ ⋃ c, C c then Φ ⟨s, hs⟩ else 0
  have hΨ : ∀ a : A, Ψ a.1 = Φ a := fun a ↦ dif_pos a.2
  have hΨs : IsSmoothFamily (U ∩ ⋃ c, C c) Ψ := isSmoothFamily_iff_subtype.2
    (((isSmoothFamily_iff.1 hΦ).mono (V := univ) fun q _ ↦ ⟨trivial, trivial⟩).congr isOpen_univ
      fun q _ ↦ congrFun (hΨ q.2) q.1)
  refine ⟨U, hU, hsU, M, Ψ, hkM, hΨs, fun s hs ↦ ⟨hM s (hUU₁ hs.1).1.1 j, fun e he ↦ ?_⟩⟩
  set a : A := ⟨s, hs⟩
  obtain ⟨hv0, hinj⟩ := hvc _ _ (hmemc _ a (hsel a)) e he
  rw [hΨ a]
  exact ⟨hv0.trans (congrArg (fun w ↦ extendZero N w.1)
      (hval a trivial (e, 0) ⟨he, zero_mem _⟩).symm),
    fun v hv hd ↦ hinj v hv
      ((congrArg Prod.snd (hval a trivial (e, v) ⟨he, hv⟩)).symm.trans hd)⟩

/-- **Moves glue.**  Moves over finitely many closed sets of parameters which agree on the doubles
over the common parameters are one move over the union. -/
theorem exists_isMove_iUnion (hu : Continuous u) (hA : HasBandedDoubles X u) {ι : Type} [Finite ι]
    {C : ι → Set (ExtSimplex l)} (hC : ∀ c, IsClosed (C c)) {N : ι → ℕ}
    {σ : ι → Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    (h : ∀ c, IsMove X u (C c) (N c) (σ c))
    (hagree : ∀ c c' j, ∀ s ∈ C c ∩ C c', EqOn (σ c j s) (σ c' j s) (doublePoints X j (u s))) :
    ∃ N' σ', IsMove X u (⋃ c, C c) N' σ' ∧
      ∀ c j, ∀ s ∈ C c, EqOn (σ' j s) (σ c j s) (doublePoints X j (u s)) := by
  classical
  have := Fintype.ofFinite ι
  let N' := max k (Finset.univ.sup N)
  have h' : ∀ c, IsMove X u (C c) N' (σ c) := fun c ↦
    (h c).mono_dim ((Finset.le_sup (Finset.mem_univ c)).trans (le_max_right _ _))
  let σ' : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ := fun j s ↦
    if hs : ∃ c, s ∈ C c then σ hs.choose j s else 0
  have heq : ∀ c j, ∀ s ∈ C c, EqOn (σ' j s) (σ c j s) (doublePoints X j (u s)) := by
    intro c j s hs e he
    have hex : ∃ c, s ∈ C c := ⟨c, hs⟩
    simp only [σ', dif_pos hex]
    exact hagree _ _ j s ⟨hex.choose_spec, hs⟩ he
  have hc : ∀ c, IsMove X u (C c) N' σ' := fun c ↦ (h' c).congr (heq c)
  refine ⟨N', σ', ⟨le_max_left _ _, fun j s₀ _ ↦ ?_, fun j s hs ↦ ?_, fun j s hs ↦ ?_, ?_,
    fun j s hs ↦ ?_, fun j s hs ↦ ?_, ?_⟩, heq⟩
  · exact exists_family_iUnion hu hA hC hc j s₀
  · obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact (hc c).injOn j s hcs
  · obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact (hc c).support j s hcs
  · choose R hR using fun c ↦ (hc c).bounded
    refine ⟨∑ c, |R c|, fun j s hs e he p ↦ ?_⟩
    obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact ((hR c j s hcs e he p).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun c _ ↦ abs_nonneg (R c)) (Finset.mem_univ c))
  · obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact (hc c).flip j s hcs
  · obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact (hc c).sign j s hcs
  · choose ε hεc hε0 hεb using fun c ↦ (hc c).bands
    choose f hf using fun c ↦ ContinuousMap.exists_restrict_eq (hC c)
      (⟨fun s : C c ↦ Real.log (ε c s), (continuousOn_iff_continuous_domRestrict.1 (hεc c)).log
        fun s ↦ (hε0 c s s.2).ne'⟩ : C(C c, ℝ))
    let η : ExtSimplex l → ℝ := fun s ↦ (1 + ∑ c, (Real.exp (f c s))⁻¹)⁻¹
    have hpos : ∀ s, 0 < 1 + ∑ c, (Real.exp (f c s))⁻¹ := fun s ↦
      add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun c _ ↦ (inv_pos.2 (Real.exp_pos _)).le)
    have hle : ∀ c, ∀ s ∈ C c, η s ≤ ε c s := fun c s hs ↦ by
      have hfs : f c s = Real.log (ε c s) := DFunLike.congr_fun (hf c) ⟨s, hs⟩
      have hsum := Finset.single_le_sum (f := fun c ↦ (Real.exp (f c s))⁻¹)
        (fun c _ ↦ (inv_pos.2 (Real.exp_pos _)).le) (Finset.mem_univ c)
      rw [← Real.exp_log (hε0 c s hs), ← hfs]
      exact inv_le_of_inv_le₀ (Real.exp_pos _) (hsum.trans (le_add_of_nonneg_left zero_le_one))
    refine ⟨η, ((continuous_const.add (continuous_finsetSum _ fun c _ ↦
      ((f c).continuous.rexp.inv₀ fun s ↦ (Real.exp_pos _).ne'))).inv₀
        fun s ↦ (hpos s).ne').continuousOn, fun s _ ↦ inv_pos.2 (hpos s), fun s hs ↦ ?_⟩
    obtain ⟨c, hcs⟩ := mem_iUnion.1 hs
    exact IsBandWidth.mono (hεb c) (hle c) s hcs

end CobordismSingularities.StrataSmoothing
