/-
Cutting an open part of a closed oriented manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Bordism.SeamSignature

/-!
# Cutting an open part of a closed manifold

If a closed manifold is cut into two open parts along a set which can be moved into the second,
the first part can be cut again inside itself, its signature being the sum of the signatures of
the two pieces.  The signature of an open part is the same in every closed manifold into which
it is mapped as an open piece with its orientation.

## Main results

* `BordismPresentation.SignatureLayer.signatureIn_eq_add_of_cut`: cutting a part.
* `BordismPresentation.SignatureLayer.exists_homotopy_image`: straight homotopies in a chart.
* `BordismPresentation.SignatureLayer.signatureIn_image_eq`: comparing two closed manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace AlgebraicTopology Topology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  {O : singularChain M n → M → Prop} {k : ℕ}

/-- The signature of the union of two disjoint open sets is the sum of their signatures. -/
theorem signatureIn_union_of_disjoint (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {U U' : Set M} (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U') :
    signatureIn hO hk (U ∪ U') = signatureIn hO hk U + signatureIn hO hk U' := by
  have := Oriented.finiteDimensional_middle hO hn hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsup : classesIn (U ∪ U') (m + 1) = classesIn U (m + 1) ⊔ classesIn U' (m + 1) := by
    refine le_antisymm (fun x hx => ?_)
      (sup_le (classesIn_mono subset_union_left _) (classesIn_mono subset_union_right _))
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
    obtain ⟨a, ha, b, hb, hsum, hδ⟩ :=
      exists_add_coboundary_mem_compactSupportCochains_inter hU hU' hφ
    have ha0 : singularCoboundary ℚ M ℚ (m + 1) a = 0 := by
      obtain ⟨K, -, hK, hv⟩ := hδ
      rw [hdisj.inter_eq, subset_empty_iff] at hK
      rw [hK, compl_empty] at hv
      exact isVanishingOn_univ_iff.1 hv
    have hb0 : singularCoboundary ℚ M ℚ (m + 1) b = 0 := by
      have h := (mem_compactSupportCocycles.1 hφ).2
      rwa [← hsum, map_add, ha0, zero_add] at h
    refine Submodule.mem_sup.2 ⟨_, mk_mem_classesIn ⟨ha, ha0⟩, _, mk_mem_classesIn ⟨hb, hb0⟩, ?_⟩
    subst hsum
    rfl
  obtain ⟨hp, hq⟩ := LinearMap.BilinForm.sigPos_restrict_sup _
    (Oriented.selfPairing_isSymm hO hk he) _ _
    fun x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO hk hU' hdisj hx hy
  rw [signatureIn, hsup, hp, hq, signatureIn, signatureIn]
  push_cast
  ring

/-- **Cutting a part**: `M` is cut into `A` and `C` along `N₀`, which moves into `C`, and `A` is
cut into `A₁` and `A₂` along `N₁`, which lies in a closed subset of `A`. -/
theorem signatureIn_eq_add_of_cut (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {A C N₀ A₁ A₂ N₁ K : Set M} (hA : IsOpen A) (hC : IsOpen C) (hN₀ : IsOpen N₀)
    (hcov : A ∪ C ∪ N₀ = univ) (hAC : Disjoint A C) (G₀ : C(unitInterval × N₀, M))
    (h₀ : ∀ x : N₀, G₀ (0, x) = x) (h₀' : ∀ x : N₀, G₀ (1, x) ∈ C) (hA₁ : IsOpen A₁)
    (hA₂ : IsOpen A₂) (hN₁ : IsOpen N₁) (hK : IsClosed K) (hAeq : A₁ ∪ A₂ ∪ N₁ = A)
    (h12 : Disjoint A₁ A₂) (hNK : N₁ ⊆ K) (hKA : K ⊆ A) (G₁ : C(unitInterval × N₁, M))
    (h₁ : ∀ x : N₁, G₁ (0, x) = x) (h₁' : ∀ x : N₁, G₁ (1, x) ∈ A₁ ∪ A₂) :
    signatureIn hO hk A = signatureIn hO hk A₁ + signatureIn hO hk A₂ := by
  classical
  have hsub : A₁ ∪ A₂ ⊆ A := hAeq ▸ subset_union_left
  have hC' : Disjoint (A₁ ∪ A₂) C := hAC.mono_left hsub
  let N : Set M := N₁ ∪ N₀ \ K
  have hmem : ∀ {x : M}, x ∈ N → x ∉ N₁ → x ∈ N₀ := fun hx h => (hx.resolve_left h).1
  let f : unitInterval × N → M := fun q =>
    if h : (q.2 : M) ∈ N₁ then G₁ (q.1, ⟨q.2, h⟩) else G₀ (q.1, ⟨q.2, hmem q.2.2 h⟩)
  have hS : ∀ {T : Set M}, IsOpen T → IsOpen {q : unitInterval × N | (q.2 : M) ∈ T} :=
    fun hT => hT.preimage (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases q.2.2 with h | h
    · refine ContinuousOn.continuousAt ?_ ((hS hN₁).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (G₁.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          fun r => r.2))).congr fun r => ?_
      show _ = f r.1
      simp only [f]
      rw [dif_pos (show (r.1.2 : M) ∈ N₁ from r.2)]
      rfl
    · refine ContinuousOn.continuousAt ?_ ((hS (hN₀.sdiff hK)).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (G₀.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          fun r => r.2.1))).congr fun r => ?_
      show _ = f r.1
      simp only [f]
      rw [dif_neg fun h' : (r.1.2 : M) ∈ N₁ => r.2.2 (hNK h')]
      rfl
  have e := signatureIn_univ_eq_add hO hn hk he (U := A₁ ∪ A₂) (U' := C) (N := N)
    (hA₁.union hA₂) hC (hN₁.union (hN₀.sdiff hK)) ?_ hC' ⟨f, hf⟩ (fun x => ?_) fun x => ?_
  · rw [signatureIn_univ_eq_add hO hn hk he hA hC hN₀ hcov hAC G₀ h₀ fun x => Or.inr (h₀' x),
      add_left_inj, signatureIn_union_of_disjoint hO hn hk he hA₁ hA₂ h12] at e
    exact e
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · rw [← hAeq] at hx
      exact hx.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
    · rcases hcov.ge (mem_univ x) with (h | h) | h
      exacts [absurd h hx, Or.inl (Or.inr h), Or.inr (Or.inr ⟨h, fun hK' => hx (hKA hK')⟩)]
  · show f (0, x) = x
    simp only [f]
    split
    exacts [h₁ _, h₀ _]
  · show f (1, x) ∈ _
    simp only [f]
    split
    exacts [Or.inl (h₁' _), Or.inr (h₀' _)]

omit [T2Space M] [CompactSpace M] in
/-- The straight homotopy, read through an open embedding of an open set of a normed space, from
the inclusion of a set to a continuous map. -/
theorem exists_homotopy_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Opens V} {ι : D → M} (hι : IsOpenEmbedding ι) (N : Set D) {g : V → V}
    (hg : ContinuousOn g (Subtype.val '' N))
    (hseg : ∀ v ∈ N, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (v : V) + t • g v ∈ D) :
    ∃ G : C(unitInterval × (ι '' N : Set M), M),
      (∀ x : (ι '' N : Set M), G (0, x) = x) ∧
      ∀ x : (ι '' N : Set M), ∃ v ∈ N, ∃ h, (x : M) = ι v ∧ G (1, x) = ι ⟨g v, h⟩ := by
  let e : N ≃ₜ (ι '' N : Set M) := hι.isEmbedding.homeomorphImage N
  have hgN : Continuous fun v : N => g v.1.1 :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun v => ⟨v.1, v.2, rfl⟩
  let F : C(unitInterval × N, M) :=
    ⟨fun q => ι ⟨(1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • g q.2.1.1, hseg _ q.2.2 _ q.1.2⟩,
      hι.continuous.comp (Continuous.subtype_mk (by
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul (hgN.comp continuous_snd))) _)⟩
  refine ⟨F.comp ((ContinuousMap.id unitInterval).prodMap (e.symm : C(_, N))), fun x => ?_,
    fun x => ?_⟩ <;> obtain ⟨v, rfl⟩ := e.surjective x
  · show F (0, e.symm (e v)) = ι v.1
    rw [e.symm_apply_apply]
    simp [F]
  · refine ⟨v.1, v.2, ?_⟩
    have h : g v.1.1 ∈ D := by simpa using hseg _ v.2 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨h, rfl, ?_⟩
    show F (1, e.symm (e v)) = _
    rw [e.symm_apply_apply]
    simp [F]

/-! ### Open pieces of manifolds -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold J ∞ X]
  [ChartedSpace H M] [IsManifold J ∞ M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ChartedSpace H M']
  [IsManifold J ∞ M']

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [T2Space X] in
/-- A piece mapped by local diffeomorphisms which keep the orientation is an open piece carrying
the orientation. -/
theorem isOpenEmbedding_and_mapsOrientation (hE : finrank ℝ E = n)
    (oX : Manifold.Orientation J X) (oM : Manifold.Orientation J M) (Y : Opens X) {f : X → M}
    (hi : InjOn f Y) (hY : ∀ x ∈ Y, J.IsInteriorPoint x)
    (hd : ∀ x ∈ Y, IsLocalDiffeomorphAt J J ∞ f x ∧ oX.PreservesAt oM f x)
    (hf : Continuous fun y : Y => f y) :
    IsOpenEmbedding (fun y : Y => f y) ∧
      MapsOrientation ⟨fun y : Y => f y, hf⟩
        (fun (z : singularChain Y n) y => Manifold.IsLocalCycleAt (oX.restrictOpens Y) z y)
        (fun (z : singularChain M n) x => Manifold.IsLocalCycleAt oM z x) := by
  have hinj : Injective fun y : Y => f y := fun a b h => Subtype.ext (hi a.2 b.2 h)
  have hv : ∀ y : Y, IsLocalDiffeomorphAt J J ∞ (Subtype.val : Y → X) y := fun y =>
    Manifold.isLocalDiffeomorph_subtype_val Y y
  have hl : IsLocalDiffeomorph J J ∞ fun y : Y => f y := fun y =>
    (hv y).comp _ _ (hd y.1 y.2).1
  refine ⟨.of_continuous_injective_isOpenMap hf hinj hl.isOpenMap, fun z y hz => ?_⟩
  have hy : J.IsInteriorPoint y := ((hv y).isInteriorPoint_iff (by simp)).2 (hY _ y.2)
  exact Manifold.IsLocalCycleAt.push hE ⟨_, hf⟩ hy
    (((hl y).isInteriorPoint_iff (by simp)).1 hy) ((hl y).mdifferentiableAt (by simp))
    (Manifold.Orientation.PreservesAt.comp (g := f) (f := (Subtype.val : Y → X)) (hd y.1 y.2).2
      (oX.restrictOpens_preserves Y y) ((hd y.1 y.2).1.mdifferentiableAt (by simp))
      ((hv y).mdifferentiableAt (by simp)))
    (fun a h => hinj h) hz

/-- **An open piece has the same signature in two closed manifolds.** -/
theorem signatureIn_image_eq (hE : finrank ℝ E = n) (hn : n ≠ 0) (hk : k + k = n) (he : Even k)
    {oX : Manifold.Orientation J X} {oM : Manifold.Orientation J M}
    {oM' : Manifold.Orientation J M'}
    (hO : IsOrientation fun (z : singularChain M n) x => Manifold.IsLocalCycleAt oM z x)
    (hO' : IsOrientation fun (z : singularChain M' n) x => Manifold.IsLocalCycleAt oM' z x)
    {Y : Set X} (hYo : IsOpen Y) (hY : ∀ x ∈ Y, J.IsInteriorPoint x) {f : X → M} {f' : X → M'}
    (hi : InjOn f Y) (hd : ∀ x ∈ Y, IsLocalDiffeomorphAt J J ∞ f x ∧ oX.PreservesAt oM f x)
    (hi' : InjOn f' Y)
    (hd' : ∀ x ∈ Y, IsLocalDiffeomorphAt J J ∞ f' x ∧ oX.PreservesAt oM' f' x) :
    signatureIn hO hk (f '' Y) = signatureIn hO' hk (f' '' Y) := by
  let Y₀ : Opens X := ⟨Y, hYo⟩
  have hc : Continuous fun y : Y₀ => f y := continuous_iff_continuousAt.2 fun y =>
    (hd y.1 y.2).1.contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
  have hc' : Continuous fun y : Y₀ => f' y := continuous_iff_continuousAt.2 fun y =>
    (hd' y.1 y.2).1.contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨hι, hor⟩ := isOpenEmbedding_and_mapsOrientation hE oX oM Y₀ hi hY hd hc
  obtain ⟨hι', hor'⟩ := isOpenEmbedding_and_mapsOrientation hE oX oM' Y₀ hi' hY hd' hc'
  have hOY : IsOrientation fun (z : singularChain Y₀ n) y =>
      Manifold.IsLocalCycleAt (oX.restrictOpens Y₀) z y :=
    Manifold.isOrientation_isLocalCycleAt _ hE hn fun y =>
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) Y₀ y).isInteriorPoint_iff (by simp)).2
        (hY _ y.2)
  rw [image_eq_range f Y, image_eq_range f' Y]
  exact signatureIn_range_eq hO hO' hOY hn hk he (ι := ⟨_, hc⟩) hι hor (ι' := ⟨_, hc'⟩) hι' hor'

end BordismPresentation.SignatureLayer
