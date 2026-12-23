/-
Sums of squares of the coloured cores in a splice.
-/
import Canon.Bridge.Proofs.TQFT.SpliceBound

/-!
# Sums of squared values in a splice

A closed oriented manifold spliced from two manifolds with tubes has, on the cores of tubes of the
second side coloured below `m`, a sum of squared values at most that of the second side on all its
tubes times that of the first side on its tubes.

## Main results

* `Canon.TubeExterior.sum_norm_sq_threadEach_splice_le`
-/

noncomputable section

open Set Function Polynomial TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.TubeExterior

/-- A tube read in angles is differentiable. -/
private theorem mdifferentiableAt_comp_cover {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : Circle × ℂ → M}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g) (x : ℝ × ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ Link.tubeCover) x :=
  ((hg _).mdifferentiableAt (by simp)).comp x
    ((CircleSurgery.isLocalDiffeomorph_tubeCover x).mdifferentiableAt (by simp))

/-- The far cores are carried to the straight cores of the tubes. -/
theorem tangentMap_capMap_farCores {n : ℕ} {M : ClosedOrientedManifold 3}
    {t : Fin n → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t)
    {C : FramedLink (𝓡 3) (farOpen n)} {e : Fin n ≃ Fin C.numComponents}
    (hC : ∀ j u, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : farOpen n → (capUnion n).carrier)
          (C.band (e j) u) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTubes n j ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), 1)⟩)
    (j : Fin n) (u : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (capMap t ∘ Subtype.val : farOpen n → M.carrier) (C.band (e j) u) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  have hproj : (C.band (e j) u).proj.1 = farTubes n j (Link.tubeCover (u, 0)) :=
    congrArg Bundle.TotalSpace.proj (hC j u)
  rw [tangentMap_comp_at (C.band (e j) u)
    (hproj ▸ (isLocalDiffeomorphAt_capMap h j _).mdifferentiableAt (by simp))
    (((farOpen n).isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp)), hC j u,
    ← tangentMap_comp_at (f := farTubes n j ∘ Link.tubeCover) _
      ((isLocalDiffeomorphAt_capMap h j _).mdifferentiableAt (by simp))
      (mdifferentiableAt_comp_cover ((isFramedLinkTubes_farTubes n).tube j).isLocalDiffeomorph _)]
  exact congrArg (fun g => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g _)
    (funext fun x => capMap_farTubes t j (Link.tubeCover x))

/-- **Sums of squares in a splice.**  Let `N` be the splice of `A₁` and `A` along `n` pairs of
tubes and let `k` further tubes of `A` become tubes of `N`.  The sum of squared values of `N` on
the cores of these coloured below `m` is at most that of `A₁` on its `n` cores times that of `A`
on all `k + n` cores. -/
theorem sum_norm_sq_threadEach_splice_le {k n m : ℕ} [Nonempty (Fin n)] (hm : 1 ≤ m) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {A₁ A N : ClosedOrientedManifold 3} {t₁ : Fin n → Circle × ℂ → A₁.carrier}
    {T : Fin (k + n) → Circle × ℂ → A.carrier} (h₁ : IsFramedLinkTubes A₁.orientation t₁)
    (hT : IsFramedLinkTubes A.orientation T)
    {f₁ : A₁.carrier → N.carrier} {f : A.carrier → N.carrier}
    (hd₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z)
    (hd : ∀ z, (∀ i, z ∉ coreCircle (T (Fin.natAdd k i))) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z)
    (ho₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) →
      PreservesOrientationAt A₁.orientation (-N.orientation) f₁ z)
    (ho : ∀ z, (∀ i, z ∉ coreCircle (T (Fin.natAdd k i))) →
      PreservesOrientationAt A.orientation N.orientation f z)
    (hi₁ : InjOn f₁ {z | ∀ i, z ∉ coreCircle (t₁ i)})
    (hi : InjOn f {z | ∀ i, z ∉ coreCircle (T (Fin.natAdd k i))})
    (hseam : ∀ i (q : Circle × ℂ), q.2 ≠ 0 →
      f₁ (t₁ i q) = f (T (Fin.natAdd k i) (q.1, (‖q.2‖ ^ 2)⁻¹ • q.2)))
    (hmeet : ∀ x y, (∀ i, x ∉ coreCircle (t₁ i)) →
      (∀ i, y ∉ coreCircle (T (Fin.natAdd k i))) → f₁ x = f y → ∃ i, x ∈ range (t₁ i))
    (hcover : ∀ z, (∃ x, (∀ i, x ∉ coreCircle (t₁ i)) ∧ f₁ x = z) ∨
      ∃ x, (∀ i, x ∉ coreCircle (T (Fin.natAdd k i))) ∧ f x = z)
    {Φ₁ : SkeinModule A₁.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ₁ : IsClosedFunctional θ (2 * m + 1) Φ₁)
    {Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ (2 * m + 1) Φ)
    {ΦN : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ} (hΦN : IsClosedFunctional θ (2 * m + 1) ΦN)
    (C₁ : FramedLink (𝓡 3) A₁.carrier) (e₁ : Fin n ≃ Fin C₁.numComponents)
    (hC₁ : ∀ j u, C₁.band (e₁ j) u =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t₁ j ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (C : FramedLink (𝓡 3) A.carrier) (e : Fin (k + n) ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (e j) u =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (CN : FramedLink (𝓡 3) N.carrier) (eN : Fin k ≃ Fin CN.numComponents)
    (hCN : ∀ j u, CN.band (eN j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      ((f ∘ T (Fin.castAdd n j)) ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    ∑ c : Fin k → Fin m, ‖ΦN (SkeinModule.threadEach N.orientation a CN
        fun i => Chebyshev.S ℂ ((c (eN.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
      (∑ c : Fin n → Fin m, ‖Φ₁ (SkeinModule.threadEach A₁.orientation a C₁
        fun i => Chebyshev.S ℂ ((c (e₁.symm i) : ℕ) : ℤ))‖ ^ 2) *
      ∑ c : Fin (k + n) → Fin m, ‖Φ (SkeinModule.threadEach A.orientation a C
        fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 := by
  classical
  let t : Fin n → Circle × ℂ → A.carrier := fun i => T (Fin.natAdd k i)
  have ht : IsFramedLinkTubes A.orientation t :=
    ⟨fun i => hT.tube _, fun i j hij => hT.disjoint ((Fin.natAdd_injective _ _).ne hij),
      inferInstance⟩
  have hs : IsFramedLinkTubes A.orientation fun i : Fin k => T (Fin.castAdd n i) :=
    ⟨fun i => hT.tube _, fun i j hij => hT.disjoint ((Fin.castAdd_injective _ _).ne hij),
      inferInstance⟩
  let U : Opens A.carrier := ⟨⋃ i : Fin k, range (T (Fin.castAdd n i)),
    isOpen_iUnion fun i => (hT.tube _).isOpenEmbedding.isOpen_range⟩
  have hU : ∀ z ∈ U, ∀ i, z ∉ t i '' {q | ‖q.2‖ ≤ 1} := by
    intro z hz i hzi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact disjoint_left.1 (hT.disjoint fun hh => by
      have h1 := congrArg Fin.val hh
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      have h2 := j.isLt
      omega) hj (image_subset_range _ _ hzi)
  have hoff : ∀ z : U, ∀ i, (z : A.carrier) ∉ coreCircle (t i) := fun z i ⟨x, hx⟩ =>
    hU z z.2 i ⟨(x, 0), by simp, hx⟩
  have hfd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val : U → N.carrier) := fun z =>
    (U.isLocalDiffeomorph_val z).comp _ _ (hd _ (hoff z))
  have hfi : Injective (f ∘ Subtype.val : U → N.carrier) :=
    fun z z' hzz => Subtype.ext (hi (hoff z) (hoff z') hzz)
  have hfo : IsOrientationPreserving (A.orientation.restrict U) N.orientation
      (f ∘ Subtype.val : U → N.carrier) := fun z =>
    PreservesOrientationAt.comp (f := Subtype.val) (ho _ (hoff z))
      (A.orientation.isOrientationPreserving_restrict U z)
      ((hd _ (hoff z)).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  obtain ⟨Ct, et, hCt, hCti⟩ := hs.exists_straightCores
  obtain ⟨CU, rfl⟩ := FramedLink.exists_map_eq (I := 𝓡 3) (J := 𝓡 3)
    (f := (Subtype.val : U → A.carrier)) contMDiff_subtype_val Subtype.val_injective
    (fun x => ((U.isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv
      (by simp)).bijective) Ct (by
        rw [hCti]
        rintro z hz
        obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hz
        exact ⟨⟨_, mem_iUnion.2 ⟨j, (x, 0), rfl⟩⟩, rfl⟩)
  let eU : Fin k ≃ Fin CU.numComponents := et
  have hCU : ∀ j u, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → A.carrier) (CU.band (eU j) u) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.castAdd n j) ∘ Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := hCt
  obtain ⟨C₂, e₂, hC₂⟩ := exists_farCores n
  let P : (Fin k → Fin m) → Fin CU.numComponents → ℂ[X] :=
    fun c i => Chebyshev.S ℂ ((c (eU.symm i) : ℕ) : ℤ)
  let Q : (Fin n → Fin m) → Fin C₂.numComponents → ℂ[X] :=
    fun c i => Chebyshev.S ℂ ((c (e₂.symm i) : ℕ) : ℤ)
  -- the cores of the further tubes in the splice
  have hN : ∀ c, ΦN (SkeinModule.map ℂ a hfd.contMDiff hfi hfo
      (SkeinModule.threadEach _ a CU (P c))) = ΦN (SkeinModule.threadEach N.orientation a CN
        fun i => Chebyshev.S ℂ ((c (eN.symm i) : ℕ) : ℤ)) := fun c => by
    let σ : Fin (CU.map hfd.contMDiff hfi hfo.injective_mfderiv).numComponents ≃
        Fin CN.numComponents := eU.symm.trans eN
    rw [← SkeinModule.threadEach_map CU (P c)]
    refine congrArg ΦN ((SkeinModule.threadEach_of_band_eq σ (fun _ => false)
      (fun i u => ?_) (P c)).symm.trans (congrArg _ (funext fun i => ?_)))
    · obtain ⟨j, rfl⟩ := eU.surjective i
      show CN.band (eN (eU.symm (eU j))) u =
        tangentMap (𝓡 3) (𝓡 3) (f ∘ Subtype.val) (CU.band (eU j) u)
      have hproj : (CU.band (eU j) u).proj.1 = T (Fin.castAdd n j) (Link.tubeCover (u, 0)) :=
        congrArg Bundle.TotalSpace.proj (hCU j u)
      have hz : ∀ i, T (Fin.castAdd n j) (Link.tubeCover (u, 0)) ∉ coreCircle (t i) :=
        hproj ▸ hoff _
      rw [eU.symm_apply_apply, hCN, tangentMap_comp_at (CU.band (eU j) u)
        (hproj ▸ (hd _ hz).mdifferentiableAt (by simp))
        ((U.isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp)), hCU j u]
      exact tangentMap_comp_at (g := f) (f := T (Fin.castAdd n j) ∘ Link.tubeCover) _
        ((hd _ hz).mdifferentiableAt (by simp))
        (mdifferentiableAt_comp_cover (hT.tube _).isLocalDiffeomorph _)
    · show Chebyshev.S ℂ ((c (eU.symm (eU (eN.symm i))) : ℕ) : ℤ) = _
      rw [eU.symm_apply_apply]
  -- the cores of the first side
  have h₁' : ∀ c, Φ₁ (SkeinModule.map ℂ a (isLocalDiffeomorph_capMap_val h₁).contMDiff
      (capMap_val_injective h₁) (isOrientationPreserving_capMap_val h₁)
      (SkeinModule.threadEach _ a C₂ (Q c))) = Φ₁ (SkeinModule.threadEach A₁.orientation a C₁
        fun i => Chebyshev.S ℂ ((c (e₁.symm i) : ℕ) : ℤ)) := fun c => by
    let σ : Fin (C₂.map (isLocalDiffeomorph_capMap_val h₁).contMDiff (capMap_val_injective h₁)
        (isOrientationPreserving_capMap_val h₁).injective_mfderiv).numComponents ≃
        Fin C₁.numComponents := e₂.symm.trans e₁
    rw [← SkeinModule.threadEach_map C₂ (Q c)]
    refine congrArg Φ₁ ((SkeinModule.threadEach_of_band_eq σ (fun _ => false)
      (fun i u => ?_) (Q c)).symm.trans (congrArg _ (funext fun i => ?_)))
    · obtain ⟨j, rfl⟩ := e₂.surjective i
      show C₁.band (e₁ (e₂.symm (e₂ j))) u =
        tangentMap (𝓡 3) (𝓡 3) (capMap t₁ ∘ Subtype.val) (C₂.band (e₂ j) u)
      rw [e₂.symm_apply_apply, hC₁, tangentMap_capMap_farCores h₁ hC₂]
    · show Chebyshev.S ℂ ((c (e₂.symm (e₂ (e₁.symm i))) : ℕ) : ℤ) = _
      rw [e₂.symm_apply_apply]
  -- all the cores of the second side
  have hdis := disjoint_range_capMap_val_of_notMem (U := U) hU
  have hA : ∀ (c : Fin k → Fin m) (d : Fin n → Fin m),
      Φ (SkeinModule.union₂ ℂ a (isLocalDiffeomorph_capMap_val ht).contMDiff
        (capMap_val_injective ht) (isOrientationPreserving_capMap_val ht) contMDiff_subtype_val
        Subtype.val_injective (A.orientation.isOrientationPreserving_restrict U) hdis
        (SkeinModule.threadEach _ a C₂ (Q d)) (SkeinModule.threadEach _ a CU (P c))) =
      Φ (SkeinModule.threadEach A.orientation a C
        fun i => Chebyshev.S ℂ (((Fin.append c d (e.symm i) : Fin m) : ℕ) : ℤ)) := fun c d => by
    have hd' : Disjoint (C₂.map (isLocalDiffeomorph_capMap_val ht).contMDiff
        (capMap_val_injective ht) (isOrientationPreserving_capMap_val ht).injective_mfderiv).image
        (CU.map (N := A.carrier) contMDiff_subtype_val Subtype.val_injective
          (A.orientation.isOrientationPreserving_restrict U).injective_mfderiv).image := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact hdis.mono (image_subset_range _ _) (image_subset_range _ _)
    rw [← SkeinModule.threadEach_union_map (o := (capUnion n).orientation.restrict (farOpen n))
      (o₂ := A.orientation.restrict U) C₂ CU (Q d) (P c) (hd := hd')]
    set L := (C₂.map (isLocalDiffeomorph_capMap_val ht).contMDiff
        (capMap_val_injective ht) (isOrientationPreserving_capMap_val ht).injective_mfderiv).union
      (CU.map (N := A.carrier) contMDiff_subtype_val Subtype.val_injective
        (A.orientation.isOrientationPreserving_restrict U).injective_mfderiv) hd'
    let σ : Fin L.numComponents ≃ Fin C.numComponents :=
      finSumFinEquiv.symm.trans (((Equiv.sumCongr e₂.symm eU.symm).trans
        ((Equiv.sumComm _ _).trans finSumFinEquiv)).trans e)
    have hσl : ∀ j, σ (Fin.castAdd CU.numComponents (e₂ j)) = e (Fin.natAdd k j) := fun j => by
      show e (finSumFinEquiv ((Equiv.sumComm _ _) (Sum.map e₂.symm eU.symm
        (finSumFinEquiv.symm (Fin.castAdd CU.numComponents (e₂ j)))))) = _
      simp
    have hσr : ∀ j, σ (Fin.natAdd C₂.numComponents (eU j)) = e (Fin.castAdd n j) := fun j => by
      show e (finSumFinEquiv ((Equiv.sumComm _ _) (Sum.map e₂.symm eU.symm
        (finSumFinEquiv.symm (Fin.natAdd C₂.numComponents (eU j)))))) = _
      simp
    refine congrArg Φ ((SkeinModule.threadEach_of_band_eq σ (fun _ => false) (fun i u => ?_)
      (Fin.append (Q d) (P c))).symm.trans (congrArg _ (funext fun i => ?_)))
    · revert i
      refine fun i => Fin.addCases (m := C₂.numComponents) (n := CU.numComponents)
        (fun i => ?_) (fun i => ?_) i
      · obtain ⟨j, rfl⟩ := e₂.surjective i
        show C.band (σ (Fin.castAdd _ (e₂ j))) u =
          Fin.append (α := ℝ → TangentBundle (𝓡 3) A.carrier)
            (fun i u => tangentMap (𝓡 3) (𝓡 3) (capMap t ∘ Subtype.val) (C₂.band i u))
            (fun i u => tangentMap (𝓡 3) (𝓡 3) Subtype.val (CU.band i u))
            (Fin.castAdd CU.numComponents (e₂ j)) u
        rw [Fin.append_left]
        exact (congrArg (fun x => C.band x u) (hσl j)).trans
          ((hC _ u).trans (tangentMap_capMap_farCores ht hC₂ j u).symm)
      · obtain ⟨j, rfl⟩ := eU.surjective i
        show C.band (σ (Fin.natAdd _ (eU j))) u =
          Fin.append (α := ℝ → TangentBundle (𝓡 3) A.carrier)
            (fun i u => tangentMap (𝓡 3) (𝓡 3) (capMap t ∘ Subtype.val) (C₂.band i u))
            (fun i u => tangentMap (𝓡 3) (𝓡 3) Subtype.val (CU.band i u))
            (Fin.natAdd C₂.numComponents (eU j)) u
        rw [Fin.append_right]
        exact (congrArg (fun x => C.band x u) (hσr j)).trans ((hC _ u).trans (hCU j u).symm)
    · obtain ⟨i, rfl⟩ := σ.surjective i
      show Fin.append (Q d) (P c) (σ.symm (σ i)) = _
      rw [σ.symm_apply_apply]
      revert i
      refine fun i => Fin.addCases (m := C₂.numComponents) (n := CU.numComponents)
        (fun i => ?_) (fun i => ?_) i
      · obtain ⟨j, rfl⟩ := e₂.surjective i
        refine (Fin.append_left ..).trans ?_
        refine Eq.trans ?_ (congrArg (fun x => Chebyshev.S ℂ
          (((Fin.append c d (e.symm x) : Fin m) : ℕ) : ℤ)) (hσl j)).symm
        simp [Q]
      · obtain ⟨j, rfl⟩ := eU.surjective i
        refine (Fin.append_right ..).trans ?_
        refine Eq.trans ?_ (congrArg (fun x => Chebyshev.S ℂ
          (((Fin.append c d (e.symm x) : Fin m) : ℕ) : ℤ)) (hσr j)).symm
        simp [P]
  have key := fun c => norm_sq_splice_le hm ha hθ h₁ ht hU hd₁ hd ho₁ ho hi₁ hi hseam hmeet hcover
    hΦ₁ hΦ hΦN C₂ e₂ hC₂ hfd.contMDiff hfi hfo (SkeinModule.threadEach _ a CU (P c))
  simp only [hN, h₁', Q, hA] at key
  refine (Finset.sum_le_sum fun c _ => key c).trans_eq ?_
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
  exact congrArg _ (Fintype.sum_equiv (Fin.appendEquiv k n) _ _ fun p => rfl)

end Canon.TubeExterior

end
