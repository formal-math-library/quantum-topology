import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.CobordismProgram.CobordismCategory.CollaredLifts
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Graphs
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Parameters
import Canon.Lemmas.Bordism.Higher.EmbeddedImage

/-!
# The cobordism category of `GMTW.nerve`

The objects of the cobordism category `C_θ` are those of `GMTW.nerve θ`, and the cobordisms whose
`θ`-structure is constant in time near the walls are its morphisms. There a manifold is the image of
an embedding, with the time scaled to `[0, 1]`, here it is a subset with local equations.

## Main results

* `ComparisonTheorems.CobordismCategory.isObject_iff`: the objects.
* `ComparisonTheorems.CobordismCategory.isMorphism_iff`: the morphisms.
-/

open CategoryTheory HigherBord Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- If the product of a line with `M` is a submanifold near a point, of codimension `c`, then so is
`M`. -/
theorem exists_isLocalEquation_of_cylinder {N c : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {p : EuclideanSpace ℝ (Fin (N + 1))} {F : EuclideanSpace ℝ (Fin (N + 1)) → Fin c → ℝ}
    (hp : forgetTime N p ∈ M) (hF : IsLocalEquation (forgetTime N ⁻¹' M) p F) :
    ∃ F' : EuclideanSpace ℝ (Fin N) → Fin c → ℝ, IsLocalEquation M (forgetTime N p) F' := by
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons 0 v.ofLp)
        map_add' := fun v w ↦ by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun c v ↦ by ext i; cases i using Fin.cases <;> simp }
  have hA : ∀ v, forgetTime N (A v) = v := fun v ↦ by ext i; simp [A, forgetTime_apply]
  have hA' : ∀ e : EuclideanSpace ℝ (Fin (N + 1)),
      A (forgetTime N e) + e 0 • EuclideanSpace.single 0 1 = e := fun e ↦ by
    ext i
    cases i using Fin.cases <;> simp [A, forgetTime_apply]
  have h₀ : forgetTime N (EuclideanSpace.single 0 1) = 0 := by ext i; simp [forgetTime_apply]
  have hker : fderiv ℝ F p (EuclideanSpace.single 0 1) = 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add p
    exact tangentSpace_le_ker hF (mem_tangentSpace_of_hasDerivAt hγ (by simp) (.of_forall fun t ↦ by
      simpa [h₀] using hp))
  have hadd : ∀ v, A v + p 0 • EuclideanSpace.single 0 1 ∈ forgetTime N ⁻¹' M ↔ v ∈ M := fun v ↦ by
    simp [h₀, hA]
  obtain ⟨hFs, hsurj, U, hU, hpU, hMU⟩ := hF
  refine ⟨fun v ↦ F (A v + p 0 • EuclideanSpace.single 0 1),
    hFs.comp (A.contDiff.add contDiff_const), fun y ↦ ?_,
    (fun v ↦ A v + p 0 • EuclideanSpace.single 0 1) ⁻¹' U, hU.preimage (by fun_prop), ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hsurj y
    have h : HasFDerivAt (fun v ↦ F (A v + p 0 • EuclideanSpace.single 0 1)) ((fderiv ℝ F p).comp A)
        (forgetTime N p) := by
      refine HasFDerivAt.comp _ ?_ (A.hasFDerivAt.add_const _)
      rw [hA']
      exact (hFs.differentiable (by simp) p).hasFDerivAt
    refine ⟨forgetTime N e, ?_⟩
    nth_rw 2 [← hA' e]
    rw [h.fderiv, map_add, map_smul, hker, smul_zero, add_zero]
    rfl
  · rw [mem_preimage, hA']
    exact hpU
  · ext v
    rw [mem_inter_iff, ← hadd]
    exact Set.ext_iff.1 hMU _


/-- The image of the differential of an immersion that goes into a submanifold of the same dimension
near a point is the tangent space of the submanifold. -/
theorem range_mfderiv_eq_tangentSpace {E E₀ H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E₀ H} [TopologicalSpace M] [ChartedSpace H M] {e : M → E}
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e) {m : M} (hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) e m))
    {C : Set E} {k : ℕ} {F : E → Fin k → ℝ} (hF : IsLocalEquation C (e m) F)
    (hC : ∀ᶠ m' in 𝓝 m, e m' ∈ C) (hk : k + Module.finrank ℝ E₀ = Module.finrank ℝ E) :
    (mfderiv I 𝓘(ℝ, E) e m).toLinearMap.range = tangentSpace C (e m) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D : E₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e m
  have h₁ := hF.finrank_ker_add
  have h₂ : Module.finrank ℝ D.toLinearMap.range = _ := LinearMap.finrank_range_of_inj hinj
  rw [tangentSpace_eq_ker hF hC.self_of_nhds]
  refine Submodule.eq_of_le_of_finrank_eq (S₁ := D.toLinearMap.range) ?_ (by omega)
  rintro _ ⟨v, rfl⟩
  obtain ⟨hFs, -, O, hO, hmO, hFO⟩ := hF
  have h₀ : F ∘ e =ᶠ[𝓝 m] fun _ ↦ 0 := by
    filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hmO), hC] with m' h h'
    exact (hFO.le ⟨h', h⟩).1
  have h₃ := h₀.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Fin k → ℝ))
  rw [mfderiv_const, mfderiv_comp m (hFs.contMDiff.mdifferentiable (by simp) _)
    (he.mdifferentiable (by simp) m), mfderiv_eq_fderiv] at h₃
  exact DFunLike.congr_fun h₃ v

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The embedding of `ℝ^N × ℝ` in `ℝ^∞` for `GMTW.nerve` puts the time first, as `atTime` does. -/
theorem ambient_eq (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    GMTW.ambient N (v, t) = atTime t (TopCat.finiteCoordinates N v) :=
  add_comm _ _

/-- The linear map `(v, r) ↦ (h r, v)` from `ℝ^N × ℝ` to `ℝ × ℝ^N`. -/
def stretch (N : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin N) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons (h * v.2) v.1.ofLp)
      map_add' := fun v w ↦ by ext i; cases i using Fin.cases <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; cases i using Fin.cases <;> simp [mul_left_comm] }

/-- The time of `stretch N h (v, r)` is `h r`. -/
theorem stretch_zero (N : ℕ) (h : ℝ) (v : EuclideanSpace ℝ (Fin N) × ℝ) :
    stretch N h v 0 = h * v.2 :=
  rfl

/-- If the time of `stretch N h (v, r)` is forgotten, `v` is left. -/
theorem forgetTime_stretch (N : ℕ) (h : ℝ) (v : EuclideanSpace ℝ (Fin N) × ℝ) :
    forgetTime N (stretch N h v) = v.1 := by
  ext i
  simp [stretch, forgetTime_apply]

/-- In `ℝ^∞`, `stretch N h` rescales the time of `ℝ^N × ℝ` by `h` and changes nothing else. -/
theorem finiteCoordinates_stretch (N : ℕ) (h : ℝ) :
    TopCat.finiteCoordinates (N + 1) ∘ₗ (stretch N h).toLinearMap =
      GMTW.ambient N ∘ₗ LinearMap.id.prodMap (h • LinearMap.id) := by
  refine LinearMap.ext fun v ↦ ?_
  exact (atTime_forgetTime (stretch_zero N h v)).symm.trans
    ((congrArg (fun w ↦ atTime _ (TopCat.finiteCoordinates N w)) (forgetTime_stretch N h v)).trans
      (ambient_eq N v.1 _).symm)

/-- Two points of `ℝ^{N+1}` agree if their times and their other coordinates do. -/
theorem ext_forgetTime {N : ℕ} {p q : EuclideanSpace ℝ (Fin (N + 1))} (h₀ : p 0 = q 0)
    (h : forgetTime N p = forgetTime N q) : p = q := by
  ext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i => exact congrArg (· i) h

/-- **The objects are those of `GMTW.nerve`.** -/
theorem isObject_iff {a : ℝ} {G : Set ((ℕ →₀ ℝ) × B)} :
    GMTW.IsObject θ (a, G) ↔ ∃ x : Obj θ, x.time = a ∧ x.graph = G := by
  have hamb : ∀ N, (GMTW.ambient N).comp (LinearMap.inl ℝ _ ℝ) =
      Finsupp.lmapDomain ℝ ℝ Nat.succ ∘ₗ TopCat.finiteCoordinates N := fun N ↦
    LinearMap.coprod_inl _ _
  constructor
  · rintro ⟨N, M, _, _, _, _, ⟨⟨t, f, l⟩, hl⟩, hG⟩
    obtain ⟨rfl, rfl⟩ : t = a ∧ _ = G := Prod.ext_iff.1 hG
    have hf := f.1.contMDiff.continuous.isClosedEmbedding f.2.isEmbedding.injective
    have hinj := f.2.isImmersion.injective_mfderiv (by simp)
    let e := hf.isEmbedding.toHomeomorph
    have hs := isSubmanifold_range_of_isClosedEmbedding f.1.contMDiff hf hinj
    rw [finrank_euclideanSpace_fin] at hs
    refine ⟨⟨t, _, N, range f.1, l.comp e.symm, isCompact_range f.1.contMDiff.continuous, hs,
      fun h ↦ ?_, fun p ↦ ?_, rfl⟩, rfl, ?_⟩
    · subst h
      refine range_eq_empty_iff.2 ⟨fun m ↦ ?_⟩
      have h₀ : (θ (l m)).1 = ⊥ := Submodule.rank_eq_zero.1 ((θ (l m)).2.trans Nat.cast_zero)
      have h₁ : Finsupp.single 0 1 ∈ (θ (l m)).1 := by
        refine (hl m).ge (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      rw [h₀, Submodule.mem_bot, Finsupp.single_eq_zero] at h₁
      exact one_ne_zero h₁
    · obtain ⟨m, rfl⟩ := e.surjective p
      have h := hl m
      rw [hamb] at h
      refine (congrArg (fun m ↦ (θ (l m)).1) (e.symm_apply_apply m)).trans (h.trans ?_)
      refine congrArg (fun V ↦ _ ⊔ Submodule.map _ V) ?_
      obtain ⟨c, F, hc, hF⟩ := hs (f.1 m) (mem_range_self m)
      exact range_mfderiv_eq_tangentSpace f.1.contMDiff (hinj m) hF (.of_forall mem_range_self)
        (by rwa [finrank_euclideanSpace_fin])
    · change (range fun p ↦ (atTime t (TopCat.finiteCoordinates N p.1), l (e.symm p))) = _
      rw [← e.surjective.range_comp]
      refine congrArg range (funext fun m ↦ Prod.ext ?_ ?_)
      · exact (ambient_eq N (f.1 m) t).symm
      · exact congrArg l (e.symm_apply_apply m)
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨N, M, l, hM, hs, -, hl, hG⟩ := x.exists_lift
    have := isCompact_iff_compactSpace.1 hM
    obtain ⟨cs, hman, hsm, hinj, htan, -⟩ := exists_chartedSpace_of_isSubmanifold
      (ι := (Subtype.val : M → EuclideanSpace ℝ (Fin N))) .subtypeVal (by rwa [Subtype.range_val])
    refine ⟨N, M, _, cs, hman, this, ⟨⟨x.time, ⟨⟨_, hsm⟩, isSmoothEmbedding_of_injective_mfderiv
      (by simp) hsm Subtype.val_injective hinj⟩, l⟩, fun p ↦ ?_⟩, ?_⟩
    · refine (hl p).trans ?_
      rw [hamb]
      refine congrArg (fun V ↦ _ ⊔ Submodule.map _ V) (Submodule.ext fun v ↦ ?_)
      have h := htan p v
      rw [Subtype.range_val] at h
      exact h
    · refine Prod.ext rfl (Eq.trans ?_ hG.symm)
      exact congrArg range (funext fun m ↦ Prod.ext (ambient_eq N m x.time) rfl)

/-- The tangent plane of a structured manifold at a point is the image of the differential of each
embedding into it. -/
theorem map_range_mfderiv_eq {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) {m : M}
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m))
    {C : Set (EuclideanSpace ℝ (Fin N))} (hC : ∀ᶠ m' in 𝓝 m, e m' ∈ C) {V : Submodule ℝ (ℕ →₀ ℝ)}
    (h : IsSubmersiveOnAt d C (TopCat.finiteCoordinates N) V (e m)) :
    V = Submodule.map (TopCat.finiteCoordinates N)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m).toLinearMap.range := by
  obtain ⟨⟨c, F, hc, hF⟩, h⟩ := (isSubmersiveOnAt_iff_map_tangentSpace h.mem).1 h
  rw [← h]
  exact congrArg (Submodule.map _) (range_mfderiv_eq_tangentSpace he hinj hF hC
    (by rwa [finrank_euclideanSpace_fin])).symm

variable [NeZero d]

/-- Near a time at which a structured manifold is a product in time, it gives an object. -/
theorem exists_obj_of_cylinder {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))} (hM : IsCompact M)
    (l : C(M, B)) {W : Set (EuclideanSpace ℝ (Fin (N + 1)))} {J : Set ℝ} (hJ : IsOpen J)
    (hW : ∀ p, p 0 ∈ J → (p ∈ W ↔ forgetTime N p ∈ M))
    (hs : ∀ v : M, ∃ p, p 0 ∈ J ∧ forgetTime N p = v ∧
      IsSubmersiveOnAt d W (TopCat.finiteCoordinates (N + 1)) (θ (l v)).1 p) (a : ℝ) :
    ∃ x : Obj θ, x.time = a ∧
      x.graph = range fun v : M ↦ (atTime a (TopCat.finiteCoordinates N v), l v) := by
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 ∈ J} := hJ.preimage (by fun_prop)
  have hs' : ∀ v : M, ∃ p, forgetTime N p = v ∧ IsSubmersiveOnAt d (forgetTime N ⁻¹' M)
      (TopCat.finiteCoordinates (N + 1)) (θ (l v)).1 p := fun v ↦ by
    obtain ⟨p, hp, hv, h⟩ := hs v
    exact ⟨p, hv, h.congr_inter hO hp (ext fun q ↦ and_congr_left fun hq ↦ hW q hq)⟩
  have hsub : IsSubmanifold (d - 1) M := fun v hv ↦ by
    obtain ⟨p, hp, h⟩ := hs' ⟨v, hv⟩
    obtain rfl : forgetTime N p = v := hp
    obtain ⟨⟨c, F, hc, hF⟩, -⟩ := (isSubmersiveOnAt_iff_map_tangentSpace h.mem).1 h
    obtain ⟨F', hF'⟩ := exists_isLocalEquation_of_cylinder hv hF
    have := NeZero.ne d
    rw [finrank_euclideanSpace_fin] at hc
    exact ⟨c, F', by rw [finrank_euclideanSpace_fin]; omega, hF'⟩
  refine ⟨⟨a, _, N, M, l, hM, hsub, fun h ↦ absurd h (NeZero.ne d), fun v ↦ ?_, rfl⟩, rfl, rfl⟩
  obtain ⟨p, hp, h⟩ := hs' v
  have h' := isSubmersiveOnAt_cylinder hsub (NeZero.ne d) (p := p) (hp ▸ v.2)
  rw [← ((isSubmersiveOnAt_iff_map_tangentSpace h.mem).1 h).2,
    ((isSubmersiveOnAt_iff_map_tangentSpace h'.mem).1 h').2, hp]

/-- **A structured manifold between two walls is a cobordism** if it and its structure are constant
in time near the walls. -/
theorem exists_cobordism {N : ℕ} {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {W : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hW : IsCompact W) (ht : ∀ p ∈ W, p 0 ∈ Icc a b)
    (l : C(W, B)) (hs : ∀ p : W, p.1 0 ∈ Ioo a b →
      IsSubmersiveOnAt d W (TopCat.finiteCoordinates (N + 1)) (θ (l p)).1 p.1)
    (hc : ∀ I ∈ ({Ico a (a + ε), Ioc (b - ε) b} : Set (Set ℝ)), ∀ p : W, p.1 0 ∈ I → ∀ q, q 0 ∈ I →
      forgetTime N q = forgetTime N p → ∃ h : q ∈ W, l ⟨q, h⟩ = l p) :
    ∃ (x y : Obj θ) (f : Cobordism x y), f.IsCollared ∧ x.time = a ∧ y.time = b ∧
      f.graph = range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p) := by
  let G := range fun p : W ↦ (TopCat.finiteCoordinates (N + 1) p, l p)
  let P (t : ℝ) (v : EuclideanSpace ℝ (Fin N)) := atZero N v + EuclideanSpace.single 0 t
  have hP₀ : ∀ t v, P t v 0 = t := fun t v ↦ by simp [P, atZero]
  have hP : ∀ t v, forgetTime N (P t v) = v := fun t v ↦ by
    ext i
    simp [P, atZero, forgetTime_apply]
  have hPG : ∀ t v, atTime t (TopCat.finiteCoordinates N v) =
      TopCat.finiteCoordinates (N + 1) (P t v) := fun t v ↦ by
    rw [← atTime_forgetTime (hP₀ t v), hP]
  have wall : ∀ I ∈ ({Ico a (a + ε), Ioc (b - ε) b} : Set (Set ℝ)), ∀ c ∈ I,
      (interior I ∩ Ioo a b).Nonempty → ∃ x : Obj θ, x.time = c ∧
        ∀ t ∈ I, ∀ v z, (atTime t v, z) ∈ G ↔ (atTime c v, z) ∈ x.graph := by
    rintro I hI c hcI ⟨s, hs₁, hs₂⟩
    let M : Set (EuclideanSpace ℝ (Fin N)) := P c ⁻¹' W
    have hM : IsCompact M := by
      refine (hW.image (forgetTime N).continuous).of_isClosed_subset
        (hW.isClosed.preimage (by fun_prop)) fun v hv ↦ ⟨_, hv, hP c v⟩
    let l' : C(M, B) := l.comp ⟨fun v ↦ ⟨P c v, v.2⟩, by fun_prop⟩
    have hmove : ∀ t ∈ I, ∀ v : M, ∃ h : P t v ∈ W, l ⟨_, h⟩ = l' v := fun t ht v ↦
      hc I hI ⟨_, v.2⟩ ((hP₀ c v).symm ▸ hcI) _ ((hP₀ t v).symm ▸ ht) ((hP t v).trans (hP c v).symm)
    have hJ : ∀ p : EuclideanSpace ℝ (Fin (N + 1)), p 0 ∈ interior I ∩ Ioo a b →
        (p ∈ W ↔ forgetTime N p ∈ M) := fun p hp ↦
      ⟨fun h ↦ (hc I hI ⟨p, h⟩ (interior_subset hp.1) _ ((hP₀ _ _).symm ▸ hcI) (hP _ _)).1,
        fun h ↦ (hc I hI ⟨_, h⟩ ((hP₀ _ _).symm ▸ hcI) _ (interior_subset hp.1) (hP _ _).symm).1⟩
    obtain ⟨x, hx, hG⟩ := exists_obj_of_cylinder hM l' (isOpen_interior.inter isOpen_Ioo) hJ
      (fun v ↦ by
        obtain ⟨h, hl⟩ := hmove s (interior_subset hs₁) v
        exact ⟨P s v, (hP₀ s v).symm ▸ ⟨hs₁, hs₂⟩, hP s v,
          hl ▸ hs ⟨_, h⟩ ((hP₀ s v).symm ▸ hs₂)⟩) c
    refine ⟨x, hx, fun t ht v z ↦ ?_⟩
    rw [hG]
    constructor
    · rintro ⟨p, hp⟩
      have hp₁ : TopCat.finiteCoordinates (N + 1) p = atTime t v := congrArg Prod.fst hp
      have hp₀ : p.1 0 = t := by rw [← finiteCoordinates_succ_zero, hp₁, atTime_zero]
      obtain ⟨h, hl⟩ := hc I hI p (hp₀.symm ▸ ht) (P c (forgetTime N p)) ((hP₀ _ _).symm ▸ hcI)
        (hP _ _)
      refine ⟨⟨_, h⟩, Prod.ext (congrArg (atTime c) (atTime_injective t ?_))
        (hl.trans (congrArg Prod.snd hp :))⟩
      exact (atTime_forgetTime hp₀).trans hp₁
    · rintro ⟨w, hw⟩
      obtain ⟨h, hl⟩ := hmove t ht w
      refine ⟨⟨_, h⟩, Prod.ext ?_ (hl.trans (congrArg Prod.snd hw :))⟩
      exact (hPG t w).symm.trans (congrArg (atTime t) (atTime_injective c (congrArg Prod.fst hw)))
  obtain ⟨x, rfl, hx⟩ := wall _ (.inl rfl) a ⟨le_rfl, by linarith⟩ <| by
    rw [interior_Ico, Ioo_inter_Ioo, max_self]
    exact nonempty_Ioo.2 (lt_min (by linarith) hab)
  obtain ⟨y, rfl, hy⟩ := wall _ (.inr rfl) b ⟨by linarith, le_rfl⟩ <| by
    rw [interior_Ioc, Ioo_inter_Ioo, min_self]
    exact nonempty_Ioo.2 (max_lt (by linarith) hab)
  have hx₀ : x.time ∈ Ico x.time (x.time + ε) := ⟨le_rfl, by linarith⟩
  have hy₀ : y.time ∈ Ioc (y.time - ε) y.time := ⟨by linarith, le_rfl⟩
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 ∈ Ioo x.time y.time} :=
    isOpen_Ioo.preimage (by fun_prop)
  have key := (isSubmanifold_and_tangentSpace_iff hO).2 hs
  have hfst : ∀ p, p ∈ Prod.fst '' G ↔ ∃ z, (p, z) ∈ G := fun p ↦
    ⟨fun ⟨q, hq, h⟩ ↦ ⟨q.2, h ▸ hq⟩, fun ⟨z, hz⟩ ↦ ⟨_, hz, rfl⟩⟩
  have hwall : ∀ z : Obj θ, (∀ v c, (atTime z.time v, c) ∈ G ↔ (atTime z.time v, c) ∈ z.graph) →
      G ∩ {q | q.1 0 = z.time} = z.graph := fun z hz ↦ by
    ext ⟨q, c⟩
    obtain ⟨v, hv⟩ := exists_atTime q
    constructor
    · rintro ⟨hq, hq₀ : q 0 = z.time⟩
      rw [← hv, hq₀] at hq ⊢
      exact (hz v c).1 hq
    · intro hq
      have hq₀ : q 0 = z.time := z.time_eq hq
      rw [← hv, hq₀] at hq ⊢
      exact ⟨(hz v c).2 hq, atTime_zero _ _⟩
  refine ⟨x, y, ⟨G, hab, ⟨N, W, l, hW, ht, key.1, key.2, rfl⟩, hwall x (hx _ hx₀),
    hwall y (hy _ hy₀), ε, hε, fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩,
    ⟨ε, hε, fun v z ↦ ⟨fun t ht ↦ hx t ht v z, fun t ht ↦ hy t ht v z⟩⟩, rfl, rfl, rfl⟩ <;>
    rw [hfst, hfst]
  · exact exists_congr fun z ↦ (hx t ht v z).trans (hx _ hx₀ v z).symm
  · exact exists_congr fun z ↦ (hy t ht v z).trans (hy _ hy₀ v z).symm

/-- A morphism of `GMTW.nerve` is a cobordism. -/
theorem exists_cobordism_of_isMorphism {a b : ℝ} {G : Set ((ℕ →₀ ℝ) × B)}
    (h : GMTW.IsMorphism θ ((a, b), G)) : ∃ (x y : Obj θ) (f : Cobordism x y),
      f.IsCollared ∧ x.time = a ∧ y.time = b ∧ f.graph = G := by
  obtain ⟨N, ⟨ε, hε⟩, M, _, _, _, _, ⟨⟨⟨s, t⟩, f, l⟩, hst, hmem, hbd, hcol, hpl⟩, hG⟩ := h
  obtain ⟨hG₁, rfl⟩ : (s, t) = (a, b) ∧ _ = G := Prod.ext_iff.1 hG
  obtain ⟨rfl, rfl⟩ : s = a ∧ t = b := Prod.ext_iff.1 hG₁
  have hh : 0 < t - s := sub_pos.2 hst
  -- the embedding in `ℝ × ℝ^N`
  let e : M → EuclideanSpace ℝ (Fin (N + 1)) := fun m ↦
    stretch N (t - s) (f.1 m) + EuclideanSpace.single 0 s
  have he₀ : ∀ m, e m 0 = s + (t - s) * (f.1 m).2 := fun m ↦ by
    simp [e, stretch_zero, add_comm]
  have he₁ : ∀ m, forgetTime N (e m) = (f.1 m).1 := fun m ↦ by
    have h₀ : forgetTime N (EuclideanSpace.single 0 s) = 0 := by ext i; simp [forgetTime_apply]
    rw [map_add, forgetTime_stretch, h₀, add_zero]
  have hsm : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) ∞ e :=
    ((stretch N (t - s)).contDiff.add contDiff_const).contMDiff.comp f.1.contMDiff
  have hinj : Function.Injective e := fun m m' h ↦ f.2.isEmbedding.injective <| Prod.ext
    (by rw [← he₁, ← he₁, h]) (mul_left_cancel₀ hh.ne' (add_left_cancel
      ((he₀ m).symm.trans ((congrArg (· 0) h).trans (he₀ m')))))
  have hclosed : IsClosedEmbedding e := hsm.continuous.isClosedEmbedding hinj
  let g := hclosed.isEmbedding.toHomeomorph
  let l' : C(range e, B) := l.comp g.symm
  have hl' : ∀ m, l' ⟨e m, mem_range_self m⟩ = l m := fun m ↦ congrArg l (g.symm_apply_apply m)
  have hder : ∀ m, mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) e m =
      (stretch N (t - s)).comp (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) f.1 m) :=
    fun m ↦ ((((stretch N (t - s)).hasFDerivAt (x := f.1 m)).add_const
      (EuclideanSpace.single 0 s)).hasMFDerivAt.comp m
        (f.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt).mfderiv
  have hdinj : ∀ m, Function.Injective
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) e m) := fun m ↦ by
    rw [hder]
    have hst : Function.Injective (stretch N (t - s)) := fun v w h ↦ Prod.ext
      (by rw [← forgetTime_stretch N (t - s) v, h, forgetTime_stretch])
      (mul_left_cancel₀ hh.ne' (congrArg (· 0) h))
    exact hst.comp (IsImmersionAt.mfderiv_injective (by simp) (f.2.isImmersion.isImmersionAt m))
  have ht : ∀ p ∈ range e, p 0 ∈ Icc s t := by
    rintro _ ⟨m, rfl⟩
    rw [he₀]
    exact ⟨by nlinarith [(hmem m).1], by nlinarith [(hmem m).2]⟩
  have hs : ∀ p : range e, p.1 0 ∈ Ioo s t → IsSubmersiveOnAt d (range e)
      (TopCat.finiteCoordinates (N + 1)) (θ (l' p)).1 p.1 := by
    rintro ⟨_, m, rfl⟩ (hm : e m 0 ∈ Ioo s t)
    have hint : (𝓡∂ d).IsInteriorPoint m := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      refine fun h ↦ ((hbd m).1 h).elim (fun h ↦ ?_) fun h ↦ ?_ <;> rw [he₀, h] at hm
      · exact hm.1.ne' (by ring)
      · exact hm.2.ne (by ring)
    obtain ⟨c, F, hc, hF⟩ :=
      exists_isLocalEquation_range_of_isInteriorPoint hsm hclosed hdinj hint
    rw [finrank_euclideanSpace_fin] at hc
    refine (isSubmersiveOnAt_iff_map_tangentSpace (mem_range_self m)).2 ⟨⟨c, F, hc, hF⟩, ?_⟩
    refine Eq.trans (congrArg (Submodule.map _) (range_mfderiv_eq_tangentSpace hsm (hdinj m) hF
      (.of_forall mem_range_self) (by rwa [finrank_euclideanSpace_fin])).symm) ?_
    refine Eq.trans ?_ ((hpl m).symm.trans (congrArg (fun b ↦ (θ b).1) (hl' m).symm))
    rw [hder]
    exact (congrArg (Submodule.map _) (LinearMap.range_comp _ _)).trans
      ((Submodule.map_comp _ _ _).symm.trans
        (congrArg (Submodule.map · _) (finiteCoordinates_stretch N (t - s))))
  have hmove : ∀ I ∈ ({Ico s (s + (t - s) * ε), Ioc (t - (t - s) * ε) t} : Set (Set ℝ)), ∀ τ ∈ I,
      ∀ σ ∈ I, ∀ v z, ((v, (τ - s) / (t - s)), z) ∈ range (fun m ↦ (f.1 m, l m)) →
        ((v, (σ - s) / (t - s)), z) ∈ range fun m ↦ (f.1 m, l m) := by
    rintro _ (rfl | rfl) τ hτ σ hσ v z h
    · have hcol : ∀ τ ∈ Ico s (s + (t - s) * ε), _ := fun τ hτ ↦ (hcol v z ((τ - s) / (t - s))
        (div_nonneg (sub_nonneg.2 hτ.1) hh.le) ((div_lt_iff₀' hh).2 (by linarith [hτ.2]))).1
      exact (hcol σ hσ).2 ((hcol τ hτ).1 h)
    · have hcol : ∀ τ ∈ Ioc (t - (t - s) * ε) t, _ := fun τ hτ ↦ (hcol v z ((t - τ) / (t - s))
        (div_nonneg (sub_nonneg.2 hτ.2) hh.le) ((div_lt_iff₀' hh).2 (by linarith [hτ.1]))).2
      have hr : ∀ τ, 1 - (t - τ) / (t - s) = (τ - s) / (t - s) := fun τ ↦ by field_simp; ring
      simp only [hr] at hcol
      exact (hcol σ hσ).2 ((hcol τ hτ).1 h)
  have hc : ∀ I ∈ ({Ico s (s + (t - s) * ε), Ioc (t - (t - s) * ε) t} : Set (Set ℝ)),
      ∀ p : range e, p.1 0 ∈ I → ∀ q, q 0 ∈ I → forgetTime N q = forgetTime N p →
        ∃ h : q ∈ range e, l' ⟨q, h⟩ = l' p := by
    rintro I hI ⟨_, m, rfl⟩ hp q hq hqp
    obtain ⟨m', hm'⟩ := hmove I hI _ hp _ hq (forgetTime N q) (l m) ⟨m, Prod.ext (Prod.ext
      ((he₁ m).symm.trans hqp.symm) (by rw [he₀]; field_simp; ring)) rfl⟩
    have hm'₁ : f.1 m' = _ := congrArg Prod.fst hm'
    obtain rfl : e m' = q :=
      ext_forgetTime (by rw [he₀, hm'₁]; field_simp; ring) (by rw [he₁, hm'₁])
    exact ⟨mem_range_self m', (hl' m').trans ((congrArg Prod.snd hm').trans (hl' m).symm)⟩
  obtain ⟨x, y, F, hF, hx, hy, hG⟩ := exists_cobordism (θ := θ) hst (mul_pos hh hε)
    (isCompact_range hsm.continuous) ht l' hs hc
  refine ⟨x, y, F, hF, hx, hy, hG.trans ?_⟩
  rw [← g.surjective.range_comp]
  refine congrArg range (funext fun m ↦ Prod.ext ?_ (congrArg l (g.symm_apply_apply m)))
  refine (atTime_forgetTime (he₀ m)).symm.trans ?_
  rw [he₁]
  exact (ambient_eq N _ _).symm

variable {x y : Obj θ}

/-- The tangent planes of a cobordism in every embedding. -/
theorem plane_eq_of_isInteriorPoint (f : Cobordism x y) {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ d) M) (l : C(M, B))
    (h : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph) {m : M}
    (hm : j.1 m 0 ∈ Ioo x.time y.time) (hint : (𝓡∂ d).IsInteriorPoint m) :
    IsSubmersiveOnAt d (range j.1) (TopCat.finiteCoordinates (N + 1)) (θ (l m)).1 (j.1 m) := by
  have hj := j.1.contMDiff.continuous.isClosedEmbedding j.2.isEmbedding.injective
  obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_range_of_isInteriorPoint j.1.contMDiff hj
    (fun m ↦ IsImmersionAt.mfderiv_injective (by simp) (j.2.isImmersion.isImmersionAt m)) hint
  rw [finrank_euclideanSpace_fin] at hc
  have h₀ := (isSubmersiveOnAt_iff_map_tangentSpace (p := TopCat.finiteCoordinates (N + 1))
    (mem_range_self m)).2 ⟨⟨c, F, hc, hF⟩, rfl⟩
  obtain ⟨N₀, hN₀⟩ := f.exists_stage
  obtain ⟨W₁, l₁, -, hs₁, hG₁⟩ := hN₀ (N + N₀) (by omega)
  obtain ⟨W', l', -, hG', ht⟩ := exists_lift_of_le (show N + 1 ≤ N + N₀ + 1 by omega)
    (isCompact_range j.1.contMDiff.continuous) (l.comp hj.isEmbedding.toHomeomorph.symm)
  have hG : (range fun p : range j.1 ↦ (TopCat.finiteCoordinates (N + 1) p.1,
      l.comp hj.isEmbedding.toHomeomorph.symm p)) = f.graph := by
    rw [← hj.isEmbedding.toHomeomorph.surjective.range_comp, ← h]
    exact congrArg range (funext fun m ↦
      Prod.ext rfl (congrArg l (hj.isEmbedding.toHomeomorph.symm_apply_apply m)))
  obtain rfl : W' = W₁ := by
    refine (TopCat.finiteCoordinates_injective (N + N₀ + 1)).image_injective ?_
    have h' := congrArg (image Prod.fst) (hG'.trans (hG.trans hG₁))
    rw [← range_comp, ← range_comp] at h'
    rw [image_eq_range, image_eq_range]
    exact h'
  obtain ⟨p', hp'⟩ := (hG'.trans (hG.trans h.symm)).ge ⟨m, rfl⟩
  have h₁ : TopCat.finiteCoordinates (N + N₀ + 1) p'.1 = TopCat.finiteCoordinates (N + 1) (j.1 m) :=
    congrArg Prod.fst hp'
  have h₂ := ht d _ ⟨j.1 m, mem_range_self m⟩ p' h₁ h₀
  have hp₀ : p'.1 0 ∈ Ioo x.time y.time := by
    rwa [← finiteCoordinates_succ_zero, h₁, finiteCoordinates_succ_zero]
  have h₃ := hs₁ p' hp₀
  have h₄ : l₁ p' = l m := f.eq_of_mem (hG₁.ge ⟨p', rfl⟩) (h.le ⟨m, Prod.ext h₁.symm rfl⟩)
  rw [← h₄, ← ((isSubmersiveOnAt_iff_map_tangentSpace h₃.mem).1 h₃).2,
    ((isSubmersiveOnAt_iff_map_tangentSpace h₂.mem).1 h₂).2]
  exact h₀

omit [NeZero d] in
/-- The tangent planes of a product with the line of the times do not depend on the time. -/
theorem isSubmersiveOnAt_translate {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    {V : Submodule ℝ (ℕ →₀ ℝ)} {p q : EuclideanSpace ℝ (Fin (N + 1))}
    (hpq : forgetTime N p = forgetTime N q)
    (h : IsSubmersiveOnAt d (forgetTime N ⁻¹' M) (TopCat.finiteCoordinates (N + 1)) V p) :
    IsSubmersiveOnAt d (forgetTime N ⁻¹' M) (TopCat.finiteCoordinates (N + 1)) V q := by
  have h₁ : ∀ z, forgetTime N (z + (q - p)) = forgetTime N z := fun z ↦ by simp [hpq]
  have hd : ∀ z, fderiv ℝ (fun z ↦ z + (q - p)) z = .id ℝ _ := fun z ↦
    ((hasFDerivAt_id z).add_const _).fderiv
  have h₂ := h.image (M' := forgetTime N ⁻¹' M) (Φ := fun z ↦ z + (q - p)) (by fun_prop)
    (by rw [hd]; exact Function.injective_id) (.of_forall fun z hz ↦ ?_) (fun U hU ↦ ?_)
    (p' := TopCat.finiteCoordinates (N + 1)) fun e ↦ by rw [hd]; rfl
  · rwa [add_sub_cancel] at h₂
  · rwa [mem_preimage, h₁]
  · have hc : ContinuousAt (fun y ↦ y - (q - p)) (p + (q - p)) := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (by rwa [add_sub_cancel_right])] with y hy hyM
    refine ⟨y - (q - p), ⟨?_, hy⟩, sub_add_cancel _ _⟩
    rwa [mem_preimage, ← h₁, sub_add_cancel]

/-- The tangent planes of a cobordism whose structure is constant near a wall, at the wall. -/
theorem plane_eq_of_wall (f : Cobordism x y) {N : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
    (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ d) M) (l : C(M, B))
    (h : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph)
    (hint : ∀ m, j.1 m 0 ∈ Ioo x.time y.time → (𝓡∂ d).IsInteriorPoint m)
    {c : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 c) (hUc : ∀ τ ∈ U ∩ Icc x.time y.time, ∀ v z,
      (atTime τ v, z) ∈ f.graph ↔ (atTime c v, z) ∈ f.graph) {τ : ℝ} (hτ : τ ∈ interior U)
    (hτ' : τ ∈ Ioo x.time y.time) {m : M} (hm : j.1 m 0 = c) :
    (θ (l m)).1 = Submodule.map (TopCat.finiteCoordinates (N + 1))
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) j.1 m).toLinearMap.range := by
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    {v | ∃ z, (atTime c (TopCat.finiteCoordinates N v), z) ∈ f.graph}
  have hmem : ∀ p, p ∈ range j.1 ↔ ∃ z, (TopCat.finiteCoordinates (N + 1) p, z) ∈ f.graph :=
    fun p ↦ by
      rw [← h]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨l m, m, hm ▸ rfl⟩, fun ⟨z, m, hm⟩ ↦
        ⟨m, TopCat.finiteCoordinates_injective _ (congrArg Prod.fst hm)⟩⟩
  have hS : ∀ p : EuclideanSpace ℝ (Fin (N + 1)), p 0 ∈ U ∩ Icc x.time y.time →
      (p ∈ range j.1 ↔ forgetTime N p ∈ S) := fun p hp ↦ by
    rw [hmem, ← atTime_forgetTime rfl]
    exact exists_congr fun z ↦ hUc _ hp _ _
  -- a point of the collar over the point in the wall
  have hcm : (atTime c (TopCat.finiteCoordinates N (forgetTime N (j.1 m))), l m) ∈ f.graph := by
    rw [atTime_forgetTime hm, ← h]
    exact ⟨m, rfl⟩
  obtain ⟨m', hm'⟩ := h.ge ((hUc τ ⟨interior_subset hτ, Ioo_subset_Icc_self hτ'⟩ _ _).2 hcm)
  have hm'₁ : TopCat.finiteCoordinates (N + 1) (j.1 m') = _ := congrArg Prod.fst hm'
  have hm'₂ : l m' = l m := congrArg Prod.snd hm'
  have hm'₀ : j.1 m' 0 = τ := by
    rw [← finiteCoordinates_succ_zero, hm'₁, atTime_zero]
  have hm'₃ : forgetTime N (j.1 m') = forgetTime N (j.1 m) := TopCat.finiteCoordinates_injective N
    (atTime_injective τ ((atTime_forgetTime hm'₀).trans hm'₁))
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin (N + 1)) | p 0 ∈ interior U ∩ Ioo x.time y.time} :=
    (isOpen_interior.inter isOpen_Ioo).preimage (by fun_prop)
  have hmO : j.1 m' 0 ∈ interior U ∩ Ioo x.time y.time := hm'₀ ▸ ⟨hτ, hτ'⟩
  have h₁ := (hm'₂ ▸ plane_eq_of_isInteriorPoint f j l h hmO.2 (hint m' hmO.2)).congr_inter
    (M' := forgetTime N ⁻¹' S) hO hmO (ext fun q ↦ and_congr_left fun hq ↦
      hS q ⟨interior_subset hq.1, Ioo_subset_Icc_self hq.2⟩)
  have h₂ := isSubmersiveOnAt_translate hm'₃ h₁
  refine map_range_mfderiv_eq j.1.contMDiff
    (IsImmersionAt.mfderiv_injective (by simp) (j.2.isImmersion.isImmersionAt m)) ?_ h₂
  have hc₀ : ContinuousAt (fun m ↦ j.1 m 0) m :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin (N + 1)) ↦ p 0).continuousAt.comp
      j.1.contMDiff.continuous.continuousAt
  filter_upwards [hc₀.preimage_mem_nhds (by rwa [hm])] with m'' h₃
  refine (hS _ ⟨h₃, ?_⟩).1 ⟨m'', rfl⟩
  rw [← finiteCoordinates_succ_zero]
  exact f.time_mem (h.le ⟨m'', rfl⟩)

/-- The inverse of `stretch N h`, for `h ≠ 0`. -/
def unstretch (N : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ :=
  (forgetTime N).prod (h⁻¹ • EuclideanSpace.proj 0)

/-- For `h ≠ 0`, `stretch N h` undoes `unstretch N h`. -/
theorem stretch_unstretch (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (stretch N h).toLinearMap ∘ₗ (unstretch N h).toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ext_forgetTime ?_ ?_
  · exact mul_inv_cancel_left₀ hh (p 0)
  · exact forgetTime_stretch N h _

/-- Each embedding onto a cobordism whose `θ`-structure is constant near the walls is a parameter of
a morphism of `GMTW.nerve`, once the times are scaled to `[0, 1]`. -/
theorem exists_morphismParam (f : Cobordism x y) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : (y.time - x.time) * δ ≤ ε) (hc : ∀ v b,
      (∀ t ∈ Ico x.time (x.time + ε), (atTime t v, b) ∈ f.graph ↔ (atTime x.time v, b) ∈ x.graph) ∧
      ∀ t ∈ Ioc (y.time - ε) y.time, (atTime t v, b) ∈ f.graph ↔ (atTime y.time v, b) ∈ y.graph)
    {N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ d) M)
    (l : C(M, B)) (h : (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph)
    (hb : ∀ m, m ∈ (𝓡∂ d).boundary M ↔ j.1 m 0 = x.time ∨ j.1 m 0 = y.time) :
    ∃ q : GMTW.MorphismParam θ N δ M, q.graph = ((x.time, y.time), f.graph) ∧ q.1.2.2 = l ∧
      ∀ m, q.1.2.1.1 m =
        unstretch N (y.time - x.time) (j.1 m - EuclideanSpace.single 0 x.time) := by
  have hh : 0 < y.time - x.time := sub_pos.2 f.time_lt
  let e : M → EuclideanSpace ℝ (Fin N) × ℝ := fun m ↦
    unstretch N (y.time - x.time) (j.1 m - EuclideanSpace.single 0 x.time)
  have he₁ : ∀ m, (e m).1 = forgetTime N (j.1 m) := fun m ↦ by
    have h₀ : forgetTime N (EuclideanSpace.single 0 x.time) = 0 := by
      ext i
      simp [forgetTime_apply]
    simp [e, unstretch, h₀]
  have he₂ : ∀ m, (e m).2 = (y.time - x.time)⁻¹ * (j.1 m 0 - x.time) := fun m ↦ by
    simp [e, unstretch]
  have he₀ : ∀ m, x.time + (y.time - x.time) * (e m).2 = j.1 m 0 := fun m ↦ by
    rw [he₂, mul_inv_cancel_left₀ hh.ne', add_sub_cancel]
  have hsm : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ e :=
    ((unstretch N _).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp j.1.contMDiff
  have hder : ∀ m, mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e m =
      (unstretch N (y.time - x.time)).comp
        (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) j.1 m) := fun m ↦
    (((unstretch N (y.time - x.time)).hasFDerivAt.comp (j.1 m)
      ((hasFDerivAt_id (j.1 m)).sub_const _)).hasMFDerivAt.comp m
        (j.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt).mfderiv
  have hinj : Function.Injective (unstretch N (y.time - x.time)) := fun p q h ↦ ext_forgetTime
    (mul_left_cancel₀ (inv_ne_zero hh.ne') (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have hjd : ∀ m, Function.Injective
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) j.1 m) := fun m ↦
    IsImmersionAt.mfderiv_injective (by simp) (j.2.isImmersion.isImmersionAt m)
  have he : IsSmoothEmbedding (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ e := by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
    · obtain ⟨F, i₁, i₂, -⟩ := j.2.isImmersion
      exact ⟨⟨F, i₁, i₂, fun m ↦ isEmptyElim m⟩,
        (hsm.continuous.isClosedEmbedding (Function.injective_of_subsingleton _)).isEmbedding⟩
    · let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
        mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) j.1 m₀
      have hn := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) (hjd m₀)
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hn
      refine HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simpa using hn) hsm
        (fun m m' h ↦ j.2.isEmbedding.injective (sub_left_injective (hinj h))) fun m ↦ ?_
      rw [hder]
      exact hinj.comp (hjd m)
  have hmem : ∀ m, (e m).2 ∈ Icc (0 : ℝ) 1 := fun m ↦ by
    have hm : j.1 m 0 ∈ Icc x.time y.time := by
      rw [← finiteCoordinates_succ_zero]
      exact f.time_mem (h.le ⟨m, rfl⟩)
    rw [← he₀] at hm
    exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  have hbd : ∀ m, m ∈ (𝓡∂ d).boundary M ↔ (e m).2 = 0 ∨ (e m).2 = 1 := fun m ↦ by
    rw [hb, ← he₀]
    refine or_congr ?_ ⟨fun h ↦ mul_left_cancel₀ hh.ne' (by linarith), fun h ↦ ?_⟩
    · rw [add_eq_left, mul_eq_zero, or_iff_right hh.ne']
    · rw [h]
      ring
  have hGr : ∀ v r z, ((v, r), z) ∈ range (fun m ↦ (e m, l m)) ↔
      (atTime (x.time + (y.time - x.time) * r) (TopCat.finiteCoordinates N v), z) ∈ f.graph :=
    fun v r z ↦ by
      rw [← h]
      constructor
      · rintro ⟨m, hm⟩
        have h₁ : e m = (v, r) := congrArg Prod.fst hm
        refine ⟨m, Prod.ext ((atTime_forgetTime (he₀ m).symm).symm.trans ?_)
          (congrArg Prod.snd hm :)⟩
        rw [← he₁, h₁]
      · rintro ⟨m, hm⟩
        have h₁ : TopCat.finiteCoordinates (N + 1) (j.1 m) = _ := congrArg Prod.fst hm
        have h₂ := DFunLike.congr_fun h₁ 0
        rw [finiteCoordinates_succ_zero, atTime_zero, ← he₀] at h₂
        obtain rfl : (e m).2 = r := mul_left_cancel₀ hh.ne' (add_left_cancel h₂)
        rw [← atTime_forgetTime (he₀ m).symm] at h₁
        have h₃ := TopCat.finiteCoordinates_injective N (atTime_injective _ h₁)
        exact ⟨m, Prod.ext (Prod.ext ((he₁ m).trans h₃) rfl) (congrArg Prod.snd hm :)⟩
  have hcol : GMTW.IsCollared δ (range fun m ↦ (e m, l m)) := by
    intro v z s hs hs'
    have hs'' : (y.time - x.time) * s < ε := (mul_lt_mul_of_pos_left hs' hh).trans_le hδ
    have hs₀ := mul_nonneg hh.le hs
    rw [hGr, hGr, hGr, hGr]
    exact ⟨((hc _ z).1 _ ⟨by linarith, by linarith⟩).trans
      ((hc _ z).1 _ ⟨by linarith, by linarith⟩).symm,
      ((hc _ z).2 _ ⟨by linarith, by linarith⟩).trans
        ((hc _ z).2 _ ⟨by linarith, by linarith⟩).symm⟩
  have hpl : ∀ m, (θ (l m)).1 = Submodule.map (TopCat.finiteCoordinates (N + 1))
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) j.1 m).toLinearMap.range := by
    have hint : ∀ m, j.1 m 0 ∈ Ioo x.time y.time → (𝓡∂ d).IsInteriorPoint m := fun m hm ↦ by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h ↦ ((hb m).1 h).elim hm.1.ne' hm.2.ne
    have hx : ∀ t ∈ Ico x.time (x.time + ε), ∀ v z,
        (atTime t v, z) ∈ f.graph ↔ (atTime x.time v, z) ∈ f.graph := fun t ht v z ↦
      ((hc v z).1 t ht).trans ((hc v z).1 _ ⟨le_rfl, by linarith⟩).symm
    have hy : ∀ t ∈ Ioc (y.time - ε) y.time, ∀ v z,
        (atTime t v, z) ∈ f.graph ↔ (atTime y.time v, z) ∈ f.graph := fun t ht v z ↦
      ((hc v z).2 t ht).trans ((hc v z).2 _ ⟨by linarith, le_rfl⟩).symm
    intro m
    have hm : j.1 m 0 ∈ Icc x.time y.time := by
      rw [← finiteCoordinates_succ_zero]
      exact f.time_mem (h.le ⟨m, rfl⟩)
    have hδ : 0 < min ε (y.time - x.time) / 2 := half_pos (lt_min hε hh)
    have hδε := min_le_left ε (y.time - x.time)
    have hδt := min_le_right ε (y.time - x.time)
    rcases hm.1.eq_or_lt with h₀ | h₀
    · refine plane_eq_of_wall f j l h hint (U := Ioo (x.time - ε) (x.time + ε))
        (Ioo_mem_nhds (by linarith) (by linarith)) (fun t ht ↦ hx t ⟨ht.2.1, ht.1.2⟩)
        (τ := x.time + min ε (y.time - x.time) / 2) ?_ ⟨by linarith, by linarith⟩ h₀.symm
      rw [isOpen_Ioo.interior_eq]
      exact ⟨by linarith, by linarith⟩
    rcases hm.2.eq_or_lt with h₁ | h₁
    · refine plane_eq_of_wall f j l h hint (U := Ioo (y.time - ε) (y.time + ε))
        (Ioo_mem_nhds (by linarith) (by linarith)) (fun t ht ↦ hy t ⟨ht.1.1, ht.2.2⟩)
        (τ := y.time - min ε (y.time - x.time) / 2) ?_ ⟨by linarith, by linarith⟩ h₁
      rw [isOpen_Ioo.interior_eq]
      exact ⟨by linarith, by linarith⟩
    exact map_range_mfderiv_eq j.1.contMDiff (hjd m) (.of_forall mem_range_self)
      (plane_eq_of_isInteriorPoint f j l h ⟨h₀, h₁⟩ (hint m ⟨h₀, h₁⟩))
  have hpl' : ∀ m, (θ (l m)).1 = Submodule.map
      (GMTW.ambient N ∘ₗ LinearMap.id.prodMap ((y.time - x.time) • LinearMap.id))
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e m).toLinearMap.range := fun m ↦ by
    rw [hpl, ← finiteCoordinates_stretch, hder]
    refine Eq.trans (congrArg (Submodule.map _) ?_) (Submodule.map_comp _ _ _).symm
    refine Eq.trans ?_ (congrArg (Submodule.map _) (LinearMap.range_comp _ _).symm)
    rw [← Submodule.map_comp, stretch_unstretch N hh.ne']
    exact (Submodule.map_id _).symm
  have hG : (range fun m ↦ (GMTW.ambient N ((e m).1, x.time + (y.time - x.time) * (e m).2), l m)) =
      f.graph := by
    refine Eq.trans ?_ h
    refine congrArg range (funext fun m ↦ Prod.ext ?_ rfl)
    change GMTW.ambient N ((e m).1, x.time + (y.time - x.time) * (e m).2) = _
    rw [he₀, he₁, ambient_eq, atTime_forgetTime rfl]
  exact ⟨⟨⟨(x.time, y.time), ⟨⟨e, hsm⟩, he⟩, l⟩, f.time_lt, hmem, hbd, hcol, hpl'⟩, Prod.ext rfl hG,
    rfl, fun _ ↦ rfl⟩

/-- A cobordism whose `θ`-structure is constant near the walls is a morphism of `GMTW.nerve`. -/
theorem isMorphism_of_isCollared {f : Cobordism x y} (hf : f.IsCollared) :
    GMTW.IsMorphism θ ((x.time, y.time), f.graph) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨N, M, _, _, _, _, j, l, h, hb⟩ : ∃ (N : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) M) (_ : IsManifold (𝓡∂ (n + 1)) ∞ M)
      (_ : CompactSpace M) (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ (n + 1)) M) (l : C(M, B)),
      (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph ∧
      ∀ m, m ∈ (𝓡∂ (n + 1)).boundary M ↔ j.1 m 0 = x.time ∨ j.1 m 0 = y.time := f.exists_embedding
  obtain ⟨ε, hε, hc⟩ := hf
  have hh : 0 < y.time - x.time := sub_pos.2 f.time_lt
  obtain ⟨q, hq, -, -⟩ := exists_morphismParam f (δ := ε / (y.time - x.time)) hε
    (mul_div_cancel₀ _ hh.ne').le hc j l h hb
  exact ⟨N, ⟨_, div_pos hε hh⟩, M, _, _, ‹_›, ‹_›, q, hq⟩

/-- **The morphisms of `GMTW.nerve` that are no identities are the cobordisms whose `θ`-structure is
constant near the walls.** -/
theorem isMorphism_iff {a b : ℝ} {G : Set ((ℕ →₀ ℝ) × B)} :
    GMTW.IsMorphism θ ((a, b), G) ↔ ∃ (x y : Obj θ) (f : Cobordism x y),
      f.IsCollared ∧ x.time = a ∧ y.time = b ∧ f.graph = G :=
  ⟨exists_cobordism_of_isMorphism, by
    rintro ⟨x, y, f, hf, rfl, rfl, rfl⟩
    exact isMorphism_of_isCollared hf⟩

end ComparisonTheorems.CobordismCategory
