import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Sections
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Operations

/-!
# Twisting a bundle by a point

At a point `e` of the overlap the ideal bundle of the table of degree one is contained in the
structure bundle. Tensoring with it or with its dual gives `L(-e) → L → L(e)`. Such a morphism
raises the Euler characteristic by one, and the space of sections grows exactly when a section of
the target does not vanish at the point.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section Algebra

variable {B : Type u} [CommRing B]

/-- Tensoring a map with image `I • ⊤` on the left gives one with image `I • ⊤`. -/
theorem range_lTensor_of_range_eq {M N P : Type u} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module B M] [Module B N] [Module B P] {g : N →ₗ[B] P} {I : Ideal B}
    (h : LinearMap.range g = I • ⊤) :
    LinearMap.range (g.lTensor M) = I • (⊤ : Submodule B (M ⊗[B] P)) := by
  refine le_antisymm ?_ (Submodule.smul_le.2 fun a ha z _ ↦ ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul m x =>
      rw [LinearMap.lTensor_tmul]
      refine Submodule.smul_induction_on
        (p := fun q : P ↦ m ⊗ₜ[B] q ∈ I • (⊤ : Submodule B (M ⊗[B] P)))
        (h ▸ LinearMap.mem_range_self g x) (fun a ha p _ ↦ ?_)
        fun p q hp hq ↦ ?_
      · rw [TensorProduct.tmul_smul]
        exact Submodule.smul_mem_smul ha trivial
      · rw [TensorProduct.tmul_add]
        exact add_mem hp hq
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add]; exact add_mem (hx trivial) (hy trivial)
    | tmul m p =>
      obtain ⟨x, hx⟩ : a • p ∈ LinearMap.range g := h ▸ Submodule.smul_mem_smul ha trivial
      exact ⟨m ⊗ₜ x, by rw [LinearMap.lTensor_tmul, hx, TensorProduct.tmul_smul]⟩

/-- The inclusion of an invertible ideal `I` spans `I` times the linear forms on it. -/
theorem range_toSpanSingleton_subtype [IsDomain B] (I : Ideal B) [Module.Invertible B I] :
    LinearMap.range (LinearMap.toSpanSingleton B (Module.Dual B I) I.subtype) = I • ⊤ := by
  have key : ∀ (φ : Module.Dual B I) (p : I), φ p • I.subtype = (p : B) • φ := fun φ p ↦
    LinearMap.ext fun x ↦ by
      have h := congrArg (fun y : I ↦ (y : B)) (dual_apply_smul_comm φ p x)
      simp only [Submodule.coe_smul, smul_eq_mul] at h
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, smul_eq_mul]
      rw [h, mul_comm]
  refine le_antisymm ?_ (Submodule.smul_le.2 fun a ha φ _ ↦ ⟨φ ⟨a, ha⟩, key φ ⟨a, ha⟩⟩)
  have hmem : ∀ z, contractLeft B I z • I.subtype ∈ I • (⊤ : Submodule B (Module.Dual B I)) :=
    fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, add_smul]; exact add_mem hx hy
      | tmul φ p =>
        rw [contractLeft_apply, key]
        exact Submodule.smul_mem_smul p.2 trivial
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B) (M := I)).2 1
  rintro _ ⟨b, rfl⟩
  rw [LinearMap.toSpanSingleton_apply]
  refine Submodule.smul_mem _ b ?_
  simpa [hz] using hmem z

/-- The inclusion of a non-zero invertible ideal spans a copy of the ring among the forms. -/
theorem injective_toSpanSingleton_subtype [IsDomain B] (I : Ideal B) [Module.Invertible B I] :
    Function.Injective (LinearMap.toSpanSingleton B (Module.Dual B I) I.subtype) := by
  obtain ⟨φ, x, hx⟩ := exists_dual_apply_notMem (M := I) (bot_ne_top : (⊥ : Ideal B) ≠ ⊤)
  have hI : I.subtype ≠ 0 := fun h ↦ hx (by
    rw [show x = 0 from I.injective_subtype (by rw [h, map_zero, LinearMap.zero_apply]), map_zero]
    exact zero_mem _)
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ?_
  by_contra hb0
  exact hI (eq_zero_of_smul_eq_zero hb0 hb)

/-- The right unit isomorphism commutes with restriction from a chart. -/
theorem IsLocalChart.rid_tensorMap {R B₀ : Type u} [CommRing R] [CommRing B₀] [Algebra R B₀]
    [Algebra R B] {r : B₀ →ₐ[R] B} {v : Bˣ} {M₀ M : Type u} [AddCommGroup M₀] [AddCommGroup M]
    [Module B₀ M₀] [Module B M] [Module R M₀] [Module R M] [IsScalarTower R B₀ M₀]
    [IsScalarTower R B M] {ι : M₀ →ₗ[R] M} (h : IsLocalChart r v ι)
    (h' : IsLocalChart r v r.toLinearMap) (z : M₀ ⊗[B₀] B₀) :
    TensorProduct.rid B M (h.tensorMap h' z) = ι (TensorProduct.rid B₀ M₀ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul m a => simp [h.map_smul]

end Algebra

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K]
  {L L' L'' : C.Bundle K}

/-- The isomorphism inverse to an isomorphism of bundles. -/
noncomputable def Hom.IsIso.symm {f : Hom L L'} (h : f.IsIso) : Hom L' L where
  map₀ := (LinearEquiv.ofBijective f.map₀ h.bijective₀).symm
  map₁ := (LinearEquiv.ofBijective f.map₁ h.bijective₁).symm
  map := (LinearEquiv.ofBijective f.map h.bijective).symm
  map_ι₀ p := h.bijective.1 (((LinearEquiv.ofBijective f.map h.bijective).apply_symm_apply _).trans
    ((f.map_ι₀ _).trans (congrArg L'.ι₀
      ((LinearEquiv.ofBijective f.map₀ h.bijective₀).apply_symm_apply p))).symm)
  map_ι₁ p := h.bijective.1 (((LinearEquiv.ofBijective f.map h.bijective).apply_symm_apply _).trans
    ((f.map_ι₁ _).trans (congrArg L'.ι₁
      ((LinearEquiv.ofBijective f.map₁ h.bijective₁).apply_symm_apply p))).symm)

omit [IsAlgClosed k] in
/-- The inverse of an isomorphism is an isomorphism. -/
theorem Hom.IsIso.isIso_symm {f : Hom L L'} (h : f.IsIso) : h.symm.IsIso :=
  ⟨LinearEquiv.bijective _, LinearEquiv.bijective _, LinearEquiv.bijective _⟩

/-- A morphism tensored on the left with a bundle. -/
noncomputable def Hom.lTensor (N : C.Bundle K) (f : Hom L L') :
    Hom (N.tensor L) (N.tensor L') where
  map₀ := f.map₀.lTensor N.M₀
  map₁ := f.map₁.lTensor N.M₁
  map := f.map.lTensor N.M
  map_ι₀ (z : N.M₀ ⊗[K ⊗[k] C.A₀] L.M₀) := by
    change f.map.lTensor N.M (N.isLocalChart₀.tensorMap L.isLocalChart₀ z) =
      N.isLocalChart₀.tensorMap L'.isLocalChart₀ (f.map₀.lTensor N.M₀ z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m x => simp [f.map_ι₀]
  map_ι₁ (z : N.M₁ ⊗[K ⊗[k] C.A₁] L.M₁) := by
    change f.map.lTensor N.M (N.isLocalChart₁.tensorMap L.isLocalChart₁ z) =
      N.isLocalChart₁.tensorMap L'.isLocalChart₁ (f.map₁.lTensor N.M₁ z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m x => simp [f.map_ι₁]

/-- Tensoring with the structure bundle changes nothing. -/
noncomputable def rid (L : C.Bundle K) : Hom (L.tensor (trivial C K)) L where
  map₀ := (TensorProduct.rid (K ⊗[k] C.A₀) L.M₀).toLinearMap
  map₁ := (TensorProduct.rid (K ⊗[k] C.A₁) L.M₁).toLinearMap
  map := (TensorProduct.rid (K ⊗[k] C.A) L.M).toLinearMap
  map_ι₀ (z : L.M₀ ⊗[K ⊗[k] C.A₀] (K ⊗[k] C.A₀)) :=
    L.isLocalChart₀.rid_tensorMap (trivial C K).isLocalChart₀ z
  map_ι₁ (z : L.M₁ ⊗[K ⊗[k] C.A₁] (K ⊗[k] C.A₁)) :=
    L.isLocalChart₁.rid_tensorMap (trivial C K).isLocalChart₁ z

omit [IsAlgClosed k] in
/-- The unit isomorphism is an isomorphism. -/
theorem isIso_rid (L : C.Bundle K) : L.rid.IsIso :=
  ⟨LinearEquiv.bijective _, LinearEquiv.bijective _, LinearEquiv.bijective _⟩

/-- A morphism which at the point `e` is the inclusion of the sections vanishing there. -/
structure Hom.IsTwist (f : Hom L L') (e : C.A →ₐ[k] k) : Prop where
  injective : Function.Injective f.map
  range_map : LinearMap.range f.map = RingHom.ker (C.evalAt (K := K) e).toRingHom • ⊤
  range_map₀ : LinearMap.range f.map₀ = RingHom.ker (C.evalAt₀ (K := K) e).toRingHom • ⊤
  range_map₁ : LinearMap.range f.map₁ = RingHom.ker (C.evalAt₁ (K := K) e).toRingHom • ⊤

namespace Hom.IsTwist

variable {f : Hom L L'} {e : C.A →ₐ[k] k}

omit [IsAlgClosed k] in
/-- Tensoring a twist on the left gives a twist. -/
theorem lTensor (h : f.IsTwist e) (N : C.Bundle K) : (f.lTensor N).IsTwist e :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap f.map h.injective,
    range_lTensor_of_range_eq h.range_map, range_lTensor_of_range_eq h.range_map₀,
    range_lTensor_of_range_eq h.range_map₁⟩

omit [IsAlgClosed k] in
/-- A twist followed by an isomorphism is a twist. -/
theorem comp_isIso (h : f.IsTwist e) {g : Hom L' L''} (hg : g.IsIso) :
    (f.comp g).IsTwist e := by
  refine ⟨hg.bijective.1.comp h.injective, ?_, ?_, ?_⟩ <;>
    simp only [Hom.comp, LinearMap.range_comp, h.range_map, h.range_map₀, h.range_map₁,
      Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg.bijective.2,
      LinearMap.range_eq_top.2 hg.bijective₀.2, LinearMap.range_eq_top.2 hg.bijective₁.2]

omit [IsAlgClosed k] in
/-- An isomorphism followed by a twist is a twist. -/
theorem isIso_comp {g : Hom L' L''} (hg : g.IsTwist e) (hf : f.IsIso) :
    (f.comp g).IsTwist e := by
  refine ⟨hg.injective.comp hf.bijective.1, ?_, ?_, ?_⟩ <;>
    simp only [Hom.comp, LinearMap.range_comp, LinearMap.range_eq_top.2 hf.bijective.2,
      LinearMap.range_eq_top.2 hf.bijective₀.2, LinearMap.range_eq_top.2 hf.bijective₁.2,
      Submodule.map_top, hg.range_map, hg.range_map₀, hg.range_map₁]

/-- The image of a twist is the kernel of every form on the fibre at the point. -/
theorem mem_range_iff (h : f.IsTwist e) {ε : L'.M →ₗ[K] K} (hε : ε ≠ 0)
    (hsmul : ∀ (b : K ⊗[k] C.A) m, ε (b • m) = C.evalAt e b * ε m) (y : L'.M) :
    y ∈ LinearMap.range f.map ↔ ε y = 0 := by
  have := C.isDomain (K := K)
  rw [h.range_map, fibreForm_eq_zero_iff hε hsmul]

omit [IsAlgClosed k] in
/-- A form on the fibre at the point is non-zero on the first chart. -/
theorem comp_ι₀_ne_zero {ε : L'.M →ₗ[K] K} (hε : ε ≠ 0)
    (hsmul : ∀ (b : K ⊗[k] C.A) m, ε (b • m) = C.evalAt e b * ε m) : ε.comp L'.ι₀ ≠ 0 :=
  fun h0 ↦ hε (LinearMap.ext fun y ↦ by
    obtain ⟨n, p, hp⟩ := L'.exists_pow₀ y
    have := LinearMap.congr_fun h0 p
    rw [LinearMap.comp_apply, hp, hsmul, map_pow, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (C.evalAt_coord_ne_zero e)))

omit [IsAlgClosed k] in
/-- A form on the fibre at the point is non-zero on the second chart. -/
theorem comp_ι₁_ne_zero {ε : L'.M →ₗ[K] K} (hε : ε ≠ 0)
    (hsmul : ∀ (b : K ⊗[k] C.A) m, ε (b • m) = C.evalAt e b * ε m) : ε.comp L'.ι₁ ≠ 0 :=
  fun h0 ↦ hε (LinearMap.ext fun y ↦ by
    obtain ⟨n, p, hp⟩ := L'.exists_pow₁ y
    have := LinearMap.congr_fun h0 p
    rw [LinearMap.comp_apply, hp, hsmul, map_pow, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (C.evalAt_coord_inv_ne_zero e)))

/-- The image on the first chart is the part of the image on the overlap. -/
theorem ι₀_mem_range_iff (h : f.IsTwist e) (p : L'.M₀) :
    L'.ι₀ p ∈ LinearMap.range f.map ↔ p ∈ LinearMap.range f.map₀ := by
  have := C.isDomain₀ (K := K)
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L'.M (C.evalAt (K := K) e)
  rw [h.mem_range_iff hε hsmul, h.range_map₀,
    ← fibreForm_eq_zero_iff (ev := C.evalAt₀ e) (comp_ι₀_ne_zero hε hsmul)
      (fun b m ↦ by simp [L'.map_smul₀, hsmul]), LinearMap.comp_apply]

/-- The image on the second chart is the part of the image on the overlap. -/
theorem ι₁_mem_range_iff (h : f.IsTwist e) (p : L'.M₁) :
    L'.ι₁ p ∈ LinearMap.range f.map ↔ p ∈ LinearMap.range f.map₁ := by
  have := C.isDomain₁ (K := K)
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L'.M (C.evalAt (K := K) e)
  rw [h.mem_range_iff hε hsmul, h.range_map₁,
    ← fibreForm_eq_zero_iff (ev := C.evalAt₁ e) (comp_ι₁_ne_zero hε hsmul)
      (fun b m ↦ by simp [L'.map_smul₁, hsmul]), LinearMap.comp_apply]

omit [IsAlgClosed k] in
/-- The quotient by the kernel of a non-zero form is a line. -/
theorem finrank_quotient_ker_eq_one {V : Type u} [AddCommGroup V] [Module K V] {ε : V →ₗ[K] K}
    (hε : ε ≠ 0) : Module.finrank K (V ⧸ LinearMap.ker ε) = 1 := by
  rw [ε.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.2 (LinearMap.surjective hε),
    finrank_top, Module.finrank_self]

/-- A twist raises the Euler characteristic by one. -/
theorem euler_eq (h : f.IsTwist e) : L'.euler = L.euler + 1 := by
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L'.M (C.evalAt (K := K) e)
  have := f.finite_coker_map h.injective
  have := f.finite_coker_map₀ h.injective
  have := f.finite_coker_map₁ h.injective
  have e₂ : Module.finrank K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) = 1 := by
    rw [show LinearMap.range (f.map.restrictScalars K) = LinearMap.ker ε from
      Submodule.ext fun y ↦ h.mem_range_iff hε hsmul y]
    exact finrank_quotient_ker_eq_one hε
  have e₀ : Module.finrank K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) = 1 := by
    rw [show LinearMap.range (f.map₀.restrictScalars K) = LinearMap.ker (ε.comp L'.ι₀) from
      Submodule.ext fun y ↦ ((h.ι₀_mem_range_iff y).symm.trans (h.mem_range_iff hε hsmul _))]
    exact finrank_quotient_ker_eq_one (comp_ι₀_ne_zero hε hsmul)
  have e₁ : Module.finrank K (L'.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) = 1 := by
    rw [show LinearMap.range (f.map₁.restrictScalars K) = LinearMap.ker (ε.comp L'.ι₁) from
      Submodule.ext fun y ↦ ((h.ι₁_mem_range_iff y).symm.trans (h.mem_range_iff hε hsmul _))]
    exact finrank_quotient_ker_eq_one (comp_ι₁_ne_zero hε hsmul)
  rw [euler_eq_add L L' f h.injective, e₀, e₁, e₂]
  omega

/-- The sections of the source are the sections of the target vanishing at the point. -/
theorem map_sections (h : f.IsTwist e) :
    L.sections.map (f.map.restrictScalars K) =
      L'.sections ⊓ LinearMap.range (f.map.restrictScalars K) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨f.map_mem_sections hy, y, rfl⟩
  · rintro _ ⟨⟨⟨p, hp⟩, q, hq⟩, y, rfl⟩
    obtain ⟨p, rfl⟩ := (h.ι₀_mem_range_iff p).1 ⟨y, hp.symm⟩
    obtain ⟨q, rfl⟩ := (h.ι₁_mem_range_iff q).1 ⟨y, hq.symm⟩
    rw [← f.map_ι₀] at hp
    rw [← f.map_ι₁] at hq
    exact ⟨y, ⟨⟨p, h.injective hp⟩, q, h.injective hq⟩, rfl⟩

/-- If all sections of the target vanish at the point the twist adds no section. -/
theorem h0_eq_of_sections_le (h : f.IsTwist e)
    (hle : ∀ y ∈ L'.sections, y ∈ LinearMap.range f.map) : L'.h0 = L.h0 := by
  rw [Bundle.h0_eq, Bundle.h0_eq,
    (Submodule.equivMapOfInjective (f.map.restrictScalars K) h.injective L.sections).finrank_eq,
    h.map_sections, inf_eq_left.2 fun y hy ↦ hle y hy]

/-- If a section of the target does not vanish at the point the twist adds one section. -/
theorem h0_eq_add_one (h : f.IsTwist e) {y : L'.M} (hy : y ∈ L'.sections)
    (hy' : y ∉ LinearMap.range f.map) : L'.h0 = L.h0 + 1 := by
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L'.M (C.evalAt (K := K) e)
  have := L'.finite_sections
  have hg : ε.comp L'.sections.subtype ≠ 0 := fun h0 ↦
    hy' ((h.mem_range_iff hε hsmul y).2 (LinearMap.congr_fun h0 ⟨y, hy⟩))
  have hker : Module.finrank K (LinearMap.ker (ε.comp L'.sections.subtype)) = L.h0 := by
    have hk : LinearMap.ker (ε.comp L'.sections.subtype) = Submodule.comap L'.sections.subtype
        (L'.sections ⊓ LinearMap.range (f.map.restrictScalars K)) :=
      Submodule.ext fun z ↦ (h.mem_range_iff hε hsmul z.1).symm.trans
        (and_iff_right (a := z.1 ∈ L'.sections) z.2).symm
    rw [hk, Bundle.h0_eq, (Submodule.equivMapOfInjective (f.map.restrictScalars K) h.injective
      L.sections).finrank_eq, h.map_sections,
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : L'.sections ⊓
        LinearMap.range (f.map.restrictScalars K) ≤ L'.sections)).finrank_eq]
  rw [Bundle.h0_eq, ← (ε.comp L'.sections.subtype).finrank_range_add_finrank_ker, hker,
    LinearMap.range_eq_top.2 (LinearMap.surjective hg), finrank_top, Module.finrank_self,
    add_comm]

/-- A twist adds at most one section. -/
theorem h0_le_add_one (h : f.IsTwist e) : L'.h0 ≤ L.h0 + 1 := by
  by_cases H : ∀ y ∈ L'.sections, y ∈ LinearMap.range f.map
  · rw [h.h0_eq_of_sections_le H]; omega
  · push Not at H
    obtain ⟨y, hy, hy'⟩ := H
    rw [h.h0_eq_add_one hy hy']

end Hom.IsTwist


/-- The table of degree one at a point. -/
noncomputable def pointTable (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    CoordTable (k := k) (fun _ : PUnit.{u + 1} ↦ C.i₀ 1) K where
  toLinearMap := LinearMap.pi fun _ ↦ (Algebra.linearMap k K).comp e.toLinearMap
  map_basis i := funext fun l ↦ by simp
  map_mul a a' l := by simp

/-- The ideal bundle of a point of the overlap. -/
noncomputable def point (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) : C.Bundle K :=
  ofTable (pointTable C K e) (fun _ ↦ 1) 1 fun _ ↦ by simp

omit [IsAlgClosed k] in
/-- The ideal of the table at a point consists of the functions vanishing there. -/
theorem pointTable_ideal (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    (pointTable C K e).ideal = RingHom.ker (C.evalAt (K := K) e).toRingHom := by
  have hc : ∀ x, (pointTable C K e).coords x = fun _ ↦ C.evalAt (K := K) e x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => funext; simp
    | add x y hx hy => funext; simp [hx, hy]
    | tmul r a => funext; simp [CoordTable.coords_tmul, pointTable]
  ext x
  rw [CoordTable.mem_ideal, hc, RingHom.mem_ker]
  exact ⟨fun h ↦ congrFun h PUnit.unit, fun h ↦ funext fun _ ↦ h⟩

/-- The ideal bundle of a point in the structure bundle. -/
noncomputable def pointHom (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    Hom (point C K e) (trivial C K) where
  map₀ := Submodule.subtype _
  map₁ := Submodule.subtype _
  map := Submodule.subtype _
  map_ι₀ _ := rfl
  map_ι₁ _ := rfl

omit [IsAlgClosed k] in
/-- The ideal of a point on the first chart consists of the functions vanishing there. -/
theorem pointTable_ideal₀ (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    ((pointTable C K e).comap C.i₀ (b' := fun _ ↦ 1) fun _ ↦ rfl).ideal =
      RingHom.ker (C.evalAt₀ (K := K) e).toRingHom := by
  ext x
  rw [CoordTable.ideal_comap, Ideal.mem_comap, pointTable_ideal]
  exact Iff.rfl

omit [IsAlgClosed k] in
/-- The ideal of a point on the second chart consists of the functions vanishing there. -/
theorem pointTable_ideal₁ (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    (((pointTable C K e).rebase 1).comap C.i₁ (b' := fun _ ↦ 1) fun _ ↦ by simp).ideal =
      RingHom.ker (C.evalAt₁ (K := K) e).toRingHom := by
  ext x
  rw [CoordTable.ideal_comap, CoordTable.ideal_rebase, Ideal.mem_comap, pointTable_ideal]
  exact Iff.rfl

/-- The inclusion of the ideal bundle of a point is a twist. -/
theorem isTwist_pointHom (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    (pointHom C K e).IsTwist e :=
  ⟨Subtype.val_injective,
    (Submodule.range_subtype _).trans ((pointTable_ideal C K e).trans (Ideal.mul_top _).symm),
    (Submodule.range_subtype _).trans ((pointTable_ideal₀ C K e).trans (Ideal.mul_top _).symm),
    (Submodule.range_subtype _).trans ((pointTable_ideal₁ C K e).trans (Ideal.mul_top _).symm)⟩

/-- The structure bundle in the dual of the ideal bundle of a point. -/
noncomputable def dualPointHom (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    Hom (trivial C K) (point C K e).dual where
  map₀ := LinearMap.toSpanSingleton (K ⊗[k] C.A₀) (Module.Dual _ (point C K e).M₀)
    (pointHom C K e).map₀
  map₁ := LinearMap.toSpanSingleton (K ⊗[k] C.A₁) (Module.Dual _ (point C K e).M₁)
    (pointHom C K e).map₁
  map := LinearMap.toSpanSingleton (K ⊗[k] C.A) (Module.Dual _ (point C K e).M)
    (pointHom C K e).map
  map_ι₀ (a : K ⊗[k] C.A₀) := by
    change C.res₀ K a • (pointHom C K e).map = (point C K e).isLocalChart₀.dualMap
      (a • (pointHom C K e).map₀)
    refine (point C K e).isLocalChart₀.hom_ext fun p ↦ ?_
    exact ((congrArg (C.res₀ K a * ·) ((pointHom C K e).map_ι₀ p)).trans
      (map_mul (C.res₀ K) _ _).symm).trans
      ((point C K e).isLocalChart₀.dualMap_apply (a • (pointHom C K e).map₀) p).symm
  map_ι₁ (a : K ⊗[k] C.A₁) := by
    change C.res₁ K a • (pointHom C K e).map = (point C K e).isLocalChart₁.dualMap
      (a • (pointHom C K e).map₁)
    refine (point C K e).isLocalChart₁.hom_ext fun p ↦ ?_
    exact ((congrArg (C.res₁ K a * ·) ((pointHom C K e).map_ι₁ p)).trans
      (map_mul (C.res₁ K) _ _).symm).trans
      ((point C K e).isLocalChart₁.dualMap_apply (a • (pointHom C K e).map₁) p).symm

/-- The structure bundle in the dual of the ideal bundle of a point is a twist. -/
theorem isTwist_dualPointHom (C : TwoChartCurve k) (K : Type u) [Field K] [Algebra k K]
    (e : C.A →ₐ[k] k) :
    (dualPointHom C K e).IsTwist e := by
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  have : Module.Invertible (K ⊗[k] C.A) (pointTable C K e).ideal := (point C K e).invertible
  have : Module.Invertible (K ⊗[k] C.A₀)
      ((pointTable C K e).comap C.i₀ (b' := fun _ ↦ 1) fun _ ↦ rfl).ideal :=
    (point C K e).invertible₀
  have : Module.Invertible (K ⊗[k] C.A₁)
      (((pointTable C K e).rebase 1).comap C.i₁ (b' := fun _ ↦ 1) fun _ ↦ by simp).ideal :=
    (point C K e).invertible₁
  refine ⟨injective_toSpanSingleton_subtype (pointTable C K e).ideal, ?_, ?_, ?_⟩
  · rw [← pointTable_ideal]
    exact range_toSpanSingleton_subtype (pointTable C K e).ideal
  · rw [← pointTable_ideal₀]
    exact range_toSpanSingleton_subtype
      ((pointTable C K e).comap C.i₀ (b' := fun _ ↦ 1) fun _ ↦ rfl).ideal
  · rw [← pointTable_ideal₁]
    exact range_toSpanSingleton_subtype
      (((pointTable C K e).rebase 1).comap C.i₁ (b' := fun _ ↦ 1) _).ideal

/-- The bundle `L(-e)`. -/
noncomputable def removePoint (L : C.Bundle K) (e : C.A →ₐ[k] k) : C.Bundle K :=
  L.tensor (point C K e)

/-- The bundle `L(e)`. -/
noncomputable def addPoint (L : C.Bundle K) (e : C.A →ₐ[k] k) : C.Bundle K :=
  L.tensor (point C K e).dual

/-- The inclusion `L(-e) → L`. -/
noncomputable def removeHom (L : C.Bundle K) (e : C.A →ₐ[k] k) : Hom (L.removePoint e) L :=
  ((pointHom C K e).lTensor L).comp L.rid

/-- The inclusion `L → L(e)`. -/
noncomputable def addHom (L : C.Bundle K) (e : C.A →ₐ[k] k) : Hom L (L.addPoint e) :=
  L.isIso_rid.symm.comp ((dualPointHom C K e).lTensor L)

/-- The inclusion `L(-e) → L` is a twist. -/
theorem isTwist_removeHom (L : C.Bundle K) (e : C.A →ₐ[k] k) : (L.removeHom e).IsTwist e :=
  ((isTwist_pointHom C K e).lTensor L).comp_isIso L.isIso_rid

/-- The inclusion `L → L(e)` is a twist. -/
theorem isTwist_addHom (L : C.Bundle K) (e : C.A →ₐ[k] k) : (L.addHom e).IsTwist e :=
  ((isTwist_dualPointHom C K e).lTensor L).isIso_comp L.isIso_rid.isIso_symm

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
