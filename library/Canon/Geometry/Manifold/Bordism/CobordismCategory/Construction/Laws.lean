import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.RingTheory.Finiteness.Prod


noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)


namespace Associativity

variable {n}
variable {M N P : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (ℍ n) N] [IsManifold (𝓑 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]

theorem transport (o : TangentOrientation (𝓑 n) M (n + 1)) {z z' : M} (h : z = z')
    (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) z))
    (c' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) z'))
    (hc : ∀ i, (c i : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = c' i) :
    (c.orientation = o.toFun z ↔ c'.orientation = o.toFun z') := by
  subst h
  rw [Module.Basis.eq_of_apply_eq hc]


theorem bij_of_inj {x : M} {y : N} (L : TangentSpace (𝓑 n) x →L[ℝ] TangentSpace (𝓑 n) y)
    (h : Function.Injective L) : Function.Bijective L := by
  have : FiniteDimensional ℝ (TangentSpace (𝓑 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)))
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (L.toLinearMap : TangentSpace (𝓑 n) x →ₗ[ℝ]
    TangentSpace (𝓑 n) x))).1 h⟩


theorem pres_comp {o : TangentOrientation (𝓑 n) M (n + 1)} {o' : TangentOrientation (𝓑 n) N (n + 1)}
    {o'' : TangentOrientation (𝓑 n) P (n + 1)} {f : M → N} {g : N → P}
    (hf : o.IsPreservedBy o' f) (hg : o'.IsPreservedBy o'' g)
    (hfd : ∀ x, MDifferentiableAt (𝓑 n) (𝓑 n) f x) (hgd : ∀ y, MDifferentiableAt (𝓑 n) (𝓑 n) g y)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x)) :
    o.IsPreservedBy o'' (g ∘ f) := by
  intro x b b'' hb
  let e := LinearEquiv.ofBijective (mfderiv (𝓑 n) (𝓑 n) f x :
    TangentSpace (𝓑 n) x →ₗ[ℝ] TangentSpace (𝓑 n) (f x)) (bij_of_inj _ (hinj x))
  rw [hf x b (b.map e) (fun i => by simp [e])]
  refine hg (f x) (b.map e) b'' (fun i => ?_)
  rw [hb i, mfderiv_comp_apply x (hgd _) (hfd x)]
  simp [e]


theorem inj_diffeo (φ : Diffeomorph (𝓑 n) (𝓑 n) M N ∞) (x : M) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) φ x) := by
  have h := mfderiv_comp x (φ.symm.mdifferentiable (by simp) (φ x))
    (φ.mdifferentiable (by simp) x)
  have e : (φ.symm ∘ φ) = id := funext φ.symm_apply_apply
  rw [e, mfderiv_id] at h
  intro v w hvw
  have := congrArg (mfderiv (𝓑 n) (𝓑 n) φ.symm (φ x)) hvw
  simp only [← ContinuousLinearMap.comp_apply, ← h] at this
  exact this


theorem pres_symm {o : TangentOrientation (𝓑 n) M (n + 1)} {o' : TangentOrientation (𝓑 n) N (n + 1)}
    (φ : Diffeomorph (𝓑 n) (𝓑 n) M N ∞) (hφ : o.IsPreservedBy o' φ) :
    o'.IsPreservedBy o φ.symm := by
  intro y b b'' hb
  let e := LinearEquiv.ofBijective (mfderiv (𝓑 n) (𝓑 n) φ (φ.symm y) :
    TangentSpace (𝓑 n) (φ.symm y) →ₗ[ℝ] TangentSpace (𝓑 n) (φ (φ.symm y)))
    (bij_of_inj _ (inj_diffeo φ (φ.symm y)))
  rw [hφ (φ.symm y) b'' (b''.map e) (fun i => by simp [e])]
  have h := mfderiv_comp y (φ.mdifferentiable (by simp) (φ.symm y))
    (φ.symm.mdifferentiable (by simp) y)
  have e' : (φ ∘ φ.symm) = id := funext φ.apply_symm_apply
  rw [e', mfderiv_id] at h
  refine (transport o' (φ.apply_symm_apply y) _ _ (fun i => ?_)).symm
  simp only [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, e, hb i]
  have := congrArg (fun L => L (b i)) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  exact this.symm

theorem pres_id (o : TangentOrientation (𝓑 n) M (n + 1)) : o.IsPreservedBy o id := by
  intro x b b' hb
  rw [Module.Basis.eq_of_apply_eq (fun i => by rw [hb i, mfderiv_id]; rfl : ∀ i, b' i = b i)]
  rfl

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ Y₃ : ClosedOrientedManifold.{u} n}

theorem dif_refl (W : Cobordism Y₀ Y₁) : W.Diffeomorphic W :=
  ⟨Diffeomorph.refl _ _ _, pres_id _, rfl, rfl⟩

theorem dif_symm {W W' : Cobordism Y₀ Y₁} (h : W.Diffeomorphic W') : W'.Diffeomorphic W := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  refine ⟨φ.symm, pres_symm φ hφ, ?_, ?_⟩
  · funext y; rw [← hin]; simp
  · funext y; rw [← hout]; simp

theorem dif_trans {W W' W'' : Cobordism Y₀ Y₁} (h : W.Diffeomorphic W')
    (h' : W'.Diffeomorphic W'') : W.Diffeomorphic W'' := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  obtain ⟨ψ, hψ, hin', hout'⟩ := h'
  refine ⟨φ.trans ψ, ?_, ?_, ?_⟩
  · rw [Diffeomorph.coe_trans]
    exact pres_comp hφ hψ (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))
      (inj_diffeo φ)
  · rw [Diffeomorph.coe_trans, Function.comp_assoc, hin, hin']
  · rw [Diffeomorph.coe_trans, Function.comp_assoc, hout, hout']

theorem dif_equiv : Equivalence (Cobordism.Diffeomorphic (Y₀ := Y₀) (Y₁ := Y₁)) :=
  ⟨dif_refl, dif_symm, dif_trans⟩

theorem dif_of_eq {W W' : Cobordism Y₀ Y₁} (h : W.toClass = W'.toClass) : W.Diffeomorphic W' :=
  dif_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem dif_out (W : Cobordism Y₀ Y₁) : W.Diffeomorphic (Quot.out W.toClass) :=
  dif_of_eq (Quot.out_eq W.toClass).symm


theorem surj {M N : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [TopologicalSpace N] [ChartedSpace (ℍ n) N] (φ : Diffeomorph (𝓑 n) (𝓑 n) M N ∞) :
    Function.Surjective φ := fun y => ⟨φ.symm y, φ.apply_symm_apply y⟩

theorem inj_comp {M N P : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    [IsManifold (𝓑 n) ∞ M] [TopologicalSpace N] [ChartedSpace (ℍ n) N] [IsManifold (𝓑 n) ∞ N]
    [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]
    (φ : Diffeomorph (𝓑 n) (𝓑 n) M N ∞) (j : N → P) (hj : ContMDiff (𝓑 n) (𝓑 n) ∞ j)
    (hi : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) j x)) (x : M) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (j ∘ φ) x) := by
  rw [mfderiv_comp x ((hj (φ x)).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)]
  exact (hi _).comp (inj_diffeo φ x)


theorem gluing_pre {W₁ W₁' : Cobordism Y₀ Y₁} {W₂ W₂' : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
    (h₁ : W₁.Diffeomorphic W₁') (h₂ : W₂.Diffeomorphic W₂') (h : W₁'.IsGluing W₂' W) :
    W₁.IsGluing W₂ W := by
  obtain ⟨φ₁, hφ₁, hin₁, hout₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, hin₂, hout₂⟩ := h₂
  obtain ⟨j₁, j₂, s₁, e₁, i₁, s₂, e₂, i₂, o₁, o₂, hu, hi, hs, hin, hout⟩ := h
  refine ⟨j₁ ∘ φ₁, j₂ ∘ φ₂, s₁.comp φ₁.contMDiff, e₁.comp φ₁.toHomeomorph.isClosedEmbedding,
    inj_comp φ₁ j₁ s₁ i₁, s₂.comp φ₂.contMDiff, e₂.comp φ₂.toHomeomorph.isClosedEmbedding,
    inj_comp φ₂ j₂ s₂ i₂,
    pres_comp hφ₁ o₁ (φ₁.mdifferentiable (by simp)) (fun y => (s₁ y).mdifferentiableAt (by simp))
      (inj_diffeo φ₁),
    pres_comp hφ₂ o₂ (φ₂.mdifferentiable (by simp)) (fun y => (s₂ y).mdifferentiableAt (by simp))
      (inj_diffeo φ₂), ?_, ?_, ?_, ?_, ?_⟩
  · rw [(surj φ₁).range_comp, (surj φ₂).range_comp, hu]
  · rw [(surj φ₁).range_comp, (surj φ₂).range_comp, hi,
      Function.comp_assoc, hout₁]
  · rw [Function.comp_assoc, hout₁, hs, Function.comp_assoc, hin₂]
  · rw [Function.comp_assoc, hin₁, hin]
  · rw [Function.comp_assoc, hout₂, hout]

variable (n) in
def UniqueP : Prop := ∀ {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂} {W W' : Cobordism Y₀ Y₂}, W₁.IsGluing W₂ W → W₁.IsGluing W₂ W' →
  W.Diffeomorphic W'

variable (n) in
def AssocP : Prop := ∀ {Y₀ Y₁ Y₂ Y₃ : ClosedOrientedManifold.{u} n} {A : Cobordism Y₀ Y₁}
  {B : Cobordism Y₁ Y₂} {C : Cobordism Y₂ Y₃} {AB : Cobordism Y₀ Y₂} {BC : Cobordism Y₁ Y₃}
  {L R : Cobordism Y₀ Y₃}, A.IsGluing B AB → AB.IsGluing C L → B.IsGluing C BC →
  A.IsGluing BC R → L.Diffeomorphic R

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

theorem hp_zero : hp 0 = 0 := by
  apply EuclideanHalfSpace.ext
  show EuclideanSpace.single 0 |(0:ℝ)| = 0
  simp


def glue {W₁ W₂ W X : Type u} (j₁ : W₁ → W) (j₂ : W₂ → W) (hc : ∀ w, w ∉ range j₁ → w ∈ range j₂)
    (g₁ : W₁ → X) (g₂ : W₂ → X) (w : W) : X := by
  classical
  exact if h : w ∈ range j₁ then g₁ h.choose else g₂ (hc w h).choose

theorem glue_one {W₁ W₂ W X : Type u} {j₁ : W₁ → W} {j₂ : W₂ → W} {hc} {g₁ : W₁ → X}
    {g₂ : W₂ → X} (hj : Function.Injective j₁) (x : W₁) : glue j₁ j₂ hc g₁ g₂ (j₁ x) = g₁ x := by
  have h : j₁ x ∈ range j₁ := mem_range_self x
  simp only [glue, h, dite_true]
  exact congrArg g₁ (hj h.choose_spec)

theorem glue_two {W₁ W₂ W X : Type u} {j₁ : W₁ → W} {j₂ : W₂ → W} {hc} {g₁ : W₁ → X}
    {g₂ : W₂ → X} (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hseam : ∀ z, j₂ z ∈ range j₁ → ∃ x, j₁ x = j₂ z ∧ g₁ x = g₂ z) (z : W₂) :
    glue j₁ j₂ hc g₁ g₂ (j₂ z) = g₂ z := by
  by_cases h : j₂ z ∈ range j₁
  · obtain ⟨x, hx, hg⟩ := hseam z h
    rw [← hx, glue_one hj₁, hg]
  · simp only [glue, h, dite_false]
    exact congrArg g₂ (hj₂ (hc _ h).choose_spec)

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
variable {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}


theorem Glued.cover (h : Glued n W₁ W₂ W j₁ j₂) (w : W.W) (hw : w ∉ range j₁) :
    w ∈ range j₂ := by
  have := h.2.2.2.2.2.2.2.2.1 ▸ mem_univ w
  exact this.resolve_left hw

theorem Glued.inter (h : Glued n W₁ W₂ W j₁ j₂) {x : W₁.W} {z : W₂.W} (hxz : j₁ x = j₂ z) :
    ∃ y, x = W₁.inclOut y ∧ z = W₂.inclIn y := by
  obtain ⟨-, e₁, -, -, e₂, -, -, -, -, hi, hs, -, -⟩ := h
  have : j₁ x ∈ range j₁ ∩ range j₂ := ⟨mem_range_self x, hxz ▸ mem_range_self z⟩
  rw [hi] at this
  obtain ⟨y, hy⟩ := this
  refine ⟨y, e₁.injective hy.symm, e₂.injective ?_⟩
  rw [← hxz, ← hy]
  exact congrFun hs y

theorem closed_range_out (W₁ : Cobordism Y₀ Y₁) : IsClosed (range W₁.inclOut) :=
  (isCompact_range W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous).isClosed

theorem closed_range_in (W₁ : Cobordism Y₀ Y₁) : IsClosed (range W₁.inclIn) :=
  (isCompact_range W₁.isSmoothEmbedding_inclIn.isEmbedding.continuous).isClosed

theorem Glued.bd₁ (h : Glued n W₁ W₂ W j₁ j₂) (z : W₁.W) (hz : z ∉ range W₁.inclOut) :
    z ∈ (𝓑 n).boundary W₁.W ↔ j₁ z ∈ (𝓑 n).boundary W.W := by
  rw [← W₁.range_union, ← W.range_union]
  obtain ⟨-, e₁, -, -, e₂, -, -, -, -, hi, hs, hin, hout⟩ := h
  constructor
  · rintro (⟨y, rfl⟩ | hy)
    · exact Or.inl ⟨y, (congrFun hin y).symm⟩
    · exact absurd hy hz
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · refine Or.inl ⟨y, e₁.injective ?_⟩
      rw [← hy]; exact congrFun hin y
    · have : j₁ z ∈ range j₁ ∩ range j₂ := ⟨mem_range_self z, ⟨W₂.inclOut y, by
        rw [← hy]; exact congrFun hout y⟩⟩
      rw [hi] at this
      obtain ⟨y', hy'⟩ := this
      exact absurd ⟨y', e₁.injective hy'⟩ hz

theorem Glued.bd₂ (h : Glued n W₁ W₂ W j₁ j₂) (z : W₂.W) (hz : z ∉ range W₂.inclIn) :
    z ∈ (𝓑 n).boundary W₂.W ↔ j₂ z ∈ (𝓑 n).boundary W.W := by
  rw [← W₂.range_union, ← W.range_union]
  have h' := h
  obtain ⟨-, e₁, -, -, e₂, -, -, -, -, hi, hs, hin, hout⟩ := h
  constructor
  · rintro (hy | ⟨y, rfl⟩)
    · exact absurd hy hz
    · exact Or.inr ⟨y, (congrFun hout y).symm⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · obtain ⟨y', -, rfl⟩ := Glued.inter h' (x := W₁.inclIn y) (z := z) (by
        rw [← hy]; exact congrFun hin y)
      exact absurd (mem_range_self y') hz
    · refine Or.inr ⟨y, e₂.injective ?_⟩
      rw [← hy]; exact congrFun hout y

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
variable {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]

theorem Glued.seam (h : Glued n W₁ W₂ W j₁ j₂) {g₁ : W₁.W → X} {g₂ : W₂.W → X}
    (hg : ∀ y, g₁ (W₁.inclOut y) = g₂ (W₂.inclIn y)) (z : W₂.W) (hz : j₂ z ∈ range j₁) :
    ∃ x, j₁ x = j₂ z ∧ g₁ x = g₂ z := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨y, rfl, rfl⟩ := Glued.inter h hx
  exact ⟨_, hx, hg y⟩

theorem glue_seam (h : Glued n W₁ W₂ W j₁ j₂)
    (b : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞) (c₁ c₂)
    (hb : b.source = univ) (hc₁ : IsCollar n W₁.inclOut c₁) (hc₂ : IsCollar n W₂.inclIn c₂)
    (hbc : ∀ y t, (t ≤ 0 → b (y, t) = j₁ (c₁ (y, hp t))) ∧ (0 ≤ t → b (y, t) = j₂ (c₂ (y, hp t))))
    {g₁ : W₁.W → X} {g₂ : W₂.W → X} (hg : ∀ y, g₁ (W₁.inclOut y) = g₂ (W₂.inclIn y))
    (β : Y₁ × ℝ → X) (ε : ℝ) (hε : 0 < ε)
    (hβ : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) ∞ β (univ ×ˢ Ioo (-ε) ε))
    (hβ₁ : ∀ y t, |t| < ε → t ≤ 0 → β (y, t) = g₁ (c₁ (y, hp t)))
    (hβ₂ : ∀ y t, |t| < ε → 0 ≤ t → β (y, t) = g₂ (c₂ (y, hp t))) :
    ∀ y, ContMDiffAt (𝓑 n) (𝓑 n) ∞ (glue j₁ j₂ (Glued.cover h) g₁ g₂) (j₁ (W₁.inclOut y)) := by
  have hj₁ : Function.Injective j₁ := h.2.1.injective
  have hj₂ : Function.Injective j₂ := h.2.2.2.2.1.injective
  have hs : ∀ y, j₁ (W₁.inclOut y) = j₂ (W₂.inclIn y) := congrFun h.2.2.2.2.2.2.2.2.2.2.1
  intro y
  have hw : b (y, 0) = j₁ (W₁.inclOut y) := by
    rw [(hbc y 0).1 le_rfl, hp_zero, hc₁.2 y]
  set V := b.target ∩ b.symm ⁻¹' (univ ×ˢ Ioo (-ε) ε) with hVdef
  have hV : IsOpen V := b.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    b.open_target (isOpen_univ.prod isOpen_Ioo)
  have hmem : (y, (0:ℝ)) ∈ b.source := by rw [hb]; trivial
  have hwV : j₁ (W₁.inclOut y) ∈ V := by
    rw [← hw]
    refine ⟨b.map_source hmem, ?_⟩
    show b.symm (b (y, 0)) ∈ univ ×ˢ Ioo (-ε) ε
    rw [PartialDiffeomorph.symm_toPartialEquiv, b.left_inv hmem]
    show (y, (0:ℝ)) ∈ univ ×ˢ Ioo (-ε) ε
    exact ⟨trivial, by simp [hε]⟩
  have heq : glue j₁ j₂ (Glued.cover h) g₁ g₂ =ᶠ[𝓝 (j₁ (W₁.inclOut y))] β ∘ b.symm := by
    filter_upwards [hV.mem_nhds hwV] with w' hw'
    have hp : b (b.symm w') = w' := b.right_inv hw'.1
    have ht := hw'.2.2
    show _ = β (b.symm w')
    generalize b.symm w' = p at hp ht ⊢
    subst hp
    obtain ⟨y', t⟩ := p
    have hta : |t| < ε := abs_lt.2 ht
    rcases le_total t 0 with h0 | h0
    · rw [(hbc y' t).1 h0, glue_one hj₁, hβ₁ y' t hta h0]
    · rw [(hbc y' t).2 h0, glue_two hj₁ hj₂ (Glued.seam h hg), hβ₂ y' t hta h0]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  refine ((hβ.comp (b.symm.contMDiffOn_toFun.mono inter_subset_left) ?_).contMDiffAt
    (hV.mem_nhds hwV))
  intro w' hw'
  exact hw'.2

theorem glue_smooth (hL : LocalDiffeo.{u} n) (h : Glued n W₁ W₂ W j₁ j₂)
    {g₁ : W₁.W → X} {g₂ : W₂.W → X} (hg₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ g₁)
    (hg₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ g₂) (hg : ∀ y, g₁ (W₁.inclOut y) = g₂ (W₂.inclIn y))
    (hseam : ∀ y, ContMDiffAt (𝓑 n) (𝓑 n) ∞ (glue j₁ j₂ (Glued.cover h) g₁ g₂)
      (j₁ (W₁.inclOut y))) :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (glue j₁ j₂ (Glued.cover h) g₁ g₂) := by
  have hj₁ : Function.Injective j₁ := h.2.1.injective
  have hj₂ : Function.Injective j₂ := h.2.2.2.2.1.injective
  have hs : ∀ y, j₁ (W₁.inclOut y) = j₂ (W₂.inclIn y) := congrFun h.2.2.2.2.2.2.2.2.2.2.1
  intro w
  rcases (show w ∈ range (j₁ ∘ W₁.inclOut) ∨ (∃ x, j₁ x = w ∧ x ∉ range W₁.inclOut) ∨
      (∃ z, j₂ z = w ∧ z ∉ range W₂.inclIn) by
    by_cases hw : w ∈ range j₁
    · obtain ⟨x, rfl⟩ := hw
      by_cases hx : x ∈ range W₁.inclOut
      · obtain ⟨y, rfl⟩ := hx; exact Or.inl ⟨y, rfl⟩
      · exact Or.inr (Or.inl ⟨x, rfl, hx⟩)
    · obtain ⟨z, rfl⟩ := Glued.cover h w hw
      by_cases hz : z ∈ range W₂.inclIn
      · obtain ⟨y, rfl⟩ := hz; exact Or.inl ⟨y, hs y⟩
      · exact Or.inr (Or.inr ⟨z, rfl, hz⟩)) with ⟨y, rfl⟩ | ⟨x, rfl, hx⟩ | ⟨z, rfl, hz⟩
  · exact hseam y
  ·
    have hd := hL W₁.W W.W j₁ _ x (closed_range_out W₁).isOpen_compl hx h.1.contMDiffOn
      (h.2.2.1 x) (fun z hz => Glued.bd₁ h z hz)
    have hsrc := hd.localInverse_mem_source
    have heq : glue j₁ j₂ (Glued.cover h) g₁ g₂ =ᶠ[𝓝 (j₁ x)] g₁ ∘ hd.localInverse := by
      filter_upwards [hd.localInverse_open_source.mem_nhds hsrc] with w' hw'
      conv_lhs => rw [← hd.localInverse_right_inv hw']
      exact glue_one hj₁ _
    exact ((hg₁ _).comp _ ((hd.contmdiffOn_localInverse _ hsrc).contMDiffAt
      (hd.localInverse_open_source.mem_nhds hsrc))).congr_of_eventuallyEq heq
  ·
    have hd := hL W₂.W W.W j₂ _ z (closed_range_in W₂).isOpen_compl hz h.2.2.2.1.contMDiffOn
      (h.2.2.2.2.2.1 z) (fun z hz => Glued.bd₂ h z hz)
    have hsrc := hd.localInverse_mem_source
    have heq : glue j₁ j₂ (Glued.cover h) g₁ g₂ =ᶠ[𝓝 (j₂ z)] g₂ ∘ hd.localInverse := by
      filter_upwards [hd.localInverse_open_source.mem_nhds hsrc] with w' hw'
      conv_lhs => rw [← hd.localInverse_right_inv hw']
      exact glue_two hj₁ hj₂ (Glued.seam h hg) _
    exact ((hg₂ _).comp _ ((hd.contmdiffOn_localInverse _ hsrc).contMDiffAt
      (hd.localInverse_open_source.mem_nhds hsrc))).congr_of_eventuallyEq heq

end Associativity

namespace Associativity

variable {n}
variable {M N P : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (ℍ n) N] [IsManifold (𝓑 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]

theorem pres_at {o : TangentOrientation (𝓑 n) M (n + 1)} {o' : TangentOrientation (𝓑 n) N (n + 1)}
    {o'' : TangentOrientation (𝓑 n) P (n + 1)} {f : M → N} {F : N → P} (x : M)
    (hf : o.IsPreservedBy o' f) (hFf : o.IsPreservedBy o'' (F ∘ f))
    (hfd : MDifferentiableAt (𝓑 n) (𝓑 n) f x) (hFd : MDifferentiableAt (𝓑 n) (𝓑 n) F (f x))
    (hinj : Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x))
    (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (f x)))
    (b'' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (F (f x))))
    (hb : ∀ i, b'' i = mfderiv (𝓑 n) (𝓑 n) F (f x) (b i)) :
    (b.orientation = o'.toFun (f x) ↔ b''.orientation = o''.toFun (F (f x))) := by
  let e := LinearEquiv.ofBijective (mfderiv (𝓑 n) (𝓑 n) f x :
    TangentSpace (𝓑 n) x →ₗ[ℝ] TangentSpace (𝓑 n) (f x)) (bij_of_inj _ hinj)
  have hb₀ : ∀ i, (b.map e.symm).map e i = b i := fun i => by simp
  rw [← Module.Basis.eq_of_apply_eq hb₀, ← hf x (b.map e.symm) _ (fun i => rfl)]
  refine hFf x (b.map e.symm) b'' (fun i => ?_)
  rw [hb i, mfderiv_comp_apply x hFd hfd]
  congr 1
  exact (congrArg (fun v => v) (e.apply_symm_apply (b i))).symm

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
variable {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W W' : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W} {j₁' : W₁.W → W'.W} {j₂' : W₂.W → W'.W}

theorem smooth_part (hL : LocalDiffeo.{u} n) (hG : Glued n W₁ W₂ W j₁ j₂)
    (hG' : Glued n W₁ W₂ W' j₁' j₂')
    (b : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞)
    (c₁ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞)
    (c₂ : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞)
    (hb : b.source = univ) (hc₁ : IsCollar n W₁.inclOut c₁) (hc₂ : IsCollar n W₂.inclIn c₂)
    (hbc : ∀ y t, (t ≤ 0 → b (y, t) = j₁ (c₁ (y, hp t))) ∧ (0 ≤ t → b (y, t) = j₂ (c₂ (y, hp t))))
    (b' : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W'.W ∞)
    (c₁' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₁.W ∞)
    (c₂' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₁ × EuclideanHalfSpace 1) W₂.W ∞)
    (hb' : b'.source = univ)
    (hbc' : ∀ y t, (t ≤ 0 → b' (y, t) = j₁' (c₁' (y, hp t))) ∧
      (0 ≤ t → b' (y, t) = j₂' (c₂' (y, hp t))))
    (φ₁ : Diffeomorph (𝓑 n) (𝓑 n) W₁.W W₁.W ∞) (φ₂ : Diffeomorph (𝓑 n) (𝓑 n) W₂.W W₂.W ∞)
    (hg : ∀ y, j₁' (φ₁ (W₁.inclOut y)) = j₂' (φ₂ (W₂.inclIn y))) (ε : ℝ) (hε : 0 < ε)
    (h₁ : ∀ y t, |t| ≤ ε → φ₁ (c₁ (y, hp t)) = c₁' (y, hp t))
    (h₂ : ∀ y t, |t| ≤ ε → φ₂ (c₂ (y, hp t)) = c₂' (y, hp t)) :
    ContMDiff (𝓑 n) (𝓑 n) ∞ (glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂)) :=
  glue_smooth hL hG (hG'.1.comp φ₁.contMDiff) (hG'.2.2.2.1.comp φ₂.contMDiff) hg
    (glue_seam hG b c₁ c₂ hb hc₁ hc₂ hbc hg b' ε hε
    (b'.contMDiffOn_toFun.mono (by rw [hb']; exact subset_univ _))
    (fun y t ht h0 => by rw [(hbc' y t).1 h0, Function.comp_apply, h₁ y t ht.le])
    (fun y t ht h0 => by rw [(hbc' y t).2 h0, Function.comp_apply, h₂ y t ht.le]))

theorem glue_cancel (hG : Glued n W₁ W₂ W j₁ j₂) (hG' : Glued n W₁ W₂ W' j₁' j₂')
    (φ₁ : Diffeomorph (𝓑 n) (𝓑 n) W₁.W W₁.W ∞) (φ₂ : Diffeomorph (𝓑 n) (𝓑 n) W₂.W W₂.W ∞)
    (hg : ∀ y, j₁' (φ₁ (W₁.inclOut y)) = j₂' (φ₂ (W₂.inclIn y)))
    (hg' : ∀ y, j₁ (φ₁.symm (W₁.inclOut y)) = j₂ (φ₂.symm (W₂.inclIn y))) (w : W.W) :
    glue j₁' j₂' (Glued.cover hG') (j₁ ∘ φ₁.symm) (j₂ ∘ φ₂.symm)
      (glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂) w) = w := by
  have i₁ : Function.Injective j₁ := hG.2.1.injective
  have i₂ : Function.Injective j₂ := hG.2.2.2.2.1.injective
  have i₁' : Function.Injective j₁' := hG'.2.1.injective
  have i₂' : Function.Injective j₂' := hG'.2.2.2.2.1.injective
  by_cases hw : w ∈ range j₁
  · obtain ⟨x, rfl⟩ := hw
    rw [glue_one i₁, Function.comp_apply, glue_one i₁', Function.comp_apply,
      φ₁.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := Glued.cover hG w hw
    rw [glue_two i₁ i₂ (Glued.seam hG hg), Function.comp_apply,
      glue_two i₁' i₂' (Glued.seam hG' hg'), Function.comp_apply, φ₂.symm_apply_apply]

end Associativity

namespace Associativity

variable {n}

theorem unique (hL : LocalDiffeo.{u} n) (hB : BicollarNE.{u} n) (hM : Match.{u} n)
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂}
    {W W' : Cobordism Y₀ Y₂} (h : W₁.IsGluing W₂ W) (h' : W₁.IsGluing W₂ W') :
    W.Diffeomorphic W' := by
  obtain ⟨j₁, j₂, hG⟩ := h
  obtain ⟨j₁', j₂', hG'⟩ := h'
  have hG : Glued n W₁ W₂ W j₁ j₂ := hG
  have hG' : Glued n W₁ W₂ W' j₁' j₂' := hG'
  have hs := congrFun hG.2.2.2.2.2.2.2.2.2.2.1
  have hs' := congrFun hG'.2.2.2.2.2.2.2.2.2.2.1
  have key : ∃ (φ₁ : Diffeomorph (𝓑 n) (𝓑 n) W₁.W W₁.W ∞)
      (φ₂ : Diffeomorph (𝓑 n) (𝓑 n) W₂.W W₂.W ∞),
      W₁.orientation.IsPreservedBy W₁.orientation φ₁ ∧
      W₂.orientation.IsPreservedBy W₂.orientation φ₂ ∧
      (∀ y, φ₁ (W₁.inclOut y) = W₁.inclOut y) ∧ (∀ y, φ₂ (W₂.inclIn y) = W₂.inclIn y) ∧
      (∀ y, φ₁ (W₁.inclIn y) = W₁.inclIn y) ∧ (∀ y, φ₂ (W₂.inclOut y) = W₂.inclOut y) ∧
      ContMDiff (𝓑 n) (𝓑 n) ∞ (glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂)) ∧
      ContMDiff (𝓑 n) (𝓑 n) ∞
        (glue j₁' j₂' (Glued.cover hG') (j₁ ∘ φ₁.symm) (j₂ ∘ φ₂.symm)) := by
    by_cases hY : Nonempty Y₁
    · obtain ⟨b, c₁, c₂, hb, hc₁, hc₂, hbc⟩ := hB _ _ _ W₁ W₂ W j₁ j₂ hY hG
      obtain ⟨b', c₁', c₂', hb', hc₁', hc₂', hbc'⟩ := hB _ _ _ W₁ W₂ W' j₁' j₂' hY hG'
      obtain ⟨φ₁, o₁, f₁, ε₁, hε₁, m₁⟩ := hM Y₁ W₁.W W₁.orientation W₁.inclOut c₁ c₁' hc₁ hc₁'
        (range W₁.inclIn)ᶜ (closed_range_in W₁).isOpen_compl
        (fun _ hx => Set.disjoint_right.1 W₁.disjoint_range hx)
      obtain ⟨φ₂, o₂, f₂, ε₂, hε₂, m₂⟩ := hM Y₁ W₂.W W₂.orientation W₂.inclIn c₂ c₂' hc₂ hc₂'
        (range W₂.inclOut)ᶜ (closed_range_out W₂).isOpen_compl
        (fun _ hx => Set.disjoint_left.1 W₂.disjoint_range hx)
      have e₁ : ∀ y, φ₁ (W₁.inclOut y) = W₁.inclOut y := fun y => by
        have := m₁ y 0 (by simp [hε₁.le]); rwa [hp_zero, hc₁.2, hc₁'.2] at this
      have e₂ : ∀ y, φ₂ (W₂.inclIn y) = W₂.inclIn y := fun y => by
        have := m₂ y 0 (by simp [hε₂.le]); rwa [hp_zero, hc₂.2, hc₂'.2] at this
      have e₁' : ∀ y, φ₁.symm (W₁.inclOut y) = W₁.inclOut y := fun y => by
        conv_lhs => rw [← e₁ y]
        exact φ₁.symm_apply_apply _
      have e₂' : ∀ y, φ₂.symm (W₂.inclIn y) = W₂.inclIn y := fun y => by
        conv_lhs => rw [← e₂ y]
        exact φ₂.symm_apply_apply _
      have hg : ∀ y, j₁' (φ₁ (W₁.inclOut y)) = j₂' (φ₂ (W₂.inclIn y)) := fun y => by
        rw [e₁, e₂]; exact hs' y
      have hg' : ∀ y, j₁ (φ₁.symm (W₁.inclOut y)) = j₂ (φ₂.symm (W₂.inclIn y)) := fun y => by
        rw [e₁', e₂']; exact hs y
      have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
      have m₁' : ∀ y t, |t| ≤ min ε₁ ε₂ → φ₁ (c₁ (y, hp t)) = c₁' (y, hp t) :=
        fun y t ht => m₁ y t (ht.trans (min_le_left _ _))
      have m₂' : ∀ y t, |t| ≤ min ε₁ ε₂ → φ₂ (c₂ (y, hp t)) = c₂' (y, hp t) :=
        fun y t ht => m₂ y t (ht.trans (min_le_right _ _))
      have n₁ : ∀ y t, |t| ≤ min ε₁ ε₂ → φ₁.symm (c₁' (y, hp t)) = c₁ (y, hp t) :=
        fun y t ht => by rw [← m₁' y t ht, φ₁.symm_apply_apply]
      have n₂ : ∀ y t, |t| ≤ min ε₁ ε₂ → φ₂.symm (c₂' (y, hp t)) = c₂ (y, hp t) :=
        fun y t ht => by rw [← m₂' y t ht, φ₂.symm_apply_apply]
      have hψ := smooth_part hL hG hG' b c₁ c₂ hb hc₁ hc₂ hbc b' c₁' c₂' hb' hbc' φ₁ φ₂ hg _ hε
        m₁' m₂'
      have hψ' := smooth_part hL hG' hG b' c₁' c₂' hb' hc₁' hc₂' hbc' b c₁ c₂ hb hbc φ₁.symm φ₂.symm
        hg' _ hε n₁ n₂
      exact ⟨φ₁, φ₂, o₁, o₂, e₁, e₂, fun y => f₁ _ (fun h => h ⟨y, rfl⟩),
        fun y => f₂ _ (fun h => h ⟨y, rfl⟩), hψ, hψ'⟩
    · exact ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, pres_id _, pres_id _,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        glue_smooth hL hG (hG'.1.comp (Diffeomorph.refl _ _ _).contMDiff)
          (hG'.2.2.2.1.comp (Diffeomorph.refl _ _ _).contMDiff) hs' (fun y => (hY ⟨y⟩).elim),
        glue_smooth hL hG' (hG.1.comp (Diffeomorph.refl _ _ _).symm.contMDiff)
          (hG.2.2.2.1.comp (Diffeomorph.refl _ _ _).symm.contMDiff) hs
          (fun y => (hY ⟨y⟩).elim)⟩
  obtain ⟨φ₁, φ₂, o₁, o₂, e₁, e₂, f₁, f₂, hψ, hψ'⟩ := key
  have i₁ : Function.Injective j₁ := hG.2.1.injective
  have i₂ : Function.Injective j₂ := hG.2.2.2.2.1.injective
  have e₁' : ∀ y, φ₁.symm (W₁.inclOut y) = W₁.inclOut y := fun y => by
    conv_lhs => rw [← e₁ y]
    exact φ₁.symm_apply_apply _
  have e₂' : ∀ y, φ₂.symm (W₂.inclIn y) = W₂.inclIn y := fun y => by
    conv_lhs => rw [← e₂ y]
    exact φ₂.symm_apply_apply _
  have hg : ∀ y, j₁' (φ₁ (W₁.inclOut y)) = j₂' (φ₂ (W₂.inclIn y)) := fun y => by
    rw [e₁, e₂]; exact hs' y
  have hg' : ∀ y, j₁ (φ₁.symm (W₁.inclOut y)) = j₂ (φ₂.symm (W₂.inclIn y)) := fun y => by
    rw [e₁', e₂']; exact hs y
  have r := glue_cancel hG' hG φ₁.symm φ₂.symm hg' hg
  let Φ : Diffeomorph (𝓑 n) (𝓑 n) W.W W'.W ∞ :=
    { toFun := glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂)
      invFun := glue j₁' j₂' (Glued.cover hG') (j₁ ∘ φ₁.symm) (j₂ ∘ φ₂.symm)
      left_inv := glue_cancel hG hG' φ₁ φ₂ hg hg'
      right_inv := r
      contMDiff_toFun := hψ
      contMDiff_invFun := hψ' }
  have hΦ : ⇑Φ = glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂) := rfl
  refine ⟨Φ, ?_, ?_, ?_⟩
  · rw [hΦ]
    intro w B B'' hB
    by_cases hw : w ∈ range j₁
    · obtain ⟨x, rfl⟩ := hw
      have hc : glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂) ∘ j₁ = j₁' ∘ φ₁ :=
        funext (glue_one i₁)
      refine pres_at x hG.2.2.2.2.2.2.1 ?_ ((hG.1 x).mdifferentiableAt (by simp))
        ((hψ _).mdifferentiableAt (by simp)) (hG.2.2.1 x) B B'' hB
      rw [hc]
      exact pres_comp o₁ hG'.2.2.2.2.2.2.1 (φ₁.mdifferentiable (by simp))
        (fun y => (hG'.1 y).mdifferentiableAt (by simp)) (inj_diffeo φ₁)
    · obtain ⟨z, rfl⟩ := Glued.cover hG w hw
      have hc : glue j₁ j₂ (Glued.cover hG) (j₁' ∘ φ₁) (j₂' ∘ φ₂) ∘ j₂ = j₂' ∘ φ₂ :=
        funext (glue_two i₁ i₂ (Glued.seam hG hg))
      refine pres_at z hG.2.2.2.2.2.2.2.1 ?_ ((hG.2.2.2.1 z).mdifferentiableAt (by simp))
        ((hψ _).mdifferentiableAt (by simp)) (hG.2.2.2.2.2.1 z) B B'' hB
      rw [hc]
      exact pres_comp o₂ hG'.2.2.2.2.2.2.2.1 (φ₂.mdifferentiable (by simp))
        (fun y => (hG'.2.2.2.1 y).mdifferentiableAt (by simp)) (inj_diffeo φ₂)
  · funext y
    rw [hΦ, ← hG.2.2.2.2.2.2.2.2.2.2.2.1, ← hG'.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [Function.comp_apply]
    rw [glue_one i₁, Function.comp_apply, f₁ y]
  · funext y
    rw [hΦ, ← hG.2.2.2.2.2.2.2.2.2.2.2.2, ← hG'.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [Function.comp_apply]
    rw [glue_two i₁ i₂ (Glued.seam hG hg), Function.comp_apply, f₂ y]

end Associativity

namespace Associativity

variable {n}

theorem collar_boundary {Y : ClosedOrientedManifold.{u} n} {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W] {ι : Y → W}
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y × EuclideanHalfSpace 1) W ∞} (hc : IsCollar n ι c)
    (p : Y × EuclideanHalfSpace 1) (hp : c p ∈ (𝓑 n).boundary W) : c p = ι p.1 := by
  have hd : IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ c p :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ c (by rw [hc.1]; trivial)
  have hb : p ∈ (𝓑 n).boundary (Y × EuclideanHalfSpace 1) := (hd.isBoundaryPoint_iff (by simp)).2 hp
  rw [ModelWithCorners.boundary_of_boundaryless_left] at hb
  have h2 : (𝓡∂ 1).IsBoundaryPoint p.2 := hb.2
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at h2
  have h0 : p.2 = 0 := by
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    exact (by simpa [chartAt_self_eq] using h2.symm : _ = (0:ℝ)).trans rfl
  obtain ⟨y, s⟩ := p
  simp only at h0
  subst h0
  exact hc.2 y

end Associativity

namespace Associativity

theorem uniqueP (hL : LocalDiffeo.{u} n) (hB : BicollarNE.{u} n) (hM : Match.{u} n) :
    UniqueP.{u} n :=
  fun h h' => unique hL hB hM h h'

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
variable {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}

theorem push_collar (hL : LocalDiffeo.{u} n) (h : Glued n W₁ W₂ W j₁ j₂) [Nonempty Y₂]
    {c : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₂ × EuclideanHalfSpace 1) W₂.W ∞}
    (hc : IsCollar n W₂.inclOut c) :
    ∃ c' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₂ × EuclideanHalfSpace 1) W.W ∞,
      IsCollar n W.inclOut c' ∧ ∀ p, c' p = j₂ (c p) := by
  classical
  have i₂ : Function.Injective j₂ := h.2.2.2.2.1.injective
  have hsrc : ∀ p, p ∈ c.source := fun p => by rw [hc.1]; trivial
  have ic : Function.Injective c := fun p q hpq => by
    rw [← c.left_inv (hsrc p), ← c.left_inv (hsrc q)]
    exact congrArg _ hpq
  have hoff : ∀ p, c p ∉ range W₂.inclIn := by
    rintro p ⟨y, hy⟩
    have hb : c p ∈ (𝓑 n).boundary W₂.W := by rw [← W₂.range_union]; exact Or.inl ⟨y, hy⟩
    rw [collar_boundary hc p hb] at hy
    exact Set.disjoint_left.1 W₂.disjoint_range ⟨y, hy⟩ ⟨p.1, rfl⟩
  have hd : ∀ p, IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ j₂ (c p) := fun p =>
    hL W₂.W W.W j₂ _ (c p) (closed_range_in W₂).isOpen_compl (hoff p) h.2.2.2.1.contMDiffOn
      (h.2.2.2.2.2.1 _) (fun z hz => Glued.bd₂ h z hz)
  let f : Y₂ × EuclideanHalfSpace 1 → W.W := j₂ ∘ c
  have fi : Function.Injective f := i₂.comp ic
  let g : W.W → Y₂ × EuclideanHalfSpace 1 := fun w =>
    if hw : ∃ p, f p = w then hw.choose else Classical.arbitrary _
  have gf : ∀ p, g (f p) = p := fun p => by
    have hw : ∃ q, f q = f p := ⟨p, rfl⟩
    simp only [g, hw, dite_true]
    exact fi hw.choose_spec
  have loc : ∀ p, ∃ V : Set W.W, IsOpen V ∧ f p ∈ V ∧ V ⊆ range f ∧
      ContMDiffOn (𝓑 n) (𝓑 n) ∞ g V := by
    intro p
    let Ψ := (hd p).localInverse
    refine ⟨Ψ.source ∩ Ψ ⁻¹' c.target, Ψ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Ψ.open_source c.open_target, ⟨(hd p).localInverse_mem_source, ?_⟩, ?_, ?_⟩
    · show Ψ (j₂ (c p)) ∈ c.target
      rw [(hd p).localInverse_left_inv (hd p).localInverse_mem_target]
      exact c.map_source (hsrc p)
    · rintro w ⟨hw, hw'⟩
      refine ⟨c.symm (Ψ w), ?_⟩
      show j₂ (c (c.symm (Ψ w))) = w
      rw [PartialDiffeomorph.symm_toPartialEquiv, c.right_inv hw',
        (hd p).localInverse_right_inv hw]
    · have heq : ∀ w ∈ Ψ.source ∩ Ψ ⁻¹' c.target, g w = c.symm (Ψ w) := by
        rintro w ⟨hw, hw'⟩
        have : f (c.symm (Ψ w)) = w := by
          show j₂ (c (c.symm (Ψ w))) = w
          rw [PartialDiffeomorph.symm_toPartialEquiv, c.right_inv hw',
        (hd p).localInverse_right_inv hw]
        rw [← this, gf]
        exact this.symm ▸ rfl
      refine ContMDiffOn.congr ?_ heq
      exact (c.symm.contMDiffOn_toFun.comp (Ψ.contMDiffOn_toFun.mono inter_subset_left)
        (fun w hw => hw.2))
  let c' : PartialDiffeomorph (𝓑 n) (𝓑 n) (Y₂ × EuclideanHalfSpace 1) W.W ∞ :=
    { toFun := f
      invFun := g
      source := univ
      target := range f
      map_source' := fun p _ => mem_range_self p
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => gf p
      right_inv' := fun w hw => by
        obtain ⟨p, rfl⟩ := hw
        rw [gf]
      open_source := isOpen_univ
      open_target := by
        rw [isOpen_iff_forall_mem_open]
        rintro _ ⟨p, rfl⟩
        obtain ⟨V, hV, hpV, hVf, -⟩ := loc p
        exact ⟨V, hVf, hV, hpV⟩
      contMDiffOn_toFun := (h.2.2.2.1.comp_contMDiffOn
        (c.contMDiffOn_toFun.mono (fun p _ => hsrc p))).mono (subset_univ _)
      contMDiffOn_invFun := by
        rintro _ ⟨p, rfl⟩
        obtain ⟨V, hV, hpV, hVf, hg⟩ := loc p
        exact ((hg _ hpV).contMDiffAt (hV.mem_nhds hpV)).contMDiffWithinAt }
  refine ⟨c', ⟨rfl, fun y => ?_⟩, fun p => rfl⟩
  show j₂ (c (y, 0)) = W.inclOut y
  rw [hc.2 y]
  exact congrFun h.2.2.2.2.2.2.2.2.2.2.2.2 y

end Associativity

namespace Associativity

variable {n}
variable {M N P : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (ℍ n) N] [IsManifold (𝓑 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]


theorem inj_at {f : M → N} {F : N → P} (x : M) (hfd : MDifferentiableAt (𝓑 n) (𝓑 n) f x)
    (hFd : MDifferentiableAt (𝓑 n) (𝓑 n) F (f x))
    (hinj : Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x))
    (hG : Function.Injective (mfderiv (𝓑 n) (𝓑 n) (F ∘ f) x)) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) F (f x)) := by
  intro v w hvw
  obtain ⟨v', rfl⟩ := (bij_of_inj _ hinj).2 v
  obtain ⟨w', rfl⟩ := (bij_of_inj _ hinj).2 w
  congr 1
  apply hG
  rw [mfderiv_comp_apply x hFd hfd, mfderiv_comp_apply x hFd hfd]
  exact hvw

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
variable {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}


theorem glue_inj {X : Type u} [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    [IsManifold (𝓑 n) ∞ X] (h : Glued n W₁ W₂ W j₁ j₂)
    {g₁ : W₁.W → X} {g₂ : W₂.W → X}
    (hg : ∀ y, g₁ (W₁.inclOut y) = g₂ (W₂.inclIn y)) (i₁ : Function.Injective g₁)
    (i₂ : Function.Injective g₂)
    (hx : ∀ x z, g₁ x = g₂ z → ∃ y, x = W₁.inclOut y ∧ z = W₂.inclIn y) :
    Function.Injective (glue j₁ j₂ (Glued.cover h) g₁ g₂) := by
  have k₁ : Function.Injective j₁ := h.2.1.injective
  have k₂ : Function.Injective j₂ := h.2.2.2.2.1.injective
  have hs := congrFun h.2.2.2.2.2.2.2.2.2.2.1
  have e₁ := glue_one (j₂ := j₂) (hc := Glued.cover h) (g₁ := g₁) (g₂ := g₂) k₁
  have e₂ := glue_two (hc := Glued.cover h) k₁ k₂ (Glued.seam h hg)
  have mix : ∀ x z, glue j₁ j₂ (Glued.cover h) g₁ g₂ (j₁ x) =
      glue j₁ j₂ (Glued.cover h) g₁ g₂ (j₂ z) → j₁ x = j₂ z := fun x z hxz => by
    rw [e₁, e₂] at hxz
    obtain ⟨y, rfl, rfl⟩ := hx x z hxz
    exact hs y
  intro w w' hww
  by_cases hw : w ∈ range j₁ <;> by_cases hw' : w' ∈ range j₁
  · obtain ⟨x, rfl⟩ := hw; obtain ⟨x', rfl⟩ := hw'
    rw [e₁, e₁] at hww; rw [i₁ hww]
  · obtain ⟨x, rfl⟩ := hw; obtain ⟨z', rfl⟩ := Glued.cover h w' hw'
    exact mix x z' hww
  · obtain ⟨z, rfl⟩ := Glued.cover h w hw; obtain ⟨x', rfl⟩ := hw'
    exact (mix x' z hww.symm).symm
  · obtain ⟨z, rfl⟩ := Glued.cover h w hw; obtain ⟨z', rfl⟩ := Glued.cover h w' hw'
    rw [e₂, e₂] at hww; rw [i₂ hww]

end Associativity

namespace Associativity

variable {n}
variable {M N P Q : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (ℍ n) N] [IsManifold (𝓑 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (ℍ n) Q] [IsManifold (𝓑 n) ∞ Q]


theorem assoc_imm {f : M → N} {g : N → P} (hf : ContMDiff (𝓑 n) (𝓑 n) ∞ f)
    (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g) (i : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x))
    (i' : ∀ y, Function.Injective (mfderiv (𝓑 n) (𝓑 n) g y)) (x : M) :
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) (g ∘ f) x) := by
  rw [mfderiv_comp x ((hg _).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))]
  exact (i' _).comp (i x)


theorem assoc_pres3 {o : TangentOrientation (𝓑 n) M (n + 1)}
    {o' : TangentOrientation (𝓑 n) N (n + 1)} {o'' : TangentOrientation (𝓑 n) P (n + 1)}
    {o''' : TangentOrientation (𝓑 n) Q (n + 1)} {f : M → N} {g : N → P} {h : P → Q}
    (hf : ContMDiff (𝓑 n) (𝓑 n) ∞ f) (hg : ContMDiff (𝓑 n) (𝓑 n) ∞ g)
    (hh : ContMDiff (𝓑 n) (𝓑 n) ∞ h) (i : ∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x))
    (i' : ∀ y, Function.Injective (mfderiv (𝓑 n) (𝓑 n) g y))
    (pf : o.IsPreservedBy o' f) (pg : o'.IsPreservedBy o'' g) (ph : o''.IsPreservedBy o''' h) :
    o.IsPreservedBy o''' (h ∘ g ∘ f) :=
  pres_comp (pres_comp pf pg (fun x => (hf x).mdifferentiableAt (by simp))
    (fun y => (hg y).mdifferentiableAt (by simp)) i) ph
    (fun x => ((hg.comp hf) x).mdifferentiableAt (by simp))
    (fun y => (hh y).mdifferentiableAt (by simp)) (assoc_imm hf hg i i')

end Associativity

namespace Associativity

variable {n}
variable {Y₀ Y₁ Y₂ Y₃ : ClosedOrientedManifold.{u} n} {A : Cobordism Y₀ Y₁}
  {B : Cobordism Y₁ Y₂} {C : Cobordism Y₂ Y₃} {AB : Cobordism Y₀ Y₂} {BC : Cobordism Y₁ Y₃}
  {L : Cobordism Y₀ Y₃} {a₁ : A.W → AB.W} {b₁ : B.W → AB.W} {l₁ : AB.W → L.W} {l₂ : C.W → L.W}
  {p₁ : B.W → BC.W} {p₂ : C.W → BC.W}

theorem assoc_glued (hG1 : Glued n A B AB a₁ b₁) (hG2 : Glued n AB C L l₁ l₂)
    (hG3 : Glued n B C BC p₁ p₂) (φ : Diffeomorph (𝓑 n) (𝓑 n) AB.W AB.W ∞)
    (ψ : Diffeomorph (𝓑 n) (𝓑 n) C.W C.W ∞)
    (oφ : AB.orientation.IsPreservedBy AB.orientation φ)
    (oψ : C.orientation.IsPreservedBy C.orientation ψ)
    (fφo : ∀ y, φ (AB.inclOut y) = AB.inclOut y) (fφi : ∀ y, φ (AB.inclIn y) = AB.inclIn y)
    (fψi : ∀ y, ψ (C.inclIn y) = C.inclIn y) (fψo : ∀ y, ψ (C.inclOut y) = C.inclOut y)
    (hk : ContMDiff (𝓑 n) (𝓑 n) ∞ (glue p₁ p₂ (Glued.cover hG3) (l₁ ∘ φ ∘ b₁) (l₂ ∘ ψ))) :
    Glued n A BC L (l₁ ∘ φ ∘ a₁) (glue p₁ p₂ (Glued.cover hG3) (l₁ ∘ φ ∘ b₁) (l₂ ∘ ψ)) := by
  obtain ⟨s1₁, e1₁, i1₁, s1₂, e1₂, i1₂, o1₁, o1₂, hu1, -, hs1, hin1, hout1⟩ := id hG1
  obtain ⟨s2₁, e2₁, i2₁, s2₂, e2₂, i2₂, o2₁, o2₂, hu2, -, hs2, hin2, hout2⟩ := id hG2
  obtain ⟨s3₁, e3₁, i3₁, s3₂, e3₂, i3₂, o3₁, o3₂, hu3, -, -, hin3, hout3⟩ := id hG3
  have ho1 : ∀ y, b₁ (B.inclOut y) = AB.inclOut y := congrFun hout1
  have hs1' : ∀ y, a₁ (A.inclOut y) = b₁ (B.inclIn y) := congrFun hs1
  have hs2' : ∀ y, l₁ (AB.inclOut y) = l₂ (C.inclIn y) := congrFun hs2
  set k := glue p₁ p₂ (Glued.cover hG3) (l₁ ∘ φ ∘ b₁) (l₂ ∘ ψ) with hkdef
  have hg : ∀ y, (l₁ ∘ φ ∘ b₁) (B.inclOut y) = (l₂ ∘ ψ) (C.inclIn y) := fun y => by
    simp only [Function.comp_apply]
    rw [ho1 y, fφo, fψi]
    exact hs2' y
  have k₁ : ∀ x, k (p₁ x) = l₁ (φ (b₁ x)) := glue_one e3₁.injective
  have k₂ : ∀ z, k (p₂ z) = l₂ (ψ z) := glue_two e3₁.injective e3₂.injective (Glued.seam hG3 hg)
  have φi : Function.Injective φ := φ.injective
  have ψi : Function.Injective ψ := ψ.injective
  have sφ := φ.contMDiff
  have sψ := ψ.contMDiff
  have sg₁ : ContMDiff (𝓑 n) (𝓑 n) ∞ (l₁ ∘ φ ∘ b₁) := s2₁.comp (sφ.comp s1₂)
  have sg₂ : ContMDiff (𝓑 n) (𝓑 n) ∞ (l₂ ∘ ψ) := s2₂.comp sψ
  have ig₁ := assoc_imm (sφ.comp s1₂) s2₁ (assoc_imm s1₂ sφ i1₂ (inj_diffeo φ)) i2₁
  have ig₂ := assoc_imm sψ s2₂ (inj_diffeo ψ) i2₂
  have hx : ∀ x z, (l₁ ∘ φ ∘ b₁) x = (l₂ ∘ ψ) z → ∃ y, x = B.inclOut y ∧ z = C.inclIn y := by
    intro x z hxz
    obtain ⟨y, hy, hz⟩ := Glued.inter hG2 (x := φ (b₁ x)) (z := ψ z) hxz
    refine ⟨y, e1₂.injective (φi ?_), ψi ?_⟩
    · rw [hy, ho1, fφo]
    · rw [hz, fψi]
  have kinj : Function.Injective k :=
    glue_inj hG3 hg (e2₁.injective.comp (φi.comp e1₂.injective))
      (e2₂.injective.comp ψi) hx
  have ak : ∀ x, x ∈ range A.inclOut ↔ l₁ (φ (a₁ x)) ∈ range k := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨p₁ (B.inclIn y), ?_⟩
      rw [k₁, ← hs1' y]
    · rintro ⟨v, hv⟩
      rcases (show v ∈ range p₁ ∪ range p₂ by rw [hu3]; trivial) with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [k₁] at hv
        obtain ⟨y, rfl, -⟩ := Glued.inter hG1 (φi (e2₁.injective hv)).symm
        exact ⟨y, rfl⟩
      · rw [k₂] at hv
        obtain ⟨y, hy, -⟩ := Glued.inter hG2 hv.symm
        have : a₁ x = b₁ (B.inclOut y) := by
          apply φi
          rw [hy, ho1 y, fφo]
        obtain ⟨y', rfl, -⟩ := Glued.inter hG1 this
        exact ⟨y', rfl⟩
  refine ⟨s2₁.comp (sφ.comp s1₁),
    e2₁.comp (φ.toHomeomorph.isClosedEmbedding.comp e1₁),
    assoc_imm (sφ.comp s1₁) s2₁ (assoc_imm s1₁ sφ i1₁ (inj_diffeo φ)) i2₁,
    hk, hk.continuous.isClosedEmbedding kinj, ?_,
    assoc_pres3 s1₁ sφ s2₁ i1₁ (inj_diffeo φ) o1₁ oφ o2₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ range p₁
    · obtain ⟨x, rfl⟩ := hw
      refine inj_at x ((s3₁ x).mdifferentiableAt (by simp)) ((hk _).mdifferentiableAt (by simp))
        (i3₁ x) ?_
      rw [show k ∘ p₁ = l₁ ∘ φ ∘ b₁ from funext k₁]
      exact ig₁ x
    · obtain ⟨z, rfl⟩ := Glued.cover hG3 w hw
      refine inj_at z ((s3₂ z).mdifferentiableAt (by simp)) ((hk _).mdifferentiableAt (by simp))
        (i3₂ z) ?_
      rw [show k ∘ p₂ = l₂ ∘ ψ from funext k₂]
      exact ig₂ z
  · intro w Bs Bs'' hB
    by_cases hw : w ∈ range p₁
    · obtain ⟨x, rfl⟩ := hw
      refine pres_at x o3₁ ?_ ((s3₁ x).mdifferentiableAt (by simp))
        ((hk _).mdifferentiableAt (by simp)) (i3₁ x) Bs Bs'' hB
      rw [show k ∘ p₁ = l₁ ∘ φ ∘ b₁ from funext k₁]
      exact assoc_pres3 s1₂ sφ s2₁ i1₂ (inj_diffeo φ) o1₂ oφ o2₁
    · obtain ⟨z, rfl⟩ := Glued.cover hG3 w hw
      refine pres_at z o3₂ ?_ ((s3₂ z).mdifferentiableAt (by simp))
        ((hk _).mdifferentiableAt (by simp)) (i3₂ z) Bs Bs'' hB
      rw [show k ∘ p₂ = l₂ ∘ ψ from funext k₂]
      exact pres_comp oψ o2₂ (ψ.mdifferentiable (by simp))
        (fun y => (s2₂ y).mdifferentiableAt (by simp)) (inj_diffeo ψ)
  · refine eq_univ_of_forall fun w => ?_
    rcases (show w ∈ range l₁ ∪ range l₂ by rw [hu2]; trivial) with ⟨v, rfl⟩ | ⟨z, rfl⟩
    · rcases (show φ.symm v ∈ range a₁ ∪ range b₁ by rw [hu1]; trivial) with
        ⟨x, hx⟩ | ⟨x, hx⟩
      · refine Or.inl ⟨x, ?_⟩
        simp only [Function.comp_apply]
        rw [hx, φ.apply_symm_apply]
      · refine Or.inr ⟨p₁ x, ?_⟩
        rw [k₁, hx, φ.apply_symm_apply]
    · refine Or.inr ⟨p₂ (ψ.symm z), ?_⟩
      rw [k₂, ψ.apply_symm_apply]
  · ext w
    constructor
    · rintro ⟨⟨x, rfl⟩, hk'⟩
      obtain ⟨y, rfl⟩ := (ak x).2 hk'
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨mem_range_self _, (ak _).1 (mem_range_self y)⟩
  · funext y
    simp only [Function.comp_apply]
    rw [← hin3, Function.comp_apply, k₁, ← hs1' y]
  · funext y
    simp only [Function.comp_apply]
    rw [show a₁ (A.inclIn y) = AB.inclIn y from congrFun hin1 y, fφi]
    exact congrFun hin2 y
  · funext y
    rw [← hout3]
    simp only [Function.comp_apply]
    rw [k₂, fψo]
    exact congrFun hout2 y

theorem assoc_key (hL : LocalDiffeo.{u} n) (hB : BicollarNE.{u} n) (hM : Match.{u} n)
    (hG1 : Glued n A B AB a₁ b₁) (hG2 : Glued n AB C L l₁ l₂) (hG3 : Glued n B C BC p₁ p₂) :
    ∃ (φ : Diffeomorph (𝓑 n) (𝓑 n) AB.W AB.W ∞) (ψ : Diffeomorph (𝓑 n) (𝓑 n) C.W C.W ∞),
      AB.orientation.IsPreservedBy AB.orientation φ ∧
      C.orientation.IsPreservedBy C.orientation ψ ∧
      (∀ y, φ (AB.inclOut y) = AB.inclOut y) ∧ (∀ y, φ (AB.inclIn y) = AB.inclIn y) ∧
      (∀ y, ψ (C.inclIn y) = C.inclIn y) ∧ (∀ y, ψ (C.inclOut y) = C.inclOut y) ∧
      ContMDiff (𝓑 n) (𝓑 n) ∞ (glue p₁ p₂ (Glued.cover hG3) (l₁ ∘ φ ∘ b₁) (l₂ ∘ ψ)) := by
  obtain ⟨-, -, -, s1₂, -, -, -, -, -, -, -, -, -⟩ := id hG1
  obtain ⟨s2₁, -, -, s2₂, -, -, -, -, -, -, hs2, -, -⟩ := id hG2
  have ho1 : ∀ y, b₁ (B.inclOut y) = AB.inclOut y := congrFun hG1.2.2.2.2.2.2.2.2.2.2.2.2
  have hs2' : ∀ y, l₁ (AB.inclOut y) = l₂ (C.inclIn y) := congrFun hs2
  by_cases hY : Nonempty Y₂
  · obtain ⟨β, cB, cC, hβ, hcB, hcC, hβc⟩ := hB _ _ _ B C BC p₁ p₂ hY hG3
    obtain ⟨μ, dAB, dC, hμ, hdAB, hdC, hμc⟩ := hB _ _ _ AB C L l₁ l₂ hY hG2
    obtain ⟨e, he, hef⟩ := push_collar hL hG1 hcB
    obtain ⟨φ, oφ, fφ, ε₁, hε₁, mφ⟩ := hM Y₂ AB.W AB.orientation AB.inclOut e dAB he hdAB
      (range AB.inclIn)ᶜ (closed_range_in AB).isOpen_compl
      (fun _ hx => Set.disjoint_right.1 AB.disjoint_range hx)
    obtain ⟨ψ, oψ, fψ, ε₂, hε₂, mψ⟩ := hM Y₂ C.W C.orientation C.inclIn cC dC hcC hdC
      (range C.inclOut)ᶜ (closed_range_out C).isOpen_compl
      (fun _ hx => Set.disjoint_left.1 C.disjoint_range hx)
    have fφo : ∀ y, φ (AB.inclOut y) = AB.inclOut y := fun y => by
      have := mφ y 0 (by simp [hε₁.le]); rwa [hp_zero, he.2, hdAB.2] at this
    have fψi : ∀ y, ψ (C.inclIn y) = C.inclIn y := fun y => by
      have := mψ y 0 (by simp [hε₂.le]); rwa [hp_zero, hcC.2, hdC.2] at this
    have hg : ∀ y, (l₁ ∘ φ ∘ b₁) (B.inclOut y) = (l₂ ∘ ψ) (C.inclIn y) := fun y => by
      simp only [Function.comp_apply]
      rw [ho1 y, fφo, fψi]
      exact hs2' y
    have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    refine ⟨φ, ψ, oφ, oψ, fφo, fun y => fφ _ (fun h => h ⟨y, rfl⟩), fψi,
      fun y => fψ _ (fun h => h ⟨y, rfl⟩), ?_⟩
    refine glue_smooth hL hG3 (s2₁.comp (φ.contMDiff.comp s1₂)) (s2₂.comp ψ.contMDiff) hg
      (glue_seam hG3 β cB cC hβ hcB hcC hβc hg μ _ hε
        (μ.contMDiffOn_toFun.mono (by rw [hμ]; exact subset_univ _)) ?_ ?_)
    · intro y t ht h0
      rw [(hμc y t).1 h0, Function.comp_apply, Function.comp_apply, ← hef,
        mφ y t (ht.le.trans (min_le_left _ _))]
    · intro y t ht h0
      rw [(hμc y t).2 h0, Function.comp_apply, mψ y t (ht.le.trans (min_le_right _ _))]
  · have hg : ∀ y, (l₁ ∘ (Diffeomorph.refl (𝓑 n) AB.W ∞) ∘ b₁) (B.inclOut y) =
        (l₂ ∘ (Diffeomorph.refl (𝓑 n) C.W ∞)) (C.inclIn y) := fun y => (hY ⟨y⟩).elim
    exact ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, pres_id _, pres_id _,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      glue_smooth hL hG3 (s2₁.comp ((Diffeomorph.refl _ _ _).contMDiff.comp s1₂))
        (s2₂.comp (Diffeomorph.refl _ _ _).contMDiff) hg (fun y => (hY ⟨y⟩).elim)⟩

end Associativity

theorem assoc : LocalDiffeo.{u} n → BicollarNE.{u} n → Match.{u} n → Associativity.AssocP.{u} n :=
    by
  intro hL hB hM Y₀ Y₁ Y₂ Y₃ A B C AB BC L R h1 h2 h3 h4
  obtain ⟨a₁, b₁, hG1⟩ := h1
  obtain ⟨l₁, l₂, hG2⟩ := h2
  obtain ⟨p₁, p₂, hG3⟩ := h3
  obtain ⟨φ, ψ, oφ, oψ, f₁, f₂, f₃, f₄, hk⟩ := Associativity.assoc_key hL hB hM hG1 hG2 hG3
  exact Associativity.unique hL hB hM ⟨_, _,
      Associativity.assoc_glued hG1 hG2 hG3 φ ψ oφ oψ f₁ f₂ f₃ f₄ hk⟩ h4

end BordismConstruction
