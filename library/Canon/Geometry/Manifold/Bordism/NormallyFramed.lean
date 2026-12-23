import Canon.Geometry.Manifold.Bordism.FramedTwo
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct


open Set Bundle
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ν α : Type} [Fintype ν] [Fintype α]

namespace Bordism

inductive BoundarySide
  | incoming
  | outgoing
  deriving DecidableEq

def BoundarySide.arrowSign : BoundarySide → ℝ
  | .incoming => 1
  | .outgoing => -1

end Bordism

namespace Bundle.Framing


section Plumbing

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]


theorem continuous_linearEquiv_symm (φ : ∀ x, V x ≃ₗ[ℝ] F)
    (hφ : Continuous fun p : TotalSpace F V => φ p.proj p.2) :
    Continuous fun q : B × F => (⟨q.1, (φ q.1).symm q.2⟩ : TotalSpace F V) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  let e := trivializationAt F V q₀.1
  have h₀ : q₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀.1
  let A : B → F →L[ℝ] F := fun x =>
    LinearMap.toContinuousLinearMap ((φ x).toLinearMap ∘ₗ e.symmₗ ℝ x)
  have hA : ContinuousOn A e.baseSet := by
    refine continuousOn_clm_apply.2 fun y => ?_
    refine (hφ.comp_continuousOn (e.continuousOn_symm.comp (continuousOn_id.prodMk
      continuousOn_const) fun x hx => ⟨hx, mem_univ y⟩)).congr fun x hx => by
      change φ x (e.symmₗ ℝ x y) = φ x (e.symm x y)
      rw [Trivialization.symmₗ_apply (R := ℝ) e hx]
  let A₀ : F ≃L[ℝ] F :=
    ((e.linearEquivAt ℝ q₀.1 h₀).symm.trans (φ q₀.1)).toContinuousLinearEquiv
  have hAx : ∀ x (hx : x ∈ e.baseSet), (((e.linearEquivAt ℝ x hx).symm.trans
      (φ x)).toContinuousLinearEquiv : F →L[ℝ] F) = A x := fun x hx => by
    ext y; change φ x (e.symm x y) = φ x (e.symmₗ ℝ x y)
    rw [Trivialization.symmₗ_apply (R := ℝ) e hx]
  have hA₀ : (A₀ : F →L[ℝ] F) = A q₀.1 := hAx _ h₀
  have hinv : ContinuousAt (fun q : B × F => (A q.1).inverse q.2) q₀ := by
    refine ContinuousAt.clm_apply ?_ continuousAt_snd
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun q : B × F => A q.1) ?_ ?_
    · rw [← hA₀]; exact (contDiffAt_map_inverse (n := 0) A₀).continuousAt
    · exact (hA.continuousAt (e.open_baseSet.mem_nhds h₀)).comp continuousAt_fst
  have hG : ContinuousAt (fun q : B × F =>
      (⟨q.1, e.symm q.1 ((A q.1).inverse q.2)⟩ : TotalSpace F V)) q₀ :=
    (e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds h₀)
      Filter.univ_mem)).comp (f := fun q : B × F => (q.1, (A q.1).inverse q.2))
      (continuousAt_fst.prodMk hinv)
  refine hG.congr (Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds h₀)) fun q (hq : q.1 ∈ e.baseSet) => ?_)
  let Aq : F ≃L[ℝ] F :=
    ((e.linearEquivAt ℝ q.1 hq).symm.trans (φ q.1)).toContinuousLinearEquiv
  have hAq : (Aq : F →L[ℝ] F) = A q.1 := hAx _ hq
  change TotalSpace.mk q.1 (e.symm q.1 ((A q.1).inverse q.2)) = TotalSpace.mk q.1 _
  rw [← hAq, ContinuousLinearMap.inverse_equiv]
  exact congrArg _ (e.symm_apply_apply_mk hq _)


def ofLinearEquiv (φ : ∀ x, V x ≃ₗ[ℝ] F)
    (hφ : Continuous fun p : TotalSpace F V => φ p.proj p.2) : Bundle.Framing ℝ F V :=
  ofHomeomorph
    { toFun := fun p => (p.proj, φ p.proj p.2)
      invFun := fun q => ⟨q.1, (φ q.1).symm q.2⟩
      left_inv := fun p => by simp only [LinearEquiv.symm_apply_apply]
      right_inv := fun q => by simp only [LinearEquiv.apply_symm_apply]
      continuous_toFun := (FiberBundle.continuous_proj F V).prodMk hφ
      continuous_invFun := continuous_linearEquiv_symm φ hφ }
    (fun _ => rfl) fun x => (φ x).toLinearMap.isLinear

end Plumbing

end Bundle.Framing

namespace Manifold

def mfderivVec (I : ModelWithCorners ℝ E H) (g : M → α → ℝ) (x : M) :
    E →L[ℝ] α → ℝ :=
  mfderiv I 𝓘(ℝ, α → ℝ) g x

variable (I M ν α) in
/-- A normally framed immersion of the smooth manifold `M` into `ℝ^α`: a smooth map `toFun`
whose derivative is injective at every point, with a normal framing, given by
`|ν| = |α| - dim M` smooth maps `normalFrame i : M → ℝ^α` that at every point are linearly
independent and orthogonal to the image of the derivative.

Convention: the normal bundle is the orthogonal complement of the tangent spaces for the
standard inner product of `ℝ^α`, and `normalFrame` is the frame carried to the standard basis
by the trivialisation: the inverse trivialisation is `(x, a) ↦ ∑ i, a i • normalFrame i x`.

See more: dsps-dualizable-tensor-categories p.22 -/
structure NormallyFramedImmersion [IsManifold I ∞ M] where
  toFun : M → α → ℝ
  contMDiff_toFun : ContMDiff I 𝓘(ℝ, α → ℝ) ∞ toFun
  injective_mfderiv : ∀ x, Function.Injective (mfderivVec I toFun x)
  finrank_add_card : Module.finrank ℝ E + Fintype.card ν = Fintype.card α
  normalFrame : ν → M → α → ℝ
  contMDiff_normalFrame : ∀ i, ContMDiff I 𝓘(ℝ, α → ℝ) ∞ (normalFrame i)
  normalFrame_dotProduct : ∀ x i (v : E), normalFrame i x ⬝ᵥ mfderivVec I toFun x v = 0
  linearIndependent_normalFrame : ∀ x, LinearIndependent ℝ fun i => normalFrame i x

namespace DFraming

variable [IsManifold I 1 M]


section Plumbing


omit [FiniteDimensional ℝ E] in
theorem continuous_totalSpace_fst_snd {d : ℕ} :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin d) × E)
      (Trivial M (EuclideanSpace ℝ (Fin d)) ×ᵇ TangentSpace I (M := M)) => p.2.1) ∧
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin d) × E)
      (Trivial M (EuclideanSpace ℝ (Fin d)) ×ᵇ TangentSpace I (M := M)) =>
        (⟨p.proj, p.2.2⟩ : TangentBundle I M)) := by
  have hd := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin d))
    (Trivial M (EuclideanSpace ℝ (Fin d))) E (TangentSpace I)).continuous
  exact ⟨continuous_snd.comp ((Trivial.homeomorphProd _ _).continuous.comp
    (continuous_fst.comp hd)), continuous_snd.comp hd⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_totalSpace_mk {d : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → TotalSpace (EuclideanSpace ℝ (Fin d) × E)
      (Trivial M (EuclideanSpace ℝ (Fin d)) ×ᵇ TangentSpace I (M := M))}
    (h₁ : Continuous fun z => (g z).proj) (h₂ : Continuous fun z => (g z).2.1)
    (h₃ : Continuous fun z => (⟨(g z).proj, (g z).2.2⟩ : TangentBundle I M)) : Continuous g :=
  (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin d))
    (Trivial M (EuclideanSpace ℝ (Fin d))) E (TangentSpace I)).continuous_iff.2
    (((Trivial.homeomorphProd _ _).symm.continuous.comp (h₁.prodMk h₂)).prodMk h₃)

end Plumbing

def finSplit (k m n : ℕ) (h₁ : k ≤ m) (h₂ : m ≤ n) :
    EuclideanSpace ℝ (Fin (n - k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m - k)) × EuclideanSpace ℝ (Fin (n - m)) :=
  ((EuclideanSpace.equiv (Fin (n - k)) ℝ).toLinearEquiv ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr (by omega))) ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ ≪≫ₗ
    ((EuclideanSpace.equiv _ ℝ).toLinearEquiv.symm.prodCongr
      (EuclideanSpace.equiv _ ℝ).toLinearEquiv.symm)).toContinuousLinearEquiv

def fibre {m : ℕ} (τ : DFraming I M m) (x : M) :
    (EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E)) × E) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E)) × E) :=
  haveI := τ.toFraming.isLinear
  τ.toFraming.toTrivialization.linearEquivAt ℝ x (by rw [τ.toFraming.baseSet_eq_univ]; trivial)

/-- The stabilisation of an `m`-framing `τ` of `M` to an `n`-framing, for `m ≤ n`: fibrewise
it is `τ ⊕ id` on `(ℝ^{m-k} ⊕ T_xM) ⊕ ℝ^{n-m}`, where `ℝ^{n-k}` is split by `finSplit` into its
first `m - k` and its last `n - m` coordinates.

See more: dsps-dualizable-tensor-categories p.23 -/
def stabilize {m : ℕ} (τ : DFraming I M m) (n : ℕ) (h : m ≤ n) : DFraming I M n where
  finrank_le := τ.finrank_le.trans h
  toFraming := Bundle.Framing.ofLinearEquiv
    (fun x =>
      let P := ((finSplit _ m n τ.finrank_le h).toLinearEquiv.prodCongr
          (LinearEquiv.refl ℝ E)) ≪≫ₗ
        LinearEquiv.prodAssoc ℝ _ _ _ ≪≫ₗ
        (LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.prodComm ℝ _ _) ≪≫ₗ
        (LinearEquiv.prodAssoc ℝ _ _ _).symm
      P ≪≫ₗ (τ.fibre x).prodCongr (LinearEquiv.refl ℝ _) ≪≫ₗ P.symm) (by
    obtain ⟨h₂, h₃⟩ := continuous_totalSpace_fst_snd (I := I) (M := M)
      (d := n - Module.finrank ℝ E)
    have hs := (finSplit _ m n τ.finrank_le h).continuous.comp h₂
    have hg := continuous_totalSpace_mk (I := I) (d := m - Module.finrank ℝ E)
      (g := fun p : TotalSpace (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E)) × E)
        (Trivial M (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E))) ×ᵇ
          TangentSpace I (M := M)) =>
          ⟨p.proj, ((finSplit _ m n τ.finrank_le h p.2.1).1, p.2.2)⟩)
      (FiberBundle.continuous_proj _ _) ((continuous_fst.comp hs).congr fun _ => rfl) h₃
    have hτ := (Bundle.Framing.continuous_toTrivialization τ.toFraming).comp hg
    exact (((finSplit _ m n τ.finrank_le h).symm.continuous.comp
      ((continuous_fst.comp (continuous_snd.comp hτ)).prodMk (continuous_snd.comp hs))).prodMk
      (continuous_snd.comp (continuous_snd.comp hτ))).congr fun p => rfl)

end DFraming

namespace NormallyFramedImmersion

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] in
theorem injective_coprod_mfderivVec (f : NormallyFramedImmersion I M ν α) (x : M) :
    Function.Injective ((Fintype.linearCombination ℝ fun i => f.normalFrame i x).coprod
      (mfderivVec I f.toFun x : E →ₗ[ℝ] α → ℝ)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, v⟩ h
  have hw : ∑ i, a i • f.normalFrame i x = mfderivVec I f.toFun x (-v) := by
    rw [map_neg, eq_neg_iff_add_eq_zero]; exact h
  have h0 : ∑ i, a i • f.normalFrame i x = 0 := by
    rw [← dotProduct_self_eq_zero]; nth_rw 2 [hw]
    simp only [sum_dotProduct, smul_dotProduct, f.normalFrame_dotProduct, smul_zero,
      Finset.sum_const_zero]
  have hv : v = 0 :=
    f.injective_mfderiv x (by rw [map_zero, ← neg_eq_zero, ← map_neg, ← hw, h0])
  exact Prod.ext
    (funext (Fintype.linearIndependent_iff.1 (f.linearIndependent_normalFrame x) a h0)) hv

def blackboardFrame (f : NormallyFramedImmersion I M ν α) (x : M) :
    ((ν → ℝ) × E) ≃L[ℝ] (α → ℝ) :=
  (LinearEquiv.ofBijective
    ((Fintype.linearCombination ℝ fun i => f.normalFrame i x).coprod
      (mfderivVec I f.toFun x : E →ₗ[ℝ] α → ℝ))
    ⟨f.injective_coprod_mfderivVec x,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, ← f.finrank_add_card, add_comm])).1
        (f.injective_coprod_mfderivVec x)⟩).toContinuousLinearEquiv

def reindexFrame {n : ℕ} (σ : ν ≃ Fin n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (ν → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).trans
    (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv

def toDFraming (f : NormallyFramedImmersion I M ν α)
    (e : (α → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card α - Module.finrank ℝ E)) × E)
    (σ : ν ≃ Fin (Fintype.card α - Module.finrank ℝ E)) :
    DFraming I M (Fintype.card α) where
  finrank_le := f.finrank_add_card ▸ Nat.le_add_right _ _
  toFraming := Bundle.Framing.ofLinearEquiv
    (fun x => (((reindexFrame σ).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ E)).trans
      (f.blackboardFrame x).toLinearEquiv).trans e.toLinearEquiv) (by
    refine e.continuous.comp ?_
    obtain ⟨h₂, h₃⟩ := DFraming.continuous_totalSpace_fst_snd (I := I) (M := M)
      (d := Fintype.card α - Module.finrank ℝ E)
    have hv := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, α → ℝ)).continuous.comp
        ((ContMDiff.continuous_tangentMap f.contMDiff_toFun (by simp)).comp h₃))
    refine (continuous_finsetSum _ fun i _ => ?_).add hv
    exact ((continuous_apply i).comp ((reindexFrame σ).continuous.comp h₂)).smul
      ((f.contMDiff_normalFrame i).continuous.comp (FiberBundle.continuous_proj _ _)))

theorem card_sub_finrank (n k : ℕ) :
    n - k = Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
  rw [Fintype.card_fin, finrank_euclideanSpace_fin]

def standardSplit (n k : ℕ) (h : k ≤ n) :
    (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) ×
        EuclideanSpace ℝ (Fin k) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.sub_zero n))).toContinuousLinearEquiv.trans
    ((EuclideanSpace.equiv (Fin (n - 0)) ℝ).symm.trans
      ((DFraming.finSplit 0 k n (Nat.zero_le k) h).trans
        ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
          (ContinuousLinearEquiv.prodCongr
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (finCongr (card_sub_finrank n k))).toContinuousLinearEquiv
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (finCongr (Nat.sub_zero k))).toContinuousLinearEquiv))))

/-- The `n`-framing of `M` induced by a normally framed immersion `f` into `ℝ^n`: at `x` it
sends `(a, v)` in `ℝ^{n-k} ⊕ T_xM` to the vector `dι_x v + ∑ j, a j • normalFrame j x` of `ℝ^n`,
whose first `k` coordinates are read in the tangent summand of the model fibre and whose last
`n - k` coordinates in the other summand (`standardSplit`).

Convention: `ℝ^n` is read as `ℝ^{n-k} × ℝ^k` with its first `k` coordinates in the tangent
summand and its last `n - k` in the trivial summand, so that the standard inclusion `ℝ^k ⊂ ℝ^n`
framed by `e_{k+1}, …, e_n` induces the identity framing.

See more: dsps-dualizable-tensor-categories p.22 -/
def toDFramingStd {k n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (n - k)) (Fin n)) :
    DFraming I M (Fintype.card (Fin n)) :=
  f.toDFraming (standardSplit n k (by
      have h := f.finrank_add_card
      simp only [finrank_euclideanSpace, Fintype.card_fin] at h
      omega))
    (finCongr (card_sub_finrank n k))

def stabilizeInclusion (α β : Type) [Fintype α] : (α → ℝ) →L[ℝ] (α ⊕ β → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Sum.elim v 0
      map_add' := fun v w => by
        ext (i | i) <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply, add_zero]
      map_smul' := fun c v => by
        ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul, mul_zero] }

omit [FiniteDimensional ℝ E] in
theorem mfderivVec_stabilizeInclusion_comp (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] (x : M) :
    mfderivVec I (stabilizeInclusion α β ∘ f.toFun) x =
      (stabilizeInclusion α β).comp (mfderivVec I f.toFun x) := by
  unfold mfderivVec; rw [mfderiv_comp x (stabilizeInclusion α β).mdifferentiableAt
    (f.contMDiff_toFun.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]; rfl

omit [FiniteDimensional ℝ E] in
theorem stabilize_injective_mfderiv (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] (x : M) :
    Function.Injective (mfderivVec I (stabilizeInclusion α β ∘ f.toFun) x) := by
  rw [f.mfderivVec_stabilizeInclusion_comp, ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp (fun v w h => ?_) (f.injective_mfderiv x)
  simpa only [stabilizeInclusion, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Sum.elim_inl] using
    congrArg (fun u : α ⊕ β → ℝ => fun a => u (.inl a)) h

omit [FiniteDimensional ℝ E] in
theorem stabilize_normalFrame_dotProduct (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] [DecidableEq β] (x : M) (i : ν ⊕ β) (v : E) :
    Sum.elim (fun i x => stabilizeInclusion α β (f.normalFrame i x))
        (fun b _ => Sum.elim 0 (Pi.single b 1)) i x ⬝ᵥ
      mfderivVec I (stabilizeInclusion α β ∘ f.toFun) x v = 0 := by
  rw [f.mfderivVec_stabilizeInclusion_comp]
  rcases i with i | b <;>
    simp only [stabilizeInclusion, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.comp_apply,
      sumElim_dotProduct_sumElim, f.normalFrame_dotProduct, zero_dotProduct, dotProduct_zero,
      add_zero]

omit [FiniteDimensional ℝ E] in
theorem stabilize_linearIndependent (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] [DecidableEq β] (x : M) :
    LinearIndependent ℝ fun i : ν ⊕ β =>
      Sum.elim (fun i x => stabilizeInclusion α β (f.normalFrame i x))
        (fun b _ => Sum.elim 0 (Pi.single b 1)) i x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hr : ∀ b, g (.inr b) = 0 := fun b => by
    simpa only [stabilizeInclusion, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.single_apply,
      mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_add] using
      congrFun hg (.inr b)
  have hl := Fintype.linearIndependent_iff.1 (f.linearIndependent_normalFrame x) (g ∘ .inl)
    (funext fun a => by
      simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, stabilizeInclusion, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl, hr, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero] using congrFun hg (.inl a))
  rintro (i | b); exacts [hl i, hr b]

/-- The stabilisation of a normally framed immersion into `ℝ^α` to one into `ℝ^(α ⊕ β)`: the
immersion is followed by the inclusion `ℝ^α → ℝ^(α ⊕ β)`, and the normal frame is extended by
the new coordinate vectors `e_b`, `b : β`.

See more: dsps-dualizable-tensor-categories p.23 -/
def stabilize (f : NormallyFramedImmersion I M ν α) (β : Type) [Fintype β] [DecidableEq β] :
    NormallyFramedImmersion I M (ν ⊕ β) (α ⊕ β) where
  toFun := stabilizeInclusion α β ∘ f.toFun
  contMDiff_toFun := (stabilizeInclusion α β).contMDiff.comp f.contMDiff_toFun
  injective_mfderiv := f.stabilize_injective_mfderiv β
  finrank_add_card := by rw [Fintype.card_sum, Fintype.card_sum, ← add_assoc, f.finrank_add_card]
  normalFrame := Sum.elim (fun i x => stabilizeInclusion α β (f.normalFrame i x))
    fun b _ => Sum.elim 0 (Pi.single b 1)
  contMDiff_normalFrame := by
    rintro (i | b)
    exacts [(stabilizeInclusion α β).contMDiff.comp (f.contMDiff_normalFrame i),
      contMDiff_const]
  normalFrame_dotProduct := f.stabilize_normalFrame_dotProduct β
  linearIndependent_normalFrame := f.stabilize_linearIndependent β

variable (I' N) in
structure BoundaryPiece (f : NormallyFramedImmersion I M ν α) where
  toFun : N → M
  contMDiff_toFun : ContMDiff I' I ∞ toFun
  injective_mfderiv : ∀ y, Function.Injective (mfderiv I' I toFun y)
  injective_toFun : Function.Injective toFun
  mem_boundary : ∀ y, toFun y ∈ I.boundary M
  finrank_add_one : Module.finrank ℝ E' + 1 = Module.finrank ℝ E
  inwardNormal : N → E
  inwardNormal_ne_zero : ∀ y, inwardNormal y ≠ 0
  hasMFDerivWithinAt_curve : ∀ y, ∃ γ : ℝ → M, γ 0 = toFun y ∧
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (inwardNormal y))
  contMDiff_inwardNormal :
    ContMDiff I' 𝓘(ℝ, α → ℝ) ∞ fun y => mfderivVec I f.toFun (toFun y) (inwardNormal y)
  inwardNormal_dotProduct : ∀ y w, mfderivVec I f.toFun (toFun y) (inwardNormal y) ⬝ᵥ
    mfderivVec I f.toFun (toFun y) (mfderiv I' I toFun y w) = 0

def BoundaryPiece.arrow {f : NormallyFramedImmersion I M ν α} (b : f.BoundaryPiece I' N)
    (side : Bordism.BoundarySide) (y : N) : α → ℝ :=
  mfderivVec I f.toFun (b.toFun y) (side.arrowSign • b.inwardNormal y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
theorem mfderivVec_comp_boundaryPiece (f : NormallyFramedImmersion I M ν α)
    (b : f.BoundaryPiece I' N) (y : N) :
    mfderivVec I' (f.toFun ∘ b.toFun) y =
      (mfderivVec I f.toFun (b.toFun y)).comp (mfderiv I' I b.toFun y) :=
  mfderiv_comp y (f.contMDiff_toFun.mdifferentiableAt (by simp))
    (b.contMDiff_toFun.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
theorem restrictBoundary_injective_mfderiv (f : NormallyFramedImmersion I M ν α)
    (b : f.BoundaryPiece I' N) (y : N) :
    Function.Injective (mfderivVec I' (f.toFun ∘ b.toFun) y) := by
  rw [f.mfderivVec_comp_boundaryPiece b]
  exact (f.injective_mfderiv _).comp (b.injective_mfderiv y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
theorem restrictBoundary_normalFrame_dotProduct (f : NormallyFramedImmersion I M ν α)
    (b : f.BoundaryPiece I' N) (side : Bordism.BoundarySide) (y : N) (o : Option ν) (w : E') :
    (o.elim (b.arrow side y) fun i => f.normalFrame i (b.toFun y)) ⬝ᵥ
      mfderivVec I' (f.toFun ∘ b.toFun) y w = 0 := by
  rw [f.mfderivVec_comp_boundaryPiece b]
  rcases o with _ | i
  · simp only [Option.elim, BoundaryPiece.arrow, map_smul, smul_dotProduct]
    exact (congrArg (side.arrowSign • ·) (b.inwardNormal_dotProduct y w)).trans (smul_zero _)
  · exact f.normalFrame_dotProduct _ i _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] in
theorem restrictBoundary_linearIndependent (f : NormallyFramedImmersion I M ν α)
    (b : f.BoundaryPiece I' N) (side : Bordism.BoundarySide) (y : N) :
    LinearIndependent ℝ fun o : Option ν =>
      o.elim (b.arrow side y) fun i => f.normalFrame i (b.toFun y) := by
  rw [linearIndependent_option]
  refine ⟨f.linearIndependent_normalFrame _, fun h => ?_⟩
  have h0 : ∀ u ∈ Submodule.span ℝ (range fun i => f.normalFrame i (b.toFun y)),
      u ⬝ᵥ b.arrow side y = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact f.normalFrame_dotProduct _ i _
    | zero => exact zero_dotProduct _
    | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
    | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
  have hs : side.arrowSign ≠ 0 := by cases side <;> norm_num [Bordism.BoundarySide.arrowSign]
  exact smul_ne_zero hs (b.inwardNormal_ne_zero y)
    (f.injective_mfderiv _ (by rw [map_zero]; exact dotProduct_self_eq_zero.1 (h0 _ h)))

def restrictBoundary (f : NormallyFramedImmersion I M ν α) (b : f.BoundaryPiece I' N)
    (side : Bordism.BoundarySide) : NormallyFramedImmersion I' N (Option ν) α where
  toFun := f.toFun ∘ b.toFun
  contMDiff_toFun := f.contMDiff_toFun.comp b.contMDiff_toFun
  injective_mfderiv := f.restrictBoundary_injective_mfderiv b
  finrank_add_card := by
    rw [Fintype.card_option, add_comm (Fintype.card ν), ← add_assoc, b.finrank_add_one,
      f.finrank_add_card]
  normalFrame o y := o.elim (b.arrow side y) fun i => f.normalFrame i (b.toFun y)
  contMDiff_normalFrame := by
    rintro (_ | i)
    · simp only [Option.elim, BoundaryPiece.arrow, map_smul]
      exact (contMDiff_const (I := I') (I' := 𝓘(ℝ, ℝ)) (c := side.arrowSign)).smul
        b.contMDiff_inwardNormal
    · exact (f.contMDiff_normalFrame i).comp b.contMDiff_toFun
  normalFrame_dotProduct := f.restrictBoundary_normalFrame_dotProduct b side
  linearIndependent_normalFrame := f.restrictBoundary_linearIndependent b side

theorem framedPoint_injective_mfderiv (x : Fin 0 → ℝ) :
    Function.Injective
      (mfderivVec 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : α → ℝ)) x) :=
  fun v w _ => Subsingleton.elim (α := Fin 0 → ℝ) v w

theorem framedPoint_normalFrame_dotProduct (B : Module.Basis α ℝ (α → ℝ)) (x : Fin 0 → ℝ)
    (i : α) (v : Fin 0 → ℝ) :
    B i ⬝ᵥ mfderivVec 𝓘(ℝ, Fin 0 → ℝ) (fun _ : Fin 0 → ℝ => (0 : α → ℝ)) x v = 0 := by
  rw [Subsingleton.elim (α := Fin 0 → ℝ) v 0, map_zero, dotProduct_zero]

def framedPoint (B : Module.Basis α ℝ (α → ℝ)) :
    NormallyFramedImmersion 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) α α where
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  injective_mfderiv := framedPoint_injective_mfderiv
  finrank_add_card := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero, zero_add]
  normalFrame i _ := B i
  contMDiff_normalFrame _ := contMDiff_const
  normalFrame_dotProduct := framedPoint_normalFrame_dotProduct B
  linearIndependent_normalFrame _ := B.linearIndependent

def posPoint : NormallyFramedImmersion 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Fin 2) (Fin 2) :=
  framedPoint (Pi.basisFun ℝ (Fin 2))

def negPoint : NormallyFramedImmersion 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Fin 2) (Fin 2) :=
  framedPoint ((Pi.basisFun ℝ (Fin 2)).unitsSMul ![1, -1])

end NormallyFramedImmersion

end Manifold

open Manifold

variable (I I' M N) in
structure Bordism.StabilizedSurfaceBordism [IsManifold I ∞ M] [IsManifold I' ∞ N] (N' : Type*)
    [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N'] where
  surface : NormallyFramedImmersion I M Unit (Fin 2 ⊕ Fin 1)
  source : NormallyFramedImmersion I' N Unit (Fin 2)
  target : NormallyFramedImmersion I' N' Unit (Fin 2)
  compactSpace_surface : CompactSpace M
  compactSpace_source : CompactSpace N
  compactSpace_target : CompactSpace N'
  incoming : surface.BoundaryPiece I' N
  outgoing : surface.BoundaryPiece I' N'
  injective_incoming : Function.Injective incoming.toFun
  injective_outgoing : Function.Injective outgoing.toFun
  boundary_eq : I.boundary M = range incoming.toFun ∪ range outgoing.toFun
  disjoint : Disjoint (range incoming.toFun) (range outgoing.toFun)
  incoming_toFun : surface.toFun ∘ incoming.toFun = (source.stabilize (Fin 1)).toFun
  outgoing_toFun : surface.toFun ∘ outgoing.toFun = (target.stabilize (Fin 1)).toFun
  incoming_normalFrame : ∀ y,
    (surface.restrictBoundary incoming .incoming).normalFrame none y =
        (source.stabilize (Fin 1)).normalFrame (.inl ()) y ∧
      (surface.restrictBoundary incoming .incoming).normalFrame (some ()) y =
        (source.stabilize (Fin 1)).normalFrame (.inr 0) y
  outgoing_normalFrame : ∀ y,
    (surface.restrictBoundary outgoing .outgoing).normalFrame none y =
        (target.stabilize (Fin 1)).normalFrame (.inl ()) y ∧
      (surface.restrictBoundary outgoing .outgoing).normalFrame (some ()) y =
        (target.stabilize (Fin 1)).normalFrame (.inr 0) y
