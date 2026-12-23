import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.CompactOpen


open Bundle Manifold Set Topology PrincipalBundle
open scoped ContDiff

noncomputable section

universe u

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

structure ScanningExponential where
  toFun : TangentBundle I M → M
  contMDiff : ContMDiff I.tangent I ∞ toFun
  map_zeroSection : ∀ x, toFun (zeroSection E (TangentSpace I) x) = x
  isSmoothEmbedding : ∀ x : M, IsSmoothEmbedding 𝓘(ℝ, E) I ∞ fun v : E => toFun ⟨x, v⟩
  isOpen_range : ∀ x : M, IsOpen (range fun v : E => toFun ⟨x, v⟩)

structure ScanningExponentialWithBoundary where
  toFun : TangentBundle I M → M
  contMDiff : ContMDiff I.tangent I ∞ toFun
  map_zeroSection : ∀ x, toFun (zeroSection E (TangentSpace I) x) = x
  isSmoothEmbedding : ∀ x ∈ I.interior M, IsSmoothEmbedding 𝓘(ℝ, E) I ∞ fun v : E => toFun ⟨x, v⟩
  isOpen_range : ∀ x ∈ I.interior M, IsOpen (range fun v : E => toFun ⟨x, v⟩)
  degenerate : ∀ U : Set M, IsOpen U → I.boundary M ⊆ U → ∃ V : Set M, IsOpen V ∧
    I.boundary M ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V, range (fun v : E => toFun ⟨x, v⟩) ⊆ U

variable {m d : ℕ} {X : Type u} [TopologicalSpace X] [MulAction (GL (Fin m) ℝ) X]
  [ContinuousSMul (GL (Fin m) ℝ) X] (ξ : EquivariantGrassmannMap d m X)

local notation "Ψℝ" => EquivariantStructuredSubmanifolds (𝓡 m) (M := EuclideanSpace ℝ (Fin m)) ξ
  finrank_euclideanSpace_fin
local notation "Fr" => PrincipalBundle.Associated (euclideanFrameBundle m) X

def euclideanGL (g : GL (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).trans ((Bundle.FrameBundle.toGL m).symm g)).trans
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm).toContinuousLinearEquiv

def EquivariantGrassmannMap.glSmul (g : GL (Fin m) ℝ) (W : Ψℝ) : Ψℝ :=
  structuredPreimage (euclideanGL g⁻¹).toHomeomorph.toOpenPartialHomeomorph
    (Homeomorph.toOpenPartialHomeomorph_source _) (by
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      exact ⟨(euclideanGL g⁻¹).contDiff.contDiffOn, (euclideanGL g⁻¹).symm.contDiff.contDiffOn⟩) W

instance : MulAction (GL (Fin m) ℝ) Ψℝ :=
  have ext : ∀ S T : Ψℝ, (S.1 : Set (EuclideanSpace ℝ (Fin m))) = T.1 → (∀ v hS hT,
        S.2.toContinuousMap ⟨v, hS⟩ = T.2.toContinuousMap ⟨v, hT⟩) → S = T := by
    rintro ⟨⟨W, hW⟩, θ, hθ⟩ ⟨⟨W', hW'⟩, θ', hθ'⟩ h h'
    obtain rfl : W = W' := h
    obtain rfl : θ = θ' := ContinuousMap.ext fun w => h' w.1 w.2 w.2
    rfl
  have formula : ∀ (g : GL (Fin m) ℝ) W v (hv : euclideanGL g⁻¹ v ∈ (W.1 : Set _))
      (q : (euclideanFrameBundle m).E) (χ : X), W.2.toContinuousMap ⟨_, hv⟩ = Quot.mk _ (q, χ) →
      (ξ.glSmul g W).2.toContinuousMap ⟨v, hv⟩ =
        Quot.mk _ (⟨v, q.2.trans (euclideanGL g⁻¹).symm.toLinearEquiv⟩, χ) := by
    intro g W v hv q χ hq
    change preimageAssociatedMap (euclideanGL g⁻¹).toHomeomorph.toOpenPartialHomeomorph _ _ v
      (W.2.toContinuousMap ⟨_, hv⟩) = _
    rw [hq]
    change (Quot.mk _ (⟨v, q.2.trans (preimageFrameEquiv
      (euclideanGL g⁻¹).toHomeomorph.toOpenPartialHomeomorph _ _ v)⟩, χ) : Fr) = _
    refine congrArg (fun p : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) =>
      (Quot.mk _ (⟨v, p⟩, χ) : Fr)) (LinearEquiv.ext fun u => ?_)
    change fderiv ℝ (euclideanGL g⁻¹).symm (euclideanGL g⁻¹ v) (q.2 u) = _
    rw [ContinuousLinearEquiv.fderiv]
    rfl
  { smul := ξ.glSmul
    one_smul := fun W => by
      have h1 : ∀ v, euclideanGL (1 : GL (Fin m) ℝ)⁻¹ v = v := fun v => by
        simp only [euclideanGL, inv_one, map_one, LinearEquiv.coe_toContinuousLinearEquiv',
          LinearEquiv.trans_apply, LinearEquiv.coe_one, id_eq, LinearEquiv.symm_apply_apply]
      refine ext _ _ (Set.ext fun v => show euclideanGL 1⁻¹ v ∈ (W.1 : Set _) ↔ _ by rw [h1])
        fun v hS hT => ?_
      change (ξ.glSmul 1 W).2.toContinuousMap ⟨v, hS⟩ = W.2.toContinuousMap ⟨v, hT⟩
      obtain ⟨⟨⟨x, q⟩, χ⟩, hq⟩ := Quot.exists_rep (W.2.toContinuousMap ⟨v, hT⟩)
      have hl := W.2.lift ⟨v, hT⟩
      rw [← hq] at hl
      have hx : x = v := congrArg Sigma.fst hl
      subst v
      rw [formula 1 W x hS ⟨x, q⟩ χ ((congrArg _ (Subtype.ext (h1 x))).trans hq.symm), ← hq]
      refine congrArg (fun p : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) =>
        (Quot.mk _ (⟨x, p⟩, χ) : Fr)) (LinearEquiv.ext fun u => ?_)
      exact (fun z => by rw [ContinuousLinearEquiv.symm_apply_eq, h1] :
        ∀ z, (euclideanGL (1 : GL (Fin m) ℝ)⁻¹).symm z = z) _
    mul_smul := fun g k W => by
      have hm : ∀ v, euclideanGL (g * k)⁻¹ v = euclideanGL k⁻¹ (euclideanGL g⁻¹ v) := fun v => by
        simp only [euclideanGL, mul_inv_rev, map_mul, map_inv,
          LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply, LinearEquiv.mul_apply,
          LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply]
      refine ext _ _ (Set.ext fun v => show euclideanGL (g * k)⁻¹ v ∈ (W.1 : Set _) ↔
        euclideanGL k⁻¹ (euclideanGL g⁻¹ v) ∈ (W.1 : Set _) by rw [hm]) fun v hS hT => ?_
      change (ξ.glSmul (g * k) W).2.toContinuousMap ⟨v, hS⟩ =
        (ξ.glSmul g (ξ.glSmul k W)).2.toContinuousMap ⟨v, hT⟩
      obtain ⟨⟨q, χ⟩, hq⟩ := Quot.exists_rep (W.2.toContinuousMap ⟨_, hT⟩)
      rw [formula (g * k) W v hS q χ ((congrArg _ (Subtype.ext (hm v))).trans hq.symm),
        formula g (ξ.glSmul k W) v hT _ χ (formula k W _ hT q χ hq.symm)]
      refine congrArg (fun p : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) =>
        (Quot.mk _ (⟨v, p⟩, χ) : Fr)) (LinearEquiv.ext fun u => ?_)
      exact (fun z => by rw [ContinuousLinearEquiv.symm_apply_eq, hm,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] :
        ∀ z, (euclideanGL (g * k)⁻¹).symm z = (euclideanGL g⁻¹).symm ((euclideanGL k⁻¹).symm z)) _ }

variable [FiniteDimensional ℝ E] (h : Module.finrank ℝ E = m)

local notation "ΨM" => EquivariantStructuredSubmanifolds I (M := M) ξ h

abbrev FiberwiseStructuredSubmanifolds : Type _ :=
  (frameBundle E (TangentSpace I : M → Type _) h).Associated Ψℝ

local notation "Fib" => FiberwiseStructuredSubmanifolds I M ξ h

def FiberwiseStructuredSubmanifolds.zeroSection (x : M) : Fib :=
  Associated.mk _ (⟨x, (Bundle.FrameBundle.modelEquiv E h).symm⟩, ξ.emptyStructured)

def FiberwiseStructuredSubmanifolds.sectionsRelBoundary : Set C(M, Fib) :=
  {s | ∀ x, Associated.proj (s x) = x ∧ (x ∈ I.boundary M → s x = zeroSection I M ξ h x)}

def IsScanningPreimage (f : TangentBundle I M → M) (W : ΨM) (x : M) (y : Fib) : Prop :=
  ∃ (p : (Fin m → ℝ) ≃ₗ[ℝ] TangentSpace I x) (V : Ψℝ),
    y = Associated.mk (frameBundle E (TangentSpace I : M → Type _) h) (⟨x, p⟩, V) ∧
    (V.1 : Set (EuclideanSpace ℝ (Fin m))) =
      (fun v : EuclideanSpace ℝ (Fin m) => f ⟨x, p (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) v)⟩) ⁻¹'
        (W.1 : Set M) ∧
    ∀ v (hv : v ∈ (V.1 : Set (EuclideanSpace ℝ (Fin m)))) (w : (W.1 : Set M)),
      f ⟨x, p (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) v)⟩ = w →
      ∀ (q : (euclideanFrameBundle m).E) (χ : X),
      V.2.toContinuousMap ⟨v, hv⟩ = Quot.mk _ (q, χ) → ∃ q' : (frameBundle E
        (TangentSpace I : M → Type _) h).E, W.2.toContinuousMap w = Quot.mk _ (q', χ) ∧
        ∀ u, (q'.2 u : E) = mfderiv (𝓡 m) I (fun v : EuclideanSpace ℝ (Fin m) =>
          f ⟨x, p (WithLp.linearEquiv 2 ℝ (Fin m → ℝ) v)⟩) v (q.2 u)

structure ScanningMap (e : ScanningExponential I M) where
  toFun : ΨM → M → Fib
  isScanningPreimage : ∀ W x, IsScanningPreimage I M ξ h e.toFun W x (toFun W x)

structure ScanningMapWithBoundary (e : ScanningExponentialWithBoundary I M) where
  toFun : ΨM → M → Fib
  isScanningPreimage : ∀ W, ∀ x ∉ I.boundary M, IsScanningPreimage I M ξ h e.toFun W x (toFun W x)
  eq_zeroSection : ∀ W, ∀ x ∈ I.boundary M,
    toFun W x = FiberwiseStructuredSubmanifolds.zeroSection I M ξ h x

end Manifold
