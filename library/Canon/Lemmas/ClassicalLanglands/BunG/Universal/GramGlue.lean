/-
Families of torsors with generating sections of a given Gram matrix as glued reductions.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Sections
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramFrame

/-!
# Generating sections and glued reductions

Let `G₀`, `G₁` be matrices over the charts with generalized inverses `K₀`, `K₁` and
`G₀ = t²ᵐ G₁` on the overlap. The idempotents `e = G K` of the charts are glued by `p = tᵐ e₁`,
`q = t⁻ᵐ e₀`. A family of torsors with generating sections of the twist `m` of Gram matrix `G`
gives a glued reduction of this bundle, one on which the pairings of the rows take the values
`G`, and conversely every such glued reduction comes from such a family.

* `ClassicalLanglands.BunG.exists_gluedReduction_of_sections`: from sections to reductions.
* `ClassicalLanglands.BunG.exists_gramFamily`: from reductions to families.
* `ClassicalLanglands.BunG.exists_hom_of_frames`: maps of families from maps of points.
-/

noncomputable section

open TensorProduct Matrix RightComodule
open HopfAlgebra (AffineTorsor FrameRing IsSelfPairing)
open HopfAlgebra.FrameRing (frameMatrix coframeMatrix projection invariantProjection)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.FrameRing

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {N n : ℕ} {c : Fin n → Fin n → H}

omit [Algebra k B] in
/-- The projection of a frame fixes its rows. -/
theorem map_mul_frameMatrix {A : Type u} [CommRing A] [Algebra k A] [Algebra B A]
    {θ : FrameRing k N n →ₐ[k] A} {e : Matrix (Fin N) (Fin N) B}
    (hu : ∀ r s, θ (projection k n r s) = algebraMap B A (e r s)) :
    e.map (algebraMap B A) * frameMatrix θ = frameMatrix θ := by
  rw [← RightComodule.IsAlgebraCoaction.IsTorsor.frameMatrix_mul_coframeMatrix_eq θ hu,
    Matrix.mul_assoc, coframeMatrix_mul_frameMatrix, Matrix.mul_one]

/-- A map of torsors carries frames to frames. -/
theorem isEquivariant_hom_comp (hc : FDComod.IsComatrix (k := k) c) {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P')
    {θ : FrameRing k N n →ₐ[k] P}
    (hθ : (coaction hc).IsEquivariant P.coaction θ.toLinearMap) :
    (coaction hc).IsEquivariant P'.coaction (f.toAlgHom.comp θ).toLinearMap :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
    rw [hθ.apply, f.isEquivariant.apply]

variable (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

/-- A frame as a map from the universal torsor over its point. -/
def frameHom {P : AffineTorsor k H B} (θ : FrameRing k N n →ₐ[k] P)
    (hθ : (coaction hc).IsEquivariant P.coaction θ.toLinearMap)
    {φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] B}
    (hφ : ∀ q : (isAlgebraCoaction (N := N) hc).invariantSubalgebra,
      algebraMap B P (φ q) = θ q) :
    (torsor hc hμ htop).Hom φ P :=
  ⟨θ, hθ, fun q ↦ (hφ q).symm⟩

include hμ htop in
/-- Every point of the quotient of the frames is the point of a framed torsor. -/
theorem exists_affineTorsor_of_point
    (φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] B) :
    ∃ (P : AffineTorsor k H B) (θ : FrameRing k N n →ₐ[k] P),
      (coaction hc).IsEquivariant P.coaction θ.toLinearMap ∧
        ∀ q : (isAlgebraCoaction (N := N) hc).invariantSubalgebra,
          algebraMap B P (φ q) = θ q :=
  let f := (torsor hc hμ htop).baseChangeHom φ
  ⟨(torsor hc hμ htop).baseChange φ, f.toAlgHom, f.isEquivariant,
    fun q ↦ (f.map_algebraMap q).symm⟩

end HopfAlgebra.FrameRing

namespace ClassicalLanglands.BunG

open HopfAlgebra.FrameRing (transportFrame transportPoint)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R]

/-- Maps of parameters fix the powers of the coordinate. -/
theorem map_coord_zpow {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (m : ℤ) :
    Algebra.TensorProduct.map g (AlgHom.id k C.A) (↑(C.coord R ^ m) : R ⊗[k] C.A) =
      ↑(C.coord S ^ m) := by
  have h : Units.map (Algebra.TensorProduct.map g (AlgHom.id k C.A)).toMonoidHom (C.coord R) =
      C.coord S := Units.ext (by simp [TwoChartCurve.coord])
  rw [← h, ← map_zpow]
  rfl

/-- A pair of sections is global when on the overlap the first is `tᵐ` times the second. -/
theorem mem_sections_iff {T : TwoChartTorsor H C R} {m : ℤ} {x : T.P₀.rows c × T.P₁.rows c} :
    x ∈ T.sections c m ↔ ∀ l, T.ι₀.toAlgHom ((x.1 : Fin n → T.P₀) l) =
      algebraMap (R ⊗[k] C.A) T.P ↑(C.coord R ^ m) * T.ι₁.toAlgHom ((x.2 : Fin n → T.P₁) l) := by
  rw [TwoChartTorsor.sections, LinearMap.mem_ker]
  show T.ι₀.mapRows x.1 - (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2 = 0 ↔ _
  rw [sub_eq_zero, Subtype.ext_iff, funext_iff]
  simp [AffineTorsor.Hom.mapRows, Algebra.smul_def]

section Glue

variable (m : ℤ) (G₀ K₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀))
  (G₁ K₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁))

/-- The matrix `tᵐ e₁` of the gluing of the idempotents `G K`. -/
def gramP : Matrix (Fin a) (Fin a) (R ⊗[k] C.A) :=
  (↑(C.coord R ^ m) : R ⊗[k] C.A) • (G₁ * K₁).map (C.res₁ R)

/-- The matrix `t⁻ᵐ e₀` of the gluing of the idempotents `G K`. -/
def gramQ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A) :=
  (↑(C.coord R ^ m)⁻¹ : R ⊗[k] C.A) • (G₀ * K₀).map (C.res₀ R)

variable {m G₀ K₀ G₁ K₁}
  (hrel : ∀ i j, C.res₀ R (G₀ i j) = (↑(C.coord R ^ (2 * m)) : R ⊗[k] C.A) * C.res₁ R (G₁ i j))

include hrel in
/-- The Gram matrices differ on the overlap by a scalar. -/
theorem map_res₀_eq_smul :
    G₀.map (C.res₀ R) = (↑(C.coord R ^ (2 * m)) : R ⊗[k] C.A) • G₁.map (C.res₁ R) :=
  Matrix.ext fun i j ↦ hrel i j

include hrel in
/-- The product `p q` is the first idempotent. -/
theorem gramP_mul_gramQ (hK₁ : G₁ * K₁ * G₁ = G₁) :
    gramP m G₁ K₁ * gramQ m G₀ K₀ = (G₀ * K₀).map (C.res₀ R) := by
  rw [gramP, gramQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
    Matrix.map_mul, Matrix.map_mul, map_res₀_eq_smul hrel, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hK₁]

include hrel in
/-- The product `q p` is the second idempotent. -/
theorem gramQ_mul_gramP (hK₀ : G₀ * K₀ * G₀ = G₀) :
    gramQ m G₀ K₀ * gramP m G₁ K₁ = (G₁ * K₁).map (C.res₁ R) := by
  rw [gramP, gramQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
  have h : G₁.map (C.res₁ R) =
      (↑(C.coord R ^ (2 * m))⁻¹ : R ⊗[k] C.A) • G₀.map (C.res₀ R) := by
    rw [map_res₀_eq_smul hrel, smul_smul, Units.inv_mul, one_smul]
  rw [Matrix.map_mul, Matrix.map_mul, h, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.map_mul, ← Matrix.map_mul, hK₀]

/-- The rows of the transport of a frame over the overlap are `t⁻ᵐ` times those of the frame. -/
theorem frameMatrix_transportFrame_gram {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S)
    (P : AffineTorsor k H (S ⊗[k] C.A)) {θ : FrameRing k a n →ₐ[k] P}
    (hu : ∀ r s, θ (projection k n r s) = algebraMap (S ⊗[k] C.A) P
      (Algebra.TensorProduct.map g (AlgHom.id k C.A) (C.res₀ R ((G₀ * K₀) r s))))
    {h : frameMatrix θ * coframeMatrix θ =
      ((gramP m G₁ K₁).map (Algebra.TensorProduct.map g (AlgHom.id k C.A))).map
          (algebraMap (S ⊗[k] C.A) P) *
        ((gramQ m G₀ K₀).map (Algebra.TensorProduct.map g (AlgHom.id k C.A))).map
          (algebraMap (S ⊗[k] C.A) P)} (r : Fin a) (j : Fin n) :
    frameMatrix (transportFrame θ _ _ h) r j =
      algebraMap (S ⊗[k] C.A) P ↑(C.coord S ^ m)⁻¹ * frameMatrix θ r j := by
  have he := HopfAlgebra.FrameRing.map_mul_frameMatrix (θ := θ)
    (e := ((G₀ * K₀).map (C.res₀ R)).map (Algebra.TensorProduct.map g (AlgHom.id k C.A))) hu
  rw [HopfAlgebra.FrameRing.frameMatrix_transportFrame]
  conv_rhs => rw [← congrFun (congrFun he r) j]
  simp only [gramQ, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    ← zpow_neg, map_coord_zpow, Finset.mul_sum, mul_assoc]

variable (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hσ hμ htop hrel in
/-- Generating sections with Gram matrix `G` give frames whose points are a glued reduction on
which the pairings take the values `G`. -/
theorem exists_gluedReduction_of_sections (hK₀ : G₀ * K₀ * G₀ = G₀) (hK₁ : G₁ * K₁ * G₁ = G₁)
    {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (T : TwoChartTorsor H C S)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) (hv : ∀ i, v i ∈ T.sections c m)
    (hgen : T.IsGenerating v)
    (hG : T.IsGram σ v (G₀.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)))) :
    ∃ (θ₀ : FrameRing k a n →ₐ[k] T.P₀) (θ₁ : FrameRing k a n →ₐ[k] T.P₁)
      (hθ₀ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₀.coaction θ₀.toLinearMap)
      (hθ₁ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₁.coaction θ₁.toLinearMap),
      frameMatrix θ₀ = T.P₀.rowsMatrix (fun i ↦ (v i).1) ∧
      frameMatrix θ₁ = T.P₁.rowsMatrix (fun i ↦ (v i).2) ∧
      IsGluedReduction hc hμ htop (G₀ * K₀) (G₁ * K₁) (gramP m G₁ K₁) (gramQ m G₀ K₀) g
        (T.P₀.isTorsor.framePoint θ₀ hθ₀) (T.P₁.isTorsor.framePoint θ₁ hθ₁) ∧
      (∀ i j, T.P₀.isTorsor.framePoint θ₀ hθ₀ (hσ.gramInvariant hc i j) =
        Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (G₀ i j)) ∧
      ∀ i j, T.P₁.isTorsor.framePoint θ₁ hθ₁ (hσ.gramInvariant hc i j) =
        Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (G₁ i j) := by
  obtain ⟨θ₀, ⟨hθ₀, hV₀, hu₀⟩, -⟩ := T.P₀.existsUnique_gramFrame hσ hc hgen.1
    (G := G₀.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)))
    (K := K₀.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₀))) hG.1
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hK₀])
  obtain ⟨θ₁, ⟨hθ₁, hV₁, hu₁⟩, -⟩ := T.P₁.existsUnique_gramFrame hσ hc hgen.2
    (G := G₁.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)))
    (K := K₁.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₁))) hG.2
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hK₁])
  simp only [← Matrix.map_mul, Matrix.map_apply] at hu₀ hu₁
  have hproj₀ : ∀ r s, T.P₀.isTorsor.framePoint θ₀ hθ₀ (invariantProjection hc r s) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₀) ((G₀ * K₀) r s) := fun r s ↦ by
    refine T.P₀.isTorsor.injective_algebraMap ?_
    rw [T.P₀.isTorsor.algebraMap_framePoint]
    exact hu₀ r s
  have hproj₁ : ∀ r s, T.P₁.isTorsor.framePoint θ₁ hθ₁ (invariantProjection hc r s) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₁) ((G₁ * K₁) r s) := fun r s ↦ by
    refine T.P₁.isTorsor.injective_algebraMap ?_
    rw [T.P₁.isTorsor.algebraMap_framePoint]
    exact hu₁ r s
  refine ⟨θ₀, θ₁, hθ₀, hθ₁, hV₀, hV₁, ⟨hproj₀, hproj₁, fun hp ↦ ?_⟩, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · -- the transport of the frame over the first chart is the frame over the second
    have hθ₀' := HopfAlgebra.FrameRing.isEquivariant_hom_comp hc T.ι₀ hθ₀
    have hpt : T.P.isTorsor.framePoint _ hθ₀' =
        ((C.res₀ S).restrictScalars k).comp (T.P₀.isTorsor.framePoint θ₀ hθ₀) :=
      T.P₀.isTorsor.framePoint_comp θ₀ hθ₀ T.P.isTorsor _ _ T.ι₀.map_algebraMap hθ₀'
    have hθ₁' := HopfAlgebra.FrameRing.isEquivariant_hom_comp hc T.ι₁ hθ₁
    have hpt₁ : T.P.isTorsor.framePoint _ hθ₁' =
        ((C.res₁ S).restrictScalars k).comp (T.P₁.isTorsor.framePoint θ₁ hθ₁) :=
      T.P₁.isTorsor.framePoint_comp θ₁ hθ₁ T.P.isTorsor _ _ T.ι₁.map_algebraMap hθ₁'
    have hmat := HopfAlgebra.FrameRing.frameMatrix_mul_of_framePoint T.P.isTorsor hθ₀' hpt hp
    have hu : ∀ r s, T.ι₀.toAlgHom (θ₀ (projection k n r s)) = algebraMap (S ⊗[k] C.A) T.P
        (Algebra.TensorProduct.map g (AlgHom.id k C.A) (C.res₀ R ((G₀ * K₀) r s))) := fun r s ↦ by
      rw [hu₀, T.ι₀.map_algebraMap, ← C.res₀_map]
      rfl
    have heq : transportFrame (T.ι₀.toAlgHom.comp θ₀) _ _ hmat = T.ι₁.toAlgHom.comp θ₁ := by
      refine HopfAlgebra.FrameRing.ext_of_frameMatrix (Matrix.ext fun r j ↦ ?_) fun r s ↦ ?_
      · rw [frameMatrix_transportFrame_gram g T.P (θ := T.ι₀.toAlgHom.comp θ₀) hu]
        show algebraMap (S ⊗[k] C.A) T.P ↑(C.coord S ^ m)⁻¹ * T.ι₀.toAlgHom (frameMatrix θ₀ r j) =
          T.ι₁.toAlgHom (frameMatrix θ₁ r j)
        rw [hV₀, hV₁]
        show algebraMap (S ⊗[k] C.A) T.P ↑(C.coord S ^ m)⁻¹ *
          T.ι₀.toAlgHom (((v r).1 : Fin n → T.P₀) j) = T.ι₁.toAlgHom (((v r).2 : Fin n → T.P₁) j)
        rw [mem_sections_iff.1 (hv r) j, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      · rw [← HopfAlgebra.FrameRing.frameMatrix_mul_coframeMatrix,
          HopfAlgebra.FrameRing.transportFrame_mul, ← Matrix.map_mul, ← Matrix.map_mul,
          ← Matrix.map_mul, ← Matrix.map_mul, gramQ_mul_gramP hrel hK₀, ← Matrix.map_mul,
          show G₁ * K₁ * (G₁ * K₁) = G₁ * K₁ by rw [← Matrix.mul_assoc, hK₁],
          AlgHom.comp_apply, hu₁, T.ι₁.map_algebraMap]
        simp only [Matrix.map_apply, ← C.res₁_map]
        rfl
    rw [← HopfAlgebra.FrameRing.transportPoint_framePoint hc hμ htop _ _ _ hp T.P.isTorsor hθ₀'
      hpt, ← hpt₁]
    exact T.P.isTorsor.framePoint_eq _ _ fun x ↦ by
      rw [T.P.isTorsor.algebraMap_framePoint, heq]
  · refine T.P₀.isTorsor.injective_algebraMap ?_
    rw [T.P₀.isTorsor.algebraMap_framePoint, ← Matrix.map_apply (f := Algebra.TensorProduct.map g
      (AlgHom.id k C.A₀)), hG.1]
    simp only [IsSelfPairing.gramInvariant, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) (congrFun (congrFun hV₀ i) l)
      (congrFun (congrFun hV₀ j) (σ l))
  · refine T.P₁.isTorsor.injective_algebraMap ?_
    rw [T.P₁.isTorsor.algebraMap_framePoint, ← Matrix.map_apply (f := Algebra.TensorProduct.map g
      (AlgHom.id k C.A₁)), hG.2]
    simp only [IsSelfPairing.gramInvariant, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) (congrFun (congrFun hV₁ i) l)
      (congrFun (congrFun hV₁ j) (σ l))

include hσ hμ htop hrel in
/-- A glued reduction on which the pairings take the values `G` is that of a family with
generating sections of Gram matrix `G`. -/
theorem exists_gramFamily (hK₁ : G₁ * K₁ * G₁ = G₁) {S : Type u} [CommRing S]
    [Algebra k S] (g : R →ₐ[k] S)
    {φ₀ : (HopfAlgebra.FrameRing.isAlgebraCoaction (N := a) hc).invariantSubalgebra →ₐ[k]
      S ⊗[k] C.A₀}
    {φ₁ : (HopfAlgebra.FrameRing.isAlgebraCoaction (N := a) hc).invariantSubalgebra →ₐ[k]
      S ⊗[k] C.A₁}
    (hφ : IsGluedReduction hc hμ htop (G₀ * K₀) (G₁ * K₁) (gramP m G₁ K₁) (gramQ m G₀ K₀) g φ₀ φ₁)
    (hG₀ : ∀ i j, φ₀ (hσ.gramInvariant hc i j) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (G₀ i j))
    (hG₁ : ∀ i j, φ₁ (hσ.gramInvariant hc i j) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (G₁ i j)) :
    ∃ (T : TwoChartTorsor H C S) (v : Fin a → T.P₀.rows c × T.P₁.rows c)
      (θ₀ : FrameRing k a n →ₐ[k] T.P₀) (θ₁ : FrameRing k a n →ₐ[k] T.P₁)
      (hθ₀ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₀.coaction θ₀.toLinearMap)
      (hθ₁ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₁.coaction θ₁.toLinearMap),
      T.P₀.isTorsor.framePoint θ₀ hθ₀ = φ₀ ∧ T.P₁.isTorsor.framePoint θ₁ hθ₁ = φ₁ ∧
      frameMatrix θ₀ = T.P₀.rowsMatrix (fun i ↦ (v i).1) ∧
      frameMatrix θ₁ = T.P₁.rowsMatrix (fun i ↦ (v i).2) ∧
      (∀ i, v i ∈ T.sections c m) ∧ T.IsGenerating v ∧
      T.IsGram σ v (G₀.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)))
        (G₁.map (Algebra.TensorProduct.map g (AlgHom.id k C.A₁))) := by
  obtain ⟨P₀, θ₀, hθ₀, hp₀⟩ := HopfAlgebra.FrameRing.exists_affineTorsor_of_point hc hμ htop φ₀
  obtain ⟨P₁, θ₁, hθ₁, hp₁⟩ := HopfAlgebra.FrameRing.exists_affineTorsor_of_point hc hμ htop φ₁
  obtain ⟨P, ⟨ι₀⟩⟩ : ∃ P : AffineTorsor k H (S ⊗[k] C.A),
      Nonempty (AffineTorsor.Hom ((C.res₀ S).restrictScalars k) P₀ P) :=
    ⟨P₀.baseChange _, ⟨P₀.baseChangeHom _⟩⟩
  have hθ₀' := HopfAlgebra.FrameRing.isEquivariant_hom_comp hc ι₀ hθ₀
  have hpt : P.isTorsor.framePoint _ hθ₀' = ((C.res₀ S).restrictScalars k).comp φ₀ :=
    P.isTorsor.framePoint_eq _ _ fun q ↦ by
      rw [AlgHom.comp_apply, ← ι₀.map_algebraMap, hp₀]
      rfl
  have hh := res₀_proj hc _ _ _ (gramP_mul_gramQ hrel hK₁) g hφ.proj₀
  have hmat := HopfAlgebra.FrameRing.frameMatrix_mul_of_framePoint P.isTorsor hθ₀' hpt hh
  have hθt := HopfAlgebra.FrameRing.isEquivariant_transportFrame P.isTorsor hc hθ₀' hmat
  have hptt : P.isTorsor.framePoint _ hθt = ((C.res₁ S).restrictScalars k).comp φ₁ :=
    (HopfAlgebra.FrameRing.transportPoint_framePoint hc hμ htop _ _ _ hh P.isTorsor hθ₀'
      hpt).trans (hφ.glue hh)
  let u₁ := HopfAlgebra.FrameRing.frameHom hc hμ htop θ₁ hθ₁ hp₁
  let u' := HopfAlgebra.FrameRing.frameHom hc hμ htop (transportFrame _ _ _ hmat) hθt
    (φ := ((C.res₁ S).restrictScalars k).comp φ₁) fun q ↦ by
      rw [← hptt, P.isTorsor.algebraMap_framePoint]
  obtain ⟨ι₁, hι₁, -⟩ := u₁.existsUnique_extend (χ := (C.res₁ S).restrictScalars k)
    (fun _ ↦ rfl) u'
  have hι₁' : ι₁.toAlgHom.comp θ₁ = transportFrame _ _ _ hmat := hι₁
  let T : TwoChartTorsor H C S := ⟨P₀, P₁, P, ι₀, ι₁⟩
  let v : Fin a → T.P₀.rows c × T.P₁.rows c := fun i ↦
    (P₀.isTorsor.frameRows θ₀ hθ₀ i, P₁.isTorsor.frameRows θ₁ hθ₁ i)
  have hu₀ : ∀ r s, θ₀ (projection k n r s) =
      algebraMap (S ⊗[k] C.A₀) P₀ (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)
        ((G₀ * K₀) r s)) := fun r s ↦ by
    rw [← hφ.proj₀ r s]
    exact (hp₀ (invariantProjection hc r s)).symm
  have hu₁ : ∀ r s, θ₁ (projection k n r s) =
      algebraMap (S ⊗[k] C.A₁) P₁ (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)
        ((G₁ * K₁) r s)) := fun r s ↦ by
    rw [← hφ.proj₁ r s]
    exact (hp₁ (invariantProjection hc r s)).symm
  refine ⟨T, v, θ₀, θ₁, hθ₀, hθ₁, P₀.isTorsor.framePoint_eq _ _ hp₀,
    P₁.isTorsor.framePoint_eq _ _ hp₁, rfl, rfl, fun i ↦ mem_sections_iff.2 fun l ↦ ?_,
    ⟨P₀.span_range_frameRows θ₀ hθ₀ (e := (G₀ * K₀).map _) hu₀,
      P₁.span_range_frameRows θ₁ hθ₁ (e := (G₁ * K₁).map _) hu₁⟩,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · show ι₀.toAlgHom (frameMatrix θ₀ i l) = algebraMap (S ⊗[k] C.A) P ↑(C.coord S ^ m) *
      frameMatrix (ι₁.toAlgHom.comp θ₁) i l
    have hu : ∀ r s, ι₀.toAlgHom (θ₀ (projection k n r s)) = algebraMap (S ⊗[k] C.A) P
        (Algebra.TensorProduct.map g (AlgHom.id k C.A) (C.res₀ R ((G₀ * K₀) r s))) := fun r s ↦ by
      rw [hu₀, ι₀.map_algebraMap, ← C.res₀_map]
      rfl
    rw [hι₁', frameMatrix_transportFrame_gram g P (θ := ι₀.toAlgHom.comp θ₀) hu, ← mul_assoc,
      ← map_mul, Units.mul_inv, map_one, one_mul]
    rfl
  · rw [Matrix.map_apply, ← hG₀, hp₀]
    simp [IsSelfPairing.gramInvariant, T, v,
      RightComodule.IsAlgebraCoaction.IsTorsor.frameRows, frameMatrix]
  · rw [Matrix.map_apply, ← hG₁, hp₁]
    simp [IsSelfPairing.gramInvariant, T, v,
      RightComodule.IsAlgebraCoaction.IsTorsor.frameRows, frameMatrix]

end Glue

section Hom

variable (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) {m : ℤ}

include hμ htop in
/-- Families with sections that are the rows of frames: a map of parameters carrying the points of
the frames to each other lifts to a map of families carrying the sections to each other. -/
theorem exists_hom_of_frames {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S']
    [Algebra k S'] (f : S →ₐ[k] S') {T : TwoChartTorsor H C S} {T' : TwoChartTorsor H C S'}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} {v' : Fin a → T'.P₀.rows c × T'.P₁.rows c}
    (hv : ∀ i, v i ∈ T.sections c m) (hv' : ∀ i, v' i ∈ T'.sections c m)
    {θ₀ : FrameRing k a n →ₐ[k] T.P₀} {θ₁ : FrameRing k a n →ₐ[k] T.P₁}
    (hθ₀ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₀.coaction θ₀.toLinearMap)
    (hθ₁ : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₁.coaction θ₁.toLinearMap)
    {θ₀' : FrameRing k a n →ₐ[k] T'.P₀} {θ₁' : FrameRing k a n →ₐ[k] T'.P₁}
    (hθ₀' : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T'.P₀.coaction θ₀'.toLinearMap)
    (hθ₁' : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T'.P₁.coaction θ₁'.toLinearMap)
    (hV₀ : frameMatrix θ₀ = T.P₀.rowsMatrix (fun i ↦ (v i).1))
    (hV₁ : frameMatrix θ₁ = T.P₁.rowsMatrix (fun i ↦ (v i).2))
    (hV₀' : frameMatrix θ₀' = T'.P₀.rowsMatrix (fun i ↦ (v' i).1))
    (hV₁' : frameMatrix θ₁' = T'.P₁.rowsMatrix (fun i ↦ (v' i).2))
    (h₀ : T'.P₀.isTorsor.framePoint θ₀' hθ₀' =
      (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)).comp (T.P₀.isTorsor.framePoint θ₀ hθ₀))
    (h₁ : T'.P₁.isTorsor.framePoint θ₁' hθ₁' =
      (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)).comp (T.P₁.isTorsor.framePoint θ₁ hθ₁)) :
    ∃ h : TwoChartTorsor.Hom f T T', ∀ i, h.mapPair (v i) = v' i := by
  let u₀ := HopfAlgebra.FrameRing.frameHom hc hμ htop θ₀ hθ₀
    (φ := T.P₀.isTorsor.framePoint θ₀ hθ₀) (T.P₀.isTorsor.algebraMap_framePoint θ₀ hθ₀)
  let u₁ := HopfAlgebra.FrameRing.frameHom hc hμ htop θ₁ hθ₁
    (φ := T.P₁.isTorsor.framePoint θ₁ hθ₁) (T.P₁.isTorsor.algebraMap_framePoint θ₁ hθ₁)
  let u₀' := HopfAlgebra.FrameRing.frameHom hc hμ htop θ₀' hθ₀'
    (φ := T'.P₀.isTorsor.framePoint θ₀' hθ₀') (T'.P₀.isTorsor.algebraMap_framePoint θ₀' hθ₀')
  let u₁' := HopfAlgebra.FrameRing.frameHom hc hμ htop θ₁' hθ₁'
    (φ := T'.P₁.isTorsor.framePoint θ₁' hθ₁') (T'.P₁.isTorsor.algebraMap_framePoint θ₁' hθ₁')
  obtain ⟨h₀', he₀, -⟩ := u₀.existsUnique_extend
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) (DFunLike.congr_fun h₀) u₀'
  obtain ⟨h₁', he₁, -⟩ := u₁.existsUnique_extend
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) (DFunLike.congr_fun h₁) u₁'
  obtain ⟨e, he, -⟩ := T.ι₀.existsUnique_extend
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A))
    (χ' := ((C.res₀ S').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)))
    (fun x ↦ C.res₀_map f x) (T'.ι₀.comp h₀' fun _ ↦ rfl)
  have he₀' : ∀ x, h₀'.toAlgHom (θ₀ x) = θ₀' x := DFunLike.congr_fun he₀
  have he₁' : ∀ x, h₁'.toAlgHom (θ₁ x) = θ₁' x := DFunLike.congr_fun he₁
  have he' : ∀ x, e.toAlgHom (T.ι₀.toAlgHom x) = T'.ι₀.toAlgHom (h₀'.toAlgHom x) :=
    DFunLike.congr_fun he
  have hrow₀ : ∀ i l, h₀'.toAlgHom (((v i).1 : Fin n → T.P₀) l) =
      ((v' i).1 : Fin n → T'.P₀) l := fun i l ↦
    (congrArg h₀'.toAlgHom (congrFun (congrFun hV₀ i) l).symm).trans
      ((he₀' _).trans (congrFun (congrFun hV₀' i) l))
  have hrow₁ : ∀ i l, h₁'.toAlgHom (((v i).2 : Fin n → T.P₁) l) =
      ((v' i).2 : Fin n → T'.P₁) l := fun i l ↦
    (congrArg h₁'.toAlgHom (congrFun (congrFun hV₁ i) l).symm).trans
      ((he₁' _).trans (congrFun (congrFun hV₁' i) l))
  have hframe : (e.toAlgHom.comp T.ι₁.toAlgHom).comp θ₁ = (T'.ι₁.toAlgHom).comp θ₁' := by
    refine HopfAlgebra.FrameRing.ext_of_frameMatrix (Matrix.ext fun i l ↦ ?_) fun r s ↦ ?_
    · show e.toAlgHom (T.ι₁.toAlgHom (frameMatrix θ₁ i l)) =
        T'.ι₁.toAlgHom (frameMatrix θ₁' i l)
      rw [hV₁, hV₁']
      show e.toAlgHom (T.ι₁.toAlgHom (((v i).2 : Fin n → T.P₁) l)) =
        T'.ι₁.toAlgHom (((v' i).2 : Fin n → T'.P₁) l)
      have h := congrArg e.toAlgHom (mem_sections_iff.1 (hv i) l)
      rw [he', hrow₀, mem_sections_iff.1 (hv' i) l, map_mul, e.map_algebraMap,
        map_coord_zpow] at h
      exact ((((C.coord S' ^ m).isUnit).map (algebraMap (S' ⊗[k] C.A) T'.P)).mul_left_cancel h).symm
    · show e.toAlgHom (T.ι₁.toAlgHom (θ₁ (invariantProjection hc r s))) =
        T'.ι₁.toAlgHom (θ₁' (invariantProjection hc r s))
      rw [← T.P₁.isTorsor.algebraMap_framePoint θ₁ hθ₁, T.ι₁.map_algebraMap, e.map_algebraMap,
        ← T'.P₁.isTorsor.algebraMap_framePoint θ₁' hθ₁', h₁, T'.ι₁.map_algebraMap,
        AlgHom.comp_apply]
      exact congrArg _ (C.res₁_map f _).symm
  have hext := u₁.extend_unique
    (χ := ((C.res₁ S').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)))
    (e := e.comp T.ι₁ fun x ↦ C.res₁_map f x) (e' := T'.ι₁.comp h₁' fun _ ↦ rfl)
    (AlgHom.ext fun x ↦ (DFunLike.congr_fun hframe x).trans
      (congrArg T'.ι₁.toAlgHom (he₁' x)).symm)
  refine ⟨⟨h₀'.toAlgHom, h₁'.toAlgHom, e.toAlgHom, h₀'.map_algebraMap, h₁'.map_algebraMap,
    e.map_algebraMap, h₀'.isEquivariant, h₁'.isEquivariant, e.isEquivariant, he,
    congrArg AffineTorsor.Hom.toAlgHom hext⟩, fun i ↦ ?_⟩
  exact Prod.ext (Subtype.ext (funext (hrow₀ i))) (Subtype.ext (funext (hrow₁ i)))

end Hom

end ClassicalLanglands.BunG
