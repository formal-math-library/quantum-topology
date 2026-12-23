/-
Tensor products of separable sectors and of intertwiners.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorTensorFusion
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.FieldTheoryResults.ConformalNets.Tensor

/-!
# Tensor products of separable sectors and of intertwiners

Two separable sectors have a separable tensor product, unique up to a unitary intertwiner. Two
intertwiners have exactly one tensor product, and taking it respects identities and composition.
Tensor products of vacuum sectors are vacuum sectors and tensor products commute with vertical
fusion, for sectors between defects of finite nets.

## Main results

* `FieldTheoryResults.ConformalNets.comp_eq_comp_of_factors`: what intertwines two representations on both
  factors of a tensor product of algebras intertwines them.
* `FieldTheoryResults.ConformalNets.tensorConj_comp`: the tensor product of two intertwining maps
  intertwines.
* `FieldTheoryResults.ConformalNets.isTensorOperator_iff`: tensor products of operators are unique.
* `FieldTheoryResults.ConformalNets.exists_isTensorHom`: tensor products of intertwiners exist.
* `FieldTheoryResults.ConformalNets.isTensorHom_iff`: and are unique.
* `FieldTheoryResults.ConformalNets.exists_unitary_of_isTensor`: tensor products of sectors are unique up
  to a unitary intertwiner.
* `FieldTheoryResults.ConformalNets.exists_defectSector_tensor`: separable sectors have a separable tensor
  product.
* `FieldTheoryResults.ConformalNets.isVacuum_tensor`, `FieldTheoryResults.ConformalNets.isVerticalFusion_tensor`,
  `FieldTheoryResults.ConformalNets.isInvertible_tensor`: vacuum sectors, vertical fusion and inverses.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Conj

variable {M N R H K X H' K' Y : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [CompleteSpace M] [NormedAddCommGroup N] [InnerProductSpace ℂ N] [CompleteSpace N]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {A : VonNeumannAlgebra M} {B : VonNeumannAlgebra N} {C : VonNeumannAlgebra R}

/-- The tensor product of two bounded maps, read through identifications of both spaces with
tensor products. -/
def tensorConj (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) (U' : Y ≃ₗᵢ[ℂ] HilbertTensor H' K')
    (p : H →L[ℂ] H') (q : K →L[ℂ] K') : X →L[ℂ] Y :=
  U'.symm.toLinearIsometry.toContinuousLinearMap ∘L
    map p q ∘L U.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace H'] [CompleteSpace K']
  [CompleteSpace Y] in
/-- The defining property of the tensor product of two maps. -/
theorem apply_tensorConj (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) (U' : Y ≃ₗᵢ[ℂ] HilbertTensor H' K')
    (p : H →L[ℂ] H') (q : K →L[ℂ] K') (v : X) : U' (tensorConj U U' p q v) = map p q (U v) :=
  U'.apply_symm_apply _

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace H'] [CompleteSpace K']
  [CompleteSpace Y] in
/-- The tensor product of identities is the identity. -/
theorem tensorConj_one (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) :
    tensorConj U U (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 :=
  ContinuousLinearMap.ext fun v => U.injective <| by
    rw [apply_tensorConj, HilbertTensor.map_one]
    rfl

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace H'] [CompleteSpace K']
  [CompleteSpace Y] in
/-- The composite of two tensor products of maps is the tensor product of the composites. -/
theorem tensorConj_comp_tensorConj {H'' K'' Z : Type} [NormedAddCommGroup H'']
    [InnerProductSpace ℂ H''] [NormedAddCommGroup K''] [InnerProductSpace ℂ K'']
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] (U : X ≃ₗᵢ[ℂ] HilbertTensor H K)
    (U' : Y ≃ₗᵢ[ℂ] HilbertTensor H' K') (U'' : Z ≃ₗᵢ[ℂ] HilbertTensor H'' K'')
    (p : H →L[ℂ] H') (q : K →L[ℂ] K') (p' : H' →L[ℂ] H'') (q' : K' →L[ℂ] K'') :
    tensorConj U' U'' p' q' ∘L tensorConj U U' p q = tensorConj U U'' (p' ∘L p) (q' ∘L q) :=
  ContinuousLinearMap.ext fun v => U''.injective <| by
    show U'' (tensorConj U' U'' p' q' (tensorConj U U' p q v)) = _
    rw [apply_tensorConj, apply_tensorConj, apply_tensorConj, HilbertTensor.map_comp]
    rfl

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace H'] [CompleteSpace K'] in
/-- What intertwines two normal representations on both factors of a tensor product of algebras
intertwines them. -/
theorem comp_eq_comp_of_factors (e : NormalStarAlgHom C (spatialTensor A B))
    (he : Function.Bijective e.toStarAlgHom)
    (f : C.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X)) (hf : IsNormalMap fun z => f z)
    (g : C.toStarSubalgebra →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hg : IsNormalMap fun z => g z) (T : X →L[ℂ] Y)
    (hl : ∀ z x, e z = leftFactor B x → T ∘L f z = g z ∘L T)
    (hr : ∀ z y, e z = rightFactor A y → T ∘L f z = g z ∘L T) (z : C.toStarSubalgebra) :
    T ∘L f z = g z ∘L T := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have h := IsNormalMap.comp_eq_comp_of_generators (Q := spatialTensor A B) le_rfl
    (f.comp ι.toStarAlgHom) (g.comp ι.toStarAlgHom) (hf.comp ι) (hg.comp ι) T ?_ (e z)
  · change T ∘L f (ι (e z)) = g (ι (e z)) ∘L T at h
    rwa [show ι (e z) = z from congrArg (fun f => f z) hι] at h
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · refine ⟨leftFactor B ⟨x, hx⟩, rfl, hl _ _ (hforth _), ?_⟩
    rw [star_leftFactor]
    exact hl _ _ (hforth _)
  · refine ⟨rightFactor A ⟨y, hy⟩, rfl, hr _ _ (hforth _), ?_⟩
    rw [star_rightFactor]
    exact hr _ _ (hforth _)

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace H'] [CompleteSpace K']
  [CompleteSpace Y] in
/-- **An operator is the tensor product of two exactly if it is `tensorConj`.** -/
theorem isTensorOperator_iff {U : X ≃ₗᵢ[ℂ] HilbertTensor H K}
    {U' : Y ≃ₗᵢ[ℂ] HilbertTensor H' K'} {p : H →L[ℂ] H'} {q : K →L[ℂ] K'} {c : X →L[ℂ] Y} :
    IsTensorOperator U U' p q c ↔ c = tensorConj U U' p q := by
  refine ⟨fun h => ?_, fun h ξ η => ?_⟩
  · have he : U'.toLinearIsometry.toContinuousLinearMap ∘L c ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap = map p q :=
      HilbertTensor.ext fun ξ η => (h ξ η).trans (map_tensorVector _ _ ξ η).symm
    refine ContinuousLinearMap.ext fun v => U'.injective ?_
    rw [apply_tensorConj, ← he]
    exact congrArg (fun w => U' (c w)) (U.symm_apply_apply v).symm
  · rw [h, apply_tensorConj, LinearIsometryEquiv.apply_symm_apply, map_tensorVector]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace H'] [CompleteSpace K'] in
/-- Two normal representations of an algebra identified with a tensor product that act through
the factors on tensor products of spaces are intertwined by the tensor product of two maps that
intertwine the factors. -/
theorem tensorConj_comp (e : NormalStarAlgHom C (spatialTensor A B))
    (he : Function.Bijective e.toStarAlgHom)
    (f : C.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X)) (hf : IsNormalMap fun z => f z)
    (g : C.toStarSubalgebra →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hg : IsNormalMap fun z => g z)
    {π : A.toStarSubalgebra → (H →L[ℂ] H)} {π' : A.toStarSubalgebra → (H' →L[ℂ] H')}
    {θ : B.toStarSubalgebra → (K →L[ℂ] K)} {θ' : B.toStarSubalgebra → (K' →L[ℂ] K')}
    (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) (U' : Y ≃ₗᵢ[ℂ] HilbertTensor H' K')
    (hl : ∀ z x, e z = leftFactor B x →
      (∀ v, U (f z v) = leftAmp (π x) (U v)) ∧ ∀ w, U' (g z w) = leftAmp (π' x) (U' w))
    (hr : ∀ z y, e z = rightFactor A y →
      (∀ v, U (f z v) = rightAmp (θ y) (U v)) ∧ ∀ w, U' (g z w) = rightAmp (θ' y) (U' w))
    {p : H →L[ℂ] H'} (hp : ∀ x, p ∘L π x = π' x ∘L p) {q : K →L[ℂ] K'}
    (hq : ∀ y, q ∘L θ y = θ' y ∘L q) (z : C.toStarSubalgebra) :
    tensorConj U U' p q ∘L f z = g z ∘L tensorConj U U' p q := by
  refine comp_eq_comp_of_factors e he f hf g hg _ (fun z x hz => ?_) (fun z y hz => ?_) z
  · refine ContinuousLinearMap.ext fun v => U'.injective ?_
    show U' (tensorConj U U' p q (f z v)) = U' (g z (tensorConj U U' p q v))
    rw [apply_tensorConj, (hl z x hz).2, apply_tensorConj, (hl z x hz).1]
    exact DFunLike.congr_fun (map_comp_leftAmp (hp x)) (U v)
  · refine ContinuousLinearMap.ext fun v => U'.injective ?_
    show U' (tensorConj U U' p q (f z v)) = U' (g z (tensorConj U U' p q v))
    rw [apply_tensorConj, (hr z y hz).2, apply_tensorConj, (hr z y hz).1]
    exact DFunLike.congr_fun (map_comp_rightAmp (hq y)) (U v)

end Conj

section Intertwiners

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}
  {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
  {H H' H'' : ConformalNet.Sector D E} {K K' K'' : ConformalNet.Sector D' E'}
  {L L' L'' : ConformalNet.Sector F G} {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
  {U' : L'.space ≃ₗᵢ[ℂ] HilbertTensor H'.space K'.space}
  {U'' : L''.space ≃ₗᵢ[ℂ] HilbertTensor H''.space K''.space}

/-- **At most one intertwiner is the tensor product of two**: it is given on all vectors. -/
theorem isTensorHom_iff {a : Sector.Hom H H'} {b : Sector.Hom K K'} {c : Sector.Hom L L'} :
    Sector.IsTensorHom U U' a b c ↔ c.toCLM = tensorConj U U' a.toCLM b.toCLM :=
  isTensorOperator_iff

/-- Two tensor products of the same intertwiners are equal. -/
theorem isTensorHom_toCLM_eq {a : Sector.Hom H H'} {b : Sector.Hom K K'}
    {c c' : Sector.Hom L L'} (h : Sector.IsTensorHom U U' a b c)
    (h' : Sector.IsTensorHom U U' a b c') : c.toCLM = c'.toCLM :=
  (isTensorHom_iff.1 h).trans (isTensorHom_iff.1 h').symm

/-- Tensor products of identities are identities. -/
theorem isTensorHom_of_id {a : Sector.Hom H H} {b : Sector.Hom K K} {c : Sector.Hom L L}
    (ha : a.toCLM = 1) (hb : b.toCLM = 1) (hc : c.toCLM = 1) :
    Sector.IsTensorHom U U a b c :=
  isTensorHom_iff.2 <| by rw [ha, hb, hc, tensorConj_one]

/-- The tensor product of two composites is the composite of the tensor products. -/
theorem isTensorHom_of_comp {a : Sector.Hom H H'} {a' : Sector.Hom H' H''}
    {a'' : Sector.Hom H H''} {b : Sector.Hom K K'} {b' : Sector.Hom K' K''}
    {b'' : Sector.Hom K K''} {c : Sector.Hom L L'} {c' : Sector.Hom L' L''}
    {c'' : Sector.Hom L L''} (h : Sector.IsTensorHom U U' a b c)
    (h' : Sector.IsTensorHom U' U'' a' b' c') (ha : a''.toCLM = a'.toCLM ∘L a.toCLM)
    (hb : b''.toCLM = b'.toCLM ∘L b.toCLM) (hc : c''.toCLM = c'.toCLM ∘L c.toCLM) :
    Sector.IsTensorHom U U'' a'' b'' c'' := by
  refine isTensorHom_iff.2 ?_
  rw [hc, ha, hb, isTensorHom_iff.1 h, isTensorHom_iff.1 h', tensorConj_comp_tensorConj]

/-- **Two intertwiners have a tensor product.** -/
theorem exists_isTensorHom (hL : Sector.IsTensor φ ψ H K L U)
    (hL' : Sector.IsTensor φ ψ H' K' L' U') (a : Sector.Hom H H') (b : Sector.Hom K K') :
    ∃ c : Sector.Hom L L', Sector.IsTensorHom U U' a b c := by
  refine ⟨⟨tensorConj U U' a.toCLM b.toCLM, fun J h z => ?_, fun J h z => ?_, fun I h z => ?_,
    fun I h z => ?_⟩, isTensorHom_iff.2 rfl⟩
  · exact tensorConj_comp (τ.iso J) (τ.bijective J) (L.white J h) (L.white_normal J h)
      (L'.white J h) (L'.white_normal J h) U U'
      (fun z x hz => ⟨fun v => (hL.1 J h z v).1 x hz, fun w => (hL'.1 J h z w).1 x hz⟩)
      (fun z y hz => ⟨fun v => (hL.1 J h z v).2 y hz, fun w => (hL'.1 J h z w).2 y hz⟩)
      (a.comm_white J h) (b.comm_white J h) z
  · exact tensorConj_comp (σ.iso J) (σ.bijective J) (L.black J h) (L.black_normal J h)
      (L'.black J h) (L'.black_normal J h) U U'
      (fun z x hz => ⟨fun v => (hL.2.1 J h z v).1 x hz, fun w => (hL'.2.1 J h z w).1 x hz⟩)
      (fun z y hz => ⟨fun v => (hL.2.1 J h z v).2 y hz, fun w => (hL'.2.1 J h z w).2 y hz⟩)
      (a.comm_black J h) (b.comm_black J h) z
  · exact tensorConj_comp (φ.iso I) (φ.bijective I) (L.upper I h) (L.upper_normal I h)
      (L'.upper I h) (L'.upper_normal I h) U U'
      (fun z x hz => ⟨fun v => (hL.2.2.1 I h z v).1 x hz,
        fun w => (hL'.2.2.1 I h z w).1 x hz⟩)
      (fun z y hz => ⟨fun v => (hL.2.2.1 I h z v).2 y hz,
        fun w => (hL'.2.2.1 I h z w).2 y hz⟩)
      (a.comm_upper I h) (b.comm_upper I h) z
  · exact tensorConj_comp (ψ.iso I) (ψ.bijective I) (L.lower I h) (L.lower_normal I h)
      (L'.lower I h) (L'.lower_normal I h) U U'
      (fun z x hz => ⟨fun v => (hL.2.2.2 I h z v).1 x hz,
        fun w => (hL'.2.2.2 I h z w).1 x hz⟩)
      (fun z y hz => ⟨fun v => (hL.2.2.2 I h z v).2 y hz,
        fun w => (hL'.2.2.2 I h z w).2 y hz⟩)
      (a.comm_lower I h) (b.comm_lower I h) z

/-- **Tensor products of sectors are unique up to a unitary intertwiner.** -/
theorem exists_unitary_of_isTensor {L' : ConformalNet.Sector F G}
    {U' : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space} (hL : Sector.IsTensor φ ψ H K L U)
    (hL' : Sector.IsTensor φ ψ H K L' U') :
    ∃ c : Sector.Hom L L', ∀ v, c.toCLM v = U'.symm (U v) := by
  let idH : Sector.Hom H H :=
    ⟨1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  let idK : Sector.Hom K K :=
    ⟨1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨c, hc⟩ := exists_isTensorHom hL hL' idH idK
  refine ⟨c, fun v => U'.injective ?_⟩
  rw [isTensorHom_iff.1 hc, apply_tensorConj, LinearIsometryEquiv.apply_symm_apply]
  exact DFunLike.congr_fun HilbertTensor.map_one (U v)

end Intertwiners

section Bundled

open TopologicalSpace

variable {A A' B B' P Q : FiniteNet} {τ : Net.TensorProduct A.net A'.net P.net}
  {σ : Net.TensorProduct B.net B'.net Q.net}

/-- **Two separable sectors have a separable tensor product.** -/
theorem exists_defectSector_tensor {D E : Defect A B} {D' E' : Defect A' B'} {F G : Defect P Q}
    (φ : BicolouredNet.TensorProduct τ σ D.net D'.net F.net)
    (ψ : BicolouredNet.TensorProduct τ σ E.net E'.net G.net)
    (H : DefectSector D E) (K : DefectSector D' E') :
    ∃ (L : DefectSector F G)
      (U : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space K.sector.space),
      Sector.IsTensor φ ψ H.sector K.sector L.sector U := by
  obtain ⟨L, U, hU⟩ := Sector.exists_tensorProduct φ ψ H.sector K.sector
  have := H.separable
  have := K.separable
  have : SeparableSpace (HilbertTensor H.sector.space K.sector.space) :=
    HilbertTensor.separableSpace
  exact ⟨⟨L, U.symm.surjective.denseRange.separableSpace U.symm.continuous⟩, U, hU⟩

/-- **The tensor product of two vacuum sectors is a vacuum sector.** -/
theorem isVacuum_tensor {D : Defect A B} {D' : Defect A' B'} {F : Defect P Q}
    {φ : BicolouredNet.TensorProduct τ σ D.net D'.net F.net} {H : DefectSector D D}
    {K : DefectSector D' D'} {L : DefectSector F F}
    {U : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space K.sector.space}
    (hL : Sector.IsTensor φ φ H.sector K.sector L.sector U) (hH : H.sector.IsVacuum)
    (hK : K.sector.IsVacuum) : L.sector.IsVacuum := by
  have := D.separable BiInterval.standard
  have := D'.separable BiInterval.standard
  exact hL.isVacuum hH hK (NormalStarAlgHom.id _) Function.bijective_id (NormalStarAlgHom.id _)
    Function.bijective_id

variable {D₁ D₂ D₃ : Defect A B} {E₁ E₂ E₃ : Defect A' B'} {F₁ F₂ F₃ : Defect P Q}
  {φ₁ : BicolouredNet.TensorProduct τ σ D₁.net E₁.net F₁.net}
  {φ₂ : BicolouredNet.TensorProduct τ σ D₂.net E₂.net F₂.net}
  {φ₃ : BicolouredNet.TensorProduct τ σ D₃.net E₃.net F₃.net}
  {H₁ : DefectSector D₁ D₂} {K₁ : DefectSector E₁ E₂} {L₁ : DefectSector F₁ F₂}
  {U₁ : L₁.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₁.sector.space K₁.sector.space}

/-- **Tensor products commute with vertical fusion.** -/
theorem isVerticalFusion_tensor {H₂ : DefectSector D₂ D₃} {H : DefectSector D₁ D₃}
    {K₂ : DefectSector E₂ E₃} {K : DefectSector E₁ E₃} {L₂ : DefectSector F₂ F₃}
    {L : DefectSector F₁ F₃}
    {U₂ : L₂.sector.space ≃ₗᵢ[ℂ] HilbertTensor H₂.sector.space K₂.sector.space}
    {U : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space K.sector.space}
    (h₁ : Sector.IsTensor φ₁ φ₂ H₁.sector K₁.sector L₁.sector U₁)
    (h₂ : Sector.IsTensor φ₂ φ₃ H₂.sector K₂.sector L₂.sector U₂)
    (h : Sector.IsTensor φ₁ φ₃ H.sector K.sector L.sector U)
    (hH : Sector.IsVerticalFusion H₁.sector H₂.sector H.sector)
    (hK : Sector.IsVerticalFusion K₁.sector K₂.sector K.sector) :
    Sector.IsVerticalFusion L₁.sector L₂.sector L.sector := by
  have := D₂.separable BiInterval.standard
  have := E₂.separable BiInterval.standard
  exact h₁.isVerticalFusion h₂ h hH hK

/-- The tensor product of two invertible sectors is invertible. -/
theorem isInvertible_tensor (h₁ : Sector.IsTensor φ₁ φ₂ H₁.sector K₁.sector L₁.sector U₁)
    (hH : H₁.sector.IsInvertible) (hK : K₁.sector.IsInvertible) : L₁.sector.IsInvertible := by
  have := D₁.separable BiInterval.standard
  have := E₁.separable BiInterval.standard
  have := D₂.separable BiInterval.standard
  have := E₂.separable BiInterval.standard
  exact h₁.isInvertible hH hK

end Bundled

end FieldTheoryResults.ConformalNets
