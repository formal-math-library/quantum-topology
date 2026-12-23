/-
Isomorphic bundles have isomorphic algebras of reductions.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Rows

/-!
# Transport of reductions along isomorphisms of bundles

Matrices `p`, `q` with `p q = e` and `q p = e'` idempotent are inverse isomorphisms of the ranges
of `e` and `e'`.  The frame `(a, b)` with projection `e` goes to `(q a, b p)`, with projection
`e'`; on points of the quotients of the frames this is independent of all choices and natural, so
the algebras of reductions of the two ranges are isomorphic.

* `HopfAlgebra.FrameRing.transportFrame`: the transported frame.
* `HopfAlgebra.FrameRing.transportPoint`: the transported point, with `transportPoint_framePoint`,
  `transportPoint_comp` and `transportPoint_transportPoint`.
* `HopfAlgebra.FrameRing.transportEquiv`: the isomorphism of the algebras of reductions.
-/

noncomputable section

open TensorProduct Matrix RightComodule RightComodule.IsAlgebraCoaction

universe u

/-- A torsor has a base change along every map of bases. -/
theorem RightComodule.IsAlgebraCoaction.IsTorsor.exists_baseChange {k H S S' A : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A] {P : RightComodule k H A}
    {hP : P.IsAlgebraCoaction} (hT : hP.IsTorsor S) (g : S →ₐ[k] S') :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra k A') (_ : Algebra S' A')
      (_ : IsScalarTower k S' A') (P' : RightComodule k H A') (hP' : P'.IsAlgebraCoaction)
      (_ : hP'.IsTorsor S') (ι : A →ₐ[k] A'), P.IsEquivariant P' ι.toLinearMap ∧
        ∀ s, ι (algebraMap S A s) = algebraMap S' A' (g s) :=
  let T : HopfAlgebra.AffineTorsor k H S := ⟨A, P, hP, hT⟩
  let T' := T.baseChange g
  let ι := T.baseChangeHom g
  ⟨T'.A, T'.commRing, T'.algebra, T'.algebraBase, T'.isScalarTower, T'.coaction,
    T'.isAlgebraCoaction, T'.isTorsor, ι.toAlgHom, ι.isEquivariant, ι.map_algebraMap⟩

namespace HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N N' n : ℕ}
  {c : Fin n → Fin n → H}

section Frame

variable {A : Type u} [CommRing A] [Algebra k A] (θ : FrameRing k N n →ₐ[k] A)
  (p : Matrix (Fin N) (Fin N') A) (q : Matrix (Fin N') (Fin N) A)

/-- The frame `(q a, b p)` of a frame `(a, b)` with projection `p q`. -/
def transportFrame (h : frameMatrix θ * coframeMatrix θ = p * q) : FrameRing k N' n →ₐ[k] A :=
  lift (fun i ↦ bif i.1 then (coframeMatrix θ * p) i.2.2 i.2.1
      else (q * frameMatrix θ) i.2.1 i.2.2) fun j l ↦ by
    have h1 : coframeMatrix θ * p * (q * frameMatrix θ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, ← h, Matrix.mul_assoc (frameMatrix θ),
        coframeMatrix_mul_frameMatrix, Matrix.mul_one, coframeMatrix_mul_frameMatrix]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 j) l

variable {θ p q} {h : frameMatrix θ * coframeMatrix θ = p * q}

/-- The matrix `q a` of the transported frame. -/
theorem frameMatrix_transportFrame : frameMatrix (transportFrame θ p q h) = q * frameMatrix θ := by
  ext r j
  simp [frameMatrix, transportFrame]

/-- The matrix `b p` of the transported frame. -/
theorem coframeMatrix_transportFrame :
    coframeMatrix (transportFrame θ p q h) = coframeMatrix θ * p := by
  ext j r
  simp [coframeMatrix, transportFrame]

/-- The projection of the transported frame. -/
theorem transportFrame_mul :
    frameMatrix (transportFrame θ p q h) * coframeMatrix (transportFrame θ p q h) =
      q * p * (q * p) := by
  rw [frameMatrix_transportFrame, coframeMatrix_transportFrame, Matrix.mul_assoc,
    ← Matrix.mul_assoc (frameMatrix θ), h]
  simp only [Matrix.mul_assoc]

/-- Transport commutes with algebra maps. -/
theorem comp_transportFrame {A' : Type u} [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A')
    {h' : frameMatrix (f.comp θ) * coframeMatrix (f.comp θ) = p.map f * q.map f} :
    f.comp (transportFrame θ p q h) = transportFrame (f.comp θ) (p.map f) (q.map f) h' := by
  refine algHom_ext fun ⟨s, r, j⟩ ↦ ?_
  cases s <;> simp [transportFrame, frameMatrix, coframeMatrix, Matrix.mul_apply, map_sum]

/-- Transport back undoes transport. -/
theorem transportFrame_transportFrame
    {h' : frameMatrix (transportFrame θ p q h) * coframeMatrix (transportFrame θ p q h) = q * p} :
    transportFrame (transportFrame θ p q h) q p h' = θ := by
  have ha : p * frameMatrix (transportFrame θ p q h) = frameMatrix θ := by
    rw [frameMatrix_transportFrame, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc,
      coframeMatrix_mul_frameMatrix, Matrix.mul_one]
  have hb : coframeMatrix (transportFrame θ p q h) * q = coframeMatrix θ := by
    rw [coframeMatrix_transportFrame, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc,
      coframeMatrix_mul_frameMatrix, Matrix.one_mul]
  refine algHom_ext fun ⟨s, r, j⟩ ↦ ?_
  cases s
  · exact (congrFun (congrFun (frameMatrix_transportFrame (h := h')) r) j).trans
      (congrFun (congrFun ha r) j)
  · exact (congrFun (congrFun (coframeMatrix_transportFrame (h := h')) j) r).trans
      (congrFun (congrFun hb j) r)

end Frame

/-- An entry of the image of a product of matrices. -/
theorem map_mul_apply {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Matrix (Fin N) (Fin N') R) (q : Matrix (Fin N') (Fin N) R) (r s : Fin N) :
    f ((p * q) r s) = (p.map f * q.map f) r s := by
  rw [← Matrix.map_mul, Matrix.map_apply]

section Points

variable {S A : Type u} [CommRing S] [Algebra k S] [CommRing A] [Algebra k A] [Algebra S A]
  [IsScalarTower k S A] {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- Transport along matrices over the base preserves equivariance. -/
theorem isEquivariant_transportFrame (hT : hP.IsTorsor S) (hc : FDComod.IsComatrix (k := k) c)
    {θ : FrameRing k N n →ₐ[k] A} (hθ : (coaction hc).IsEquivariant P θ.toLinearMap)
    {p : Matrix (Fin N) (Fin N') S} {q : Matrix (Fin N') (Fin N) S}
    (h : frameMatrix θ * coframeMatrix θ = p.map (algebraMap S A) * q.map (algebraMap S A)) :
    (coaction hc).IsEquivariant P
      (transportFrame θ (p.map (algebraMap S A)) (q.map (algebraMap S A)) h).toLinearMap := by
  have key : (Algebra.TensorProduct.map (transportFrame θ _ _ h) (AlgHom.id k H)).comp
      (translate hc) = hP.algHom.comp (transportFrame θ _ _ h) := by
    refine algHom_ext fun ⟨s, r, j⟩ ↦ ?_
    have hs : ∀ x : S, P.coact (algebraMap S A x) = algebraMap S A x ⊗ₜ[k] (1 : H) :=
      fun x ↦ mem_invariants.mp (hT.isInvariantOver x)
    cases s
    · simp only [AlgHom.comp_apply, translate_coord, map_sum, Algebra.TensorProduct.map_tmul,
        transportFrame, lift_coord, cond_false, Matrix.mul_apply, AlgHom.id_apply,
        algHom_apply, hP.coact_mul, hs, frameMatrix, of_apply, coact_apply_coord hc θ hθ,
        Matrix.map_apply]
      simp only [sum_tmul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact Finset.sum_comm
    · simp only [AlgHom.comp_apply, translate_coord, map_sum, Algebra.TensorProduct.map_tmul,
        transportFrame, lift_coord, cond_true, Matrix.mul_apply, AlgHom.id_apply,
        algHom_apply, hP.coact_mul, hs, coframeMatrix, of_apply, coact_apply_coord hc θ hθ,
        Matrix.map_apply]
      simp only [sum_tmul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact Finset.sum_comm
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun key x

/-- The projection of a frame from its point. -/
theorem frameMatrix_mul_of_framePoint (hT : hP.IsTorsor S) {hc : FDComod.IsComatrix (k := k) c}
    {θ : FrameRing k N n →ₐ[k] A} (hθ : (coaction hc).IsEquivariant P θ.toLinearMap)
    {φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S}
    (hφθ : hT.framePoint θ hθ = φ) {p : Matrix (Fin N) (Fin N') S} {q : Matrix (Fin N') (Fin N) S}
    (hφ : ∀ r s, φ (invariantProjection hc r s) = (p * q) r s) :
    frameMatrix θ * coframeMatrix θ = p.map (algebraMap S A) * q.map (algebraMap S A) := by
  rw [← Matrix.map_mul]
  ext r s
  rw [frameMatrix_mul_coframeMatrix, Matrix.map_apply, ← hφ, ← hφθ, hT.algebraMap_framePoint]
  rfl

variable (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  (p : Matrix (Fin N) (Fin N') S) (q : Matrix (Fin N') (Fin N) S)
  (φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S)
  (hφ : ∀ r s, φ (invariantProjection hc r s) = (p * q) r s)

include hμ htop in
/-- The point of the transport of a frame depends only on the point of the frame. -/
theorem exists_transportPoint :
    ∃ φ' : (isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] S,
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
        (P : RightComodule k H A) (hP : P.IsAlgebraCoaction) (hT : hP.IsTorsor S)
        (θ : FrameRing k N n →ₐ[k] A) (hθ : (coaction hc).IsEquivariant P θ.toLinearMap)
        (h : hT.framePoint θ hθ = φ),
        hT.framePoint _ (isEquivariant_transportFrame hT hc hθ
          (frameMatrix_mul_of_framePoint hT hθ h hφ)) = φ' := by
  obtain ⟨A₀, _, _, _, _, P₀, hP₀, hT₀, θ₀, hθ₀, h₀⟩ := exists_torsor_of_point hc hμ htop φ
  refine ⟨hT₀.framePoint _ (isEquivariant_transportFrame hT₀ hc hθ₀
    (frameMatrix_mul_of_framePoint hT₀ hθ₀ h₀ hφ)), fun A _ _ _ _ P hP hT θ hθ h ↦ ?_⟩
  obtain ⟨f, ⟨hf, hfθ⟩, -⟩ :=
    existsUnique_framedEquiv hc hμ htop hT₀ hT θ₀ hθ₀ θ hθ (h₀.trans h.symm)
  refine hT.framePoint_eq _ _ fun x ↦ ?_
  rw [← f.commutes, hT₀.algebraMap_framePoint]
  have hcomp : (f.toAlgHom.restrictScalars k).comp θ₀ = θ := AlgHom.ext hfθ
  subst hcomp
  show (f.toAlgHom.restrictScalars k) (transportFrame θ₀ _ _ _ (x : FrameRing k N' n)) = _
  rw [← AlgHom.comp_apply, comp_transportFrame]
  · congr 2 <;> ext i j <;> simp
  · rw [frameMatrix_mul_of_framePoint hT hθ h hφ]
    congr 1 <;> ext i j <;> simp

/-- The transported point of the quotient of the frames. -/
def transportPoint : (isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] S :=
  (exists_transportPoint hc hμ htop p q φ hφ).choose

/-- The transported point is the point of the transported frame. -/
theorem transportPoint_framePoint (hT : hP.IsTorsor S) {θ : FrameRing k N n →ₐ[k] A}
    (hθ : (coaction hc).IsEquivariant P θ.toLinearMap) (h : hT.framePoint θ hθ = φ) :
    hT.framePoint _ (isEquivariant_transportFrame hT hc hθ
      (frameMatrix_mul_of_framePoint hT hθ h hφ)) = transportPoint hc hμ htop p q φ hφ :=
  (exists_transportPoint hc hμ htop p q φ hφ).choose_spec A P hP hT θ hθ h

/-- The projection at the transported point. -/
theorem transportPoint_invariantProjection (r s : Fin N') :
    transportPoint hc hμ htop p q φ hφ (invariantProjection hc r s) = (q * p * (q * p)) r s := by
  obtain ⟨A₀, _, _, _, _, P₀, hP₀, hT₀, θ₀, hθ₀, h₀⟩ := exists_torsor_of_point hc hμ htop φ
  rw [← transportPoint_framePoint hc hμ htop p q φ hφ hT₀ hθ₀ h₀]
  refine hT₀.injective_algebraMap ?_
  rw [hT₀.algebraMap_framePoint]
  refine (frameMatrix_mul_coframeMatrix _ r s).symm.trans ?_
  rw [transportFrame_mul, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

/-- Transport of points commutes with maps of the base. -/
theorem transportPoint_comp {S' : Type u} [CommRing S'] [Algebra k S'] (g : S →ₐ[k] S')
    (hφ' : ∀ r s, g.comp φ (invariantProjection hc r s) = (p.map g * q.map g) r s) :
    transportPoint hc hμ htop (p.map g) (q.map g) (g.comp φ) hφ' =
      g.comp (transportPoint hc hμ htop p q φ hφ) := by
  obtain ⟨A₀, _, _, _, _, P₀, hP₀, hT₀, θ₀, hθ₀, h₀⟩ := exists_torsor_of_point hc hμ htop φ
  obtain ⟨A', _, _, _, _, P', hP', hT', ι, hι, hιg⟩ := hT₀.exists_baseChange g
  have hθ' : (coaction hc).IsEquivariant P' (ι.comp θ₀).toLinearMap :=
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
      rw [hθ₀.apply, hι.apply]
  have h' : hT'.framePoint _ hθ' = g.comp φ :=
    (hT₀.framePoint_comp θ₀ hθ₀ hT' g ι hιg hθ').trans (congrArg g.comp h₀)
  have hpq : ∀ {α β : Type} (m : Matrix α β S),
      (m.map (algebraMap S A₀)).map ι = (m.map g).map (algebraMap S' A') :=
    fun m ↦ Matrix.ext fun i j ↦ hιg (m i j)
  have hfr := frameMatrix_mul_of_framePoint hT' hθ' h' hφ'
  have hcomp : ι.comp (transportFrame θ₀ _ _ (frameMatrix_mul_of_framePoint hT₀ hθ₀ h₀ hφ)) =
      transportFrame (ι.comp θ₀) _ _ hfr := by
    rw [comp_transportFrame]
    · simp only [hpq]
    · rw [hpq, hpq]; exact hfr
  refine (transportPoint_framePoint hc hμ htop _ _ _ hφ' hT' hθ' h').symm.trans ?_
  refine hT'.framePoint_eq _ _ fun x ↦ ?_
  rw [AlgHom.comp_apply, ← hιg, ← transportPoint_framePoint hc hμ htop p q φ hφ hT₀ hθ₀ h₀,
    hT₀.algebraMap_framePoint, ← hcomp]
  rfl

include hμ htop in
/-- Transport depends only on the values of the matrices and of the point. -/
theorem transportPoint_congr {p' : Matrix (Fin N) (Fin N') S} {q' : Matrix (Fin N') (Fin N) S}
    {φ' : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S}
    (hp : p = p') (hq : q = q') (hφφ' : φ = φ')
    {hφ' : ∀ r s, φ' (invariantProjection hc r s) = (p' * q') r s} :
    transportPoint hc hμ htop p q φ hφ = transportPoint hc hμ htop p' q' φ' hφ' := by
  subst hp hq hφφ'
  rfl

/-- Transport back undoes transport. -/
theorem transportPoint_transportPoint
    (h' : ∀ r s, transportPoint hc hμ htop p q φ hφ (invariantProjection hc r s) = (q * p) r s) :
    transportPoint hc hμ htop q p (transportPoint hc hμ htop p q φ hφ) h' = φ := by
  obtain ⟨A₀, _, _, _, _, P₀, hP₀, hT₀, θ₀, hθ₀, h₀⟩ := exists_torsor_of_point hc hμ htop φ
  have e₁ := frameMatrix_mul_of_framePoint hT₀ hθ₀ h₀ hφ
  have h₁ := transportPoint_framePoint hc hμ htop p q φ hφ hT₀ hθ₀ h₀
  rw [← transportPoint_framePoint hc hμ htop q p _ h' hT₀ _ h₁]
  refine hT₀.framePoint_eq _ _ fun x ↦ ?_
  refine ((congrArg (algebraMap S A₀) (DFunLike.congr_fun h₀ x)).symm.trans
    (hT₀.algebraMap_framePoint θ₀ hθ₀ x)).trans ?_
  exact (DFunLike.congr_fun (transportFrame_transportFrame (θ := θ₀)) _).symm

end Points

section Equiv

variable (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {R : Type u} [CommRing R] [Algebra k R] (p : Matrix (Fin N) (Fin N') R)
  (q : Matrix (Fin N') (Fin N) R) (he : p * q * (p * q) = p * q) (he' : q * p * (q * p) = q * p)

include he' in
/-- The projection at the transport of a point of the reductions. -/
theorem transportPoint_map_invariantProjection {S : Type u} [CommRing S] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S]
    (φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S)
    (hφ : ∀ r s, φ (invariantProjection hc r s) =
      (p.map (algebraMap R S) * q.map (algebraMap R S)) r s) (r s : Fin N') :
    transportPoint hc hμ htop _ _ φ hφ (invariantProjection hc r s) =
      algebraMap R S ((q * p) r s) := by
  rw [transportPoint_invariantProjection, ← Matrix.map_mul, ← Matrix.map_mul, he', Matrix.map_apply]

/-- The points of the reductions of the two ranges correspond. -/
def transportPointsEquiv (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] :
    {φ : (isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S //
        ∀ r s, φ (invariantProjection hc r s) = algebraMap R S ((p * q) r s)} ≃
      {φ : (isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] S //
        ∀ r s, φ (invariantProjection hc r s) = algebraMap R S ((q * p) r s)} where
  toFun φ := ⟨transportPoint hc hμ htop (p.map (algebraMap R S)) (q.map (algebraMap R S)) φ.1
    fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s),
    transportPoint_map_invariantProjection hc hμ htop p q he' _ _⟩
  invFun φ := ⟨transportPoint hc hμ htop (q.map (algebraMap R S)) (p.map (algebraMap R S)) φ.1
    fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s),
    transportPoint_map_invariantProjection hc hμ htop q p he _ _⟩
  left_inv φ := Subtype.ext (transportPoint_transportPoint hc hμ htop (p.map (algebraMap R S))
    (q.map (algebraMap R S)) φ.1 (fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s)) fun r s ↦
      (transportPoint_map_invariantProjection hc hμ htop p q he' _ (fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s)) r s).trans
        (map_mul_apply _ _ _ r s))
  right_inv φ := Subtype.ext (transportPoint_transportPoint hc hμ htop (q.map (algebraMap R S))
    (p.map (algebraMap R S)) φ.1 (fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s)) fun r s ↦
      (transportPoint_map_invariantProjection hc hμ htop q p he _ (fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s)) r s).trans
        (map_mul_apply _ _ _ r s))

/-- Transport of points of reductions commutes with maps of the base. -/
theorem transportPointsEquiv_comp {S S' : Type u} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [CommRing S'] [Algebra k S'] [Algebra R S'] [IsScalarTower k R S']
    (g : S →ₐ[R] S') (φ φ') (hφ : (φ'.1 : _ →ₐ[k] S') = (g.restrictScalars k).comp φ.1) :
    (transportPointsEquiv hc hμ htop p q he he' S' φ').1 =
      (g.restrictScalars k).comp (transportPointsEquiv hc hμ htop p q he he' S φ).1 := by
  have hm : ∀ {α β : Type} (m : Matrix α β R),
      (m.map (algebraMap R S)).map (g.restrictScalars k) = m.map (algebraMap R S') :=
    fun m ↦ Matrix.ext fun i j ↦ g.commutes (m i j)
  refine Eq.trans ?_ (transportPoint_comp hc hμ htop (p.map (algebraMap R S))
    (q.map (algebraMap R S)) φ.1 (fun r s ↦ (φ.2 r s).trans (map_mul_apply _ _ _ r s))
    (g.restrictScalars k) ?_)
  · exact transportPoint_congr hc hμ htop (p.map (algebraMap R S')) (q.map (algebraMap R S')) φ'.1
      (fun r s ↦ (φ'.2 r s).trans (map_mul_apply _ _ _ r s)) (hm p).symm (hm q).symm hφ
  · intro r s
    rw [hm, hm, ← hφ, φ'.2]
    exact map_mul_apply _ _ _ r s

/-- The map of algebras of reductions whose effect on points is transport. -/
def transportHom : ReductionAlgebra hc (q * p) →ₐ[R] ReductionAlgebra hc (p * q) :=
  (Algebra.entryPointsEquiv k (invariantProjection hc) (q * p)
      (ReductionAlgebra hc (p * q))).symm
    (transportPointsEquiv hc hμ htop p q he he' (ReductionAlgebra hc (p * q))
      (Algebra.entryPointsEquiv k (invariantProjection hc) (p * q) (ReductionAlgebra hc (p * q))
        (AlgHom.id R (ReductionAlgebra hc (p * q)))))

/-- `transportHom` transports points. -/
theorem transportHom_spec (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] (f : ReductionAlgebra hc (p * q) →ₐ[R] S) :
    Algebra.entryPointsEquiv k (invariantProjection hc) (q * p) S
        (f.comp (transportHom hc hμ htop p q he he')) =
      transportPointsEquiv hc hμ htop p q he he' S
        (Algebra.entryPointsEquiv k (invariantProjection hc) (p * q) S f) := by
  refine Subtype.ext ?_
  rw [Algebra.entryPointsEquiv_comp, transportHom, Equiv.apply_symm_apply]
  exact (transportPointsEquiv_comp hc hμ htop p q he he' f _ _
    (Algebra.entryPointsEquiv_comp k _ _ f (AlgHom.id R _))).symm

/-- Isomorphic bundles have isomorphic algebras of reductions. -/
def transportEquiv : ReductionAlgebra hc (q * p) ≃ₐ[R] ReductionAlgebra hc (p * q) :=
  AlgEquiv.ofAlgHom (transportHom hc hμ htop p q he he') (transportHom hc hμ htop q p he' he)
    ((Algebra.entryPointsEquiv k (invariantProjection hc) (p * q)
        (ReductionAlgebra hc (p * q))).injective (by
      rw [transportHom_spec, ← AlgHom.id_comp (transportHom hc hμ htop p q he he'),
        transportHom_spec]
      exact (transportPointsEquiv hc hμ htop p q he he' _).symm_apply_apply _))
    ((Algebra.entryPointsEquiv k (invariantProjection hc) (q * p)
        (ReductionAlgebra hc (q * p))).injective (by
      rw [transportHom_spec, ← AlgHom.id_comp (transportHom hc hμ htop q p he' he),
        transportHom_spec]
      exact (transportPointsEquiv hc hμ htop p q he he' _).apply_symm_apply _))

/-- On points `transportEquiv` is transport. -/
theorem transportEquiv_spec (S : Type u) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] (f : ReductionAlgebra hc (p * q) →ₐ[R] S) :
    Algebra.entryPointsEquiv k (invariantProjection hc) (q * p) S
        (f.comp (transportEquiv hc hμ htop p q he he').toAlgHom) =
      transportPointsEquiv hc hμ htop p q he he' S
        (Algebra.entryPointsEquiv k (invariantProjection hc) (p * q) S f) :=
  transportHom_spec hc hμ htop p q he he' S f

end Equiv

end HopfAlgebra.FrameRing
