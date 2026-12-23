/-
The tensor product of two sectors.
-/
import Canon.ConformalNet.SectorTensor
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# Tensor products of sectors

If `F` is a tensor product of defects `D`, `D'` and `G` one of `E`, `E'`, a `D`-`E`-sector and a
`D'`-`E'`-sector give an `F`-`G`-sector on the Hilbert tensor product, each factor acting on its
own side. As a bimodule it is the tensor product of the two bimodules, and two vacuum sectors give
a vacuum sector.

## Main results

* `VonNeumannAlgebra.exists_isTensorRep`: the representation of an algebra identified with a
  tensor product by two representations.
* `ConformalNet.Sector.exists_tensorProduct`: the tensor product of two sectors.
* `ConformalNet.Sector.IsTensor.isVacuum`: tensor products of vacuum sectors are vacuum sectors.
-/

universe u

open VonNeumannAlgebra

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

attribute [local instance] instHomCoe

section

variable {H K L X H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {R : VonNeumannAlgebra L}

/-- `f` is the tensor product of `π` and `π'`, read through `e : R ≅ M ⊗̄ N`. -/
def IsTensorRep (e : NormalStarAlgHom R (spatialTensor M N))
    (π : M.toStarSubalgebra → (H' →L[ℂ] H')) (π' : N.toStarSubalgebra → (K' →L[ℂ] K'))
    (f : R.toStarSubalgebra →⋆ₐ[ℂ] (HilbertTensor H' K' →L[ℂ] HilbertTensor H' K')) : Prop :=
  IsNormalMap (fun z => f z) ∧ (∀ z x, e z = leftFactor N x → f z = leftAmp (π x)) ∧
    ∀ z y, e z = rightFactor M y → f z = rightAmp (π' y)

variable (e : NormalStarAlgHom R (spatialTensor M N)) (he : Function.Bijective e.toStarAlgHom)
include he

/-- Two normal representations of an algebra identified with a tensor product are equal when they
agree on the two factors. -/
theorem hom_ext_of_factors (f g : R.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hf : IsNormalMap fun z => f z) (hg : IsNormalMap fun z => g z)
    (hl : ∀ z x, e z = leftFactor N x → f z = g z)
    (hr : ∀ z y, e z = rightFactor M y → f z = g z) : f = g := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have h : f.comp ι.toStarAlgHom = g.comp ι.toStarAlgHom :=
    IsNormalMap.eq_of_eqOn_generators (M := spatialTensor M N) le_rfl _ _ (hf.comp ι) (hg.comp ι)
      (by
        rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨leftFactor N ⟨x, hx⟩, rfl, hl _ ⟨x, hx⟩ (hforth _)⟩
        · exact ⟨rightFactor M ⟨y, hy⟩, rfl, hr _ ⟨y, hy⟩ (hforth _)⟩)
  refine StarAlgHom.ext fun z => ?_
  have hz : ι (e z) = z := congrArg (fun f => f z) hι
  rw [← hz]
  exact congrArg (fun f => f (e z)) h

/-- What commutes with the images of the two factors commutes with the image of the algebra. -/
theorem commute_of_factors (f : R.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hf : IsNormalMap fun z => f z) (T : X →L[ℂ] X)
    (hl : ∀ z x, e z = leftFactor N x → T * f z = f z * T)
    (hr : ∀ z y, e z = rightFactor M y → T * f z = f z * T) (z : R.toStarSubalgebra) :
    T * f z = f z * T := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have hmem : ∀ w, f (ι w) ∈ ofCommutant {T} :=
    IsNormalMap.apply_mem_of_generators (M := spatialTensor M N) le_rfl (f.comp ι.toStarAlgHom)
      (hf.comp ι) _ (by
        have key : ∀ w, T * f (ι w) = f (ι w) * T → T * f (ι (star w)) = f (ι (star w)) * T →
            f (ι w) ∈ ofCommutant {T} := fun w h h' => mem_ofCommutant.2 (by
          rintro _ rfl
          rw [map_star ι.toStarAlgHom w, map_star f] at h'
          refine ⟨h, ?_⟩
          simpa only [star_mul, star_star] using (congrArg star h').symm)
        rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · refine ⟨leftFactor N ⟨x, hx⟩, rfl, key _ (hl _ ⟨x, hx⟩ (hforth _))
            (hl _ (star ⟨x, hx⟩) ((hforth _).trans (Subtype.ext ?_)))⟩
          show star (leftAmp x : HilbertTensor H K →L[ℂ] _) = leftAmp (star x)
          rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one]
        · refine ⟨rightFactor M ⟨y, hy⟩, rfl, key _ (hr _ ⟨y, hy⟩ (hforth _))
            (hr _ (star ⟨y, hy⟩) ((hforth _).trans (Subtype.ext ?_)))⟩
          show star (rightAmp y : HilbertTensor H K →L[ℂ] _) = rightAmp (star y)
          rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one])
  have h := (mem_ofCommutant.1 (hmem (e z)) T rfl).1
  rwa [show ι (e z) = z from congrArg (fun f => f z) hι] at h

omit he in
/-- Two normal representations give one of an algebra identified with their tensor product. -/
theorem exists_isTensorRep (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H'))
    (hπ : IsNormalMap fun x => π x) (π' : N.toStarSubalgebra →⋆ₐ[ℂ] (K' →L[ℂ] K'))
    (hπ' : IsNormalMap fun y => π' y) : ∃ f, IsTensorRep e π π' f := by
  obtain ⟨f, hf, hl, hr⟩ := exists_rep_spatialTensor π hπ π' hπ'
  exact ⟨f.comp e.toStarAlgHom, hf.comp e, fun z x hz => (congrArg f hz).trans (hl x),
    fun z y hz => (congrArg f hz).trans (hr y)⟩

end

section Commute

variable {A B : Type u} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B]
  [InnerProductSpace ℂ B]

/-- Amplifications of commuting operators commute. -/
theorem leftAmp_mul_comm {a b : A →L[ℂ] A} (h : a * b = b * a) :
    leftAmp a * leftAmp b = (leftAmp b * leftAmp a : HilbertTensor A B →L[ℂ] _) := by
  rw [leftAmp_eq_map, leftAmp_eq_map, ← HilbertTensor.map_mul, h, HilbertTensor.map_mul]

/-- Amplifications of commuting operators commute. -/
theorem rightAmp_mul_comm {a b : B →L[ℂ] B} (h : a * b = b * a) :
    rightAmp a * rightAmp b = (rightAmp b * rightAmp a : HilbertTensor A B →L[ℂ] _) := by
  rw [rightAmp_eq_map, rightAmp_eq_map, ← HilbertTensor.map_mul, h, HilbertTensor.map_mul]

/-- Amplifications of operators on the two factors commute. -/
theorem leftAmp_mul_rightAmp (a : A →L[ℂ] A) (b : B →L[ℂ] B) :
    leftAmp a * rightAmp b = (rightAmp b * leftAmp a : HilbertTensor A B →L[ℂ] _) := by
  rw [leftAmp_eq_map, rightAmp_eq_map, ← HilbertTensor.map_mul, ← HilbertTensor.map_mul,
    mul_one, one_mul, mul_one, one_mul]

end Commute

section Unitary

variable {H K A B A' B' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup A'] [InnerProductSpace ℂ A'] [CompleteSpace A']
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B'] [CompleteSpace B']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

omit [CompleteSpace A] [CompleteSpace B] [CompleteSpace A'] [CompleteSpace B'] in
/-- The tensor product of two unitaries carries amplifications to amplifications. -/
theorem exists_tensorCongr (u : A ≃ₗᵢ[ℂ] A') (w : B ≃ₗᵢ[ℂ] B') :
    ∃ m : HilbertTensor A B ≃ₗᵢ[ℂ] HilbertTensor A' B',
      (∀ (a : A →L[ℂ] A) (b : A' →L[ℂ] A'), (∀ x, u (a x) = b (u x)) →
        ∀ t, m (leftAmp a t) = leftAmp b (m t)) ∧
      ∀ (a : B →L[ℂ] B) (b : B' →L[ℂ] B'), (∀ x, w (a x) = b (w x)) →
        ∀ t, m (rightAmp a t) = rightAmp b (m t) := by
  obtain ⟨m, hm⟩ := HilbertTensor.exists_isometryEquiv
    ((LinearMap.mk₂ ℂ (fun (x : A') (y : B') => tensorVector x y)
      (fun x x' y => add_tensorVector x x' y) (fun c x y => smul_tensorVector c x y)
      (fun x y y' => tensorVector_add x y y') (fun c x y => tensorVector_smul c x y)).compl₁₂
        u.toLinearEquiv.toLinearMap w.toLinearEquiv.toLinearMap)
    (fun x x' y y' => by
      show inner ℂ (tensorVector (u x) (w y)) (tensorVector (u x') (w y')) = _
      rw [inner_tensorVector, u.inner_map_map, w.inner_map_map])
    (HilbertTensor.dense_span.mono (Submodule.span_mono (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(u.symm p.1, w.symm p.2), ?_⟩
      show tensorVector (u (u.symm p.1)) (w (w.symm p.2)) = _
      rw [u.apply_symm_apply, w.apply_symm_apply])))
  have hm' : ∀ x y, m (tensorVector x y) = tensorVector (u x) (w y) := hm
  refine ⟨m, fun a b h => DFunLike.congr_fun (HilbertTensor.ext
      (f := m.toLinearIsometry.toContinuousLinearMap ∘L leftAmp a)
      (g := leftAmp b ∘L m.toLinearIsometry.toContinuousLinearMap) fun x y => ?_),
    fun a b h => DFunLike.congr_fun (HilbertTensor.ext
      (f := m.toLinearIsometry.toContinuousLinearMap ∘L rightAmp a)
      (g := rightAmp b ∘L m.toLinearIsometry.toContinuousLinearMap) fun x y => ?_)⟩
  · show m (leftAmp a (tensorVector x y)) = leftAmp b (m (tensorVector x y))
    rw [leftAmp_tensorVector, hm', hm', leftAmp_tensorVector, h]
  · show m (rightAmp a (tensorVector x y)) = rightAmp b (m (tensorVector x y))
    rw [rightAmp_tensorVector, hm', hm', rightAmp_tensorVector, h]

/-- A unitary between two bimodules of tensor products that intertwines both actions of the
factors intertwines both actions. -/
theorem Bimodule.intertwines_of_factors {H₁ K₁ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] {M₁ : VonNeumannAlgebra H₁} {N₁ : VonNeumannAlgebra K₁}
    (Z X : Bimodule (spatialTensor M N) (spatialTensor M₁ N₁)) (W : Z.space ≃ₗᵢ[ℂ] X.space)
    (hl : ∀ x v, W (Z.left (leftFactor N x) v) = X.left (leftFactor N x) (W v))
    (hr : ∀ y v, W (Z.left (rightFactor M y) v) = X.left (rightFactor M y) (W v))
    (hl' : ∀ x v, W ((Z.right (leftFactor N₁ x)).unop v) =
      (X.right (leftFactor N₁ x)).unop (W v))
    (hr' : ∀ y v, W ((Z.right (rightFactor M₁ y)).unop v) =
      (X.right (rightFactor M₁ y)).unop (W v)) :
    (∀ t v, W (Z.left t v) = X.left t (W v)) ∧
      ∀ t v, W ((Z.right t).unop v) = (X.right t).unop (W v) := by
  let w := W.toLinearIsometry.toContinuousLinearMap
  refine ⟨fun t => DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators
      (Q := spatialTensor M N) le_rfl Z.left X.left Z.left_normal X.left_normal w ?_ t),
    fun t => DFunLike.congr_fun (Bimodule.comp_right_of_generators
      (N := spatialTensor M₁ N₁) le_rfl Z X w ?_ t)⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨leftFactor N ⟨x, hx⟩, rfl, ContinuousLinearMap.ext (hl ⟨x, hx⟩), ?_⟩
      rw [star_leftFactor]
      exact ContinuousLinearMap.ext (hl (star ⟨x, hx⟩))
    · refine ⟨rightFactor M ⟨y, hy⟩, rfl, ContinuousLinearMap.ext (hr ⟨y, hy⟩), ?_⟩
      rw [star_rightFactor]
      exact ContinuousLinearMap.ext (hr (star ⟨y, hy⟩))
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨leftFactor N₁ ⟨x, hx⟩, rfl, ContinuousLinearMap.ext (hl' ⟨x, hx⟩), ?_⟩
      rw [star_leftFactor]
      exact ContinuousLinearMap.ext (hl' (star ⟨x, hx⟩))
    · refine ⟨rightFactor M₁ ⟨y, hy⟩, rfl, ContinuousLinearMap.ext (hr' ⟨y, hy⟩), ?_⟩
      rw [star_rightFactor]
      exact ContinuousLinearMap.ext (hr' (star ⟨y, hy⟩))

end Unitary

end VonNeumannAlgebra

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

section Representations

variable {M N R M₁ N₁ R₁ : VonNeumannAlgCat.{0}} {A B X : Type} [NormedAddCommGroup A]
  [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] {U : X ≃ₗᵢ[ℂ] HilbertTensor A B}

/-- Operators commute when a unitary carries them to commuting ones. -/
private theorem mul_comm_of_conj {p q : X →L[ℂ] X} {S T : HilbertTensor A B →L[ℂ] HilbertTensor A B}
    (hp : ∀ v, U (p v) = S (U v)) (hq : ∀ v, U (q v) = T (U v)) (h : S * T = T * S) :
    p * q = q * p :=
  ContinuousLinearMap.ext fun v => U.injective <| (hp _).trans <| (congrArg S (hq v)).trans <|
    (congrArg (fun r => r (U v)) h).trans <| (congrArg T (hp v)).symm.trans (hq _).symm

variable [CompleteSpace A] [CompleteSpace B] [CompleteSpace X]
  {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
  {e₁ : NormalStarAlgHom R₁.alg (spatialTensor M₁.alg N₁.alg)}
  {π : ElementsRep M A} {π' : ElementsRep N B} {π₁ : ElementsRep M₁ A} {π₁' : ElementsRep N₁ B}
  {f : ElementsRep R X} {g : ElementsRep R₁ X}

variable (U e π π' f) in
/-- `f` is the tensor product of `π` and `π'`, read through `e : R ≅ M ⊗̄ N` and `U : X ≅ A ⊗ B`. -/
private structure IsTensorOf : Prop where
  normal : IsNormalMap fun z => f z
  left : ∀ z x, e z = leftFactor _ x → ∀ v, U (f z v) = leftAmp (π x) (U v)
  right : ∀ z y, e z = rightFactor _ y → ∀ v, U (f z v) = rightAmp (π' y) (U v)

variable (U e) in
/-- Two normal representations have a tensor product. -/
private theorem exists_isTensorOf (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun y => π' y) : ∃ f, IsTensorOf U e π π' f := by
  obtain ⟨f, hf, hl, hr⟩ := exists_isTensorRep e π hπ π' hπ'
  have h : ∀ z v, U (U.symm.conjStarAlgEquiv.toStarAlgHom.comp f z v) = f z (U v) :=
    fun z v => U.apply_symm_apply (f z (U v))
  have hn := hf.compress (U : X →L[ℂ] HilbertTensor A B)
    U.toLinearIsometry.norm_toContinuousLinearMap_le
  rw [U.adjoint_eq_symm] at hn
  exact ⟨U.symm.conjStarAlgEquiv.toStarAlgHom.comp f, hn,
    fun z x hx v => (h z v).trans (congrArg (fun r => r (U v)) (hl z x hx)),
    fun z y hy v => (h z v).trans (congrArg (fun r => r (U v)) (hr z y hy))⟩

variable (U e) in
/-- The tensor product of two normal representations. -/
private def tensorOf (hπ : IsNormalMap fun x => π x) (hπ' : IsNormalMap fun y => π' y) :
    ElementsRep R X :=
  (exists_isTensorOf U e hπ hπ').choose

variable (U e) in
/-- Its defining property. -/
private theorem tensorOf_spec (hπ : IsNormalMap fun x => π x) (hπ' : IsNormalMap fun y => π' y) :
    IsTensorOf U e π π' (tensorOf U e hπ hπ') :=
  (exists_isTensorOf U e hπ hπ').choose_spec

/-- Tensor products of commuting representations commute. -/
private theorem IsTensorOf.commute (hf : IsTensorOf U e π π' f)
    (hg : IsTensorOf U e₁ π₁ π₁' g) (he : Function.Bijective e.toStarAlgHom)
    (he₁ : Function.Bijective e₁.toStarAlgHom) (hl : ∀ x x₁, π x * π₁ x₁ = π₁ x₁ * π x)
    (hr : ∀ y y₁, π' y * π₁' y₁ = π₁' y₁ * π' y) (z : R.Elements) (w : R₁.Elements) :
    f z * g w = g w * f z := by
  refine (commute_of_factors e he f hf.normal (g w) (fun z x hz => ?_) (fun z y hz => ?_) z).symm
  · refine (commute_of_factors e₁ he₁ g hg.normal _ (fun w x₁ hw => ?_) (fun w y₁ hw => ?_) w).symm
    · exact mul_comm_of_conj (hf.left z x hz) (hg.left w x₁ hw) (leftAmp_mul_comm (hl x x₁))
    · exact mul_comm_of_conj (hf.left z x hz) (hg.right w y₁ hw) (leftAmp_mul_rightAmp _ _)
  · refine (commute_of_factors e₁ he₁ g hg.normal _ (fun w x₁ hw => ?_) (fun w y₁ hw => ?_) w).symm
    · exact mul_comm_of_conj (hf.right z y hz) (hg.left w x₁ hw) (leftAmp_mul_rightAmp _ _).symm
    · exact mul_comm_of_conj (hf.right z y hz) (hg.right w y₁ hw) (rightAmp_mul_comm (hr y y₁))

/-- Tensor products of compatible representations are compatible. -/
private theorem IsTensorOf.map {p : Prop} {m : R₁.Elements →ₗ[ℂ] R.Elements}
    {μ : M₁.Elements →ₗ[ℂ] M.Elements} {ν : N₁.Elements →ₗ[ℂ] N.Elements}
    (hf : IsTensorOf U e π π' f) (hg : IsTensorOf U e₁ π₁ π₁' g) (hm : IsOrientedHom p m) (hp : p)
    (he₁ : Function.Bijective e₁.toStarAlgHom)
    (hμ : ∀ z x, e₁ z = leftFactor _ x → e (m z) = leftFactor _ (μ x))
    (hν : ∀ z y, e₁ z = rightFactor _ y → e (m z) = rightFactor _ (ν y))
    (hl : ∀ x, π (μ x) = π₁ x) (hr : ∀ y, π' (ν y) = π₁' y) (z : R₁.Elements) : f (m z) = g z :=
  DFunLike.congr_fun (hom_ext_of_factors e₁ he₁ (compHom f m hm hp) g
    (isNormalMap_comp (φ := fun z => m z) hm.normal hf.normal) hg.normal
    (fun w x hw => ContinuousLinearMap.ext fun v => U.injective <|
      (hf.left _ _ (hμ w x hw) v).trans <|
        (congrArg (fun r => leftAmp r (U v)) (hl x)).trans (hg.left w x hw v).symm)
    fun w y hw => ContinuousLinearMap.ext fun v => U.injective <|
      (hf.right _ _ (hν w y hw) v).trans <|
        (congrArg (fun r => rightAmp r (U v)) (hr y)).trans (hg.right w y hw v).symm) z

end Representations

namespace BiInterval

/-- An included white interval of a positive interval keeps its orientation. -/
theorem WhiteEmb.isPreserving_incl {J : Interval} {I : BiInterval} (hI : I.positive = true)
    (h₁ : I.lo ≤ J.lo) (h₂ : J.hi < 0) : (WhiteEmb.incl (I := I) h₁ h₂).IsPreserving :=
  iff_of_true (fun _ _ h => h) hI

/-- An included black interval of a positive interval keeps its orientation. -/
theorem BlackEmb.isPreserving_incl {J : Interval} {I : BiInterval} (hI : I.positive = true)
    (h₁ : 0 < J.lo) (h₂ : J.hi ≤ I.hi) : (BlackEmb.incl (I := I) h₁ h₂).IsPreserving :=
  iff_of_true (fun _ _ h => h) hI

/-- A white interval read in a negative interval below keeps its orientation. -/
theorem WhiteEmb.isPreserving_below {J : Interval} {I : BiInterval} (hI : I.positive = false)
    (h₁ : -2 < J.lo) (h₂ : I.lo ≤ -2 - J.hi) : (WhiteEmb.below (I := I) h₁ h₂).IsPreserving := by
  refine iff_of_false (fun h => ?_) (by simp [hI])
  have hlt : (-2 : ℝ) - J.lo < -2 - J.hi := h (Interval.Emb.lo_lt_hi J)
  linarith [J.lt]

/-- A black interval read in a negative interval below keeps its orientation. -/
theorem BlackEmb.isPreserving_below {J : Interval} {I : BiInterval} (hI : I.positive = false)
    (h₁ : J.hi < 2) (h₂ : 2 - J.lo ≤ I.hi) : (BlackEmb.below (I := I) h₁ h₂).IsPreserving := by
  refine iff_of_false (fun h => ?_) (by simp [hI])
  have hlt : (2 : ℝ) - J.lo < 2 - J.hi := h (Interval.Emb.lo_lt_hi J)
  linarith [J.lt]

end BiInterval

namespace Sector

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}

variable {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
  {H : Sector D E} {K : Sector D' E'} {L : Sector F G}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}

/-- Tensor products of sectors, with the homomorphisms written as functions. -/
theorem isTensor_iff : IsTensor φ ψ H K L U ↔
    (∀ J h z v, (∀ x, τ.iso J z = leftFactor _ x →
        U (L.white J h z v) = leftAmp (H.white J h x) (U v)) ∧
      ∀ y, τ.iso J z = rightFactor _ y → U (L.white J h z v) = rightAmp (K.white J h y) (U v)) ∧
    (∀ J h z v, (∀ x, σ.iso J z = leftFactor _ x →
        U (L.black J h z v) = leftAmp (H.black J h x) (U v)) ∧
      ∀ y, σ.iso J z = rightFactor _ y → U (L.black J h z v) = rightAmp (K.black J h y) (U v)) ∧
    (∀ I h z v, (∀ x, φ.iso I z = leftFactor _ x →
        U (L.upper I h z v) = leftAmp (H.upper I h x) (U v)) ∧
      ∀ y, φ.iso I z = rightFactor _ y → U (L.upper I h z v) = rightAmp (K.upper I h y) (U v)) ∧
    ∀ I h z v, (∀ x, ψ.iso I z = leftFactor _ x →
        U (L.lower I h z v) = leftAmp (H.lower I h x) (U v)) ∧
      ∀ y, ψ.iso I z = rightFactor _ y → U (L.lower I h z v) = rightAmp (K.lower I h y) (U v) :=
  Iff.rfl

/-- Two sectors have a tensor product on each space identified with the tensor product of theirs. -/
private theorem exists_tensorProduct_of (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (ψ : BicolouredNet.TensorProduct τ σ E E' G) (H : Sector D E) (K : Sector D' E') {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (U : X ≃ₗᵢ[ℂ] HilbertTensor H.space K.space) :
    ∃ (L : Sector F G) (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space),
      IsTensor φ ψ H K L U := by
  have hW := fun J h => tensorOf_spec U (τ.iso J) (H.white_normal J h) (K.white_normal J h)
  have hB := fun J h => tensorOf_spec U (σ.iso J) (H.black_normal J h) (K.black_normal J h)
  have hU := fun I h => tensorOf_spec U (φ.iso I) (H.upper_normal I h) (K.upper_normal I h)
  have hL := fun I h => tensorOf_spec U (ψ.iso I) (H.lower_normal I h) (K.lower_normal I h)
  exact ⟨{
    space := X
    white := fun J h => tensorOf U (τ.iso J) (H.white_normal J h) (K.white_normal J h)
    black := fun J h => tensorOf U (σ.iso J) (H.black_normal J h) (K.black_normal J h)
    upper := fun I h => tensorOf U (φ.iso I) (H.upper_normal I h) (K.upper_normal I h)
    lower := fun I h => tensorOf U (ψ.iso I) (H.lower_normal I h) (K.lower_normal I h)
    white_normal := fun J h => (hW J h).normal
    black_normal := fun J h => (hB J h).normal
    upper_normal := fun I h => (hU I h).normal
    lower_normal := fun I h => (hL I h).normal
    white_incl := fun {J J'} hJ hJ' h₁ h₂ => (hW J' hJ').map (hW J hJ) (P.isOrientedHom _)
      (Interval.Emb.isPreserving_incl h₁ h₂) (τ.bijective J) (τ.map_left _) (τ.map_right _)
      (H.white_incl hJ hJ' h₁ h₂) (K.white_incl hJ hJ' h₁ h₂)
    black_incl := fun {J J'} hJ hJ' h₁ h₂ => (hB J' hJ').map (hB J hJ) (Q.isOrientedHom _)
      (Interval.Emb.isPreserving_incl h₁ h₂) (σ.bijective J) (σ.map_left _) (σ.map_right _)
      (H.black_incl hJ hJ' h₁ h₂) (K.black_incl hJ hJ' h₁ h₂)
    upper_incl := fun {I I'} hI hI' h₁ h₂ => (hU I' hI').map (hU I hI) (F.map_oriented _)
      (hI.1.trans hI'.1.symm) (φ.bijective I) (φ.map_left _) (φ.map_right _)
      (H.upper_incl hI hI' h₁ h₂) (K.upper_incl hI hI' h₁ h₂)
    lower_incl := fun {I I'} hI hI' h₁ h₂ => (hL I' hI').map (hL I hI) (G.map_oriented _)
      (hI.1.trans hI'.1.symm) (ψ.bijective I) (ψ.map_left _) (ψ.map_right _)
      (H.lower_incl hI hI' h₁ h₂) (K.lower_incl hI hI' h₁ h₂)
    upper_white := fun {J I} hJ hI h => (hU I hI).map (hW J hJ) (F.white_oriented _)
      (BiInterval.WhiteEmb.isPreserving_incl hI.1 h hJ.2) (τ.bijective J) (φ.white_left _)
      (φ.white_right _) (H.upper_white hJ hI h) (K.upper_white hJ hI h)
    upper_black := fun {J I} hJ hI h => (hU I hI).map (hB J hJ) (F.black_oriented _)
      (BiInterval.BlackEmb.isPreserving_incl hI.1 hJ.1 h) (σ.bijective J) (φ.black_left _)
      (φ.black_right _) (H.upper_black hJ hI h) (K.upper_black hJ hI h)
    lower_white := fun {J I} hJ hI h => (hL I hI).map (hW J hJ) (G.white_oriented _)
      (BiInterval.WhiteEmb.isPreserving_below hI.1 hJ.1 h) (τ.bijective J) (ψ.white_left _)
      (ψ.white_right _) (H.lower_white hJ hI h) (K.lower_white hJ hI h)
    lower_black := fun {J I} hJ hI h => (hL I hI).map (hB J hJ) (G.black_oriented _)
      (BiInterval.BlackEmb.isPreserving_below hI.1 hJ.2 h) (σ.bijective J) (ψ.black_left _)
      (ψ.black_right _) (H.lower_black hJ hI h) (K.lower_black hJ hI h)
    white_white_comm := fun hJ hJ' h => (hW _ hJ).commute (hW _ hJ') (τ.bijective _)
      (τ.bijective _) (H.white_white_comm hJ hJ' h) (K.white_white_comm hJ hJ' h)
    black_black_comm := fun hJ hJ' h => (hB _ hJ).commute (hB _ hJ') (σ.bijective _)
      (σ.bijective _) (H.black_black_comm hJ hJ' h) (K.black_black_comm hJ hJ' h)
    white_black_comm := fun hJ hJ' => (hW _ hJ).commute (hB _ hJ') (τ.bijective _) (σ.bijective _)
      (H.white_black_comm hJ hJ') (K.white_black_comm hJ hJ')
    white_upper_comm := fun hJ hI h => (hW _ hJ).commute (hU _ hI) (τ.bijective _) (φ.bijective _)
      (H.white_upper_comm hJ hI h) (K.white_upper_comm hJ hI h)
    black_upper_comm := fun hJ hI h => (hB _ hJ).commute (hU _ hI) (σ.bijective _) (φ.bijective _)
      (H.black_upper_comm hJ hI h) (K.black_upper_comm hJ hI h)
    white_lower_comm := fun hJ hI h => (hW _ hJ).commute (hL _ hI) (τ.bijective _) (ψ.bijective _)
      (H.white_lower_comm hJ hI h) (K.white_lower_comm hJ hI h)
    black_lower_comm := fun hJ hI h => (hB _ hJ).commute (hL _ hI) (σ.bijective _) (ψ.bijective _)
      (H.black_lower_comm hJ hI h) (K.black_lower_comm hJ hI h)
    upper_lower_comm := fun hI hI' h₁ h₂ => (hU _ hI).commute (hL _ hI') (φ.bijective _)
      (ψ.bijective _) (H.upper_lower_comm hI hI' h₁ h₂) (K.upper_lower_comm hI hI' h₁ h₂) }, U,
    isTensor_iff.2 ⟨
    fun J h z v => ⟨fun x hx => (hW J h).left z x hx v, fun y hy => (hW J h).right z y hy v⟩,
    fun J h z v => ⟨fun x hx => (hB J h).left z x hx v, fun y hy => (hB J h).right z y hy v⟩,
    fun I h z v => ⟨fun x hx => (hU I h).left z x hx v, fun y hy => (hU I h).right z y hy v⟩,
    fun I h z v => ⟨fun x hx => (hL I h).left z x hx v, fun y hy => (hL I h).right z y hy v⟩⟩⟩

/-- **Two sectors have a tensor product.** -/
theorem exists_tensorProduct (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (ψ : BicolouredNet.TensorProduct τ σ E E' G) (H : Sector D E) (K : Sector D' E') :
    ∃ (L : Sector F G) (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space),
      IsTensor φ ψ H K L U :=
  exists_tensorProduct_of φ ψ H K (LinearIsometryEquiv.refl ℂ _)

/-- The upper half of a tensor product acts on the left factor. -/
theorem IsTensor.left_leftFactor (hL : IsTensor φ ψ H K L U) {z x}
    (hz : φ.iso BiInterval.standard z = leftFactor _ x) (v : L.space) :
    U (L.toBimodule.left z v) = leftAmp (H.toBimodule.left x) (U v) :=
  ((isTensor_iff.1 hL).2.2.1 _ _ z v).1 x hz

/-- The upper half of a tensor product acts on the right factor. -/
theorem IsTensor.left_rightFactor (hL : IsTensor φ ψ H K L U) {z y}
    (hz : φ.iso BiInterval.standard z = rightFactor _ y) (v : L.space) :
    U (L.toBimodule.left z v) = rightAmp (K.toBimodule.left y) (U v) :=
  ((isTensor_iff.1 hL).2.2.1 _ _ z v).2 y hz

/-- The lower half of a tensor product acts on the left factor. -/
theorem IsTensor.right_leftFactor (hL : IsTensor φ ψ H K L U) {z x}
    (hz : ψ.iso BiInterval.standard z = leftFactor _ x) (v : L.space) :
    U ((L.toBimodule.right z).unop v) = leftAmp (H.toBimodule.right x).unop (U v) :=
  ((isTensor_iff.1 hL).2.2.2 _ _ _ v).1 _ (ψ.map_left BiInterval.standard.flip z x hz)

/-- The lower half of a tensor product acts on the right factor. -/
theorem IsTensor.right_rightFactor (hL : IsTensor φ ψ H K L U) {z y}
    (hz : ψ.iso BiInterval.standard z = rightFactor _ y) (v : L.space) :
    U ((L.toBimodule.right z).unop v) = rightAmp (K.toBimodule.right y).unop (U v) :=
  ((isTensor_iff.1 hL).2.2.2 _ _ _ v).2 _ (ψ.map_right BiInterval.standard.flip z y hz)

end Sector

section Vacuum

open TopologicalSpace

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {F : BicolouredNet P Q}
      {φ : BicolouredNet.TensorProduct τ σ D D' F}
  {H : Sector D D} {K : Sector D' D'} {L : Sector F F}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
  {M M' : VonNeumannAlgCat.{0}} [SeparableSpace M.space] [SeparableSpace M'.space]

/-- **The tensor product of two vacuum sectors is a vacuum sector**, the defects taking values on
the upper half isomorphic to algebras on separable spaces. -/
theorem Sector.IsTensor.isVacuum (hL : Sector.IsTensor φ φ H K L U) (hH : H.IsVacuum)
    (hK : K.IsVacuum) (ρ : NormalStarAlgHom (D.alg BiInterval.standard).alg M.alg)
    (hρ : Function.Bijective ρ) (σ' : NormalStarAlgHom (D'.alg BiInterval.standard).alg M'.alg)
    (hσ' : Function.Bijective σ') : L.IsVacuum := by
  obtain ⟨S, u₀, hul₀, hur₀⟩ := hH
  obtain ⟨T, w₀, hwl₀, hwr₀⟩ := hK
  obtain ⟨u, hul, hur⟩ : ∃ u : S.space ≃ₗᵢ[ℂ] H.space,
      (∀ x v, u (S.rep x v) = H.toBimodule.left x (u v)) ∧
        ∀ y v, u ((S.right y).unop v) = (H.toBimodule.right y).unop (u v) := ⟨u₀, hul₀, hur₀⟩
  obtain ⟨w, hwl, hwr⟩ : ∃ w : T.space ≃ₗᵢ[ℂ] K.space,
      (∀ x v, w (T.rep x v) = K.toBimodule.left x (w v)) ∧
        ∀ y v, w ((T.right y).unop v) = (K.toBimodule.right y).unop (w v) := ⟨w₀, hwl₀, hwr₀⟩
  obtain ⟨Z, V, hVl, hVr, hVl', hVr'⟩ := S.exists_tensor_of_bijective T ρ hρ σ' hσ'
  obtain ⟨m, hml, hmr⟩ := exists_tensorCongr u w
  let e := φ.iso BiInterval.standard
  have he : Function.Bijective e.toStarAlgHom := φ.bijective _
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ z, e (ι z) = z := fun z => congrArg (fun f => f z) hι'
  have hback : ∀ z, ι (e z) = z := fun z => congrArg (fun f => f z) hι
  let W : Z.space ≃ₗᵢ[ℂ] L.space := (V.trans m).trans U.symm
  have hW : ∀ v, U (W v) = m (V v) := fun v => U.apply_symm_apply _
  obtain ⟨hleft, hright⟩ := Z.toBimodule.intertwines_of_factors (L.toBimodule.restrict ι ι) W
    (fun x v => U.injective <| by
      refine (hW _).trans (Eq.trans ?_ (hL.left_leftFactor (hforth _) (W v)).symm)
      exact ((congrArg m (hVl x v)).trans (hml _ _ (hul x) _)).trans
        (congrArg _ (hW v).symm))
    (fun y v => U.injective <| by
      refine (hW _).trans (Eq.trans ?_ (hL.left_rightFactor (hforth _) (W v)).symm)
      exact ((congrArg m (hVr y v)).trans (hmr _ _ (hwl y) _)).trans
        (congrArg _ (hW v).symm))
    (fun x v => U.injective <| by
      refine (hW _).trans (Eq.trans ?_ (hL.right_leftFactor (hforth _) (W v)).symm)
      exact ((congrArg m (hVl' x v)).trans (hml _ _ (hur x) _)).trans
        (congrArg _ (hW v).symm))
    (fun y v => U.injective <| by
      refine (hW _).trans (Eq.trans ?_ (hL.right_rightFactor (hforth _) (W v)).symm)
      exact ((congrArg m (hVr' y v)).trans (hmr _ _ (hwr y) _)).trans
        (congrArg _ (hW v).symm))
  refine ⟨Z.pullback e he, W, fun z v => ?_, fun z v => ?_⟩
  · refine (hleft (e z) v).trans ?_
    exact congrArg (fun t => L.toBimodule.left t (W v)) (hback z)
  · refine (hright (e z) v).trans ?_
    exact congrArg (fun t => (L.toBimodule.right t).unop (W v)) (hback z)

end Vacuum

end ConformalNet
