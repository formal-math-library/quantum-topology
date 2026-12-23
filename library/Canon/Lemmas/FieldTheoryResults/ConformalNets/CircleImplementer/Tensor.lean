/-
Implementers of products of commutators on a tensor product of nets.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorTensor
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleImplementer
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# The implementer of a product of commutators on a tensor product

A circle representation of a tensor product of nets can be the tensor product of representations
of the two factors. The tensor product of two inner implementers of a diffeomorphism is then an
inner implementer, so the implementer of a product of commutators is the tensor product of those
of the two factors.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTensorCircle`: tensor products of circle representations.

## Main results

* `FieldTheoryResults.ConformalNets.isTensorCircle_of_halves`: it is enough to look at the two halves.
* `FieldTheoryResults.ConformalNets.IsInnerImplementer.tensor`: tensor products of inner implementers.
* `FieldTheoryResults.ConformalNets.IsWordImplementer.tensor`: tensor products of word implementers.
-/

open Set ConformalNet VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace ConformalNet.Net.CircleRep

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A T : Net}

/-- A representation pulled back along a natural family of normal homomorphisms. -/
def comap (C : CircleRep T) (φ : ∀ J, NormalStarAlgHom (A.alg J).alg (T.alg J).alg)
    (hφ : ∀ {J K : Interval} (f : Interval.Emb J K) x, T.map f (φ J x) = φ K (A.map f x)) :
    CircleRep A where
  space := C.space
  act J h := (C.act J h).comp (φ J).toStarAlgHom
  act_normal J h := (C.act_normal J h).comp (φ J)
  act_incl hJ hK f hf x :=
    (congrArg (C.act _ hK) (hφ f x).symm).trans (C.act_incl hJ hK f hf _)
  act_translate hJ hK f hf x :=
    (congrArg (C.act _ hK) (hφ f x).symm).trans (C.act_translate hJ hK f hf _)
  act_comm hJ hK h₁ h₂ _ _ := C.act_comm hJ hK h₁ h₂ _ _

/-- A representation amplified on the right by a Hilbert space. -/
def amplifyLeft (C : CircleRep A) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : CircleRep A where
  space := HilbertTensor C.space K
  act J h := (leftAmpHom (allOperators C.space) K).comp
    (NormalStarAlgHom.ofRep (C.act J h) (C.act_normal J h)
      fun _ => mem_allOperators _).toStarAlgHom
  act_normal J h := (isNormalMap_leftAmp (allOperators C.space)).comp
    (NormalStarAlgHom.ofRep (C.act J h) (C.act_normal J h) fun _ => mem_allOperators _)
  act_incl hJ hK f hf x := congrArg leftAmp (C.act_incl hJ hK f hf x)
  act_translate hJ hK f hf x := congrArg leftAmp (C.act_translate hJ hK f hf x)
  act_comm hJ hK h₁ h₂ x y := by
    refine HilbertTensor.ext fun u v => ?_
    show leftAmp (C.act _ hJ x) (leftAmp (C.act _ hK y) (tensorVector u v)) =
      leftAmp (C.act _ hK y) (leftAmp (C.act _ hJ x) (tensorVector u v))
    simp only [leftAmp_tensorVector]
    exact congrArg (fun P : C.space →L[ℂ] C.space => tensorVector (P u) v)
      (C.act_comm hJ hK h₁ h₂ x y).eq

/-- A representation amplified on the left by a Hilbert space. -/
def amplifyRight (C : CircleRep A) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : CircleRep A where
  space := HilbertTensor K C.space
  act J h := (rightAmpHom K (allOperators C.space)).comp
    (NormalStarAlgHom.ofRep (C.act J h) (C.act_normal J h)
      fun _ => mem_allOperators _).toStarAlgHom
  act_normal J h := (isNormalMap_rightAmp (allOperators C.space)).comp
    (NormalStarAlgHom.ofRep (C.act J h) (C.act_normal J h) fun _ => mem_allOperators _)
  act_incl hJ hK f hf x := congrArg rightAmp (C.act_incl hJ hK f hf x)
  act_translate hJ hK f hf x := congrArg rightAmp (C.act_translate hJ hK f hf x)
  act_comm hJ hK h₁ h₂ x y := by
    refine HilbertTensor.ext fun u v => ?_
    show rightAmp (C.act _ hJ x) (rightAmp (C.act _ hK y) (tensorVector u v)) =
      rightAmp (C.act _ hK y) (rightAmp (C.act _ hJ x) (tensorVector u v))
    simp only [rightAmp_tensorVector]
    exact congrArg (fun P : C.space →L[ℂ] C.space => tensorVector u (P v))
      (C.act_comm hJ hK h₁ h₂ x y).eq

end ConformalNet.Net.CircleRep

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B T : Net} (τ : Net.TensorProduct A B T) {C₁ : Net.CircleRep A}
  {C₂ : Net.CircleRep B} {C : Net.CircleRep T}

/-- `R` reads `C` as the tensor product of `C₁` and `C₂`: the first factor of an arc acts on the
first space and the second factor on the second. -/
def IsTensorCircle (C₁ : Net.CircleRep A) (C₂ : Net.CircleRep B) (C : Net.CircleRep T)
    (R : C.space ≃ₗᵢ[ℂ] HilbertTensor C₁.space C₂.space) : Prop :=
  ∀ J hJ, (∀ x v, R (C.act J hJ (τ.first J x) v) = leftAmp (C₁.act J hJ x) (R v)) ∧
    ∀ y v, R (C.act J hJ (τ.second J y) v) = rightAmp (C₂.act J hJ y) (R v)

variable {τ} {R : C.space ≃ₗᵢ[ℂ] HilbertTensor C₁.space C₂.space}

/-- The two halves are enough. -/
theorem isTensorCircle_of_halves (hA : A.IsConformal) (hB : B.IsConformal)
    (hu₁ : ∀ x v, R (C.act upperHalf Net.upperHalf_length (τ.first _ x) v) =
      leftAmp (C₁.act upperHalf Net.upperHalf_length x) (R v))
    (hu₂ : ∀ y v, R (C.act upperHalf Net.upperHalf_length (τ.second _ y) v) =
      rightAmp (C₂.act upperHalf Net.upperHalf_length y) (R v))
    (hl₁ : ∀ x v, R (C.act Net.lowerHalf Net.lowerHalf_length (τ.first _ x) v) =
      leftAmp (C₁.act Net.lowerHalf Net.lowerHalf_length x) (R v))
    (hl₂ : ∀ y v, R (C.act Net.lowerHalf Net.lowerHalf_length (τ.second _ y) v) =
      rightAmp (C₂.act Net.lowerHalf Net.lowerHalf_length y) (R v)) :
    IsTensorCircle τ C₁ C₂ C R := by
  have h₁ := isCircleIntertwiner_of_halves (C := C.comap τ.first fun f x => τ.map_first f x)
    (C' := C₁.amplifyLeft C₂.space) hA (NetIso.id A) (R := R) hu₁ hl₁
  have h₂ := isCircleIntertwiner_of_halves (C := C.comap τ.second fun f x => τ.map_second f x)
    (C' := C₂.amplifyRight C₁.space) hB (NetIso.id B) (R := R) hu₂ hl₂
  exact fun J hJ => ⟨fun x v => h₁ J hJ x v, fun y v => h₂ J hJ y v⟩

/-- An operator that commutes with the amplified actions of all arcs commutes with an amplified
inner implementer. -/
theorem IsInnerImplementer.commute_leftAmp {Φ : ℝ → ℝ}
    {V : unitary (C₁.space →L[ℂ] C₁.space)} (hV : IsInnerImplementer C₁ V Φ) {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X : HilbertTensor C₁.space K →L[ℂ] HilbertTensor C₁.space K}
    (hX : ∀ J hJ x, leftAmp (C₁.act J hJ x) * X = X * leftAmp (C₁.act J hJ x)) :
    leftAmp (V : C₁.space →L[ℂ] C₁.space) * X = X * leftAmp (V : C₁.space →L[ℂ] C₁.space) := by
  refine commute_leftAmp_of_generated (S := {s | ∃ J hJ x, C₁.act J hJ x = s})
    (fun s ⟨J, hJ, x, e⟩ => ⟨J, hJ, star x, e ▸ map_star _ x⟩)
    (fun s ⟨J, hJ, x, e⟩ => e ▸ hX J hJ x) ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_)
  have hc : ∀ g, g ∈ StarSubalgebra.centralizer ℂ
      {s : C₁.space →L[ℂ] C₁.space | ∃ J hJ x, C₁.act J hJ x = s} →
      g * (V : C₁.space →L[ℂ] C₁.space) = V * g := fun g hg => (hV.2 g fun J hJ x =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨J, hJ, x, rfl⟩).1.symm).eq
  exact ⟨hc g hg, hc _ (star_mem hg)⟩

/-- An operator that commutes with the actions of all arcs amplified on the other side commutes
with an inner implementer so amplified. -/
theorem IsInnerImplementer.commute_rightAmp {Φ : ℝ → ℝ}
    {V : unitary (C₂.space →L[ℂ] C₂.space)} (hV : IsInnerImplementer C₂ V Φ) {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X : HilbertTensor K C₂.space →L[ℂ] HilbertTensor K C₂.space}
    (hX : ∀ J hJ x, rightAmp (C₂.act J hJ x) * X = X * rightAmp (C₂.act J hJ x)) :
    rightAmp (V : C₂.space →L[ℂ] C₂.space) * X = X * rightAmp (V : C₂.space →L[ℂ] C₂.space) := by
  refine commute_rightAmp_of_generated (S := {s | ∃ J hJ x, C₂.act J hJ x = s})
    (fun s ⟨J, hJ, x, e⟩ => ⟨J, hJ, star x, e ▸ map_star _ x⟩)
    (fun s ⟨J, hJ, x, e⟩ => e ▸ hX J hJ x) ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_)
  have hc : ∀ g, g ∈ StarSubalgebra.centralizer ℂ
      {s : C₂.space →L[ℂ] C₂.space | ∃ J hJ x, C₂.act J hJ x = s} →
      g * (V : C₂.space →L[ℂ] C₂.space) = V * g := fun g hg => (hV.2 g fun J hJ x =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨J, hJ, x, rfl⟩).1.symm).eq
  exact ⟨hc g hg, hc _ (star_mem hg)⟩

/-- **Tensor products of inner implementers are inner implementers.** -/
theorem IsInnerImplementer.tensor (hR : IsTensorCircle τ C₁ C₂ C R) {Φ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ)
    {V₁ : unitary (C₁.space →L[ℂ] C₁.space)} {V₂ : unitary (C₂.space →L[ℂ] C₂.space)}
    (h₁ : IsInnerImplementer C₁ V₁ Φ) (h₂ : IsInnerImplementer C₂ V₂ Φ) :
    ∃ V : unitary (C.space →L[ℂ] C.space), IsInnerImplementer C V Φ ∧
      ∀ v, R ((V : C.space →L[ℂ] C.space) v) =
        map (V₁ : C₁.space →L[ℂ] C₁.space) (V₂ : C₂.space →L[ℂ] C₂.space) (R v) := by
  let m : HilbertTensor C₁.space C₂.space →L[ℂ] HilbertTensor C₁.space C₂.space :=
    map (V₁ : C₁.space →L[ℂ] C₁.space) (V₂ : C₂.space →L[ℂ] C₂.space)
  have hm : m ∈ unitary _ := by
    constructor <;>
      rw [star_map, ← HilbertTensor.map_mul] <;>
      simp only [Unitary.star_mul_self_of_mem V₁.2, Unitary.star_mul_self_of_mem V₂.2,
        Unitary.mul_star_self_of_mem V₁.2, Unitary.mul_star_self_of_mem V₂.2,
        HilbertTensor.map_one]
  let V : unitary (C.space →L[ℂ] C.space) :=
    ⟨R.symm.conjStarAlgEquiv m, Unitary.map_mem R.symm.conjStarAlgEquiv hm⟩
  have hV : ∀ v, R ((V : C.space →L[ℂ] C.space) v) = m (R v) := fun v => R.apply_symm_apply _
  have hmove : ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
      (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = Φ t) →
      (∀ x, m * leftAmp (C₁.act J hJ x) = leftAmp (C₁.act J' hJ' (A.map f x)) * m) ∧
        ∀ y, m * rightAmp (C₂.act J hJ y) = rightAmp (C₂.act J' hJ' (B.map f y)) * m :=
    fun hJ hJ' f hf => ⟨fun x => map_comp_leftAmp (implements_mul h₁.1 hJ hJ' f hf x),
      fun y => map_comp_rightAmp (implements_mul h₂.1 hJ hJ' f hf y)⟩
  refine ⟨V, ⟨?_, fun X hX => ?_⟩, hV⟩
  · intro J J' hJ hJ' f hf z
    obtain ⟨k₁, k₂⟩ := hmove hJ hJ' f hf
    have hp : f.IsPreserving := fun s t hst => Subtype.coe_lt_coe.1
      (by rw [hf, hf]; exact hΦ.strictMono hst)
    have key : ∀ a a', (∀ v, (V : C.space →L[ℂ] C.space) (C.act J hJ a v) =
        C.act J' hJ' a' ((V : C.space →L[ℂ] C.space) v)) →
        Unitary.conjStarAlgAut ℂ _ V (C.act J hJ a) = C.act J' hJ' a' := fun a a' h => by
      show (V : C.space →L[ℂ] C.space) * C.act J hJ a * star (V : C.space →L[ℂ] C.space) = _
      rw [show (V : C.space →L[ℂ] C.space) * C.act J hJ a = C.act J' hJ' a' * V from
        ContinuousLinearMap.ext h, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
    refine DFunLike.congr_fun (hom_ext_of_factors (τ.iso J) (τ.bijective J)
      ((Unitary.conjStarAlgAut ℂ _ V).toStarAlgHom.comp (C.act J hJ))
      ((C.act J' hJ').comp (T.normalMapHom f hp).toStarAlgHom) ?_
      ((C.act_normal J' hJ').comp (T.normalMapHom f hp)) ?_ ?_) z
    · exact (isNormalMap_conjRep (allOperators C.space) (Unitary.linearIsometryEquiv V)).comp
        (NormalStarAlgHom.ofRep (C.act J hJ) (C.act_normal J hJ) fun _ => mem_allOperators _)
    · intro z x hz
      rw [show z = τ.first J x from (τ.bijective J).1 (hz.trans (τ.iso_first J x).symm)]
      refine key _ _ fun v => R.injective ?_
      rw [hV, (hR J hJ).1]
      refine (DFunLike.congr_fun (k₁ x) (R v)).trans (Eq.symm ?_)
      refine (congrArg (fun a => R (C.act J' hJ' a ((V : C.space →L[ℂ] C.space) v)))
        (τ.map_first f x)).trans ?_
      rw [(hR J' hJ').1, hV]
      rfl
    · intro z y hz
      rw [show z = τ.second J y from (τ.bijective J).1 (hz.trans (τ.iso_second J y).symm)]
      refine key _ _ fun v => R.injective ?_
      rw [hV, (hR J hJ).2]
      refine (DFunLike.congr_fun (k₂ y) (R v)).trans (Eq.symm ?_)
      refine (congrArg (fun a => R (C.act J' hJ' a ((V : C.space →L[ℂ] C.space) v)))
        (τ.map_second f y)).trans ?_
      rw [(hR J' hJ').2, hV]
      rfl
  · let Y := R.conjStarAlgEquiv X
    have hY : ∀ v, Y (R v) = R (X v) := fun v => congrArg (fun w => R (X w)) (R.symm_apply_apply v)
    have hc : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) {a}
        {P : HilbertTensor C₁.space C₂.space →L[ℂ] HilbertTensor C₁.space C₂.space},
        (∀ v, R (C.act J hJ a v) = P (R v)) → P * Y = Y * P := fun hJ a P h =>
      ContinuousLinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := R.surjective w
        show P (Y (R v)) = Y (P (R v))
        rw [hY, ← h, ← h, hY]
        exact congrArg (fun Q : C.space →L[ℂ] C.space => R (Q v)) (hX _ hJ a).eq.symm
    have c₁ := h₁.commute_leftAmp fun J hJ x => hc hJ ((hR J hJ).1 x)
    have c₂ := h₂.commute_rightAmp fun J hJ y => hc hJ ((hR J hJ).2 y)
    have c : m * Y = Y * m := by
      show map _ _ * Y = Y * map _ _
      rw [map_eq_mul, mul_assoc, c₂, ← mul_assoc, c₁, mul_assoc]
    refine ContinuousLinearMap.ext fun v => R.injective ?_
    show R (X (V.1 v)) = R (V.1 (X v))
    rw [hV, ← hY, ← hY, hV]
    exact (DFunLike.congr_fun c (R v)).symm

/-- **The implementer of a product of commutators on a tensor product is the tensor product of
those of the factors.** -/
theorem IsWordImplementer.tensor (hR : IsTensorCircle τ C₁ C₂ C R)
    {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l)
    {U₁ : unitary (C₁.space →L[ℂ] C₁.space)} (hU₁ : IsWordImplementer C₁ l U₁)
    {U₂ : unitary (C₂.space →L[ℂ] C₂.space)} (hU₂ : IsWordImplementer C₂ l U₂)
    {U : unitary (C.space →L[ℂ] C.space)} (hU : IsWordImplementer C l U) (v : C.space) :
    R ((U : C.space →L[ℂ] C.space) v) =
      map (U₁ : C₁.space →L[ℂ] C₁.space) (U₂ : C₂.space →L[ℂ] C₂.space) (R v) := by
  induction l generalizing U₁ U₂ U v with
  | nil =>
    obtain rfl : U = 1 := hU
    obtain rfl : U₁ = 1 := hU₁
    obtain rfl : U₂ = 1 := hU₂
    simp
  | cons p l ih =>
    obtain ⟨V₁, W₁, U₁', hV₁, hW₁, hU₁', rfl⟩ := hU₁
    obtain ⟨V₂, W₂, U₂', hV₂, hW₂, hU₂', rfl⟩ := hU₂
    obtain ⟨V, hV, hVv⟩ := hV₁.tensor hR (h p List.mem_cons_self).1 hV₂
    obtain ⟨W, hW, hWv⟩ := hW₁.tensor hR (h p List.mem_cons_self).2 hW₂
    obtain ⟨_, _, U', _, _, hU', -⟩ := id hU
    have ih' := fun w => ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hU₁' hU₂' hU' w
    rw [IsWordImplementer.unique h hU ⟨V, W, U', hV, hW, hU', rfl⟩]
    have hstar : ∀ {Z : unitary (C.space →L[ℂ] C.space)} {a : C₁.space →L[ℂ] C₁.space}
        {b : C₂.space →L[ℂ] C₂.space}, (∀ w, R ((Z : C.space →L[ℂ] C.space) w) = map a b (R w)) →
        a ∈ unitary _ → b ∈ unitary _ →
        ∀ w, R (star (Z : C.space →L[ℂ] C.space) w) = map (star a) (star b) (R w) := by
      intro Z a b hZ ha hb w
      have e := hZ (star (Z : C.space →L[ℂ] C.space) w)
      rw [show (Z : C.space →L[ℂ] C.space) (star (Z : C.space →L[ℂ] C.space) w) = w from
        DFunLike.congr_fun (Unitary.mul_star_self_of_mem Z.2) w] at e
      rw [e]
      show _ = (map (star a) (star b) * map a b) _
      rw [← HilbertTensor.map_mul, Unitary.star_mul_self_of_mem ha,
        Unitary.star_mul_self_of_mem hb, HilbertTensor.map_one]
      rfl
    simp only [Submonoid.coe_mul, Unitary.coe_star, HilbertTensor.map_mul, mul_apply_eq_comp,
      hVv, hWv, hstar hVv V₁.2 V₂.2, hstar hWv W₁.2 W₂.2, ih']

end FieldTheoryResults.ConformalNets
