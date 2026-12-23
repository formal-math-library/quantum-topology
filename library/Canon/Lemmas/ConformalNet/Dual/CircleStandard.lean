/-
Haag duality, standard arcs and the split property in a vacuum representation on the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleMoves
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# The vacuum representation on the circle

Every arc of a vacuum representation is moved onto the upper half, so what the standard form says
of the upper half holds of every arc: its commutant is the algebra of the complementary arc, and
it is in standard form. For an irreducible net the representation is irreducible. Two arcs with a
gap on both sides give a representation of the spatial tensor product, as both lie in one arc.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.commutant_algebra`: Haag duality.
* `ConformalNet.Net.CircleRep.IsVacuum.exists_standardForm`: every arc is standard.
* `ConformalNet.Net.CircleRep.IsVacuum.exists_eq_smul_one`: irreducibility.
* `ConformalNet.Net.CircleRep.exists_rep_spatialTensor`: the split property.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net}

/-- An orientation preserving embedding onto an interval induces a surjection. -/
theorem IsConformal.map_surjective_of_range (hA : A.IsConformal) {J J' : Interval}
    (ψ : Interval.Emb J J') (hψ : ψ.IsPreserving) (hr : ψ.range = J'.carrier) :
    Function.Surjective (A.map ψ) := by
  intro y
  let f := (A.normalMapHom ψ hψ).rep
  have hf : IsNormalMap fun x => f x := (A.normalMapHom ψ hψ).isNormalMap_rep
  have h : (y : (A.alg J').space →L[ℂ] (A.alg J').space) ∈ IsNormalMap.range f hf :=
    generated_le (by rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact IsNormalMap.mem_range.2 ⟨x, rfl⟩)
      (hA.le_generated ψ ψ (by rw [Set.union_self, hr]) y.2)
  obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 h
  exact ⟨x, Subtype.ext hx⟩

namespace CircleRep

variable (C : CircleRep A)

/-- The algebra of an arc. -/
def algebra (J : Interval) (hJ : J.hi - J.lo < 4) : VonNeumannAlgebra C.space :=
  IsNormalMap.range (C.act J hJ) (C.act_normal J hJ)

/-- The values of the action lie in the algebra of the arc. -/
theorem act_mem_algebra (J : Interval) (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) :
    C.act J hJ x ∈ C.algebra J hJ :=
  IsNormalMap.mem_range.2 ⟨x, rfl⟩

variable {C}

/-- The algebra of a subarc is inside. -/
theorem algebra_mono {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) : C.algebra J hJ ≤ C.algebra K hK := by
  intro z hz
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
  exact IsNormalMap.mem_range.2
    ⟨A.map (Interval.Emb.incl h₁ h₂) x, C.act_incl hJ hK _ (fun _ => rfl) x⟩

/-- The algebras of arcs with disjoint interiors commute. -/
theorem algebra_le_commutant {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4)
    (h₁ : J.hi ≤ K.lo) (h₂ : K.hi ≤ J.lo + 4) :
    C.algebra K hK ≤ (C.algebra J hJ).commutant := by
  intro z hz
  obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hz
  refine mem_commutant_iff.2 fun g hg => ?_
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
  exact (C.act_comm hJ hK h₁ h₂ x y).eq

/-- **Strong additivity on the circle.** -/
theorem algebra_eq_generated (hA : A.IsConformal) (J : Interval) (hJ : J.hi - J.lo < 4) {m : ℝ}
    (h₁ : J.lo < m) (h₂ : m < J.hi) (hJ₁ : (J.initial h₁).hi - (J.initial h₁).lo < 4)
    (hJ₂ : (J.final h₂).hi - (J.final h₂).lo < 4) :
    C.algebra J hJ = generated (↑(C.algebra (J.initial h₁) hJ₁) ∪ ↑(C.algebra (J.final h₂) hJ₂)) := by
  refine le_antisymm (fun z hz => ?_) (generated_le ?_)
  · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
    let i₁ : Interval.Emb (J.initial h₁) J := Interval.Emb.incl (le_refl J.lo) h₂.le
    let i₂ : Interval.Emb (J.final h₂) J := Interval.Emb.incl h₁.le (le_refl J.hi)
    refine IsNormalMap.apply_mem_of_generators (hA.le_generated i₁ i₂ ?_) (C.act J hJ)
      (C.act_normal J hJ) _ ?_ x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨A.map i₁ y, rfl, subset_generated _ (.inl ?_)⟩
        rw [C.act_incl hJ₁ hJ i₁ fun _ => rfl]
        exact C.act_mem_algebra _ hJ₁ y
      · refine ⟨A.map i₂ y, rfl, subset_generated _ (.inr ?_)⟩
        rw [C.act_incl hJ₂ hJ i₂ fun _ => rfl]
        exact C.act_mem_algebra _ hJ₂ y
  · exact Set.union_subset
      (fun z hz => algebra_mono hJ₁ hJ le_rfl h₂.le hz)
      (fun z hz => algebra_mono hJ₂ hJ h₁.le le_rfl hz)

/-- A move carries the algebra of an arc onto that of its image. -/
theorem MovesTo.mem_algebra_iff (hA : A.IsConformal) {V : unitary (C.space →L[ℂ] C.space)}
    {J J' : Interval} (h : C.MovesTo V J J') (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
    (z : C.space →L[ℂ] C.space) :
    (V : C.space →L[ℂ] C.space) * z * star (V : C.space →L[ℂ] C.space) ∈ C.algebra J' hJ' ↔
      z ∈ C.algebra J hJ := by
  obtain ⟨ψ, hψ, hr, hψA⟩ := h
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := IsNormalMap.mem_range.1 hz
    obtain ⟨x, rfl⟩ := hA.map_surjective_of_range ψ hψ hr y
    rw [← hψA hJ hJ'] at hy
    have h' := congrArg (fun T => star (V : C.space →L[ℂ] C.space) * T * (V : C.space →L[ℂ] C.space)) hy
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul] at h'
    simp only [mul_assoc, Unitary.star_mul_self_of_mem V.2, mul_one] at h'
    exact h' ▸ C.act_mem_algebra J hJ x
  · intro hz
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
    rw [hψA hJ hJ']
    exact C.act_mem_algebra J' hJ' _

/-- The split property on the circle: two arcs with gaps on both sides represent the spatial
tensor product. -/
theorem exists_rep_spatialTensor (hA : A.IsConformal) {J K : Interval} (hJ : J.hi - J.lo < 4)
    (hK : K.hi - K.lo < 4) (h₁ : J.hi < K.lo) (h₂ : K.hi < J.lo + 4) :
    ∃ Φ : (spatialTensor (A.alg J).alg (A.alg K).alg).toStarSubalgebra →⋆ₐ[ℂ]
        (C.space →L[ℂ] C.space),
      IsNormalMap (fun z => Φ z) ∧ (∀ x, Φ (leftFactor _ x) = C.act J hJ x) ∧
        ∀ y, Φ (rightFactor _ y) = C.act K hK y := by
  let L : Interval := ⟨J.lo, K.hi, J.lt.trans (h₁.trans K.lt)⟩
  have hL : L.hi - L.lo < 4 := by show K.hi - J.lo < 4; linarith
  let f : Interval.Emb J L :=
    Interval.Emb.incl le_rfl (show J.hi ≤ K.hi by linarith [K.lt])
  let g : Interval.Emb K L :=
    Interval.Emb.incl (show J.lo ≤ K.lo by linarith [J.lt]) le_rfl
  obtain ⟨Φ, hl, hr⟩ := hA.split f g (fun _ _ h => h) (fun _ _ h => h) (by
    rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1])
  refine ⟨(C.act L hL).comp Φ.toStarAlgHom, (C.act_normal L hL).comp Φ, fun x => ?_, fun y => ?_⟩
  · exact (congrArg (C.act L hL) (hl x)).trans (C.act_incl hJ hL f (fun _ => rfl) x)
  · exact (congrArg (C.act L hL) (hr y)).trans (C.act_incl hK hL g (fun _ => rfl) y)

variable (hC : C.IsVacuum)

include hC in
/-- The commutant of the upper half is the algebra of the lower half. -/
theorem IsVacuum.commutant_upperHalf :
    (C.algebra upperHalf upperHalf_length).commutant = C.algebra lowerHalf lowerHalf_length := by
  refine le_antisymm (fun z hz => ?_) (algebra_le_commutant _ _ le_rfl
    (by norm_num [upperHalf, lowerHalf]))
  obtain ⟨S, U, hU, hR⟩ := hC
  let z' : S.space →L[ℂ] S.space :=
    (U.symm.toContinuousLinearEquiv : C.space →L[ℂ] S.space) ∘L z ∘L
      (U.toContinuousLinearEquiv : S.space →L[ℂ] C.space)
  have hz' : z' ∈ Set.centralizer (Set.range S.rep) := by
    rintro _ ⟨x, rfl⟩
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    show U (S.rep x (U.symm (z (U v)))) = U (U.symm (z (U (S.rep x v))))
    rw [hU, U.apply_symm_apply, U.apply_symm_apply, hU]
    exact congrArg (fun T : C.space →L[ℂ] C.space => T (U v))
      (mem_commutant_iff.1 hz _ (C.act_mem_algebra _ _ x))
  obtain ⟨y, hy⟩ := (S.mem_commutant z').1 hz'
  refine IsNormalMap.mem_range.2 ⟨A.map toLowerHalf y, ContinuousLinearMap.ext fun w => ?_⟩
  have h := hR y (U.symm w)
  rw [hy, U.apply_symm_apply] at h
  rw [← h]
  show U (U.symm (z (U (U.symm w)))) = z w
  rw [U.apply_symm_apply, U.apply_symm_apply]

include hC in
/-- **Haag duality on the circle.** The commutant of the algebra of an arc is the algebra of the
complementary arc. -/
theorem IsVacuum.commutant_algebra (hA : A.IsConformal) {J K : Interval} (hJ : J.hi - J.lo < 4)
    (hK : K.hi - K.lo < 4) (h₁ : K.lo = J.hi) (h₂ : K.hi = J.lo + 4) :
    (C.algebra J hJ).commutant = C.algebra K hK := by
  obtain ⟨V, hV₁, hV₂⟩ := C.exists_movesTo_two hA J.lt (show J.hi < J.lo + 4 by linarith)
    upperHalf.lt (show upperHalf.hi < upperHalf.lo + 4 by norm_num [upperHalf])
  rw [show (⟨J.hi, J.lo + 4, _⟩ : Interval) = K from Interval.ext h₁.symm h₂.symm,
    show (⟨upperHalf.hi, upperHalf.lo + 4, _⟩ : Interval) = lowerHalf from
      Interval.ext rfl (by norm_num [upperHalf, lowerHalf])] at hV₂
  refine le_antisymm (fun z hz => ?_) (algebra_le_commutant hJ hK h₁.ge h₂.le)
  rw [← hV₂.mem_algebra_iff hA hK lowerHalf_length, ← hC.commutant_upperHalf]
  refine mem_commutant_iff.2 fun g hg => ?_
  set v := (V : C.space →L[ℂ] C.space)
  have hg' : star v * g * v ∈ C.algebra J hJ := by
    refine (hV₁.mem_algebra_iff hA hJ upperHalf_length _).1 ?_
    show v * (star v * g * v) * star v ∈ _
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem V.2, one_mul, v]
    simp only [mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
    exact hg
  have hc := congrArg (fun T => v * T * star v) (mem_commutant_iff.1 hz _ hg')
  simp only [← mul_assoc, Unitary.mul_star_self_of_mem V.2, one_mul, v] at hc ⊢
  simp only [mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one] at hc ⊢
  exact hc

include hC in
/-- **Every arc is standard.** Some standard form of the algebra of an arc is carried by a unitary
onto the circle so that the arc acts from the left and the algebra of the complementary arc is the
right action. -/
theorem IsVacuum.exists_standardForm (hA : A.IsConformal) {J K : Interval}
    (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (h₁ : K.lo = J.hi) (h₂ : K.hi = J.lo + 4) :
    ∃ (S : StandardForm (A.alg J).alg) (W : S.space ≃ₗᵢ[ℂ] C.space),
      (∀ x v, W (S.rep x v) = C.act J hJ x (W v)) ∧
        ∀ z, z ∈ C.algebra K hK ↔ ∃ y, ∀ v, W ((S.right y).unop v) = z (W v) := by
  have hhaag := hC.commutant_algebra hA hJ hK h₁ h₂
  obtain ⟨S, U, hU, hR⟩ := hC
  obtain ⟨V, ⟨ψ, hψ, hψr, hψA⟩, -⟩ := C.exists_movesTo_two hA J.lt
    (show J.hi < J.lo + 4 by linarith) upperHalf.lt
    (show upperHalf.hi < upperHalf.lo + 4 by norm_num [upperHalf])
  have hb : Function.Bijective (A.normalMapHom ψ hψ).toStarAlgHom :=
    ⟨A.map_injective ψ, hA.map_surjective_of_range ψ hψ hψr⟩
  let W : S.space ≃ₗᵢ[ℂ] C.space := U.trans (Unitary.linearIsometryEquiv (star V))
  have hW : ∀ v, W v = star (V : C.space →L[ℂ] C.space) (U v) := fun v => rfl
  have hrep : ∀ x v, W (S.rep (A.map ψ x) v) = C.act J hJ x (W v) := fun x v => by
    rw [hW, hW, hU, ← hψA hJ upperHalf_length]
    simp only [mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (star _) (V : C.space →L[ℂ] C.space),
      Unitary.star_mul_self_of_mem V.2, one_apply_eq_self]
  refine ⟨S.pullback (A.normalMapHom ψ hψ) hb, W, hrep, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · let z' : S.space →L[ℂ] S.space :=
      (W.symm.toContinuousLinearEquiv : C.space →L[ℂ] S.space) ∘L z ∘L
        (W.toContinuousLinearEquiv : S.space →L[ℂ] C.space)
    rw [← hhaag] at hz
    obtain ⟨y, hy⟩ := (S.mem_commutant z').1 (by
      rintro _ ⟨x', rfl⟩
      obtain ⟨x, rfl⟩ := hA.map_surjective_of_range ψ hψ hψr x'
      refine ContinuousLinearMap.ext fun v => W.injective ?_
      show W (S.rep (A.map ψ x) (W.symm (z (W v)))) = W (W.symm (z (W (S.rep (A.map ψ x) v))))
      rw [hrep, W.apply_symm_apply, W.apply_symm_apply, hrep]
      exact congrArg (fun T : C.space →L[ℂ] C.space => T (W v))
        (mem_commutant_iff.1 hz _ (C.act_mem_algebra _ _ x)))
    obtain ⟨y', rfl⟩ := hA.map_surjective_of_range ψ hψ hψr y
    refine ⟨y', fun v => ?_⟩
    show W ((S.right (A.map ψ y')).unop v) = _
    rw [hy]
    exact W.apply_symm_apply _
  · rintro ⟨y, hy⟩
    rw [← hhaag]
    refine mem_commutant_iff.2 fun g hg => ?_
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := W.surjective w
    show C.act J hJ x (z (W v)) = z (C.act J hJ x (W v))
    have hy' : ∀ v, W ((S.right (A.map ψ y)).unop v) = z (W v) := hy
    rw [← hy' v, ← hrep, ← hrep, ← hy']
    exact congrArg W (S.rep_right_comm _ _ v)

include hC in
/-- **Irreducibility.** For an irreducible net an operator commuting with every arc is a scalar. -/
theorem IsVacuum.exists_eq_smul_one (hirr : A.IsIrreducible) (T : C.space →L[ℂ] C.space)
    (hupper : ∀ x, Commute T (C.act upperHalf upperHalf_length x))
    (hlower : ∀ x, Commute T (C.act lowerHalf lowerHalf_length x)) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨S, U, hU, hR⟩ := hC
  let T' : S.space →L[ℂ] S.space :=
    (U.symm.toContinuousLinearEquiv : C.space →L[ℂ] S.space) ∘L T ∘L
      (U.toContinuousLinearEquiv : S.space →L[ℂ] C.space)
  have hleft : ∀ x, Commute T' (S.rep x) := fun x => ContinuousLinearMap.ext fun v => by
    refine U.injective ?_
    show U (U.symm (T (U (S.rep x v)))) = U (S.rep x (U.symm (T (U v))))
    rw [hU, hU, U.apply_symm_apply, U.apply_symm_apply]
    exact congrArg (fun a : C.space →L[ℂ] C.space => a (U v)) (hupper x).eq
  have hright : ∀ x, Commute T' (S.right x).unop := fun x => ContinuousLinearMap.ext fun v => by
    refine U.injective ?_
    show U (U.symm (T (U ((S.right x).unop v)))) = U ((S.right x).unop (U.symm (T (U v))))
    rw [hR, hR, U.apply_symm_apply, U.apply_symm_apply]
    exact congrArg (fun a : C.space →L[ℂ] C.space => a (U v)) (hlower (A.map toLowerHalf x)).eq
  obtain ⟨z, hz⟩ : T' ∈ Set.range S.rep := S.mem_range_rep _ fun g hg => by
    obtain ⟨x, rfl⟩ := (S.mem_commutant g).1 hg
    exact (hright x).symm
  have hzc : (z : (A.alg upperHalf).space →L[ℂ] (A.alg upperHalf).space) ∈
      (A.alg upperHalf).alg.commutant := S.mem_commutant_of_rep (mem_commutant_iff.2 fun g hg => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
    rw [hz]
    exact (hleft x).symm)
  obtain ⟨c, hc⟩ := (hirr upperHalf).inter_commutant.le ⟨z.2, hzc⟩
  refine ⟨c, ContinuousLinearMap.ext fun w => ?_⟩
  have h : T' (U.symm w) = c • U.symm w := by
    rw [← hz, show z = c • (1 : (A.alg upperHalf).Elements) from Subtype.ext (hc.symm.trans
      (Algebra.algebraMap_eq_smul_one c)), _root_.map_smul, _root_.map_one]
    rfl
  have h' := congrArg U h
  rw [_root_.map_smul, U.apply_symm_apply,
    show T' (U.symm w) = U.symm (T (U (U.symm w))) from rfl, U.apply_symm_apply,
    U.apply_symm_apply] at h'
  exact h'

end CircleRep

end Net

end ConformalNet
