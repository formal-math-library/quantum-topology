import Canon.KTheory.RealK
import Canon.Lemmas.FreeFermion.MomentumGroups
import Canon.Lemmas.KTheory.Monodromy
import Canon.Lemmas.FreeFermion.Table
import Canon.Lemmas.FurtherTheory.KTheory.PairReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Canon.Lemmas.ComplementaryLemmas.RealK.Suspension
import Canon.Lemmas.ComplementaryLemmas.RealK.Double
import Canon.Lemmas.ComplementaryLemmas.RealK.Complexify

/-!
# Tests for Real K-theory

Balls, spheres and collapsed spaces; bundles over discrete spaces with trivial involution and
their classification by rank; the groups of a point in degree zero; the monodromy of pulled-back
classes on pseudo-circles, which tells bundles of the same rank apart; pullbacks as the classes of
bundles mapping fibrewise isomorphically; the exact sequences of a compact pair and the pair with
empty subspace; the relative groups of the library; complex K-theory from exchanged copies and real
K-theory from the trivial involution.
-/

noncomputable section

open Bundle

namespace KTheory.Sanity

/-! ### Spaces -/

theorem trivial_conj {X : Type} [TopologicalSpace X] (x : X) :
    (RealSpace.trivial X).conj x = x := rfl

/-- A space with trivial involution keeps its topology: the circle stays connected. -/
theorem trivial_circle_preconnected : PreconnectedSpace (RealSpace.trivial Circle).carrier :=
  inferInstanceAs (PreconnectedSpace Circle)

/-- The involution of a Real space is a bijection, so constant maps are none. -/
theorem conj_bijective (X : RealSpace) : Function.Bijective X.conj :=
  Function.Involutive.bijective X.conj_conj

/-- The momentum torus `T̄^d`: the torus of dimension `d` with the involution that inverts every
coordinate. -/
def momentumTorus (d : ℕ) : RealSpace where
  carrier := Fin d → Circle
  conj := ⟨fun z j => (z j)⁻¹, continuous_pi fun j => (continuous_apply j).inv⟩
  conj_conj z := funext fun j => inv_inv (z j)

theorem circle_inv_eq_self_iff (z : Circle) : z⁻¹ = z ↔ z = 1 ∨ z = Circle.exp Real.pi := by
  have hz : (z : ℂ) * z = 1 ↔ (z : ℂ) = 1 ∨ (z : ℂ) = -1 := mul_self_eq_one_iff
  have hpi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [inv_eq_iff_mul_eq_one, ← Circle.coe_inj, Circle.coe_mul, Circle.coe_one, hz,
    ← Circle.coe_inj (x := z), ← Circle.coe_inj (x := z), Circle.coe_one, hpi]

/-- The fixed points of the momentum torus are its `2^d` points of coordinates `±1`. -/
theorem momentumTorus_fixed (d : ℕ) (z : Fin d → Circle) :
    (momentumTorus d).conj z = z ↔ ∀ j, z j = 1 ∨ z j = Circle.exp Real.pi := by
  simp only [← circle_inv_eq_self_iff]
  exact funext_iff

theorem point_subsingleton : Subsingleton RealSpace.point.carrier := inferInstanceAs (Subsingleton PUnit)

theorem point_inhabited : Nonempty RealSpace.point.carrier := inferInstanceAs (Nonempty PUnit)

theorem prod_conj (X Y : RealSpace) (x : X.carrier) (y : Y.carrier) :
    (X.prod Y).conj (x, y) = (X.conj x, Y.conj y) := rfl

theorem ball_conj_reversed (p r : ℕ) (v : (RealSpace.ball p r).carrier) (j : Fin p) :
    ((RealSpace.ball p r).conj v).1 (.inl j) = -v.1 (.inl j) := by
  change RealSpace.reverse p r v.1 (.inl j) = _
  simp [RealSpace.reverse]

theorem ball_conj_fixed (p r : ℕ) (v : (RealSpace.ball p r).carrier) (j : Fin r) :
    ((RealSpace.ball p r).conj v).1 (.inr j) = v.1 (.inr j) := by
  change RealSpace.reverse p r v.1 (.inr j) = _
  simp [RealSpace.reverse]

theorem ball_zero_left_conj (r : ℕ) (v : (RealSpace.ball 0 r).carrier) :
    (RealSpace.ball 0 r).conj v = v := by
  apply Subtype.ext
  ext i
  rcases i with j | j
  · exact j.elim0
  · exact ball_conj_fixed 0 r v j

theorem ball_zero_mem (p r : ℕ) :
    (0 : EuclideanSpace ℝ (Fin p ⊕ Fin r)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ _) 1 := by
  simp

theorem sphere_zero_empty : RealSpace.sphere 0 0 = ∅ := by
  ext v
  change ‖_‖ = 1 ↔ False
  simp [EuclideanSpace.norm_eq]

theorem center_notMem_sphere (p r : ℕ) :
    (⟨0, ball_zero_mem p r⟩ : (RealSpace.ball p r).carrier) ∉ RealSpace.sphere p r := by
  intro h
  change ‖(0 : EuclideanSpace ℝ (Fin p ⊕ Fin r))‖ = 1 at h
  simp at h

theorem unit_mem_sphere (p r : ℕ) (i : Fin p ⊕ Fin r) :
    (⟨EuclideanSpace.single i 1, by simp⟩ : (RealSpace.ball p r).carrier) ∈
      RealSpace.sphere p r := by
  show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
  simp

/-- In momentum space the involution moves a unit vector. -/
theorem ball_one_zero_moves :
    ∃ v : (RealSpace.ball 1 0).carrier, (RealSpace.ball 1 0).conj v ≠ v := by
  refine ⟨⟨EuclideanSpace.single (.inl 0) 1, by simp⟩, fun h => ?_⟩
  have h₁ := congrArg (fun w => (w : (RealSpace.ball 1 0).carrier).1 (.inl 0)) h
  erw [ball_conj_reversed 1 0 _ 0] at h₁
  norm_num at h₁

section Collapse

variable {X : Type} [TopologicalSpace X] {Y : Set X}

theorem collapse_mem_eq_base {x : X} (hx : x ∈ Y) :
    (Quot.mk _ (Sum.inl x) : Collapse X Y) = collapseBase X Y PUnit.unit :=
  Quot.sound ⟨hx, True.intro⟩

theorem collapse_notMem_ne_base {x : X} (hx : x ∉ Y) :
    (Quot.mk _ (Sum.inl x) : Collapse X Y) ≠ collapseBase X Y PUnit.unit := by
  intro h
  let f : X ⊕ PUnit → Prop := Sum.elim (fun x => x ∈ Y) fun _ => True
  have h₁ : f (Sum.inl x) = f (Sum.inr PUnit.unit) :=
    congrArg (Quot.lift f fun a b hab => propext ⟨fun _ => hab.2, fun _ => hab.1⟩) h
  exact hx (cast h₁.symm True.intro)

omit [TopologicalSpace X] in
theorem collapse_notMem_injective {x y : X} (hx : x ∉ Y)
    (h : (Quot.mk _ (Sum.inl x) : Collapse X Y) = Quot.mk _ (Sum.inl y)) : x = y := by
  let f : X ⊕ PUnit → Prop := fun a => a = Sum.inl x
  have h₁ : f (Sum.inl x) = f (Sum.inl y) :=
    congrArg (Quot.lift f fun a b hab => propext
      ⟨fun ha => (hx (by subst ha; exact hab.1)).elim, fun hb => (hx (by subst hb; exact hab.2)).elim⟩) h
  exact (Sum.inl_injective (cast h₁ rfl)).symm

/-- With nothing to collapse, the result is the space and one further point. -/
theorem collapse_empty_bijective :
    Function.Bijective (Quot.mk _ : X ⊕ PUnit → Collapse X (∅ : Set X)) := by
  refine ⟨?_, Quot.mk_surjective⟩
  rintro (x | u) (y | v) h
  · exact congrArg Sum.inl (collapse_notMem_injective (Set.notMem_empty x) h)
  · exact (collapse_notMem_ne_base (Set.notMem_empty x) h).elim
  · exact (collapse_notMem_ne_base (Set.notMem_empty y) h.symm).elim
  · rfl

theorem collapse_conj (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y)
    (x : X.carrier) :
    (X.collapse Y hY).conj (Quot.mk _ (Sum.inl x)) = Quot.mk _ (Sum.inl (X.conj x)) := rfl

theorem collapse_conj_base (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    (X.collapse Y hY).conj (collapseBase X.carrier Y PUnit.unit) =
      collapseBase X.carrier Y PUnit.unit := rfl

theorem discrete_collapse [DiscreteTopology X] : DiscreteTopology (Collapse X Y) :=
  discreteTopology_iff_forall_isOpen.2 fun _ =>
    isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_discrete _)

end Collapse

/-! ### Bundles -/

section Bundles

variable {X : RealSpace}

theorem conjMap_I_smul (ξ : RealBundle X) {x y : X.carrier} (e : y = X.conj x)
    (v : ξ.bundle.E x) : ξ.conjMap e (Complex.I • v) = -(Complex.I • ξ.conjMap e v) := by
  simp [LinearMap.map_smulₛₗ]

/-- A quaternionic structure is not a Real structure. -/
theorem not_conjMap_sq_neg (ξ : RealBundle X) (x : X.carrier) (hx : x = X.conj x)
    (v : ξ.bundle.E x) (hv : v ≠ 0) : ξ.conjMap hx (ξ.conjMap hx v) ≠ -v := by
  rw [ξ.conjMap_conjMap]
  intro h
  apply hv
  have h₂ : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  simpa using h₂

theorem isomorphic_refl (ξ : RealBundle X) : ξ.Isomorphic ξ :=
  ⟨fun _ => LinearEquiv.refl ℂ _, continuous_id, continuous_id, fun _ _ => rfl⟩

theorem isomorphic_symm {ξ η : RealBundle X} (h : ξ.Isomorphic η) : η.Isomorphic ξ := by
  obtain ⟨f, f₁, f₂, f₃⟩ := h
  refine ⟨fun x => (f x).symm, f₂, by simpa using f₁, fun {x y} e v => ?_⟩
  apply (f y).injective
  rw [f₃, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem whitneySum_conjMap (ξ η : RealBundle X) {x y : X.carrier} (e : y = X.conj x)
    (v : ξ.bundle.E x) (w : η.bundle.E x) :
    (ξ.whitneySum η).conjMap e (v, w) = (ξ.conjMap e v, η.conjMap e w) := rfl

theorem pullback_conjMap {W : RealSpace} (f : C(W.carrier, X.carrier))
    (hf : ∀ w, f (W.conj w) = X.conj (f w)) (ξ : RealBundle X) {w z : W.carrier}
    (e : z = W.conj w) (v : ξ.bundle.E (f w)) :
    (RealBundle.pullback f hf ξ).conjMap e v =
      ξ.conjMap (show f z = X.conj (f w) by rw [e, hf]) v := rfl

theorem bundle_finite {B : Type} [TopologicalSpace B] (α : ComplexVectorBundle B) (x : B) :
    FiniteDimensional ℂ (α.E x) := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, -, -⟩ := α.locallyTrivial x
  exact FiniteDimensional.of_injective (φ x)
    (Function.LeftInverse.injective (fun v => h₁ x hx v))

theorem finrank_whitneySum {B : Type} [TopologicalSpace B] (α β : ComplexVectorBundle B) (x : B) :
    Module.finrank ℂ ((α.whitneySum β).E x) =
      Module.finrank ℂ (α.E x) + Module.finrank ℂ (β.E x) :=
  have := bundle_finite α x
  have := bundle_finite β x
  Module.finrank_prod

theorem of_whitneySum (ξ η : RealBundle X) : KR.of (ξ.whitneySum η) = KR.of ξ + KR.of η := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of (ξ.whitneySum η) - .of ξ - .of η) : KR X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure ⟨_, ξ, η, isomorphic_refl _, rfl⟩)
  rwa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h

theorem of_eq_of_isomorphic_sum {ζ ξ η : RealBundle X} (h : ζ.Isomorphic (ξ.whitneySum η)) :
    KR.of ζ = KR.of ξ + KR.of η := by
  have h' : (QuotientAddGroup.mk (FreeAbelianGroup.of ζ - .of ξ - .of η) : KR X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨ζ, ξ, η, h, rfl⟩)
  rwa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h'

/-- Isomorphic bundles have the same class. -/
theorem of_eq_of_isomorphic {ξ η : RealBundle X} (h : ξ.Isomorphic η) :
    KR.of ξ = KR.of η := by
  obtain ⟨f, f₁, f₂, f₃⟩ := h
  have h₂ : (ξ.whitneySum ξ).Isomorphic (η.whitneySum ξ) := by
    refine ⟨fun x => (f x).prodCongr (LinearEquiv.refl ℂ _), ?_, ?_, fun e v => ?_⟩
    · exact (RealBundle.sum_isInducing η.bundle ξ.bundle).continuous_iff.2
        ((f₁.comp (continuous_fst.comp
          (RealBundle.sum_isInducing ξ.bundle ξ.bundle).continuous)).prodMk
          (continuous_snd.comp (RealBundle.sum_isInducing ξ.bundle ξ.bundle).continuous))
    · exact (RealBundle.sum_isInducing ξ.bundle ξ.bundle).continuous_iff.2
        ((f₂.comp (continuous_fst.comp
          (RealBundle.sum_isInducing η.bundle ξ.bundle).continuous)).prodMk
          (continuous_snd.comp (RealBundle.sum_isInducing η.bundle ξ.bundle).continuous))
    · exact Prod.ext (f₃ e v.1) rfl
  exact add_right_cancel ((of_whitneySum ξ ξ).symm.trans (of_eq_of_isomorphic_sum h₂))

/-- An additive invariant of Real bundles factors through `KR`. -/
def KR.lift {A : Type*} [AddCommGroup A] (d : RealBundle X → A)
    (hd : ∀ ζ ξ η : RealBundle X, ζ.Isomorphic (ξ.whitneySum η) → d ζ = d ξ + d η) :
    KR X →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift d) <| by
    rw [realKRelations, AddSubgroup.closure_le]
    rintro _ ⟨ζ, ξ, η, h, rfl⟩
    simp [hd ζ ξ η h]

theorem KR.lift_of {A : Type*} [AddCommGroup A] (d : RealBundle X → A)
    (hd : ∀ ζ ξ η : RealBundle X, ζ.Isomorphic (ξ.whitneySum η) → d ζ = d ξ + d η)
    (ξ : RealBundle X) : KR.lift d hd (KR.of ξ) = d ξ := by
  simp [KR.lift, KR.of]

/-- The rank at a point. -/
def KR.rankAt (x : X.carrier) : KR X →+ ℤ :=
  KR.lift (fun ξ => (Module.finrank ℂ (ξ.bundle.E x) : ℤ)) fun ζ ξ η ⟨f, _, _, _⟩ => by
    rw [(f x).finrank_eq]
    exact_mod_cast finrank_whitneySum ξ.bundle η.bundle x

theorem KR.rankAt_of (x : X.carrier) (ξ : RealBundle X) :
    KR.rankAt x (KR.of ξ) = (Module.finrank ℂ (ξ.bundle.E x) : ℤ) :=
  KR.lift_of _ _ ξ

theorem rankAt_pullback {W : RealSpace} (f : C(W.carrier, X.carrier))
    (hf : ∀ w, f (W.conj w) = X.conj (f w)) (w : W.carrier) (a : KR X) :
    KR.rankAt w (KR.pullback f hf a) = KR.rankAt (f w) a := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => simp
    | pure ξ =>
      change KR.rankAt w (KR.pullback f hf (KR.of ξ)) = KR.rankAt (f w) (KR.of ξ)
      have : KR.pullback f hf (KR.of ξ) = KR.of (RealBundle.pullback f hf ξ) := by
        simp [KR.pullback, KR.of]
      rw [this, KR.rankAt_of, KR.rankAt_of]
      rfl
    | neg a ha => simp only [QuotientAddGroup.mk_neg, map_neg, ha]
    | add a b ha hb => simp only [QuotientAddGroup.mk_add, map_add, ha, hb]

end Bundles

/-! ### Two Real structures on one trivial bundle -/

section Mobius

/-- The inducing map of a trivial bundle into the product. -/
theorem trivialBundle_isInducing (B : Type) [TopologicalSpace B] (n : ℕ) :
    Topology.IsInducing fun p : TotalSpace ℂ
      (ComplexVectorBundle.trivial n : ComplexVectorBundle B).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd B (Fin n → ℂ)).comp (Topology.IsInducing.induced
    fun p : TotalSpace ℂ (ComplexVectorBundle.trivial n : ComplexVectorBundle B).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial B (Fin n → ℂ))))

/-- The trivial line bundle with the conjugation followed by a phase. -/
def phaseLine (g : C(Circle, Circle)) : RealBundle (RealSpace.trivial Circle) where
  bundle := ComplexVectorBundle.trivial 1
  conjMap {x _} _ :=
    { toFun := fun v => ((fun i => (g x : ℂ) * starRingEnd ℂ (v i)) : Fin 1 → ℂ)
      map_add' := fun v w => by
        funext i
        show (g x : ℂ) * starRingEnd ℂ (v i + w i) = _
        rw [map_add, mul_add]
        rfl
      map_smul' := fun c v => by
        funext i
        show (g x : ℂ) * starRingEnd ℂ (c * v i) = starRingEnd ℂ c * ((g x : ℂ) * starRingEnd ℂ (v i))
        rw [map_mul]; ring }
  conjMap_conjMap {x y} h _ v := by
    have hxy : y = x := h
    subst hxy
    funext i
    show (g y : ℂ) * starRingEnd ℂ ((g y : ℂ) * starRingEnd ℂ (v i)) = v i
    rw [map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj, Circle.normSq_coe,
      Complex.ofReal_one, one_mul]
  continuous_conjMap := by
    have hi := trivialBundle_isInducing Circle 1
    exact hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
      (continuous_pi fun i => (continuous_subtype_val.comp (g.continuous.comp
        (continuous_fst.comp hi.continuous))).mul
        (Complex.continuous_conj.comp ((continuous_apply i).comp
          (continuous_snd.comp hi.continuous)))))

/-- Over the circle with trivial involution the trivial bundle and the Möbius bundle are
isomorphic as complex bundles and are not isomorphic as Real ones. -/
theorem mobius_not_isomorphic :
    ¬ (phaseLine (ContinuousMap.const _ 1)).Isomorphic (phaseLine (ContinuousMap.id Circle)) := by
  rintro ⟨h, h₁, -, h₂⟩
  let f : Circle → (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) := fun z => h z
  let u : Circle → ℂ := fun z =>
    (show Fin 1 → ℂ from h z (show Fin 1 → ℂ from fun _ => 1)) 0
  have hu : Continuous u := by
    have hi := trivialBundle_isInducing Circle 1
    have hs : Continuous fun z : Circle => (⟨z, (show Fin 1 → ℂ from fun _ => 1)⟩ :
        TotalSpace ℂ (ComplexVectorBundle.trivial 1 : ComplexVectorBundle Circle).E) :=
      hi.continuous_iff.2 (continuous_id.prodMk continuous_const)
    exact (continuous_apply 0).comp (continuous_snd.comp (hi.continuous.comp (h₁.comp hs)))
  have key : ∀ z : Circle, u z = (z : ℂ) * starRingEnd ℂ (u z) := fun z => by
    have e := congrArg (fun w : Fin 1 → ℂ => w 0)
      (h₂ (rfl : (z : Circle) = z) (show Fin 1 → ℂ from fun _ => 1))
    have hone : (fun _ : Fin 1 => ((1 : Circle) : ℂ) * starRingEnd ℂ (1 : ℂ)) = fun _ => 1 := by
      simp
    change (show Fin 1 → ℂ from h z (show Fin 1 → ℂ from fun _ : Fin 1 =>
      ((1 : Circle) : ℂ) * starRingEnd ℂ (1 : ℂ))) 0 = (z : ℂ) * starRingEnd ℂ (u z) at e
    rw [hone] at e
    exact e
  have hne : ∀ z, u z ≠ 0 := fun z hz => by
    have h₀ : f z (fun _ => 1) = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hz
    have h' := (f z).injective (h₀.trans (map_zero (f z)).symm)
    exact one_ne_zero (congrFun h' (0 : Fin 1))
  let w : ℝ → ℂ := fun θ => u (Circle.exp θ) * Complex.exp (-((θ : ℂ) / 2 * Complex.I))
  have hreal : ∀ θ, (w θ).im = 0 := fun θ => by
    apply Complex.conj_eq_iff_im.1
    have he : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) / 2 * Complex.I)) =
        Complex.exp ((θ : ℂ) / 2 * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    have hc : starRingEnd ℂ (Complex.exp (-((θ : ℂ) / 2 * Complex.I))) =
        Complex.exp ((θ : ℂ) / 2 * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I, map_div₀, Complex.conj_ofNat]
    calc starRingEnd ℂ (w θ) = starRingEnd ℂ (u (Circle.exp θ)) *
          starRingEnd ℂ (Complex.exp (-((θ : ℂ) / 2 * Complex.I))) := map_mul _ _ _
      _ = ((Circle.exp θ : Circle) : ℂ) * starRingEnd ℂ (u (Circle.exp θ)) *
          Complex.exp (-((θ : ℂ) / 2 * Complex.I)) := by
        rw [hc, ← he, Circle.coe_exp]; ring
      _ = w θ := by rw [← key]
  have hcont : Continuous fun θ => (w θ).re :=
    Complex.continuous_re.comp ((hu.comp Circle.exp.continuous).mul (by fun_prop))
  have hne' : ∀ θ, (w θ).re ≠ 0 := fun θ h' =>
    mul_ne_zero (hne _) (Complex.exp_ne_zero _) (Complex.ext h' (hreal θ) : w θ = 0)
  have hflip : w (2 * Real.pi) = -w 0 := by
    show u (Circle.exp (2 * Real.pi)) * _ = -(u (Circle.exp 0) * _)
    have he : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) / 2 * Complex.I)) = -1 := by
      rw [show (((2 * Real.pi : ℝ) : ℂ)) / 2 * Complex.I = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [Circle.exp_two_pi, Circle.exp_zero, he]
    simp
  have hsign : (w (2 * Real.pi)).re = -(w 0).re := by rw [hflip, Complex.neg_re]
  rcases lt_or_gt_of_ne (hne' 0) with h' | h'
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h'.le⟩
      ⟨2 * Real.pi, by rw [hsign]; linarith⟩
    exact hne' θ hθ
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hcont
      ⟨2 * Real.pi, by rw [hsign]; linarith⟩ ⟨0, h'.le⟩
    exact hne' θ hθ

open Classical in
/-- The structure map of a Real bundle is continuous: over the circle with the trivial involution,
the conjugation of the trivial line bundle with its sign changed over the point `1` is not one. -/
theorem not_exists_jumpLine :
    ¬ ∃ (ξ : RealBundle (RealSpace.trivial Circle)) (e : ∀ z, ξ.bundle.E z ≃ₗ[ℂ] ℂ),
      Continuous (fun p : TotalSpace ℂ ξ.bundle.E => e p.proj p.snd) ∧
      Continuous (fun q : (RealSpace.trivial Circle).carrier × ℂ =>
        (⟨q.1, (e q.1).symm q.2⟩ : TotalSpace ℂ ξ.bundle.E)) ∧
      ∀ z (v : ξ.bundle.E z), e z (ξ.conjMap (y := z) rfl v) =
        (if z = (1 : Circle) then -1 else 1) * starRingEnd ℂ (e z v) := by
  rintro ⟨ξ, e, h1, h2, h3⟩
  have hc : Continuous fun z : Circle => (if z = 1 then -1 else 1 : ℂ) :=
    (h1.comp (ξ.continuous_conjMap.comp
      (h2.comp (continuous_id.prodMk (continuous_const (y := 1)))))).congr fun z => by
        refine ((h3 z _).trans (congrArg (fun w : ℂ => _ * starRingEnd ℂ w)
          ((e z).apply_symm_apply 1))).trans ?_
        rw [map_one, mul_one]
        rfl
  have hπ : Circle.exp Real.pi ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp] at this
    norm_num at this
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge (Complex.continuous_re.comp hc)
    (c := (0 : ℝ)) ⟨1, by simp⟩ ⟨Circle.exp Real.pi, by simp [hπ]⟩
  by_cases h : z = 1 <;> simp [h] at hz

end Mobius

/-! ### Discrete spaces -/

section Discrete

/-- The topology of the sum of the fibres. -/
@[instance_reducible]
def ofRanksTopology {B : Type} (n : B → ℕ) :
    TopologicalSpace (TotalSpace ℂ fun x => Fin (n x) → ℂ) :=
  ⨆ x, TopologicalSpace.coinduced (fun v : Fin (n x) → ℂ => ⟨x, v⟩) inferInstance

theorem ofRanks_continuous_mk {B : Type} (n : B → ℕ) (x : B) :
    @Continuous _ _ inferInstance (ofRanksTopology n)
      fun v : Fin (n x) → ℂ => (⟨x, v⟩ : TotalSpace ℂ fun x => Fin (n x) → ℂ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun y => TopologicalSpace.coinduced
    (fun v : Fin (n y) → ℂ => (⟨y, v⟩ : TotalSpace ℂ fun x => Fin (n x) → ℂ)) inferInstance) x)

/-- The bundle on a discrete space with given ranks. -/
def ofRanks {B : Type} [TopologicalSpace B] [DiscreteTopology B] (n : B → ℕ) :
    ComplexVectorBundle B :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => Fin (n x) → ℂ) := ofRanksTopology n
  { E := fun x => Fin (n x) → ℂ
    totalSpace := ofRanksTopology n
    continuous_proj := continuous_iSup_dom.2 fun x =>
      continuous_coinduced_dom.2 continuous_const
    locallyTrivial := fun x => by
      classical
      refine ⟨Fin (n x) → ℂ, inferInstance, inferInstance, inferInstance, {x},
        fun y => if h : y = x then h ▸ LinearMap.id else 0,
        fun y => if h : y = x then h ▸ LinearMap.id else 0, isOpen_discrete _, rfl,
        fun y hy v => by cases Set.mem_singleton_iff.1 hy; simp,
        fun y hy v => by cases Set.mem_singleton_iff.1 hy; simp, ?_, ?_⟩
      · refine Continuous.continuousOn ?_
        refine continuous_iSup_dom.2 fun y => continuous_coinduced_dom.2 ?_
        exact continuous_const.prodMk (LinearMap.continuous_of_finiteDimensional
          (if h : y = x then h ▸ LinearMap.id else (0 : (Fin (n y) → ℂ) →ₗ[ℂ] Fin (n x) → ℂ)))
      · refine ((ofRanks_continuous_mk n x).comp continuous_snd).continuousOn.congr ?_
        rintro ⟨y, w⟩ ⟨(hy : y = x), -⟩
        subst hy
        simp }

theorem finrank_ofRanks {B : Type} [TopologicalSpace B] [DiscreteTopology B] (n : B → ℕ) (x : B) :
    Module.finrank ℂ ((ofRanks n).E x) = n x :=
  Module.finrank_fin_fun (R := ℂ) (n := n x)

/-- Over a discrete base, maps of total spaces that are linear on fibres are continuous. -/
theorem continuous_of_discrete {B : Type} [TopologicalSpace B] [DiscreteTopology B]
    (α : ComplexVectorBundle B) {T : Type} [TopologicalSpace T] (g : TotalSpace ℂ α.E → T)
    (hg : ∀ (x : B) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] (ψ : F →ₗ[ℂ] α.E x),
      Continuous fun w : F => g ⟨x, ψ w⟩) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, -, c, -⟩ := α.locallyTrivial p.proj
  have hopen : IsOpen (TotalSpace.proj ⁻¹' ({p.proj} : Set B) : Set (TotalSpace ℂ α.E)) :=
    (isOpen_discrete _).preimage α.continuous_proj
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds rfl)
  have hc := (c.mono fun q (hq : q.proj = p.proj) => show q.proj ∈ U from hq ▸ hx).snd
  refine ((hg p.proj F (ψ p.proj)).comp_continuousOn hc).congr ?_
  rintro ⟨y, v⟩ (rfl : y = p.proj)
  simp [h₁ _ hx]

theorem continuous_fibrewise {B : Type} [TopologicalSpace B] [DiscreteTopology B]
    (α β : ComplexVectorBundle B) (h : ∀ x, α.E x →ₗ[ℂ] β.E x) :
    Continuous fun p : TotalSpace ℂ α.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ β.E) := by
  refine continuous_of_discrete α _ fun x F _ _ _ ψ => ?_
  obtain ⟨F', i₁, i₂, i₃, U, φ, ψ', -, hx, h₁, -, -, c'⟩ := β.locallyTrivial x
  have hc : Continuous fun w : F =>
      (⟨x, ψ' x ((φ x ∘ₗ h x ∘ₗ ψ) w)⟩ : TotalSpace ℂ β.E) :=
    c'.comp_continuous
      (continuous_const.prodMk (LinearMap.continuous_of_finiteDimensional (φ x ∘ₗ h x ∘ₗ ψ)))
      fun w => ⟨hx, Set.mem_univ _⟩
  exact hc.congr fun w => by simp [h₁ x hx]

variable {X : RealSpace} [DiscreteTopology X.carrier]

/-- Coordinatewise conjugation, into the coordinates named by an equality. -/
def castConj {m n : ℕ} (h : m = n) : (Fin m → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) where
  toFun v i := starRingEnd ℂ (v (Fin.cast h.symm i))
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- The Real bundle with given ranks, constant on orbits, over a discrete space. -/
def realOfRanks (n : X.carrier → ℕ) (hn : ∀ x, n (X.conj x) = n x) : RealBundle X where
  bundle := ofRanks n
  conjMap {x y} e := castConj (show n x = n y by rw [e, hn])
  conjMap_conjMap _ _ v := by
    funext i
    show starRingEnd ℂ (starRingEnd ℂ _) = _
    rw [Complex.conj_conj]
    rfl
  continuous_conjMap := continuous_of_discrete _ _ fun x F _ _ _ ψ => by
    let _ := ofRanksTopology n
    have h : n x = n (X.conj x) := (hn x).symm
    refine (ofRanks_continuous_mk n (X.conj x)).comp (g := fun v => (⟨X.conj x, v⟩ :
      TotalSpace ℂ fun x => Fin (n x) → ℂ))
      (f := fun w : F => (fun i => starRingEnd ℂ ((show Fin (n x) → ℂ from ψ w)
        (Fin.cast h.symm i)) : Fin (n (X.conj x)) → ℂ)) ?_
    exact continuous_pi fun i => Complex.continuous_conj.comp
      (LinearMap.continuous_of_finiteDimensional
        ((LinearMap.proj _ : (Fin (n x) → ℂ) →ₗ[ℂ] ℂ).comp ψ))

theorem finrank_realOfRanks (n : X.carrier → ℕ) (hn : ∀ x, n (X.conj x) = n x) (x : X.carrier) :
    Module.finrank ℂ ((realOfRanks n hn).bundle.E x) = n x :=
  finrank_ofRanks n x

/-- A conjugate-linear involution has a basis of fixed vectors. -/
theorem exists_fixed_basis {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (σ : E →ₛₗ[starRingEnd ℂ] E) (hσ : ∀ v, σ (σ v) = v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, σ (b i) = b i := by
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent ℂ {v : E | σ v = v}
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → E)) := by
    rw [Subtype.range_coe, hspan]
    intro v _
    have h₁ : v + σ v ∈ Submodule.span ℂ {v : E | σ v = v} :=
      Submodule.subset_span (show σ (v + σ v) = v + σ v by rw [map_add, hσ, add_comm])
    have h₂ : Complex.I • (v - σ v) ∈ Submodule.span ℂ {v : E | σ v = v} :=
      Submodule.subset_span (show σ (Complex.I • (v - σ v)) = Complex.I • (v - σ v) by
        rw [LinearMap.map_smulₛₗ, map_sub, hσ, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    have key : v = (1 / 2 : ℂ) • (v + σ v) - (Complex.I / 2) • (Complex.I • (v - σ v)) := by
      have hI : Complex.I / 2 * Complex.I = -(1 / 2 : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
        ring
      rw [smul_smul, hI, neg_smul, sub_neg_eq_add, ← smul_add]
      rw [show v + σ v + (v - σ v) = (2 : ℂ) • v by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [key]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  let b := Module.Basis.mk hli htop
  have : Fintype s := Module.Basis.fintypeIndexOfRankLtAleph0 b (Module.rank_lt_aleph0 ℂ E) |> id
  let e : s ≃ Fin (Module.finrank ℂ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  exact ⟨b.reindex e, fun i => by simpa [b] using hsub (e.symm i).2⟩

/-- With trivial involution on a discrete base, the ranks determine a Real bundle. -/
theorem isomorphic_of_ranks (htriv : ∀ x, X.conj x = x) (ξ η : RealBundle X)
    (h : ∀ x, Module.finrank ℂ (ξ.bundle.E x) = Module.finrank ℂ (η.bundle.E x)) :
    ξ.Isomorphic η := by
  have := fun x => bundle_finite ξ.bundle x
  have := fun x => bundle_finite η.bundle x
  choose b hb using fun x => exists_fixed_basis (ξ.conjMap (htriv x).symm)
    fun v => ξ.conjMap_conjMap _ _ v
  choose c hc using fun x => exists_fixed_basis (η.conjMap (htriv x).symm)
    fun v => η.conjMap_conjMap _ _ v
  let f := fun x => (b x).equiv (c x) (finCongr (h x))
  refine ⟨f, continuous_fibrewise _ _ fun x => (f x).toLinearMap,
    continuous_fibrewise _ _ fun x => (f x).symm.toLinearMap, fun {x y} e v => ?_⟩
  obtain rfl : y = x := e.trans (htriv x)
  have : (f y).toLinearMap.comp (ξ.conjMap e) = (η.conjMap e).comp (f y).toLinearMap :=
    (b y).ext fun i => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show ξ.conjMap e (b y i) = b y i from hb y i, Module.Basis.equiv_apply]
      exact (hc y _).symm
  exact LinearMap.congr_fun this v

omit [DiscreteTopology X.carrier] in
theorem KR.exists_eq_sub (a : KR X) (z : RealBundle X) :
    ∃ ξ η : RealBundle X, a = KR.of ξ - KR.of η := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => exact ⟨z, z, (sub_self _).symm⟩
    | pure ξ =>
      exact ⟨ξ.whitneySum z, z, by rw [of_whitneySum, add_sub_cancel_right]; rfl⟩
    | neg a ha =>
      obtain ⟨ξ, η, h⟩ := ha
      exact ⟨η, ξ, by rw [QuotientAddGroup.mk_neg, h, neg_sub]⟩
    | add a b ha hb =>
      obtain ⟨ξ, η, h⟩ := ha
      obtain ⟨ξ', η', h'⟩ := hb
      exact ⟨ξ.whitneySum ξ', η.whitneySum η', by
        rw [QuotientAddGroup.mk_add, h, h', of_whitneySum, of_whitneySum]; abel⟩

/-- With trivial involution on a discrete base, an element of `KR` is determined by its ranks. -/
theorem KR.eq_of_rankAt (htriv : ∀ x, X.conj x = x) {a b : KR X}
    (h : ∀ x, KR.rankAt x a = KR.rankAt x b) : a = b := by
  obtain ⟨ξ, η, hd⟩ := KR.exists_eq_sub (a - b) (realOfRanks (fun _ => 0) fun _ => rfl)
  have hr : ∀ x, Module.finrank ℂ (ξ.bundle.E x) = Module.finrank ℂ (η.bundle.E x) := fun x => by
    have h₁ := congrArg (KR.rankAt x) hd
    rw [map_sub, map_sub, h x, sub_self, KR.rankAt_of, KR.rankAt_of] at h₁
    omega
  rw [of_eq_of_isomorphic (isomorphic_of_ranks htriv ξ η hr), sub_self, sub_eq_zero] at hd
  exact hd

end Discrete

/-! ### The groups of a point -/

section Point

theorem point_rank_bijective : Function.Bijective (KR.rankAt (X := RealSpace.point) PUnit.unit) := by
  have : DiscreteTopology RealSpace.point.carrier := inferInstanceAs (DiscreteTopology PUnit)
  refine ⟨fun a b h => KR.eq_of_rankAt (fun _ => rfl) fun _ => h, fun k => ?_⟩
  refine ⟨KR.of (realOfRanks (X := RealSpace.point) (fun _ => k.toNat) fun _ => rfl) -
    KR.of (realOfRanks (X := RealSpace.point) (fun _ => (-k).toNat) fun _ => rfl), ?_⟩
  refine (map_sub _ _ _).trans ?_
  erw [KR.rankAt_of, KR.rankAt_of, finrank_realOfRanks, finrank_realOfRanks]
  exact Int.toNat_sub_toNat_neg k

/-- The group of a point is `ℤ`, by the rank. -/
theorem kr_point : Nonempty (KR RealSpace.point ≃+ ℤ) :=
  ⟨AddEquiv.ofBijective _ point_rank_bijective⟩

/-- The relative group of a one-point space and the empty subspace is `ℤ`. -/
theorem relativeKR_onePoint (X : RealSpace) [DiscreteTopology X.carrier]
    [Subsingleton X.carrier] (x₀ : X.carrier) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y)
    (hx₀ : x₀ ∉ Y) :
    Function.Bijective fun a : relativeKR X Y hY =>
      KR.rankAt (X := X.collapse Y hY) (Quot.mk _ (Sum.inl x₀)) a.1 := by
  have : DiscreteTopology (X.collapse Y hY).carrier := discrete_collapse
  have htriv : ∀ q, (X.collapse Y hY).conj q = q := Quot.ind fun a => by
    rcases a with x | u
    · rw [collapse_conj, Subsingleton.elim (X.conj x) x]
    · rfl
  have hbase : ∀ a : relativeKR X Y hY,
      KR.rankAt (X := X.collapse Y hY) (collapseBase X.carrier Y PUnit.unit) a.1 = 0 := fun a => by
    have h := congrArg (KR.rankAt (X := RealSpace.point) PUnit.unit) (AddMonoidHom.mem_ker.1 a.2)
    exact (rankAt_pullback (X := X.collapse Y hY) (W := RealSpace.point) _ _ PUnit.unit
      a.1).symm.trans (h.trans (map_zero _))
  refine ⟨fun a b h => Subtype.ext (KR.eq_of_rankAt htriv (Quot.ind fun c => ?_)), fun k => ?_⟩
  · rcases c with x | u
    · cases Subsingleton.elim x x₀
      exact h
    · exact (hbase a).trans (hbase b).symm
  · classical
    let p : (X.collapse Y hY).carrier := Quot.mk _ (Sum.inl x₀)
    let n : ℤ → (X.collapse Y hY).carrier → ℕ := fun k q => if q = p then k.toNat else 0
    let a : KR (X.collapse Y hY) := KR.of (realOfRanks (n k) fun q => by rw [htriv]) -
      KR.of (realOfRanks (n (-k)) fun q => by rw [htriv])
    have ha : ∀ q, KR.rankAt q a = if q = p then k else 0 := fun q => by
      simp only [a, n, map_sub, KR.rankAt_of, finrank_realOfRanks]
      split_ifs
      · exact Int.toNat_sub_toNat_neg k
      · simp
    have hk : a ∈ relativeKR X Y hY := by
      have : DiscreteTopology (RealSpace.trivial PUnit.{1}).carrier :=
        inferInstanceAs (DiscreteTopology PUnit)
      refine AddMonoidHom.mem_ker.2 (KR.eq_of_rankAt (fun _ => rfl) fun u => ?_)
      refine (rankAt_pullback (X := X.collapse Y hY) _ _ u a).trans ?_
      rw [ha, if_neg, map_zero]
      exact (collapse_notMem_ne_base hx₀).symm
    exact ⟨⟨a, hk⟩, (ha p).trans (if_pos rfl)⟩

theorem relativeKR_point_empty :
    Nonempty (relativeKR RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+ ℤ) := by
  have : DiscreteTopology RealSpace.point.carrier := inferInstanceAs (DiscreteTopology PUnit)
  have : Subsingleton RealSpace.point.carrier := point_subsingleton
  exact ⟨AddEquiv.ofBijective ((KR.rankAt _).comp (relativeKR _ _ _).subtype)
    (relativeKR_onePoint RealSpace.point PUnit.unit ∅ (Set.mapsTo_empty _ _)
      (Set.notMem_empty _))⟩

/-- Collapsing a whole one-point space leaves nothing. -/
theorem relativeKR_point_univ (a : relativeKR RealSpace.point Set.univ (Set.mapsTo_univ _ _)) :
    a = 0 := by
  have : DiscreteTopology RealSpace.point.carrier := inferInstanceAs (DiscreteTopology PUnit)
  have : DiscreteTopology (RealSpace.point.collapse Set.univ (Set.mapsTo_univ _ _)).carrier :=
    discrete_collapse
  refine Subtype.ext (KR.eq_of_rankAt (Quot.ind fun c => ?_) (Quot.ind fun c => ?_))
  · rcases c with u | u <;> rfl
  · have hq : (Quot.mk _ c : Collapse PUnit.{1} Set.univ) = collapseBase _ _ PUnit.unit := by
      rcases c with u | u
      · exact collapse_mem_eq_base (Set.mem_univ u)
      · rfl
    have h := congrArg (KR.rankAt (X := RealSpace.point) PUnit.unit) (AddMonoidHom.mem_ker.1 a.2)
    have h' := (rankAt_pullback (X := RealSpace.point.collapse Set.univ (Set.mapsTo_univ _ _))
      (W := RealSpace.point) _ _ PUnit.unit a.1).symm.trans (h.trans (map_zero _))
    rw [ZeroMemClass.coe_zero, map_zero]
    exact (congrArg (fun q => KR.rankAt (X := RealSpace.point.collapse Set.univ _) q a.1) hq).trans h'

/-- Collapsing everything leaves nothing after suspension either. -/
theorem higherKR_point_univ :
    Subsingleton (higherKR 0 RealSpace.point Set.univ (Set.mapsTo_univ _ _)) := by
  let X := RealSpace.point.prod (RealSpace.ball 0 0)
  let Y : Set X.carrier := RealSpace.point.suspensionBoundary 0 Set.univ
  have hY := RealSpace.point.mapsTo_suspensionBoundary 0 Set.univ (Set.mapsTo_univ _ _)
  have : Subsingleton X.carrier := ⟨fun v w =>
    Prod.ext rfl (Subtype.ext (PiLp.ext fun i => i.elim Fin.elim0 Fin.elim0))⟩
  have : DiscreteTopology X.carrier := inferInstance
  have : DiscreteTopology (X.collapse Y hY).carrier := discrete_collapse
  refine ⟨fun (a b : relativeKR X Y hY) => Subtype.ext (KR.eq_of_rankAt (Quot.ind fun c => ?_)
    (Quot.ind fun c => ?_))⟩
  · rcases c with x | u
    · rw [collapse_conj, Subsingleton.elim (X.conj x) x]
    · rfl
  · have hq : (Quot.mk _ c : Collapse X.carrier Y) = collapseBase _ _ PUnit.unit := by
      rcases c with x | u
      · exact collapse_mem_eq_base (Or.inr (Set.mem_univ _))
      · rfl
    have h₀ : ∀ a : relativeKR X Y hY,
        KR.rankAt (X := X.collapse Y hY) (collapseBase _ _ PUnit.unit) a.1 = 0 := fun a =>
      (rankAt_pullback (X := X.collapse Y hY) (W := RealSpace.point) _ _ PUnit.unit a.1).symm.trans
        ((congrArg (KR.rankAt (X := RealSpace.point) PUnit.unit) (AddMonoidHom.mem_ker.1 a.2)).trans
          (map_zero _))
    exact (congrArg (fun q => KR.rankAt (X := X.collapse Y hY) q a.1) hq).trans
      (((h₀ a).trans (h₀ b).symm).trans
        (congrArg (fun q => KR.rankAt (X := X.collapse Y hY) q b.1) hq).symm)

/-- In degree `0` and dimension `0` the group of momentum space is `ℤ`. -/
theorem momentumKR_zero_zero : Nonempty (momentumKR 0 0 ≃+ ℤ) := by
  let X := (RealSpace.ball 0 0).prod (RealSpace.ball 0 0)
  have : Subsingleton (RealSpace.ball 0 0).carrier :=
    ⟨fun v w => Subtype.ext (PiLp.ext fun i => i.elim Fin.elim0 Fin.elim0)⟩
  have : Subsingleton X.carrier :=
    inferInstanceAs (Subsingleton ((RealSpace.ball 0 0).carrier × (RealSpace.ball 0 0).carrier))
  have : DiscreteTopology X.carrier := inferInstance
  let x₀ : X.carrier := (⟨0, ball_zero_mem 0 0⟩, ⟨0, ball_zero_mem 0 0⟩)
  have hx₀ : x₀ ∉ (RealSpace.ball 0 0).suspensionBoundary 0 (RealSpace.sphere 0 0) := by
    rintro (h | h) <;> exact center_notMem_sphere 0 0 h
  exact ⟨AddEquiv.ofBijective ((KR.rankAt _).comp (relativeKR X _
    ((RealSpace.ball 0 0).mapsTo_suspensionBoundary 0 _ (RealSpace.mapsTo_sphere 0 0))).subtype)
    (relativeKR_onePoint X x₀ _ _ hx₀)⟩

/-- In particular the group of momentum space is not zero. -/
theorem momentumKR_zero_zero_nontrivial : Nontrivial (momentumKR 0 0) :=
  momentumKR_zero_zero.elim fun e => e.toEquiv.nontrivial

end Point

/-! ### Complex groups -/

section Complex

variable {B : Type} [TopologicalSpace B]

/-- The rank at a point, on bundles up to isomorphism. -/
def vectRank (x : B) : Vect B →+ ℤ where
  toFun := Quotient.lift (fun α : ComplexVectorBundle B => (Module.finrank ℂ (α.E x) : ℤ))
    fun _ _ ⟨f, _, _⟩ => by simp only [(f x).finrank_eq]
  map_zero' := by
    change (Module.finrank ℂ ((ComplexVectorBundle.trivial 0 : ComplexVectorBundle B).E x) : ℤ) = 0
    exact_mod_cast Module.finrank_fin_fun (R := ℂ) (n := 0)
  map_add' a b := Quotient.inductionOn₂ a b fun α β => by
    change (Module.finrank ℂ ((α.whitneySum β).E x) : ℤ) =
      (Module.finrank ℂ (α.E x) : ℤ) + Module.finrank ℂ (β.E x)
    exact_mod_cast finrank_whitneySum α β x

/-- The rank at a point, on complex K-theory. -/
def complexRankAt (x : B) : ComplexKTheory B →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift (vectRank x)

theorem complexRankAt_of (x : B) (α : ComplexVectorBundle B) :
    complexRankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk α)) =
      (Module.finrank ℂ (α.E x) : ℤ) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (vectRank x)) (Vect.mk α)

theorem complex_exists_eq_sub (a : ComplexKTheory B) :
    ∃ α β : ComplexVectorBundle B, a = Algebra.GrothendieckAddGroup.of (Vect.mk α) -
      Algebra.GrothendieckAddGroup.of (Vect.mk β) := by
  have h : a = AddMonoidHom.id _ a := rfl
  rw [← Algebra.GrothendieckAddGroup.lift.apply_symm_apply (AddMonoidHom.id (ComplexKTheory B)),
    Algebra.GrothendieckAddGroup.lift_apply] at h
  obtain ⟨α, hα⟩ := Quotient.exists_rep ((AddLocalization.addMonoidOf ⊤).sec a).1
  obtain ⟨β, hβ⟩ := Quotient.exists_rep (((AddLocalization.addMonoidOf ⊤).sec a).2 : Vect B)
  refine ⟨α, β, ?_⟩
  rw [show Vect.mk α = _ from hα, show Vect.mk β = _ from hβ]
  exact h

theorem complexRankAt_pullback {A : Type} [TopologicalSpace A] (f : C(A, B)) (x : A)
    (a : ComplexKTheory B) :
    complexRankAt x (complexKPullback f a) = complexRankAt (f x) a := by
  obtain ⟨α, β, rfl⟩ := complex_exists_eq_sub a
  have h : ∀ α : ComplexVectorBundle B,
      complexKPullback f (Algebra.GrothendieckAddGroup.of (Vect.mk α)) =
        Algebra.GrothendieckAddGroup.of (Vect.mk (ComplexVectorBundle.pullback f α)) := fun α =>
    DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
      (Algebra.GrothendieckAddGroup.of.comp (Vect.pullback f))) (Vect.mk α)
  rw [map_sub, map_sub, map_sub, h, h, complexRankAt_of, complexRankAt_of, complexRankAt_of,
    complexRankAt_of]
  rfl

theorem complex_eq_of_rankAt [DiscreteTopology B] {a b : ComplexKTheory B}
    (h : ∀ x, complexRankAt x a = complexRankAt x b) : a = b := by
  obtain ⟨α, β, hd⟩ := complex_exists_eq_sub (a - b)
  have hr : ∀ x, Module.finrank ℂ (α.E x) = Module.finrank ℂ (β.E x) := fun x => by
    have h₁ := congrArg (complexRankAt x) hd
    rw [map_sub, map_sub, h x, sub_self, complexRankAt_of, complexRankAt_of] at h₁
    omega
  have := fun x => bundle_finite α x
  have := fun x => bundle_finite β x
  let f := fun x => LinearEquiv.ofFinrankEq (α.E x) (β.E x) (hr x)
  have hiso : Vect.mk α = Vect.mk β := Quotient.sound
    ⟨f, continuous_fibrewise _ _ fun x => (f x).toLinearMap,
      continuous_fibrewise _ _ fun x => (f x).symm.toLinearMap⟩
  rw [hiso, sub_self, sub_eq_zero] at hd
  exact hd

theorem relativeK_onePoint (X : Type) [TopologicalSpace X] [DiscreteTopology X] [Subsingleton X]
    (x₀ : X) (Y : Set X) (hx₀ : x₀ ∉ Y) :
    Function.Bijective fun a : relativeK X Y =>
      complexRankAt (B := Collapse X Y) (Quot.mk _ (Sum.inl x₀)) a.1 := by
  have : DiscreteTopology (Collapse X Y) := discrete_collapse
  have hbase : ∀ a : relativeK X Y,
      complexRankAt (collapseBase X Y PUnit.unit) a.1 = 0 := fun a =>
    (complexRankAt_pullback _ PUnit.unit a.1).symm.trans
      ((congrArg (complexRankAt PUnit.unit) (AddMonoidHom.mem_ker.1 a.2)).trans (map_zero _))
  refine ⟨fun a b h => Subtype.ext (complex_eq_of_rankAt (Quot.ind fun c => ?_)), fun k => ?_⟩
  · rcases c with x | u
    · cases Subsingleton.elim x x₀
      exact h
    · exact (hbase a).trans (hbase b).symm
  · classical
    let p : Collapse X Y := Quot.mk _ (Sum.inl x₀)
    let n : ℤ → Collapse X Y → ℕ := fun k q => if q = p then k.toNat else 0
    let a : ComplexKTheory (Collapse X Y) :=
      Algebra.GrothendieckAddGroup.of (Vect.mk (ofRanks (n k))) -
        Algebra.GrothendieckAddGroup.of (Vect.mk (ofRanks (n (-k))))
    have ha : ∀ q, complexRankAt q a = if q = p then k else 0 := fun q => by
      simp only [a, n, map_sub, complexRankAt_of, finrank_ofRanks]
      split_ifs
      · exact Int.toNat_sub_toNat_neg k
      · simp
    have hk : a ∈ relativeK X Y := by
      refine AddMonoidHom.mem_ker.2 (complex_eq_of_rankAt fun u => ?_)
      rw [complexRankAt_pullback, ha, if_neg, map_zero]
      exact (collapse_notMem_ne_base hx₀).symm
    exact ⟨⟨a, hk⟩, (ha p).trans (if_pos rfl)⟩

/-- Collapsing everything leaves nothing in complex K-theory. -/
theorem relativeK_univ [Subsingleton B] [DiscreteTopology B] (a : relativeK B Set.univ) : a = 0 := by
  have : DiscreteTopology (Collapse B Set.univ) := discrete_collapse
  refine Subtype.ext (complex_eq_of_rankAt (Quot.ind fun c => ?_))
  have hq : (Quot.mk _ c : Collapse B Set.univ) = collapseBase _ _ PUnit.unit := by
    rcases c with x | u
    · exact collapse_mem_eq_base (Set.mem_univ x)
    · rfl
  rw [hq, ← complexRankAt_pullback, AddMonoidHom.mem_ker.1 a.2]
  simp

/-- Collapsing everything leaves nothing after suspension either. -/
theorem higherK_point_univ : Subsingleton (higherK 0 PUnit.{1} Set.univ) := by
  let X := PUnit.{1} × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1
  let Y : Set X := {z | ‖(z.2 : EuclideanSpace ℝ (Fin 0))‖ = 1 ∨ z.1 ∈ (Set.univ : Set PUnit.{1})}
  have : Subsingleton X := ⟨fun v w => Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _))⟩
  have : DiscreteTopology X := inferInstance
  have : DiscreteTopology (Collapse X Y) := discrete_collapse
  have hq : ∀ q : Collapse X Y, q = collapseBase _ _ PUnit.unit := Quot.ind fun c => by
    rcases c with x | u
    · exact collapse_mem_eq_base (Or.inr (Set.mem_univ _))
    · rfl
  have h₀ : ∀ a : relativeK X Y,
      complexRankAt (collapseBase X Y PUnit.unit) a.1 = 0 := fun a => by
    rw [← complexRankAt_pullback, AddMonoidHom.mem_ker.1 a.2, map_zero]
  exact ⟨fun (a b : relativeK X Y) => Subtype.ext (complex_eq_of_rankAt fun q => by
    rw [hq q, h₀, h₀])⟩

/-- The complex group of a point is `ℤ` in degree `0`. -/
theorem higherK_zero_point : Nonempty (higherK 0 PUnit.{1} ∅ ≃+ ℤ) := by
  let X := PUnit.{1} × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1
  have : Subsingleton X := ⟨fun v w => Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _))⟩
  have : DiscreteTopology X := inferInstance
  let x₀ : X := (PUnit.unit, ⟨0, by simp⟩)
  let Y : Set X := {z | ‖(z.2 : EuclideanSpace ℝ (Fin 0))‖ = 1 ∨ z.1 ∈ (∅ : Set PUnit.{1})}
  have hx₀ : x₀ ∉ Y := by simp [x₀, Y]
  exact ⟨AddEquiv.ofBijective ((complexRankAt _).comp (relativeK X Y).subtype)
    (relativeK_onePoint X x₀ Y hx₀)⟩

/-- In degree `0` and dimension `0` the complex group of momentum space is `ℤ`. -/
theorem momentumK_zero_zero : Nonempty (momentumK 0 0 ≃+ ℤ) := by
  let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 ×
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1
  have : Subsingleton X := ⟨fun v w => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
    (Subtype.ext (Subsingleton.elim _ _))⟩
  have : DiscreteTopology X := inferInstance
  let x₀ : X := (⟨0, by simp⟩, ⟨0, by simp⟩)
  let Y : Set X := {z | ‖(z.2 : EuclideanSpace ℝ (Fin 0))‖ = 1 ∨
    z.1 ∈ {v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 |
      ‖(v : EuclideanSpace ℝ (Fin 0))‖ = 1}}
  have hx₀ : x₀ ∉ Y := by simp [x₀, Y]
  exact ⟨AddEquiv.ofBijective ((complexRankAt _).comp (relativeK X Y).subtype)
    (relativeK_onePoint X x₀ Y hx₀)⟩

/-- In particular the complex group of momentum space is not zero. -/
theorem momentumK_zero_zero_nontrivial : Nontrivial (momentumK 0 0) :=
  momentumK_zero_zero.elim fun e => e.toEquiv.nontrivial

end Complex

/-- The real group of a point is `ℤ` in degree `0`. -/
theorem higherKR_zero_point :
    Nonempty (higherKR 0 RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+ ℤ) := by
  let X := RealSpace.point.prod (RealSpace.ball 0 0)
  have : Subsingleton X.carrier := ⟨fun v w =>
    Prod.ext rfl (Subtype.ext (PiLp.ext fun i => i.elim Fin.elim0 Fin.elim0))⟩
  have : DiscreteTopology X.carrier := inferInstance
  let x₀ : X.carrier := (PUnit.unit, ⟨0, ball_zero_mem 0 0⟩)
  have hx₀ : x₀ ∉ RealSpace.point.suspensionBoundary 0 ∅ := by
    rintro (h | h)
    · exact center_notMem_sphere 0 0 h
    · exact h
  exact ⟨AddEquiv.ofBijective ((KR.rankAt _).comp (relativeKR X _
    (RealSpace.point.mapsTo_suspensionBoundary 0 ∅ (Set.mapsTo_empty _ _))).subtype)
    (relativeKR_onePoint X x₀ _ _ hx₀)⟩

/-! ### The groups of a point and of momentum space in nonzero degree -/

open FreeFermion in
/-- `KR^{-1}` and `KR^{-2}` of a point are `ℤ/2`. -/
theorem higherKR_one_two_point :
    Nonempty (higherKR 1 RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+ ZMod 2) ∧
      Nonempty (higherKR 2 RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+ ZMod 2) :=
  ⟨(nonempty_higherKR_point 1).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inl rfl)).map e.trans,
    (nonempty_higherKR_point 2).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inr rfl)).map e.trans⟩

open FreeFermion in
/-- `KR^{-3}` of a point vanishes and `KR^{-4}` is `ℤ`. -/
theorem higherKR_three_four_point :
    Subsingleton (higherKR 3 RealSpace.point ∅ (Set.mapsTo_empty _ _)) ∧
      Nonempty (higherKR 4 RealSpace.point ∅ (Set.mapsTo_empty _ _) ≃+ ℤ) :=
  ⟨(nonempty_higherKR_point 3).elim fun e =>
      have := (pointPhases_realClass _).2.2 (Or.inl rfl)
      e.toEquiv.subsingleton,
    (nonempty_higherKR_point 4).elim fun e =>
      ((pointPhases_realClass _).1 (Or.inr rfl)).map e.trans⟩

open FreeFermion in
/-- `K^{-1}` of a point vanishes and `K^{-2}` is `ℤ`. -/
theorem higherK_one_two_point :
    Subsingleton (higherK 1 PUnit.{1} ∅) ∧ Nonempty (higherK 2 PUnit.{1} ∅ ≃+ ℤ) :=
  ⟨(nonempty_higherK_point 1).elim fun e =>
      have := (pointPhases_complexClass _).2 rfl
      e.toEquiv.subsingleton,
    (nonempty_higherK_point 2).elim fun e => ((pointPhases_complexClass _).1 rfl).map e.trans⟩

open FreeFermion in
/-- The reversed coordinate of momentum space lowers the degree: on the line `KR^{-3}` is `ℤ/2`,
and the complex group in degree `-1` is `ℤ`. -/
theorem momentum_line :
    Nonempty (momentumKR 3 1 ≃+ ZMod 2) ∧ Nonempty (momentumK 1 1 ≃+ ℤ) :=
  ⟨(nonempty_momentumKR 3 1).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inr rfl)).map e.trans,
    (nonempty_momentumK 1 1).elim fun e => ((pointPhases_complexClass _).1 rfl).map e.trans⟩

open FreeFermion in
/-- The table of phases of real systems: for `q` symmetries in dimension `d` the group is infinite
when `q - d` is `0` or `4` modulo `8`, has two elements when it is `1` or `2`, and vanishes when it
is `3`, `5`, `6` or `7`. -/
theorem momentumKR_table (q d : ℕ) :
    (((q : ZMod 8) - d = 0 ∨ (q : ZMod 8) - d = 4) → Infinite (momentumKR q d)) ∧
    (((q : ZMod 8) - d = 1 ∨ (q : ZMod 8) - d = 2) → Nat.card (momentumKR q d) = 2) ∧
    (((q : ZMod 8) - d = 3 ∨ (q : ZMod 8) - d = 5 ∨ (q : ZMod 8) - d = 6 ∨ (q : ZMod 8) - d = 7) →
      Subsingleton (momentumKR q d)) := by
  obtain ⟨e⟩ := nonempty_momentumKR q d
  obtain ⟨h₁, h₂, h₃⟩ := pointPhases_realClass ((q : ZMod 8) - d)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨z⟩ := h₁ h
    exact Infinite.of_injective _ (e.trans z).symm.injective
  · obtain ⟨z⟩ := h₂ h
    rw [Nat.card_congr (e.trans z).toEquiv, Nat.card_zmod]
  · have := h₃ h
    exact e.toEquiv.subsingleton

open FreeFermion in
/-- Complex systems in degree `-q` and dimension `d` have phases `ℤ` when `q - d` is even. -/
theorem momentumK_even (q d : ℕ) (h : (q : ZMod 2) - d = 0) : Nonempty (momentumK q d ≃+ ℤ) :=
  (nonempty_momentumK q d).elim fun e => ((pointPhases_complexClass _).1 h).map e.trans

open FreeFermion in
/-- Complex systems in degree `-q` and dimension `d` have a single phase when `q - d` is odd. -/
theorem momentumK_odd (q d : ℕ) (h : (q : ZMod 2) - d = 1) : Subsingleton (momentumK q d) :=
  (nonempty_momentumK q d).elim fun e =>
    have := (pointPhases_complexClass _).2 h
    e.toEquiv.subsingleton

/-! ### Functoriality, sums and products -/

section Laws

variable {X W Z : RealSpace}

theorem isomorphic_trans {ξ η ζ : RealBundle X} (h : ξ.Isomorphic η) (h' : η.Isomorphic ζ) :
    ξ.Isomorphic ζ :=
  FurtherTheory.KPair.isomorphic_trans h h'

theorem whitneySum_comm (ξ η : RealBundle X) :
    (ξ.whitneySum η).Isomorphic (η.whitneySum ξ) :=
  FurtherTheory.KPair.whitneySum_comm ξ η

theorem whitneySum_assoc (ξ η ζ : RealBundle X) :
    ((ξ.whitneySum η).whitneySum ζ).Isomorphic (ξ.whitneySum (η.whitneySum ζ)) :=
  FurtherTheory.KPair.whitneySum_assoc ξ η ζ

open FurtherTheory.KPair Algebra in
/-- The group `KR(X)` is the Grothendieck group, as Mathlib defines it, of the monoid of isomorphism
classes of Real bundles under Whitney sum. -/
theorem exists_kr_addEquiv_grothendieckAddGroup (X : RealSpace) :
    ∃ e : KR X ≃+ GrothendieckAddGroup (RealVect X),
      ∀ ξ, e (KTheory.KR.of ξ) = GrothendieckAddGroup.of (RealVect.mk ξ) := by
  let g : RealVect X →+ KR X := AddMonoidHom.mk'
    (Quotient.lift KTheory.KR.of fun _ _ h => of_eq_of_isomorphic h) (Quotient.ind₂ of_whitneySum)
  have he (ξ) : toDifferences X (KTheory.KR.of ξ) = GrothendieckAddGroup.of (RealVect.mk ξ) :=
    KR.liftHom_of _ _ ξ
  have hg (c) : GrothendieckAddGroup.lift g (GrothendieckAddGroup.of c) = g c :=
    DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply g) c
  refine ⟨(toDifferences X).toAddEquiv (GrothendieckAddGroup.lift g) ?_ ?_, he⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun ξ => ?_)
    exact (congrArg _ (he ξ)).trans (hg _)
  · refine GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext (Quotient.ind fun ξ => ?_))
    exact (congrArg _ (hg _)).trans (he ξ)

/-- Pulling back along the identity gives the bundle back. -/
theorem pullback_id (ξ : RealBundle X) :
    (RealBundle.pullback (ContinuousMap.id X.carrier) (fun _ => rfl) ξ).Isomorphic ξ := by
  have ι := RealBundle.pullback_isInducing (ContinuousMap.id X.carrier) ξ.bundle
  exact ⟨fun _ => LinearEquiv.refl ℂ _, continuous_snd.comp ι.continuous,
    ι.continuous_iff.2 (ξ.bundle.continuous_proj.prodMk continuous_id), fun _ _ => rfl⟩

/-- Pulling back along a composite is pulling back twice. -/
theorem pullback_comp (g : C(W.carrier, X.carrier)) (hg : ∀ w, g (W.conj w) = X.conj (g w))
    (f : C(Z.carrier, W.carrier)) (hf : ∀ z, f (Z.conj z) = W.conj (f z)) (ξ : RealBundle X) :
    (RealBundle.pullback (g.comp f) (fun z => (congrArg g (hf z)).trans (hg (f z))) ξ).Isomorphic
      (RealBundle.pullback f hf (RealBundle.pullback g hg ξ)) := by
  have ιgf := RealBundle.pullback_isInducing (g.comp f) ξ.bundle
  have ιg := RealBundle.pullback_isInducing g ξ.bundle
  have ιf := RealBundle.pullback_isInducing f (ComplexVectorBundle.pullback g ξ.bundle)
  have hproj := continuous_fst.comp ιgf.continuous
  exact ⟨fun _ => LinearEquiv.refl ℂ _,
    ιf.continuous_iff.2 (hproj.prodMk (ιg.continuous_iff.2
      ((f.continuous.comp hproj).prodMk (continuous_snd.comp ιgf.continuous)))),
    ιgf.continuous_iff.2 ((continuous_fst.comp ιf.continuous).prodMk
      ((continuous_snd.comp ιg.continuous).comp (continuous_snd.comp ιf.continuous))),
    fun _ _ => rfl⟩

theorem pullback_of (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    (ξ : RealBundle X) :
    KR.pullback f hf (KTheory.KR.of ξ) = KTheory.KR.of (RealBundle.pullback f hf ξ) :=
  FurtherTheory.KPair.KR_pullback_of f hf ξ

theorem kr_pullback_id (a : KR X) :
    KR.pullback (ContinuousMap.id X.carrier) (fun _ => rfl) a = a := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => simp
    | pure ξ => exact (pullback_of _ _ ξ).trans (of_eq_of_isomorphic (pullback_id ξ))
    | neg a ha => simp only [QuotientAddGroup.mk_neg, map_neg, ha]
    | add a b ha hb => simp only [QuotientAddGroup.mk_add, map_add, ha, hb]

theorem kr_pullback_comp (g : C(W.carrier, X.carrier)) (hg : ∀ w, g (W.conj w) = X.conj (g w))
    (f : C(Z.carrier, W.carrier)) (hf : ∀ z, f (Z.conj z) = W.conj (f z)) (a : KR X) :
    KR.pullback (g.comp f) (fun z => (congrArg g (hf z)).trans (hg (f z))) a =
      KR.pullback f hf (KR.pullback g hg a) := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on' with
    | zero => simp
    | pure ξ =>
      show KR.pullback (g.comp f) _ (KTheory.KR.of ξ) =
        KR.pullback f hf (KR.pullback g hg (KTheory.KR.of ξ))
      rw [pullback_of, pullback_of, pullback_of]
      exact of_eq_of_isomorphic (pullback_comp g hg f hf ξ)
    | neg a ha => simp only [QuotientAddGroup.mk_neg, map_neg, ha]
    | add a b ha hb => simp only [QuotientAddGroup.mk_add, map_add, ha, hb]

/-- The map on complex K-theory is the pullback of the library. -/
theorem complexKPullback_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    complexKPullback f = ComplexKTheory.pullback f := rfl

theorem complexKPullback_of {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (v : Vect B) :
    complexKPullback f (Algebra.GrothendieckAddGroup.of v) =
      Algebra.GrothendieckAddGroup.of (Vect.pullback f v) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    (Algebra.GrothendieckAddGroup.of.comp (Vect.pullback f))) v

theorem complexKPullback_id {A : Type} [TopologicalSpace A] (a : ComplexKTheory A) :
    complexKPullback (ContinuousMap.id A) a = a := by
  suffices h : complexKPullback (ContinuousMap.id A) = AddMonoidHom.id _ from
    DFunLike.congr_fun h a
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext v
  change complexKPullback _ (Algebra.GrothendieckAddGroup.of v) = Algebra.GrothendieckAddGroup.of v
  rw [complexKPullback_of]
  induction v using Quotient.inductionOn with
  | h ξ =>
    refine congrArg _ (Quotient.sound ?_)
    have ι := RealBundle.pullback_isInducing (ContinuousMap.id A) ξ
    exact ⟨fun _ => LinearEquiv.refl ℂ _, continuous_snd.comp ι.continuous,
      ι.continuous_iff.2 (ξ.continuous_proj.prodMk continuous_id)⟩

theorem complexKPullback_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (g : C(B, C)) (f : C(A, B)) :
    complexKPullback (g.comp f) = (complexKPullback f).comp (complexKPullback g) := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext v
  change complexKPullback _ (Algebra.GrothendieckAddGroup.of v) =
    complexKPullback f (complexKPullback g (Algebra.GrothendieckAddGroup.of v))
  rw [complexKPullback_of, complexKPullback_of, complexKPullback_of]
  induction v using Quotient.inductionOn with
  | h ξ =>
    refine congrArg _ (Quotient.sound ?_)
    have ιgf := RealBundle.pullback_isInducing (g.comp f) ξ
    have ιg := RealBundle.pullback_isInducing g ξ
    have ιf := RealBundle.pullback_isInducing f (ComplexVectorBundle.pullback g ξ)
    have hproj := continuous_fst.comp ιgf.continuous
    exact ⟨fun _ => LinearEquiv.refl ℂ _,
      ιf.continuous_iff.2 (hproj.prodMk (ιg.continuous_iff.2
        ((f.continuous.comp hproj).prodMk (continuous_snd.comp ιgf.continuous)))),
      ιgf.continuous_iff.2 ((continuous_fst.comp ιf.continuous).prodMk
        ((continuous_snd.comp ιg.continuous).comp (continuous_snd.comp ιf.continuous)))⟩

/-- The point is a unit for products of Real spaces. -/
theorem prod_point (X : RealSpace) :
    ∃ e : (RealSpace.point.prod X).carrier ≃ₜ X.carrier,
      ∀ p, e ((RealSpace.point.prod X).conj p) = X.conj (e p) :=
  ⟨Homeomorph.punitProd X.carrier, fun _ => rfl⟩

/-- Products of Real spaces are associative. -/
theorem prod_assoc (X W Z : RealSpace) :
    ∃ e : ((X.prod W).prod Z).carrier ≃ₜ (X.prod (W.prod Z)).carrier,
      ∀ p, e (((X.prod W).prod Z).conj p) = (X.prod (W.prod Z)).conj (e p) :=
  ⟨Homeomorph.prodAssoc _ _ _, fun _ => rfl⟩

/-- In `B^{1,0} × B^{0,1}` the fixed points are those whose reversed coordinate vanishes. -/
theorem prod_balls_fixed (p : ((RealSpace.ball 1 0).prod (RealSpace.ball 0 1)).carrier) :
    ((RealSpace.ball 1 0).prod (RealSpace.ball 0 1)).conj p = p ↔ p.1.1 = 0 := by
  constructor
  · intro h
    ext i
    rcases i with j | j
    · have h1 := congrArg (fun q => q.1.1 (Sum.inl j)) h
      have h2 := ball_conj_reversed 1 0 p.1 j
      simp only [PiLp.zero_apply]
      have h3 : -p.1.1 (Sum.inl j) = p.1.1 (Sum.inl j) := h2.symm.trans h1
      linarith
    · exact j.elim0
  · intro h
    refine Prod.ext (Subtype.ext ?_) (ball_zero_left_conj 1 p.2)
    ext i
    rcases i with j | j
    · change ((RealSpace.ball 1 0).conj p.1).1 (Sum.inl j) = p.1.1 (Sum.inl j)
      rw [ball_conj_reversed]
      simp [h]
    · exact j.elim0

/-- A map of infinite order is no Real structure. -/
theorem no_shift : ¬ ∃ (X : RealSpace) (e : X.carrier ≃ ℝ), ∀ x, e (X.conj x) = e x + 1 := by
  rintro ⟨X, e, h⟩
  have h0 := h (X.conj (e.symm 0))
  rw [X.conj_conj, h, Equiv.apply_symm_apply] at h0
  norm_num at h0

/-- A map of order four is no Real structure: the quarter turn of the plane. -/
theorem no_quarter_turn :
    ¬ ∃ (X : RealSpace) (e : X.carrier ≃ ℂ), ∀ x, e (X.conj x) = Complex.I * e x := by
  rintro ⟨X, e, h⟩
  have h1 := h (X.conj (e.symm 1))
  rw [X.conj_conj, h, Equiv.apply_symm_apply, mul_one, Complex.I_mul_I] at h1
  norm_num at h1

/-- Four points with two of them collapsed: the two others and the base point. -/
theorem collapse_four : Nat.card (Collapse (Fin 4) {2, 3}) = 3 := by
  let mk : Option (Fin 2) → Collapse (Fin 4) {2, 3} := fun o =>
    o.elim (Quot.mk _ (Sum.inr PUnit.unit)) fun i => Quot.mk _ (Sum.inl ⟨i, by omega⟩)
  have hne : ∀ i : Fin 2, (⟨i, by omega⟩ : Fin 4) ∉ ({2, 3} : Set (Fin 4)) := by
    intro i
    fin_cases i <;> simp
  have hb : Function.Bijective mk := by
    refine ⟨?_, ?_⟩
    · rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (collapse_notMem_ne_base (hne b))
      · exact absurd h (collapse_notMem_ne_base (hne a))
      · exact congrArg some (Fin.ext (Fin.ext_iff.1
          (collapse_notMem_injective (X := Fin 4) (x := ⟨a, by omega⟩) (y := ⟨b, by omega⟩) (hne a) h) :))
    · rintro ⟨x | u⟩
      · by_cases hx : x ∈ ({2, 3} : Set (Fin 4))
        · exact ⟨none, (collapse_mem_eq_base hx).symm⟩
        · refine ⟨some ⟨x, ?_⟩, rfl⟩
          fin_cases x <;> simp at hx ⊢
      · exact ⟨none, rfl⟩
  rw [← Nat.card_eq_of_bijective mk hb]
  simp

open FreeFermion in
/-- On the line the degrees shift by one: `KR^{-1}` and `KR^{-5}` are `ℤ`, as `KR^0` and `KR^{-4}`
of a point. -/
theorem momentum_one_one :
    Nonempty (momentumKR 1 1 ≃+ ℤ) ∧ Nonempty (momentumKR 5 1 ≃+ ℤ) :=
  ⟨(nonempty_momentumKR 1 1).elim fun e =>
      ((pointPhases_realClass _).1 (Or.inl rfl)).map e.trans,
    (nonempty_momentumKR 5 1).elim fun e =>
      ((pointPhases_realClass _).1 (Or.inr rfl)).map e.trans⟩

end Laws

/-! ### The Möbius bundle under pullbacks and sums -/

section MobiusLaws

/-- The double cover of the circle. -/
def doubleCover : C(Circle, Circle) := ⟨fun z => z * z, continuous_id.mul continuous_id⟩

/-- The Möbius bundle pulled back along the double cover has the nowhere-zero real section
`z ↦ z`. -/
theorem doubleCover_real_section (z : Circle) :
    (RealBundle.pullback (W := RealSpace.trivial Circle) doubleCover (fun _ => rfl)
      (phaseLine (ContinuousMap.id Circle))).conjMap (x := z) (y := z) rfl
      (show Fin 1 → ℂ from fun _ => (z : ℂ)) = (show Fin 1 → ℂ from fun _ => (z : ℂ)) := by
  funext i
  show ((z * z : Circle) : ℂ) * starRingEnd ℂ (z : ℂ) = (z : ℂ)
  rw [Circle.coe_mul, mul_assoc, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, mul_one]

/-- Hence it is trivial, though the Möbius bundle is not (`mobius_not_isomorphic`). -/
theorem pullback_doubleCover_trivial :
    (RealBundle.pullback (W := RealSpace.trivial Circle) doubleCover (fun _ => rfl)
      (phaseLine (ContinuousMap.id Circle))).Isomorphic
      (phaseLine (ContinuousMap.const _ 1)) := by
  have hne : ∀ z : Circle, (z : ℂ) ≠ 0 := fun z => z.coe_ne_zero
  let M : ∀ z : Circle, (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) := fun z =>
    { toFun := fun v i => starRingEnd ℂ (z : ℂ) * v i
      invFun := fun v i => (z : ℂ) * v i
      map_add' := fun v w => funext fun i => mul_add _ _ _
      map_smul' := fun c v => funext fun i => mul_left_comm _ _ _
      left_inv := fun v => funext fun i => by
        have h := Complex.mul_conj (z : ℂ)
        rw [Circle.normSq_coe, Complex.ofReal_one] at h
        linear_combination v i * h
      right_inv := fun v => funext fun i => by
        have h := Complex.mul_conj (z : ℂ)
        rw [Circle.normSq_coe, Complex.ofReal_one] at h
        linear_combination v i * h }
  have ι := RealBundle.pullback_isInducing (A := Circle) doubleCover
    (ComplexVectorBundle.trivial 1 : ComplexVectorBundle Circle)
  have τ := trivialBundle_isInducing Circle 1
  have hz : Continuous fun p : TotalSpace ℂ (ComplexVectorBundle.trivial 1 :
      ComplexVectorBundle Circle).E => ((p.proj : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp τ.continuous)
  refine ⟨fun z => M z, ?_, ?_, fun {x y} e v => ?_⟩
  · refine τ.continuous_iff.2 ((continuous_fst.comp ι.continuous).prodMk
      (continuous_pi fun i => ?_))
    exact (Complex.continuous_conj.comp (continuous_subtype_val.comp
      (continuous_fst.comp ι.continuous))).mul ((continuous_apply i).comp
      (continuous_snd.comp (τ.continuous.comp (continuous_snd.comp ι.continuous))))
  · refine ι.continuous_iff.2 ((continuous_fst.comp τ.continuous).prodMk
      (τ.continuous_iff.2 ((doubleCover.continuous.comp (continuous_fst.comp τ.continuous)).prodMk
        (continuous_pi fun i => ?_))))
    exact hz.mul ((continuous_apply i).comp (continuous_snd.comp τ.continuous))
  · obtain rfl : y = x := e
    let u : Circle := y
    funext i
    show starRingEnd ℂ (u : ℂ) * (((u * u : Circle) : ℂ) * starRingEnd ℂ ((v : Fin 1 → ℂ) i)) =
      ((1 : Circle) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (u : ℂ) * (v : Fin 1 → ℂ) i)
    have h := Complex.mul_conj (u : ℂ)
    rw [Circle.normSq_coe, Complex.ofReal_one] at h
    rw [map_mul, Complex.conj_conj, Circle.coe_mul, Circle.coe_one, one_mul]
    linear_combination (u : ℂ) * starRingEnd ℂ ((v : Fin 1 → ℂ) i) * h

/-- The sum of two Möbius bundles has the real section `z ↦ (1 + z, -i (z - 1))`. -/
theorem mobius_sum_real_section (z : Circle) :
    ((phaseLine (ContinuousMap.id Circle)).whitneySum
      (phaseLine (ContinuousMap.id Circle))).conjMap (x := z) (y := z) rfl
      ((show Fin 1 → ℂ from fun _ => 1 + (z : ℂ)),
        (show Fin 1 → ℂ from fun _ => -(Complex.I * ((z : ℂ) - 1)))) =
      ((show Fin 1 → ℂ from fun _ => 1 + (z : ℂ)),
        (show Fin 1 → ℂ from fun _ => -(Complex.I * ((z : ℂ) - 1)))) := by
  have h := Complex.mul_conj (z : ℂ)
  rw [Circle.normSq_coe, Complex.ofReal_one] at h
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  · show (z : ℂ) * starRingEnd ℂ (1 + (z : ℂ)) = 1 + (z : ℂ)
    rw [map_add, map_one]
    linear_combination h
  · show (z : ℂ) * starRingEnd ℂ (-(Complex.I * ((z : ℂ) - 1))) = -(Complex.I * ((z : ℂ) - 1))
    rw [map_neg, map_mul, map_sub, map_one, Complex.conj_I]
    linear_combination Complex.I * h

/-- Two Möbius bundles sum to two trivial ones, so the class of the Möbius bundle minus one has
order two at most. -/
theorem mobius_sum_mobius :
    ((phaseLine (ContinuousMap.const _ 1)).whitneySum
      (phaseLine (ContinuousMap.const _ 1))).Isomorphic
      ((phaseLine (ContinuousMap.id Circle)).whitneySum
        (phaseLine (ContinuousMap.id Circle))) := by
  let M : ∀ z : Circle, ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ≃ₗ[ℂ] ((Fin 1 → ℂ) × (Fin 1 → ℂ)) := fun z =>
    { toFun := fun v => (fun i => (1 + (z : ℂ)) * v.1 i + Complex.I * ((z : ℂ) - 1) * v.2 i,
        fun i => -(Complex.I * ((z : ℂ) - 1)) * v.1 i + (1 + (z : ℂ)) * v.2 i)
      invFun := fun w =>
        (fun i => starRingEnd ℂ (z : ℂ) / 4 *
            ((1 + (z : ℂ)) * w.1 i - Complex.I * ((z : ℂ) - 1) * w.2 i),
          fun i => starRingEnd ℂ (z : ℂ) / 4 *
            ((1 + (z : ℂ)) * w.2 i + Complex.I * ((z : ℂ) - 1) * w.1 i))
      map_add' := fun v w => by ext i <;> simp <;> ring
      map_smul' := fun c v => by ext i <;> simp <;> ring
      left_inv := fun v => by
        have h := Complex.mul_conj (z : ℂ)
        rw [Circle.normSq_coe, Complex.ofReal_one] at h
        ext i
        · simp only
          linear_combination v.1 i * h +
            starRingEnd ℂ (z : ℂ) / 4 * ((z : ℂ) - 1) ^ 2 * v.1 i * Complex.I_sq
        · simp only
          linear_combination v.2 i * h +
            starRingEnd ℂ (z : ℂ) / 4 * ((z : ℂ) - 1) ^ 2 * v.2 i * Complex.I_sq
      right_inv := fun v => by
        have h := Complex.mul_conj (z : ℂ)
        rw [Circle.normSq_coe, Complex.ofReal_one] at h
        ext i
        · simp only
          linear_combination v.1 i * h +
            starRingEnd ℂ (z : ℂ) / 4 * ((z : ℂ) - 1) ^ 2 * v.1 i * Complex.I_sq
        · simp only
          linear_combination v.2 i * h +
            starRingEnd ℂ (z : ℂ) / 4 * ((z : ℂ) - 1) ^ 2 * v.2 i * Complex.I_sq }
  let α : ComplexVectorBundle Circle := ComplexVectorBundle.trivial 1
  have σ : Topology.IsInducing _ := RealBundle.sum_isInducing α α
  have τ := trivialBundle_isInducing Circle 1
  have h1 := τ.continuous.comp (continuous_fst.comp σ.continuous)
  have h2 := τ.continuous.comp (continuous_snd.comp σ.continuous)
  have hz := continuous_subtype_val.comp (continuous_fst.comp h1)
  have hv := fun i : Fin 1 => (continuous_apply (A := fun _ : Fin 1 => ℂ) i).comp
    (continuous_snd.comp h1)
  have hw := fun i : Fin 1 => (continuous_apply (A := fun _ : Fin 1 => ℂ) i).comp
    (continuous_snd.comp h2)
  refine ⟨fun z => M z, ?_, ?_, fun {x y} e v => ?_⟩
  · refine σ.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact τ.continuous_iff.2 ((continuous_fst.comp h1).prodMk (continuous_pi fun i =>
        ((continuous_const.add hz).mul (hv i)).add
          ((continuous_const.mul (hz.sub continuous_const)).mul (hw i))))
    · exact τ.continuous_iff.2 ((continuous_fst.comp h1).prodMk (continuous_pi fun i =>
        ((continuous_const.mul (hz.sub continuous_const)).neg.mul (hv i)).add
          ((continuous_const.add hz).mul (hw i))))
  · refine σ.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact τ.continuous_iff.2 ((continuous_fst.comp h1).prodMk (continuous_pi fun i =>
        ((Complex.continuous_conj.comp hz).div_const 4).mul
          (((continuous_const.add hz).mul (hv i)).sub
            ((continuous_const.mul (hz.sub continuous_const)).mul (hw i)))))
    · exact τ.continuous_iff.2 ((continuous_fst.comp h1).prodMk (continuous_pi fun i =>
        ((Complex.continuous_conj.comp hz).div_const 4).mul
          (((continuous_const.add hz).mul (hw i)).add
            ((continuous_const.mul (hz.sub continuous_const)).mul (hv i)))))
  · obtain rfl : y = x := e
    let z : Circle := y
    obtain ⟨(a : Fin 1 → ℂ), (b : Fin 1 → ℂ)⟩ := v
    have h := Complex.mul_conj (z : ℂ)
    rw [Circle.normSq_coe, Complex.ofReal_one] at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (1 + (z : ℂ)) * (((1 : Circle) : ℂ) * starRingEnd ℂ (a i)) +
          Complex.I * ((z : ℂ) - 1) * (((1 : Circle) : ℂ) * starRingEnd ℂ (b i)) =
        (z : ℂ) * starRingEnd ℂ ((1 + (z : ℂ)) * a i + Complex.I * ((z : ℂ) - 1) * b i)
      simp only [map_add, map_mul, map_sub, map_one, Complex.conj_I, Circle.coe_one, one_mul]
      linear_combination (Complex.I * starRingEnd ℂ (b i) - starRingEnd ℂ (a i)) * h
    · show -(Complex.I * ((z : ℂ) - 1)) * (((1 : Circle) : ℂ) * starRingEnd ℂ (a i)) +
          (1 + (z : ℂ)) * (((1 : Circle) : ℂ) * starRingEnd ℂ (b i)) =
        (z : ℂ) * starRingEnd ℂ (-(Complex.I * ((z : ℂ) - 1)) * a i + (1 + (z : ℂ)) * b i)
      simp only [map_add, map_mul, map_sub, map_neg, map_one, Complex.conj_I, Circle.coe_one,
        one_mul]
      linear_combination (-Complex.I * starRingEnd ℂ (a i) - starRingEnd ℂ (b i)) * h

/-- So twice the class of the Möbius bundle is twice the class of the trivial line. -/
theorem two_mobius :
    KTheory.KR.of (phaseLine (ContinuousMap.id Circle)) +
        KTheory.KR.of (phaseLine (ContinuousMap.id Circle)) =
      KTheory.KR.of (phaseLine (ContinuousMap.const _ 1)) +
        KTheory.KR.of (phaseLine (ContinuousMap.const _ 1)) := by
  rw [← of_whitneySum, ← of_whitneySum]
  exact (of_eq_of_isomorphic mobius_sum_mobius).symm

/-- The pullback along the exchange of two points exchanges the ranks of a class. -/
theorem complexKPullback_swap (a : ComplexKTheory Bool) :
    complexRankAt true (complexKPullback ⟨not, continuous_of_discreteTopology⟩ a) =
        complexRankAt false a ∧
      complexRankAt false (complexKPullback ⟨not, continuous_of_discreteTopology⟩ a) =
        complexRankAt true a :=
  ⟨complexRankAt_pullback _ _ _, complexRankAt_pullback _ _ _⟩

end MobiusLaws

/-! ### Pullbacks see the gluing of a bundle

On the pseudo-circle bundles of the same rank are told apart by their monodromy. -/

section Monodromy

open Monodromy PseudoCircle

/-- The monodromy of a pulled-back class round a square is the one round the image. -/
theorem kLoopDet_complexKPullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {a b p q : A} (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b) (qa : q ⤳ a)
    (v : ComplexKTheory B) :
    kLoopDet pa pb qb qa (complexKPullback f v) = kLoopDet (pa.map f.continuous)
      (pb.map f.continuous) (qb.map f.continuous) (qa.map f.continuous) v := by
  obtain ⟨α, β, rfl⟩ := complex_exists_eq_sub v
  simp only [map_sub, complexKPullback_of]
  have h : ∀ α : ComplexVectorBundle B, kLoopDet pa pb qb qa
      (Algebra.GrothendieckAddGroup.of (Vect.pullback f (Vect.mk α))) =
      kLoopDet (pa.map f.continuous) (pb.map f.continuous) (qb.map f.continuous)
        (qa.map f.continuous) (Algebra.GrothendieckAddGroup.of (Vect.mk α)) := fun α =>
    Additive.toMul.injective (Units.ext ((kLoopDet_of pa pb qb qa _).trans
      ((loopDet_pullback f α pa pb qb qa).trans (kLoopDet_of _ _ _ _ α).symm)))
  rw [h, h]

/-- A class of rank zero at every point of the pseudo-circle that is not zero: pulling it back
along the identity keeps it, along a constant map kills it. -/
theorem complexKPullback_gluing :
    ∃ v : ComplexKTheory (PseudoCircle × Unit), (∀ x, complexRankAt x v = 0) ∧
      complexKPullback (ContinuousMap.id _) v ≠ 0 ∧
      complexKPullback (ContinuousMap.const (PseudoCircle × Unit) (PseudoCircle.a, ())) v = 0 := by
  let u : Unit → ℂˣ := fun _ => -1
  refine ⟨Algebra.GrothendieckAddGroup.of (Vect.mk (twisted u)) -
    Algebra.GrothendieckAddGroup.of (Vect.mk (ComplexVectorBundle.trivial 1)), fun x => ?_,
    fun h => ?_, ?_⟩
  · rw [map_sub, complexRankAt_of, complexRankAt_of, sub_eq_zero]
    exact congrArg Nat.cast ((Module.finrank_self ℂ).trans (Module.finrank_fin_fun ℂ).symm)
  · rw [complexKPullback_id, sub_eq_zero] at h
    have e := congrArg (fun z => ((Additive.toMul (kLoopDet
      (X := PseudoCircle × Unit) (a := (PseudoCircle.a, ())) (b := (PseudoCircle.b, ()))
      (p := (PseudoCircle.p, ())) (q := (PseudoCircle.q, ()))
      (p_specializes_a.prod specializes_rfl) (p_specializes_b.prod specializes_rfl)
      (q_specializes_b.prod specializes_rfl) (q_specializes_a.prod specializes_rfl) z) : ℂˣ) : ℂ)) h
    simp only [kLoopDet_of, loopDet_twisted, loopDet_trivial] at e
    norm_num [u] at e
  · rw [show ContinuousMap.const (PseudoCircle × Unit) (PseudoCircle.a, ()) =
      (ContinuousMap.const PUnit.{1} ((PseudoCircle.a, ()) : PseudoCircle × Unit)).comp
        (ContinuousMap.const (PseudoCircle × Unit) PUnit.unit) from rfl,
      complexKPullback_comp, AddMonoidHom.comp_apply]
    refine (congrArg _ (complex_eq_of_rankAt (b := 0) fun x => ?_)).trans (map_zero _)
    rw [complexRankAt_pullback, map_sub, complexRankAt_of, complexRankAt_of]
    refine (sub_eq_zero.2 ?_).trans (map_zero (complexRankAt x)).symm
    exact congrArg Nat.cast ((Module.finrank_self ℂ).trans (Module.finrank_fin_fun ℂ).symm)

/-- The monodromy of a pulled-back Real bundle round a square is the one round the image. -/
theorem loopDet_realPullback {X W : RealSpace} (f : C(W.carrier, X.carrier))
    (hf : ∀ w, f (W.conj w) = X.conj (f w)) (ξ : RealBundle X) {a b p q : W.carrier}
    (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b) (qa : q ⤳ a) :
    loopDet pa pb qb qa (RealBundle.pullback f hf ξ).bundle = loopDet (pa.map f.continuous)
      (pb.map f.continuous) (qb.map f.continuous) (qa.map f.continuous) ξ.bundle :=
  loopDet_pullback f ξ.bundle pa pb qb qa

/-- Two pseudo-circles, exchanged by the involution. -/
def swappedCircles : RealSpace where
  carrier := PseudoCircle × Bool
  conj := swapSheets
  conj_conj x := Prod.ext rfl (Bool.not_not x.2)

/-- The gluings `i` and `-i` on the two sheets. -/
def sheetGluing (s : Bool) : ℂˣ :=
  Units.mk0 (if s then Complex.I else -Complex.I) (by cases s <;> simp)

/-- Conjugation of a coordinate. -/
def conjCoord : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' c v := map_mul (starRingEnd ℂ) c v

/-- The Real line bundle on two exchanged pseudo-circles with gluings `i` and `-i`. -/
def swappedLine : RealBundle swappedCircles where
  bundle := twisted sheetGluing
  conjMap {_ _} _ := conjCoord
  conjMap_conjMap _ _ v := Complex.conj_conj (show ℂ from v)
  continuous_conjMap := continuous_conj_swapSheets sheetGluing fun s => by
    cases s <;> simp [sheetGluing]

/-- The monodromy round a square, on `KR`. -/
def KR.loopDet {X : RealSpace} {a b p q : X.carrier} (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b)
    (qa : q ⤳ a) : KR X →+ Additive ℂˣ :=
  KR.lift (fun ξ => vectLoopDet pa pb qb qa (Vect.mk ξ.bundle))
    fun ζ ξ η ⟨g, g₁, g₂, _⟩ => (congrArg _ (Quotient.sound
      (⟨g, g₁, g₂⟩ : ζ.bundle.Isomorphic (ξ.bundle.whitneySum η.bundle)))).trans
        (map_add _ (Vect.mk ξ.bundle) (Vect.mk η.bundle))

theorem KR.loopDet_of {X : RealSpace} {a b p q : X.carrier} (pa : p ⤳ a) (pb : p ⤳ b)
    (qb : q ⤳ b) (qa : q ⤳ a) (ξ : RealBundle X) :
    ((Additive.toMul (KR.loopDet pa pb qb qa (KTheory.KR.of ξ)) : ℂˣ) : ℂ) =
      Monodromy.loopDet pa pb qb qa ξ.bundle := by
  rw [KR.loopDet, KR.lift_of]
  exact LinearEquiv.coe_det _

/-- The pullback along the exchange of the sheets has the ranks of the bundle and another class
in `KR`: the class sees more than the ranks. -/
theorem pullback_swap_ne :
    (∀ x, Module.finrank ℂ ((RealBundle.pullback (W := swappedCircles) (X := swappedCircles)
        swapSheets (fun _ => rfl) swappedLine).bundle.E x) =
      Module.finrank ℂ (swappedLine.bundle.E x)) ∧
    KR.pullback (X := swappedCircles) (W := swappedCircles) swapSheets (fun _ => rfl)
      (KTheory.KR.of swappedLine) ≠ KTheory.KR.of swappedLine := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  let pa : @Specializes swappedCircles.carrier _ (PseudoCircle.p, true) (PseudoCircle.a, true) :=
    p_specializes_a.prod specializes_rfl
  let pb : @Specializes swappedCircles.carrier _ (PseudoCircle.p, true) (PseudoCircle.b, true) :=
    p_specializes_b.prod specializes_rfl
  let qb : @Specializes swappedCircles.carrier _ (PseudoCircle.q, true) (PseudoCircle.b, true) :=
    q_specializes_b.prod specializes_rfl
  let qa : @Specializes swappedCircles.carrier _ (PseudoCircle.q, true) (PseudoCircle.a, true) :=
    q_specializes_a.prod specializes_rfl
  have hp := pullback_of (X := swappedCircles) (W := swappedCircles) swapSheets (fun _ => rfl)
    swappedLine
  have e := congrArg (fun z => ((Additive.toMul (KR.loopDet pa pb qb qa z) : ℂˣ) : ℂ))
    (hp.symm.trans h)
  have e' : ((sheetGluing false : ℂˣ) : ℂ)⁻¹ = ((sheetGluing true : ℂˣ) : ℂ)⁻¹ :=
    (loopDet_twisted sheetGluing false).symm.trans <|
      (loopDet_realPullback (X := swappedCircles) (W := swappedCircles) swapSheets (fun _ => rfl)
        swappedLine pa pb qb qa).symm.trans <|
      ((KR.loopDet_of pa pb qb qa _).symm.trans (e.trans (KR.loopDet_of pa pb qb qa _))).trans
        (loopDet_twisted sheetGluing true)
  norm_num [sheetGluing, Complex.ext_iff] at e'

/-- A pulled-back bundle is any bundle over the source that maps by fibrewise linear
isomorphisms over the map and has the induced topology. -/
theorem complexKPullback_of_bundleMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (α : ComplexVectorBundle A) (β : ComplexVectorBundle B)
    (h : ∀ x, α.E x ≃ₗ[ℂ] β.E (f x))
    (hι : Topology.IsInducing fun p : TotalSpace ℂ α.E =>
      (p.proj, (⟨f p.proj, h p.proj p.snd⟩ : TotalSpace ℂ β.E))) :
    complexKPullback f (Algebra.GrothendieckAddGroup.of (Vect.mk β)) =
      Algebra.GrothendieckAddGroup.of (Vect.mk α) := by
  have ι := RealBundle.pullback_isInducing f β
  rw [complexKPullback_of]
  refine congrArg _ (Quotient.sound ⟨fun x => (h x).symm, hι.continuous_iff.2 ?_,
    ι.continuous_iff.2 hι.continuous⟩)
  refine ι.continuous.congr fun p => Prod.ext rfl ?_
  exact congrArg (TotalSpace.mk (f p.proj)) ((h p.proj).apply_symm_apply _).symm

/-- The monodromy of a twisted line on two sheets, pulled back along their exchange, is the inverse
of the gluing of the other sheet: `i` on the sheet with gluing `i`, not its conjugate. -/
theorem complexKPullback_swap_monodromy :
    ((Additive.toMul (kLoopDet (X := PseudoCircle × Bool) (a := (PseudoCircle.a, true))
      (b := (PseudoCircle.b, true)) (p := (PseudoCircle.p, true)) (q := (PseudoCircle.q, true))
      (p_specializes_a.prod specializes_rfl) (p_specializes_b.prod specializes_rfl)
      (q_specializes_b.prod specializes_rfl) (q_specializes_a.prod specializes_rfl)
      (complexKPullback swapSheets
        (Algebra.GrothendieckAddGroup.of (Vect.mk (twisted sheetGluing))))) : ℂˣ) : ℂ) =
      Complex.I := by
  rw [kLoopDet_complexKPullback, kLoopDet_of]
  refine (loopDet_twisted sheetGluing false).trans ?_
  simp [sheetGluing]

end Monodromy

/-! ### The sequence of a pair -/

section Pair

open FurtherTheory.KPair

/-- `K(X, Y) → K(X) → K(Y)` is exact for a closed subspace of a compact Hausdorff space. -/
theorem relativeK_pair_exact (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (Y : Set X) (hY : IsClosed Y) (a : ComplexKTheory X) :
    complexKPullback ⟨((↑) : Y → X), continuous_subtype_val⟩ a = 0 ↔
      ∃ z : relativeK X Y, complexKPullback (collapseIncl Y) z.1 = a :=
  relativeK_exact hY a

/-- For every compact Hausdorff space `K(X, ∅)` is `K(X)`, by pulling back along `X → X/∅`. -/
theorem relativeK_empty (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Function.Bijective fun z : relativeK X ∅ => complexKPullback (collapseIncl ∅) z.1 :=
  relativeK_empty_bijective

/-- `KR(X, Y) → KR(X) → KR(Y)` is exact for a closed invariant subspace of a compact Hausdorff
Real space. -/
theorem relativeKR_pair_exact (X : RealSpace) [CompactSpace X.carrier] [T2Space X.carrier]
    (Y : Set X.carrier) (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y) (a : KR X) :
    restrictKR X Y hYc a = 0 ↔ ∃ z : relativeKR X Y hYc, collapseKR X Y hYc z.1 = a :=
  relativeKR_exact hY hYc a

/-- For every compact Hausdorff Real space `KR(X, ∅)` is `KR(X)`, by pulling back along
`X → X/∅`. -/
theorem relativeKR_empty (X : RealSpace) [CompactSpace X.carrier] [T2Space X.carrier] :
    Function.Bijective fun z : relativeKR X ∅ (Set.mapsTo_empty _ _) =>
      collapseKR X ∅ (Set.mapsTo_empty _ _) z.1 :=
  relativeKR_empty_bijective

end Pair

/-! ### The relative groups of the library -/

section Library

open PointedTopCat

variable {X : Type} [TopologicalSpace X] {Y : Set X}

/-- The pointed space `X/Y` is that of the library. -/
theorem exists_collapse_homeomorph :
    ∃ e : Collapse X Y ≃ₜ Topology.PointedQuotient X Y,
      (∀ x, e (Quot.mk _ (Sum.inl x)) = Topology.PointedQuotient.mk Y x) ∧
        e (collapseBase X Y PUnit.unit) = Topology.PointedQuotient.base X Y :=
  ⟨Homeomorph.refl _, fun _ => rfl, rfl⟩

/-- `K(X, Y)` is the reduced K-theory of `X/Y`. -/
theorem relativeK_eq_reduced :
    relativeK X Y = ComplexKTheory.reduced (collapseBase X Y PUnit.unit) :=
  rfl

/-- Reduced classes pull back to reduced classes. -/
theorem complexKPullback_mem_reduced {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (a : A) {z : ComplexKTheory B} (hz : z ∈ ComplexKTheory.reduced (f a)) :
    complexKPullback f z ∈ ComplexKTheory.reduced a :=
  (DFunLike.congr_fun (complexKPullback_comp f (ContinuousMap.const Unit a)) z).symm.trans hz

/-- Homeomorphic pointed spaces have isomorphic reduced groups. -/
theorem nonempty_reduced_equiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (a : A) : Nonempty (ComplexKTheory.reduced a ≃+ ComplexKTheory.reduced (e a)) := by
  have hc {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (z) :
      complexKPullback (e : C(A, B)) (complexKPullback (e.symm : C(B, A)) z) = z := by
    rw [← AddMonoidHom.comp_apply, ← complexKPullback_comp, Homeomorph.symm_comp_toContinuousMap,
      complexKPullback_id]
  exact ⟨{
    toFun := fun z => ⟨complexKPullback (e.symm : C(B, A)) z.1,
      complexKPullback_mem_reduced _ _ ((e.symm_apply_apply a).symm ▸ z.2)⟩
    invFun := fun z => ⟨complexKPullback (e : C(A, B)) z.1, complexKPullback_mem_reduced _ _ z.2⟩
    left_inv := fun z => Subtype.ext (hc e z.1)
    right_inv := fun z => Subtype.ext (hc e.symm z.1)
    map_add' := fun z w => Subtype.ext (map_add _ z.1 w.1) }⟩

/-- `K^{-q}(X, Y)` is the relative group of the library, the reduced K-theory of the `q`-fold
suspension of `X/Y`. -/
theorem nonempty_higherK_relativeGraded (q : ℕ) :
    Nonempty (higherK q X Y ≃+ ComplexKTheory.RelativeGraded (TopCat.of X) Y (-(q : ℤ))) := by
  obtain ⟨e, he, -⟩ := ComplementaryLemmas.RelativeSuspension.exists_homeomorph X Y q
  have h : ComplexKTheory.gradedSpace (quotientPair (TopCat.of X) Y) (-(q : ℤ)) =
      (iteratedSuspension q).obj (quotientPair (TopCat.of X) Y) := by
    cases q <;> rfl
  change Nonempty (ComplexKTheory.reduced _ ≃+ ComplexKTheory.reduced
    (ComplexKTheory.gradedSpace _ _).pt)
  rw [h, ← he]
  exact nonempty_reduced_equiv e _

end Library

/-! ### Exchanged copies -/

section Copies

open Algebra ComplementaryLemmas.DoubleBundle

/-- If the involution exchanges two copies of `X`, restriction to one of them makes `KR` the complex
K-theory of `X`. -/
theorem exists_kr_copies_equiv (X : Type) [TopologicalSpace X] :
    ∃ e : KR ((RealSpace.trivial X).prod signs) ≃+ ComplexKTheory X,
      ∀ ξ : RealBundle ((RealSpace.trivial X).prod signs), e (KTheory.KR.of ξ) =
        GrothendieckAddGroup.of (Vect.mk (ComplexVectorBundle.pullback (incl X) ξ.bundle)) :=
  ⟨equiv X, restrictHom_of⟩

end Copies

/-! ### The trivial involution -/

section TrivialInvolution

open ComplementaryLemmas.FixedVectors

/-- If the involution is trivial, the fixed vectors of Real bundles make `KR` the group `KO` of real
vector bundles. -/
theorem exists_kr_trivial_equiv (X : Type) [TopologicalSpace X] :
    ∃ e : KR (RealSpace.trivial X) ≃+ KO X,
      ∀ ξ, e (KTheory.KR.of ξ) = KO.of (fixedBundle ξ) :=
  ⟨equiv X, fixedHom_of⟩

end TrivialInvolution

end KTheory.Sanity

end
