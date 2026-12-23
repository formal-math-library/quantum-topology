/-
The spin parts of the invariant at the levels of the spin theory.
-/
import Canon.Bridge.Proofs.BHMV.PairValue
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Bridge.Proofs.SpinModular.FrameClasses.ParityEquiv
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementPresentation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.PartValue
import Canon.Bridge.Proofs.SpinModular.SU2.ParityValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique

/-!
# The invariant as the sum of its spin parts

At a root of order `4 r` with `4 ∣ r` every spin structure has one spin part, and the invariant of
a manifold is the sum of the spin parts: on one presentation the Kirby colour is the sum of its
two parts, the families of parities that solve the linking equations are those of the spin
structures, and the others contribute zero.

## Main results

* `WRT.parityColouredSum_eq_threadValue`
* `WRT.isPairValue_iff_eq_finsum`
* `WRT.spinParts_of_orderOf`
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Metric Canon Canon.Skein Canon.Skein.SpaceBracket Canon.SpinModular Diagram

namespace WRT

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o} {r : ℕ} {A : ℂˣ}

/-- The parity coloured bracket of a code is the threaded bracket of the link it draws, with the
prescribed framings and the parts of the Kirby colour. -/
theorem parityColouredSum_eq_threadValue (r : ℕ) (A : ℂˣ) {m : ℕ} {P : PD} {o : P.Orientation}
    {D : PlaneDiagram m}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {comp : P.Dart → Fin m} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    (hD : D.IsProjectionOf K) (e : P.Component ≃ Fin m) (he : ∀ d, e (P.componentOf d) = comp d)
    {f : P.Component → ℤ} {g : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ c, IsFraming (K.toPeriodOne.curve c) (g c)}
    (hf : ∀ a, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber (e a) = f a)
    (d : Fin m → ℤˣ) :
    parityColouredSum r A P o f (fun a => d (e a)) =
      threadValue A (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin m => spinKirbyColour A r (signEquiv (Additive.ofMul (d i))) := by
  refine Eq.trans ?_ ((multiBracketAt_twisted_eq_threadValue A hm hD e he (hg := hg) hf
    (fun i (x : Fin (r - 1)) => if (-1 : ℤˣ) ^ (x : ℕ) = d i then
      (Chebyshev.S ℂ (x : ℕ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) else 0)
    fun _ x => (x : ℕ)).trans
      (congrArg _ (funext fun i => sum_chebyshev_eq_spinKirbyColour A r _)))
  refine congrArg (LinkPoly.multiBracketAt A P) (funext fun a => ?_)
  rw [twistedColor, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (-1 : ℤˣ) ^ (x : ℕ) = d (e a)
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx, zero_mul, map_zero, zero_mul]

/-- A manifold has at most one value of the pair with no link in it. -/
theorem isPairValue_empty_unique {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {z z' : ℂ} (hz : IsPairValue p A M o ∅ z) (hz' : IsPairValue p A M o ∅ z') : z = z' := by
  let W : Canon.ClosedOrientedManifold 3 := ⟨M, o.toOther⟩
  have : ConnectedSpace W.carrier := ‹ConnectedSpace M›
  obtain ⟨Λ, hΛ⟩ := Skein.OtherBridge.exists_linkClass_eq
    (Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M) (∅ : Skein.FramedLink (𝓡 3) M))
  obtain ⟨Φ, hΦ, -⟩ := W.exists_pairFunctional hp hA
  rw [← Manifold.Orientation.ofOther_toOther o] at hz hz'
  exact (hΦ Λ z (isPairValue_toOther (M := W) hp hA hΛ hz)).trans
    (hΦ Λ z' (isPairValue_toOther (M := W) hp hA hΛ hz')).symm

/-- A family of signs solves the linking equations when its parities do, modulo two. -/
theorem prod_zpow_eq_of_parity {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSymm)
    (d : Fin m → ℤˣ) {i : Fin m}
    (h : (B i i : ZMod 2) + ∑ j, (B j i : ZMod 2) * signEquiv (Additive.ofMul (d j)) = 0) :
    ∏ j, d j ^ B i j = (-1 : ℤˣ) ^ B i i := by
  rw [_root_.SpinModular.prod_zpow_eq_iff]
  refine signEquiv.injective ?_
  simp only [map_sum, map_zsmul, signEquiv_neg_one, zsmul_eq_mul, mul_one]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (CharTwo.add_eq_zero.1 h).symm
  rw [hB.apply]

/-- **The invariant is the sum of the spin parts, each times `η`.** -/
theorem isPairValue_iff_eq_finsum (hA : IsSpinRoot r A) (τ : Manifold.SpinStructureB o p₀ → ℂ)
    (hτ : ∀ σ, IsSpinPartValue r A σ (τ σ)) (z : ℂ) :
    IsPairValue (2 * r) A M o ∅ z ↔ z = ∑ᶠ σ, eta (2 * r) A * τ σ := by
  classical
  have hp : 3 ≤ 2 * r := by
    have := Nat.le_of_dvd hA.pos hA.four_dvd
    omega
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * (2 * r)) := by
    rw [← mul_assoc]
    exact hA.primitive
  obtain ⟨m, L, T, g, -, -, -, hex, -⟩ :=
    _root_.SpinModular.exists_isSurgeryExterior_isFramedClosure o
  obtain ⟨E, hE⟩ := exists_equiv_parities hex p₀
  obtain ⟨P, q, f, hP⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨K, D, comp, par, e, hiso, hD, hm, he, hfe⟩ := hP
  obtain ⟨v, hv, hfr⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  have hmat := linkingMatrix_eq_periodOne hiso hv hfr
  set F : SpatialFramedLink := ⟨K.toPeriodOne, v, hv⟩
  have hf : ∀ a, F.framingNumber (e a) = f a := fun a => (hfr _).trans (hfe a).symm
  have hval : IsPairValue (2 * r) A M o ∅
      (pairDiagramValue (2 * r) A P q f fun _ => true) := by
    obtain ⟨hlk, ⟨h, hg⟩, hsm, hor⟩ := id hex
    refine ⟨P, q, f, fun _ => true, ⟨m, 0, L, T, e, g, hlk,
      ⟨e.bijective, K, D, comp, par, hiso, hD, hm, he, hfe⟩, fun a => iff_of_true rfl
        ⟨e a, rfl⟩, ⟨h, hg, hsm, hor⟩, ?_⟩, rfl⟩
    rw [Skein.FramedLink.coe_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨_, ⟨i, -⟩, rfl⟩
    exact i.elim0
  let G : (Fin m → ℤˣ) → ℂ := fun d => threadValue A F.toFramedLink
    fun i : Fin m => spinKirbyColour A r (signEquiv (Additive.ofMul (d i)))
  have hsum : pairDiagramValue (2 * r) A P q f (fun _ => true) =
      surgeryNorm A (2 * r) F * ∑ d, G d := by
    refine (pairDiagramValue_eq_threadValue (k := m) (l := 0) hm hD e he
      (fun a => iff_of_true rfl ⟨e a, rfl⟩) hf (2 * r) A).trans
      (congrArg₂ (· * ·) rfl ?_)
    rw [show (Fin.addCases (fun _ : Fin m => levelKirbyColour A (2 * r)) fun _ => X :
        Fin (m + 0) → ℂ[X]) = fun _ => ∑ d : ZMod 2, (1 : ℂ) • spinKirbyColour A r d from
      funext fun i => Fin.addCases (fun i => by
        simp only [Fin.addCases_left, one_smul, levelKirbyColour_eq_sum_spinKirbyColour])
        (fun i => i.elim0) i]
    refine (threadValue_sum A F.toFramedLink (fun _ _ => 1)
      fun _ d => spinKirbyColour A r d).trans ?_
    simp only [Finset.prod_const_one, one_mul]
    exact (Equiv.sum_comp ((Equiv.refl (Fin m)).arrowCongr
      (Additive.ofMul.trans signEquiv.toEquiv)) _).symm
  let S : (Fin m → ℤˣ) → Prop := fun d => ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
    (-1 : ℤˣ) ^ L.toLink.linkingMatrix L.framing i i
  have hzero : ∀ d, ¬ S d → G d = 0 := by
    intro d hd
    obtain ⟨i, hi⟩ := not_forall.1 hd
    refine hA.threadValue_spinKirbyColour_eq_zero F i
      (fun c => hasParity_spinKirbyColour A r _) rfl fun h0 => hi ?_
    rw [hmat]
    refine prod_zpow_eq_of_parity F.isSymm_linkingMatrix d ?_
    rw [show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
    exact h0
  have hτE : ∀ σ, eta (2 * r) A * τ σ = surgeryNorm A (2 * r) F * G (E σ).1 := fun σ => by
    rw [(existsUnique_isSpinPartValue hA σ).unique (hτ σ) ⟨m, L, T, g, (E σ).1, _, hex, hE σ,
      ⟨P, q, f, e, ⟨e.bijective, K, D, comp, par, hiso, hD, hm, he, hfe⟩, rfl⟩, rfl⟩,
      mul_left_comm, ← mul_assoc (eta _ A), ← pow_succ', add_comm m, mul_left_comm, ← mul_assoc,
      parityColouredSum_eq_threadValue r A hm hD e he hf, surgeryNorm, eta_eq_so3Eta,
      kappa_eq_bhmvKappa]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg
      (fun x : ℤ => LinkDiagram.bhmvKappa (2 * r) A ^ (-x)) ?_)) rfl
    exact (congrArg (fun B : Matrix (Fin m) (Fin m) ℤ => (B.map (Int.cast : ℤ → ℝ)).signature)
      hmat).trans (Matrix.signature_map_intCast _ F.isSymm_linkingMatrix)
  have hmain : pairDiagramValue (2 * r) A P q f (fun _ => true) = ∑ᶠ σ, eta (2 * r) A * τ σ := by
    rw [hsum, finsum_congr hτE, finsum_comp_equiv E (f := fun d => surgeryNorm A (2 * r) F * G d.1),
      finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_subtype (Finset.univ.filter S)
        (fun d => by simp [S]) fun d => surgeryNorm A (2 * r) F * G d]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_).symm
    rw [hzero d (by simpa using hd), mul_zero]
  exact ⟨fun hz => (isPairValue_empty_unique hp hA' hz hval).trans hmain,
    fun hz => hz ▸ hmain ▸ hval⟩

/-- **Spin structures and spin parts at the levels `k ≡ 2 mod 4`.**  On a presentation the spin
structures are the characteristic sublinks, every spin structure has one spin part, there are
finitely many of them, and the spin parts, each times `η`, add up to the invariant. -/
theorem spinParts_of_orderOf (k : ℕ) (hk4 : k % 4 = 2) (A : ℂˣ) (hA : orderOf A = 4 * (k + 2))
    (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o) :
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Kirby.IsSurgeryExterior L T M o g →
        (∀ σ : Manifold.SpinStructureB o p₀, ∃! C : Finset (Fin m),
          (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
            L.toLink.linkingMatrix L.framing i i [ZMOD 2]) ∧
          ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
            (if i ∈ C then -1 else 1)) ∧
        ∀ C : Finset (Fin m),
          (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
            L.toLink.linkingMatrix L.framing i i [ZMOD 2]) →
            ∃! σ : Manifold.SpinStructureB o p₀,
              ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
                (if i ∈ C then -1 else 1)) ∧
    (∀ σ : Manifold.SpinStructureB o p₀, ∃! z, IsSpinPartValue (k + 2) A σ z) ∧
    Finite (Manifold.SpinStructureB o p₀) ∧
    ∀ τ : Manifold.SpinStructureB o p₀ → ℂ,
      (∀ σ, IsSpinPartValue (k + 2) A σ (τ σ)) →
        ∀ z : ℂ, IsPairValue (2 * (k + 2)) A M o ∅ z ↔
          z = ∑ᶠ σ, eta (2 * (k + 2)) A * τ σ := by
  have ha : IsSpinRoot (k + 2) A :=
    ⟨by omega, by omega, IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)⟩
  refine ⟨fun m L T g h => _root_.SpinModular.characteristicSublinks h,
    fun σ => existsUnique_isSpinPartValue ha σ, ?_, isPairValue_iff_eq_finsum ha⟩
  obtain ⟨m, L, T, g, -, -, -, hex, -⟩ :=
    _root_.SpinModular.exists_isSurgeryExterior_isFramedClosure o
  exact Finite.of_equiv _ (exists_equiv_parities hex p₀).choose.symm

end WRT

end
