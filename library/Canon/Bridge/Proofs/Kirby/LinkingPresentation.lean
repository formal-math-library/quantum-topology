/-
The first homology and the linking pairing of a result of surgery.
-/
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.Manifold.LinkingForm
import Canon.Bridge.Proofs.Manifold.LinkingFormOverEuclidean
import Canon.Kirby.Proofs.LickorishWallace
import Canon.Lemmas.AbelianInvariant.Presentation
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Manifold3.LinkingPairingValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryLinkingForm

/-!
# The first homology and the linking pairing of a result of surgery

The linking matrix `A` of a framed link presents the first homology of the surgered manifold, by
a map taking each unit vector to a meridian, and the linking pairing takes the classes of `x` and
`y`, with `A w = k y`, to `-(x · w) / k` modulo one.  So the pairing exists, is symmetric and is
nondegenerate, and the homology is finite exactly when `A` is nonsingular.

## Main results

* `Kirby.IsSurgery.exists_linkingPresentation`
* `Kirby.IsSurgery.exists_presentation_forall_linkingPairing`
* `Kirby.exists_isLinkingPairing`
* `Kirby.IsSurgery.finite_homology_iff`
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory AlgebraicTopology

namespace Canon

variable {G : Type*} [AddCommGroup G] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A congruence of presentations: if `B = P A Pᵀ` in the numbering `e`, with `P` invertible, a
presentation by `B` gives one by `A`, and a value `-(x · w) / k` read by `B` is that read by
`A`. -/
theorem exists_presentation_of_congr {A : Matrix ι ι ℤ} {B P : Matrix κ κ ℤ} (e : κ ≃ ι)
    (hP : IsUnit P.det) (hB : B = P * A.submatrix e e * Pᵀ) {ψ : (κ → ℤ) →+ G}
    (hψ : Function.Surjective ψ) (hker : ∀ x, ψ x = 0 ↔ ∃ u, B *ᵥ u = x) :
    ∃ φ : (ι → ℤ) →+ G, Function.Surjective φ ∧ (∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) ∧
      ∀ (x y w : ι → ℤ) (k : ℤ), A *ᵥ w = k • y → ∃ x' y' w' : κ → ℤ,
        ψ x' = φ x ∧ ψ y' = φ y ∧ B *ᵥ w' = k • y' ∧ x' ⬝ᵥ w' = x ⬝ᵥ w := by
  have hPT : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  have hsub : ∀ v : ι → ℤ, A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := fun v => by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  let φ : (ι → ℤ) →+ G :=
    { toFun := fun x => ψ (P *ᵥ (x ∘ e))
      map_zero' := by
        rw [show (0 : ι → ℤ) ∘ e = 0 from rfl, Matrix.mulVec_zero, map_zero]
      map_add' := fun x y => by
        rw [show (x + y) ∘ e = x ∘ e + y ∘ e from rfl, Matrix.mulVec_add, map_add] }
  refine ⟨φ, fun g => ?_, fun x => ?_, fun x y w k hw => ?_⟩
  · obtain ⟨z, rfl⟩ := hψ g
    refine ⟨(P⁻¹ *ᵥ z) ∘ e.symm, ?_⟩
    show ψ (P *ᵥ _) = _
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec]
  · refine (hker _).trans ⟨fun ⟨u, hu⟩ => ⟨(Pᵀ *ᵥ u) ∘ e.symm, ?_⟩,
      fun ⟨u, hu⟩ => ⟨Pᵀ⁻¹ *ᵥ (u ∘ e), ?_⟩⟩
    · have h := hsub ((Pᵀ *ᵥ u) ∘ e.symm)
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
      rw [hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h] at hu
      have h' := congrArg (P⁻¹ *ᵥ ·) hu
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec] at h'
      exact e.surjective.injective_comp_right h'
    · rw [hB, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Pᵀ Pᵀ⁻¹,
        Matrix.mul_nonsing_inv _ hPT, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hsub, hu]
  · refine ⟨P *ᵥ (x ∘ e), P *ᵥ (y ∘ e), Pᵀ⁻¹ *ᵥ (w ∘ e), rfl, rfl, ?_, ?_⟩
    · rw [hB, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Pᵀ Pᵀ⁻¹,
        Matrix.mul_nonsing_inv _ hPT, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hsub, hw,
        show (k • y) ∘ e = k • (y ∘ e) from rfl, Matrix.mulVec_smul]
    · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPT, Matrix.one_mulVec, dotProduct_comm,
        comp_equiv_dotProduct_comp_equiv]

end Canon

namespace Kirby

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **The first homology and the linking pairing of a result of surgery that is a closed oriented
3-manifold.**  The linking matrix
`A` presents the first homology; the linking pairing exists, takes the classes of `x` and `y`,
with `A w = k y`, to `-(x · w) / k`, and is symmetric and nondegenerate. -/
theorem IsSurgery.exists_linkingPresentation_closedOriented {B : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace B.carrier] (h : IsSurgery L B.carrier B.orientation) :
    ∃ (φ : (Fin m → ℤ) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)))
      (l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) →+ AddCommGroup.torsion
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) →+ AddCircle (1 : ℚ)),
      Function.Surjective φ ∧
      (∀ x, φ x = 0 ↔ ∃ u, L.toLink.linkingMatrix L.framing *ᵥ u = x) ∧
      (∀ a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)),
          Manifold.IsLinkingValue B.orientation (a : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) b (l a b)) ∧
      (∀ a b, l a b = l b a) ∧
      (∀ a, (∀ b, l a b = 0) → a = 0) ∧
      ∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) (x y w : Fin m → ℤ) (k : ℤ),
        φ x = a → φ y = b → k ≠ 0 → L.toLink.linkingMatrix L.framing *ᵥ w = k • y →
        l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨F, a₀, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) B.carrier
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hp : B.toOther.IsPresentedBy F := ⟨N, hN,
    (h.areOrientedHomeomorphic_of_isSurgeryPresentation hN hF).symm⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B.carrier)
  obtain ⟨ψ, hψ, hkerψ, ⟨lk, hlk⟩, hval⟩ := hp.exists_linkingForm x₀
  obtain ⟨e, P, hP, hA⟩ :=
    (isotopicB_numbering hF (Equiv.refl _)).exists_linkingMatrix_eq_mul_mul_transpose
  rw [Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne, Equiv.coe_refl,
    Matrix.submatrix_id_id] at hA
  set A := L.toLink.linkingMatrix L.framing with hAdef
  let Φ : Canon.AbelianizedFundamentalGroup B.carrier x₀ ≃+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) :=
    Canon.abelianizedHomologyEquiv x₀
  obtain ⟨φ₀, hφ₀, hker₀, hread⟩ := Canon.exists_presentation_of_congr e hP hA hψ hkerψ
  let g : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) →+
      Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup B.carrier x₀) :=
    AddMonoidHom.mk' (fun a => ⟨Φ.symm a.1, by
      obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 a.2
      exact ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩,
        show k • Φ.symm a.1 = 0 from
          (map_zsmul Φ.symm k a.1).symm.trans (by rw [hka, map_zero])⟩⟩)
      fun a b => Subtype.ext (map_add Φ.symm _ _)
  let l := (lk.comp g).compl₂ g
  have hlv : ∀ a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)),
      Manifold.IsLinkingValue B.orientation (a : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) b (l a b) := fun a b => by
    have h := (Canon.isLinkingValue_iff (M := B) hlk (g a) (g b) _).2 rfl
    rw [show Canon.abelianizedHomologyEquiv x₀ (g a).1 = (a :
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) from Φ.apply_symm_apply _,
      show Canon.abelianizedHomologyEquiv x₀ (g b).1 = (b :
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) from Φ.apply_symm_apply _] at h
    exact h
  have hl : Manifold3.IsLinkingPairing B.orientation l := Manifold3.isLinkingPairing_of_isLinkingValue hlv
  have hsymm : ∀ a b, l a b = l b a := fun a b =>
    (hl.apply_eq ((Manifold.isLinkingValue_iff_swap B.orientation _ _ _).1 (hlv b a)))
  let φ : (Fin m → ℤ) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) := Φ.toAddMonoidHom.comp φ₀
  have hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x := fun x =>
    Φ.map_eq_zero_iff.trans (hker₀ x)
  have hformula : ∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier))) (x y w : Fin m → ℤ) (k : ℤ),
      φ x = a → φ y = b → k ≠ 0 → A *ᵥ w = k • y →
      l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
    intro a b x y w k hx hy hk hw
    obtain ⟨x', y', w', hx', hy', hw', hdot⟩ := hread x y w k hw
    rw [← hdot]
    exact hval lk hlk (g a) (g b) x' y' w' k
      (hx'.trans ((Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm hx)))
      (hy'.trans ((Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm hy))) hk hw'
  have hsurj : Function.Surjective φ := Φ.surjective.comp hφ₀
  refine ⟨φ, l, hsurj, hker, hlv, hsymm, fun a ha => ?_, hformula⟩
  obtain ⟨x, hx⟩ := hsurj a.1
  obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 a.2
  obtain ⟨u, hu⟩ := (hker (k • x)).1 (by rw [map_zsmul, hx, hka])
  refine Subtype.ext ?_
  rw [← hx]
  refine Canon.eq_zero_of_forall_dvd (Knot.Link.linkingMatrix_isSymm _ _) hsurj hker hk hu
    fun y w n hn hw => ?_
  have htor : φ y ∈ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B.carrier)) :=
    isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, by
      rw [← map_zsmul, ← hw]
      exact (hker _).2 ⟨w, rfl⟩⟩
  have h0 := ha ⟨φ y, htor⟩
  rw [hsymm, hformula ⟨φ y, htor⟩ a y x u k rfl hx hk hu, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨z, hz⟩ := h0
  refine ⟨-z, ?_⟩
  rw [zsmul_one, eq_div_iff (Int.cast_ne_zero.2 hk)] at hz
  rw [dotProduct_comm]
  exact_mod_cast show ((y ⬝ᵥ u : ℤ) : ℚ) = k * (-z : ℤ) by push_cast at hz ⊢; linarith

/-- **The first homology and the linking pairing of a result of surgery.**  The linking matrix
`A` presents the first homology; the linking pairing exists, takes the classes of `x` and `y`,
with `A w = k y`, to `-(x · w) / k`, and is symmetric and nondegenerate. -/
theorem IsSurgery.exists_linkingPresentation (h : IsSurgery L M o) :
    ∃ (φ : (Fin m → ℤ) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)))
      (l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCommGroup.torsion
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ)),
      Function.Surjective φ ∧
      (∀ x, φ x = 0 ↔ ∃ u, L.toLink.linkingMatrix L.framing *ᵥ u = x) ∧
      Manifold3.IsLinkingPairing o l ∧ (∀ a b, l a b = l b a) ∧
      (∀ a, (∀ b, l a b = 0) → a = 0) ∧
      ∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) (x y w : Fin m → ℤ) (k : ℤ),
        φ x = a → φ y = b → k ≠ 0 → L.toLink.linkingMatrix L.framing *ᵥ w = k • y →
        l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  let B : BordismB.ClosedOrientedManifold 3 :=
    { carrier := Manifold.OverEuclidean 3 M, orientation := Manifold.OverEuclidean.orientation 3 o }
  have : ConnectedSpace B.carrier := inferInstanceAs (ConnectedSpace M)
  obtain ⟨φ, l, hφ, hker, hlv, hsymm, hnd, hval⟩ :=
    IsSurgery.exists_linkingPresentation_closedOriented (B := B) h.overEuclidean
  refine ⟨φ, l, hφ, hker, ?_, hsymm, hnd, hval⟩
  exact Manifold3.isLinkingPairing_of_isLinkingValue fun a b =>
    (Manifold.OverEuclidean.isLinkingValue_iff o _ _ _).1 (hlv a b)

/-- The linking matrix presents the first homology, and every linking pairing takes the classes
of `x` and `y`, with `A w = k y`, to `-(x · w) / k`. -/
theorem IsSurgery.exists_presentation_forall_linkingPairing (h : IsSurgery L M o) :
    ∃ φ : (Fin m → ℤ) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), Function.Surjective φ ∧
      (∀ x, φ x = 0 ↔ ∃ u, L.toLink.linkingMatrix L.framing *ᵥ u = x) ∧
      ∀ l, Manifold3.IsLinkingPairing o l →
        ∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) (x y w : Fin m → ℤ) (k : ℤ),
          φ x = a → φ y = b → k ≠ 0 → L.toLink.linkingMatrix L.framing *ᵥ w = k • y →
          l a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨φ, l₀, hφ, hker, hl₀, -, -, hval⟩ := h.exists_linkingPresentation
  refine ⟨φ, hφ, hker, fun l hl a b x y w k hx hy hk hw => ?_⟩
  exact ((hl₀ a b _).1 ((hl a b _).2 rfl)).trans (hval a b x y w k hx hy hk hw)

/-- **Every closed connected oriented 3-manifold has a linking pairing, and it is symmetric and
nondegenerate.** -/
theorem exists_isLinkingPairing [SecondCountableTopology M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
      Manifold3.IsLinkingPairing o l ∧ (∀ a b, l a b = l b a) ∧
        ∀ a, (∀ b, l a b = 0) → a = 0 := by
  obtain ⟨n, L, hL⟩ := exists_isSurgery_proved M o
  obtain ⟨-, l, -, -, hl, hsymm, hnd, -⟩ := hL.exists_linkingPresentation
  exact ⟨l, hl, hsymm, hnd⟩

/-- The first homology of a result of surgery is finite exactly when the linking matrix is
nonsingular. -/
theorem IsSurgery.finite_homology_iff (h : IsSurgery L M o) :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
        ↔ (L.toLink.linkingMatrix L.framing).det ≠ 0 := by
  obtain ⟨φ, -, hφ, hker, -⟩ := h.exists_linkingPresentation
  exact (Matrix.det_ne_zero_iff_finite_of_presentation _ φ hφ hker).symm

end Kirby

end
