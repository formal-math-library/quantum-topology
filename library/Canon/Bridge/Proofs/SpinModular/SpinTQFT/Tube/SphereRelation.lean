/-
The relation between two balls and the two spin necks.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Projection
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.SpherePieces
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Functor

/-!
# The sphere relation

In the plain theory two balls are `η` times the neck.  The balls have one spin variant each and
the neck two, which differ by the marks over one sphere.  With a forward formula the values of
two balls against a spin test are `η` times the sum of those of the two spin necks.

## Main results

* `Canon.SpinTQFT.thetaValue_sphereRelation`: the plain relation between fillings of two spheres.
* `Canon.SpinTQFT.finsum_variantValue_neck`: the sum over the variants of the neck.
* `Canon.SpinTQFT.sphereRelation`: the relation of spin values.
* `Canon.SpinTQFT.exists_vector_balls`: two spin balls are a combination of spin necks as vectors.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Polynomial
open Set Function Module

noncomputable section

namespace Canon

/-- Bordisms between equal surfaces with the same manifold, link and weight are one. -/
theorem LinkedBordism.heq_of_data {E E' A A' : ExtendedSurface} (hE : E = E') (hA : A = A')
    {M : LinkedBordism E A} {M' : LinkedBordism E' A'} (hb : HEq M.bordism M'.bordism)
    (hl : HEq M.link M'.link) (hw : M.weight = M'.weight) : HEq M M' := by
  subst hE hA
  obtain ⟨⟨b, w⟩, l, h⟩ := M
  obtain ⟨⟨b', w'⟩, l', h'⟩ := M'
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hl
  obtain rfl := hw
  rfl

/-- A relation of values against all tests carries over along equalities of the surfaces. -/
theorem LinkedBordism.smul_apply_comp_of_heq {E E' A A' : ExtendedSurface} (hE : E = E')
    (hA : A = A') (θ : LinkedBordism E E → ℂ) (θ' : LinkedBordism E' E' → ℂ)
    (hθ : ∀ W W', HEq W W' → θ W = θ' W') {x y : LinkedBordism E A}
    {x' y' : LinkedBordism E' A'} (hx : HEq x x') (hy : HEq y y') {r : ℂ}
    (h : ∀ t, r * θ' (x'.comp t) = θ' (y'.comp t)) (t : LinkedBordism A E) :
    r * θ (x.comp t) = θ (y.comp t) := by
  subst hE hA
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rw [hθ _ _ HEq.rfl, hθ _ _ HEq.rfl]
  exact h t

namespace Neck

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- **Against every test two balls side by side have `η` times the value of the neck.** -/
theorem thetaValue_comp_ballPairFilling (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (hconn : ∀ (S : ExtendedSurface) (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → Nonempty S.surface.carrier →
      bhmvSpace.vector θ x ∈ bhmvSpace.linkSpan θ H)
    (t : LinkedBordism (sphere.disjointUnion sphere) ExtendedSurface.empty) :
    LinkDiagram.so3Eta p a * θ (shellFilling.comp t) = θ (ballPairFilling.comp t) := by
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  have hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h =>
    huniq W' _ _ ((hval W).of_isEquivalent h) (hval W')
  have hconj := LinkedBordism.thetaValue_reverse ha hp hval huniq
  obtain ⟨c, hc⟩ := exists_vector_shellFilling hp ha hval hlin hconn
  have h : ∀ t, θ (shellFilling.comp t) = c * θ (ballPairFilling.comp t) := fun t => by
    have e := congrArg (bhmvSpace.evaluate θ t) hc
    rwa [map_smul, bhmvSpace.evaluate_vector, bhmvSpace.evaluate_vector, smul_eq_mul,
      hθ (isEquivalent_join_ballFilling.comp (LinkedBordism.IsEquivalent.refl t))] at e
  have hb : θ (ballPairFilling.comp shellFilling.reverse) = LinkDiagram.so3Eta p a := by
    rw [← Complex.conj_conj (θ _), ← hconj,
      hθ ((LinkedBordism.reverse_comp _ _).trans
        (shellFilling.reverse_reverse.comp (LinkedBordism.IsEquivalent.refl _))),
      thetaValue_shell_balls hp ha hval huniq, conj_so3Eta ha (by omega)]
  have hd := h shellFilling.reverse
  rw [thetaValue_shell_double hp ha hval huniq, hb] at hd
  rw [h, ← mul_assoc, mul_comm _ c, ← hd, one_mul]

end Neck

namespace SpinTQFT

open LinkedBordism (HasForwardFormula)

/-- **The plain relation**: a function that reads values of theta gives two balls `η` times the
value of the neck against every test. -/
theorem thetaValue_sphereRelation {p : ℕ} {a : ℂˣ}
    {θ₀ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ₀ W))
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (hconn : ∀ (S : ExtendedSurface) (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → Nonempty S.surface.carrier →
      bhmvSpace.vector θ₀ x ∈ bhmvSpace.linkSpan θ₀ H)
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ)
    (hθ : ∀ W W', HEq W W' → θ W = θ₀ W')
    (t : LinkedBordism sphereEnds.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) :
    LinkDiagram.so3Eta p a * θ (neck.comp t) = θ (balls.comp t) := by
  have hθ₀ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ₀ W = θ₀ W' := fun {W W'} h =>
    LinkedBordism.IsThetaValue.unique (fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm) ((hval W).of_isEquivalent h) (hval W')
  have hA : sphereEnds.toOther = Neck.sphere.disjointUnion Neck.sphere :=
    BordismB.ExtendedSurface.toOther_ofOther _
  have hE : BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther = ExtendedSurface.empty :=
    BordismB.ExtendedSurface.toOther_empty
  let balls₀ : LinkedBordism ExtendedSurface.empty (Neck.sphere.disjointUnion Neck.sphere) :=
    { bordism := ballsBordism
      weight := 0
      link := FramedLink.emptyLink _ _
      link_subset_interior := balls.link_subset_interior }
  have hballs : balls₀.IsEquivalent Neck.ballPairFilling :=
    LinkedBordism.isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _)
      (isOrientationPreserving_id _) (fun z => isEmptyElim z) (fun _ => .rfl)
      (by
        rw [show balls₀.link.support = ∅ from iUnion_eq_empty.2 fun i => i.elim0, image_empty]
        exact (iUnion_eq_empty.2 fun i => Fin.elim0 i).symm)
  refine LinkedBordism.smul_apply_comp_of_heq hE hA θ θ₀ hθ
    (LinkedBordism.heq_of_data hE hA (M' := Neck.shellFilling) HEq.rfl HEq.rfl rfl)
    (LinkedBordism.heq_of_data hE hA (M' := balls₀) HEq.rfl HEq.rfl rfl) (fun t' => ?_) t
  rw [Neck.thetaValue_comp_ballPairFilling hp ha hval hlin hconn,
    hθ₀ (hballs.comp (LinkedBordism.IsEquivalent.refl t'))]

variable {σ : _root_.Manifold.RigidSpinStructure sphereEnds.surface.orientation}
  {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)
  (y : SpinLinkedBordism ⟨sphereEnds, σ⟩ BordismB.ExtendedSpinSurface.empty)

/-- **The spin variants of the neck are two**: the values add up to those of a spin neck and of
the neck with the marks changed over the second sphere. -/
theorem finsum_variantValue_neck
    {q : _root_.Manifold.RigidSpinStructure (neckOver σ).freeOrientation}
    (hq : (neckOver σ).IsSpinVariant q) :
    ∑ᶠ v, (neckOver σ).variantValue y hZ v =
      Z (((neckOver σ).withSpin hq).comp y) +
        Z ((((neckOver σ).withSpin hq).markOut isLocallyConstant_secondSphere).comp y) := by
  classical
  have hne := flippedVariant_neck_ne hq
  have huniv := spinVariant_neck_eq_or_eq hq
  obtain ⟨v₀, hv₀⟩ : ∃ v : (neckOver σ).SpinVariant, v = Quotient.mk _ ⟨q, hq⟩ := ⟨_, rfl⟩
  rw [← hv₀] at hne
  simp only [← hv₀] at huniv
  rw [finsum_eq_sum_of_support_subset _
    (s := {v₀, (neckOver σ).flippedVariant isLocallyConstant_secondSphere hq})
    fun v _ => Finset.mem_coe.2 (Finset.mem_insert.2 ((huniv v).imp id Finset.mem_singleton.2)),
    Finset.sum_pair hne.symm, hv₀]
  rfl

/-- The sum over the variants of two balls is the value of any one of them. -/
theorem finsum_variantValue_balls
    {q : _root_.Manifold.RigidSpinStructure (ballsOver σ).freeOrientation}
    (hq : (ballsOver σ).IsSpinVariant q) :
    ∑ᶠ v, (ballsOver σ).variantValue y hZ v = Z (((ballsOver σ).withSpin hq).comp y) := by
  have := subsingleton_spinVariant_balls (σ := σ)
  obtain ⟨v₀, hv₀⟩ : ∃ v : (ballsOver σ).SpinVariant, v = Quotient.mk _ ⟨q, hq⟩ := ⟨_, rfl⟩
  rw [finsum_eq_single _ v₀ fun v h => absurd (Subsingleton.elim _ _) h, hv₀]
  rfl

/-- **The sphere relation.**  If a plain invariant with a forward formula gives two balls `η`
times the neck against every test, then against every spin test two spin balls have `η` times
the sum of the values of the two spin necks. -/
theorem sphereRelation
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : ℂ[X]) {η : ℂ}
    (hrel : ∀ t, η * θ (neck.comp t) = θ (balls.comp t))
    (hFballs : ((ballsOver σ).comp y.toLinkedBordism).HasForwardFormula hZ θ P)
    (hFneck : ((neckOver σ).comp y.toLinkedBordism).HasForwardFormula hZ θ P)
    (B : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩)
    (hB : B.toLinkedBordism = balls)
    {q : _root_.Manifold.RigidSpinStructure (neckOver σ).freeOrientation}
    (hq : (neckOver σ).IsSpinVariant q) :
    Z (B.comp y) = η * (Z (((neckOver σ).withSpin hq).comp y) +
      Z ((((neckOver σ).withSpin hq).markOut isLocallyConstant_secondSphere).comp y)) := by
  obtain ⟨W, Q, hi, ho, htw⟩ := B
  obtain rfl : W = balls := hB
  have h := LinkedBordism.sum_variantValue_eq_zero_of_hasForwardFormula (y := y) (hZ := hZ) θ P
    ![ballsOver σ, neckOver σ] ![1, -η]
    (fun i => by fin_cases i; exacts [hFballs, hFneck])
    (fun t => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hrel t)
  have hb : (ballsOver σ).componentsOffEnd.ncard = 0 :=
    componentsOffEnd_balls (σ := σ) ▸ ncard_empty _
  have hn : (neckOver σ).componentsOffEnd.ncard = 0 :=
    componentsOffEnd_neck (σ := σ) ▸ ncard_empty _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.card_coe_set_eq,
    finsum_variantValue_neck hZ y hq, finsum_variantValue_balls hZ y (q := Q) ⟨ho, htw⟩] at h
  erw [hb, hn] at h
  show Z (((ballsOver σ).withSpin (q := Q) ⟨ho, htw⟩).comp y) = _
  linear_combination h

open CategoryTheory MonoidalCategory in
/-- **As vectors two spin balls are a combination of spin necks.** -/
theorem exists_vector_balls
    (τ : (𝟙_ BordismB.ExtendedSpinSurface ⟶ 𝟙_ BordismB.ExtendedSpinSurface) → ℂ)
    (hτ : ∀ M, τ (BordismB.ExtendedSpinSurface.homMk M) = Z M)
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : ℂ[X]) {η : ℂ}
    (hrel : ∀ t, η * θ (neck.comp t) = θ (balls.comp t))
    (hF : ∀ W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther, W.HasForwardFormula hZ θ P)
    (B : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩)
    (hB : B.toLinkedBordism = balls) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (N : ι → SpinLinkedBordism BordismB.ExtendedSpinSurface.empty ⟨sphereEnds, σ⟩),
      (∀ i, (N i).toLinkedBordism = neck) ∧
        Space.vector τ (BordismB.ExtendedSpinSurface.homMk B) =
          ∑ i, c i • Space.vector τ (BordismB.ExtendedSpinSurface.homMk (N i)) := by
  obtain ⟨q, hq⟩ := exists_isSpinVariant_neck σ
  refine ⟨Fin 2, inferInstance, fun _ => η, ![(neckOver σ).withSpin hq,
    ((neckOver σ).withSpin hq).markOut isLocallyConstant_secondSphere], fun i => ?_, ?_⟩
  · fin_cases i <;> rfl
  refine Space.ext_evaluate fun f => ?_
  obtain ⟨y, rfl⟩ := BordismB.ExtendedSpinSurface.homMk_surjective f
  simp only [Fin.sum_univ_two, map_add, map_smul, Space.evaluate_vector, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (hτ _).trans ?_
  rw [sphereRelation hZ y θ P hrel (hF _) (hF _) B hB hq, mul_add]
  exact congrArg₂ (fun u v : ℂ => η * u + η * v) (hτ _).symm (hτ _).symm

end SpinTQFT

end Canon

end
