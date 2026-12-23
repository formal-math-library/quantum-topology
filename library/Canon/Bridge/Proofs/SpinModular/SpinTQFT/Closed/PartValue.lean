/-
The spin parts of a closed manifold as spin values without a link.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementPresentation
import Canon.Bridge.Proofs.SpinModular.SU2.ParityValue
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Unique
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.WRT.SpinRefinement

/-!
# Spin parts and spin values without a link

At a root of order `4 r`, `r` divisible by four, `η` times the spin part `τ_r(M, σ)` of a closed
connected manifold is its spin value without a link at the class of `σ` on the frames.

## Main definitions

* `WRT.spinOffClass σ X`: the class of `σ` on the frames off the set `X`.

## Main results

* `WRT.isSpinPairValue_of_isSpinPartValue`
* `WRT.existsUnique_isSpinPartValue`
-/

noncomputable section

open Module Metric Polynomial
open scoped Manifold ContDiff
open Canon Canon.SpinModular

namespace WRT

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A component coloured by the colours of one sign is coloured by a part of the Kirby colour. -/
theorem sum_chebyshev_eq_spinKirbyColour (A : ℂˣ) (r : ℕ) (d : ℤˣ) :
    (∑ x : Fin (r - 1), (if (-1 : ℤˣ) ^ (x : ℕ) = d then
        (Chebyshev.S ℂ (x : ℕ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) else 0) •
      Chebyshev.S ℂ ((x : ℕ) : ℤ)) =
      spinKirbyColour A r (signEquiv (Additive.ofMul d)) := by
  rw [spinKirbyColour, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => congrArg (· • _) (if_congr ?_ ?_ rfl)
  · refine (Iff.trans ?_ (signEquiv.injective.eq_iff.trans Additive.ofMul.injective.eq_iff)).symm
    rw [ofMul_pow, map_nsmul, signEquiv_neg_one, nsmul_one]
  · rw [ProductToSum.circleWeight, zpow_neg, zpow_ofNat]

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m} {d : Fin m → ℤˣ} {F : ℂ}

/-- **A parity coloured value is the bracket of an isotopic link in space threaded with the parts
of the Kirby colour.** -/
theorem exists_threadValue_of_isParityColouredValue {r : ℕ} {A : ℂˣ}
    (h : IsParityColouredValue r A L d F) :
    ∃ (L₀ : Knot.Link (𝓡 3) E3 m) (v : Fin m → ℝ → E3)
      (hv : ∀ c, IsFraming (L₀.toPeriodOne.curve c) (v c)),
      L.toLink.IsotopicB L₀.toSphere ∧
        (∀ c, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber c = L.framing c) ∧
        L.toLink.linkingMatrix L.framing =
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix ∧
        F = Skein.SpaceBracket.threadValue A
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
          fun i => spinKirbyColour A r (signEquiv (Additive.ofMul (d i))) := by
  classical
  obtain ⟨P, o, f, e, ⟨he, K, D, comp, par, hiso, hD, hm, hcomp, hfe⟩, rfl⟩ := h
  obtain ⟨g, hg, hf⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  refine ⟨K, g, hg, hiso, hf, linkingMatrix_eq_periodOne hiso hg hf, ?_⟩
  let E : P.Component ≃ Fin m := Equiv.ofBijective e he
  have h1 := multiBracketAt_twisted_eq_threadValue A hm hD E hcomp
    (fun a => (hf (E a)).trans (hfe a).symm)
    (fun i (x : Fin (r - 1)) => if (-1 : ℤˣ) ^ (x : ℕ) = d i then
      (Chebyshev.S ℂ (x : ℕ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) else 0)
    fun _ x => (x : ℕ)
  refine Eq.trans ?_
    (h1.trans (congrArg _ (funext fun i => sum_chebyshev_eq_spinKirbyColour A r _)))
  refine congrArg (LinkPoly.multiBracketAt A P) (funext fun a => ?_)
  rw [twistedColor, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (-1 : ℤˣ) ^ (x : ℕ) = d (e a)
  · rw [if_pos hx, if_pos (show (-1 : ℤˣ) ^ (x : ℕ) = d (E a) from hx)]
  · rw [if_neg hx, if_neg (show ¬(-1 : ℤˣ) ^ (x : ℕ) = d (E a) from hx), zero_mul, map_zero,
      zero_mul]

/-- A link without components beside a link does not count in a threaded bracket. -/
theorem threadValue_emptyLink_join (A : ℂˣ) (G : SpatialFramedLink)
    (h : SurgeryExamples.emptyLink.IsApart G)
    (P : Fin SurgeryExamples.emptyLink.numComponents → ℂ[X]) (Q : Fin G.numComponents → ℂ[X]) :
    Skein.SpaceBracket.threadValue A (SurgeryExamples.emptyLink.join G h).toFramedLink
        (Fin.append P Q) =
      Skein.SpaceBracket.threadValue A G.toFramedLink Q := by
  refine (Skein.SpaceBracket.threadValue_sublink A
    (SurgeryExamples.emptyLink.join G h).toFramedLink
    ⟨Fin.natAdd 0, Fin.natAdd_injective _ _⟩ _ fun c hc => ?_).trans ?_
  · exact absurd ⟨Fin.cast (Nat.zero_add _) c, Fin.ext (Nat.zero_add _)⟩ hc
  · have key : ∀ (n : ℕ) (b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3) hb hb'
        (P P' : Fin n → ℂ[X]), b = b' → P = P' →
        Skein.SpaceBracket.threadValue A (⟨n, b, hb⟩ : FramedLink (𝓡 3) E3) P =
          Skein.SpaceBracket.threadValue A (⟨n, b', hb'⟩ : FramedLink (𝓡 3) E3) P' := by
      rintro n b _ hb hb' P _ rfl rfl
      rfl
    refine key _ _ _ _ _ _ _ (funext fun i => funext fun t => ?_)
      (funext fun i => Fin.append_right P Q i)
    show (⟨Fin.append SurgeryExamples.emptyLink.curve G.curve (Fin.natAdd 0 i) t,
        Fin.append SurgeryExamples.emptyLink.framing G.framing (Fin.natAdd 0 i) t⟩ :
        TangentBundle (𝓡 3) E3) = ⟨G.curve i t, G.framing i t⟩
    exact congrArg₂ (fun a b : E3 => (⟨a, b⟩ : TangentBundle (𝓡 3) E3))
      (congrFun (Fin.append_right SurgeryExamples.emptyLink.curve G.curve i) t)
      (congrFun (Fin.append_right SurgeryExamples.emptyLink.framing G.framing i) t)

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o}

/-- The class of a spin structure on the frames off a set, modulo two. -/
def spinOffClass (σ : Manifold.SpinStructureB o p₀) (X : Set M) : OffClass o.toOther X :=
  (Manifold.SpinStructureB.monodromy p₀ finrank_euclideanSpace_fin σ.1).comp
    (singularHomologyMap 1 ⟨Subtype.val, continuous_subtype_val⟩)

/-- The monodromy of a spin structure is its class of frames, read modulo two. -/
theorem monodromy_eq_signEquiv_frameClass (σ : Manifold.SpinStructureB o p₀)
    (x : singularHomology 1 (PositiveFrames o.toOther 3)) :
    Manifold.SpinStructureB.monodromy p₀ finrank_euclideanSpace_fin σ.1 x =
      signEquiv (_root_.SpinModular.frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1 x) :=
  rfl

variable [T2Space M] [CompactSpace M]

/-- The spin part of a presentation, times `η`, is a spin value without a link at the class of the
structure. -/
theorem isSpinPairValue_of_isSpinPartValue {r : ℕ} {A : ℂˣ} {σ : Manifold.SpinStructureB o p₀}
    {z : ℂ} (hz : IsSpinPartValue r A σ z) :
    IsSpinPairValue r A o.toOther (FramedLink.emptyLink (𝓡 3) M) ![] ![]
      (spinOffClass σ (FramedLink.emptyLink (𝓡 3) M).image) (eta (2 * r) A * z) := by
  classical
  obtain ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩ := hz
  obtain ⟨L₀, v, hv, hiso, hfr, hmat, rfl⟩ := exists_threadValue_of_isParityColouredValue hF
  obtain ⟨τ, ψ, σg, hτ, hg, hiff⟩ :=
    _root_.SpinModular.exists_gluing_isMeridianValue_iff hex hiso hfr
  set F₀ : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have h : SurgeryExamples.emptyLink.IsApart F₀ := fun i => i.elim0
  let w : Fin F₀.numComponents → ZMod 2 := fun i => signEquiv (Additive.ofMul (d i))
  have hval : _root_.SpinModular.HasSurgeryValues F₀ ψ (Additive.ofMul (-1 : ℤˣ))
      (_root_.SpinModular.frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1)
      (Additive.ofMul ∘ d) := (hiff (by decide) p₀ σ d).1 hd
  refine ⟨F₀, SurgeryExamples.emptyLink, h, τ, ψ, σg, Equiv.refl (Fin 0), w, hτ, hg,
    fun j => Fin.elim0 j, fun K i hK _ γ hγ lk lk' hlk _ => ?_, fun i => ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg _ (Finset.sum_of_isEmpty (ι := Fin 0) _)).trans
      (add_zero _)).symm
    rw [spinOffClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      monodromy_eq_signEquiv_frameClass, hval K i hK _ hγ lk hlk, map_add, map_zsmul, map_sum,
      signEquiv_neg_one, zsmul_one]
    push_cast
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, zsmul_eq_mul]; rfl)
  · have h1 := congrArg signEquiv ((_root_.SpinModular.prod_zpow_eq_iff _ d _ _).1
      (_root_.SpinModular.prod_zpow_meridianValues hex (by decide) σ hd i))
    rw [hmat, map_sum, map_zsmul, signEquiv_neg_one, zsmul_one] at h1
    refine ((congrArg _ (Finset.sum_of_isEmpty (ι := Fin 0) _)).trans (add_zero _)).trans ?_
    refine (congrArg (_ + ·) ((Finset.sum_congr rfl fun j _ => ?_).trans h1)).trans ?_
    · rw [map_zsmul, zsmul_eq_mul]
    · rw [show F₀.linkingMatrix i i = F₀.framingNumber i from dif_pos rfl]
      exact CharTwo.add_self_eq_zero _
  · have hsig : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature =
        IntegralForm.signature F₀.linkingMatrix := by
      rw [hmat]
      exact Matrix.signature_map_intCast _ F₀.isSymm_linkingMatrix
    rw [mul_left_comm, ← mul_assoc (eta _ A), ← pow_succ', add_comm m, mul_left_comm, ← mul_assoc,
      hsig, eta_eq_so3Eta, kappa_eq_bhmvKappa]
    refine congrArg₂ (· * ·) rfl ?_
    exact (threadValue_emptyLink_join A F₀ h _ _).symm

/-- Every spin structure has exactly one spin part. -/
theorem existsUnique_isSpinPartValue {r : ℕ} {A : ℂˣ} (hA : IsSpinRoot r A)
    (σ : Manifold.SpinStructureB o p₀) : ∃! z, IsSpinPartValue r A σ z := by
  obtain ⟨m, L, T, g, -, -, -, hex, -⟩ :=
    _root_.SpinModular.exists_isSurgeryExterior_isFramedClosure (M := M) o
  obtain ⟨d, hd, -⟩ := _root_.SpinModular.existsUnique_meridianValues (c := (-1 : ℤˣ)) hex
    (by decide) σ
  obtain ⟨F, hF⟩ := exists_isParityColouredValue r A L d
  refine ⟨_, ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩,
    fun y hy => ?_⟩
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹_›
  have hη : eta (2 * r) A ≠ 0 := eta_eq_so3Eta (2 * r) A ▸ Canon.LinkDiagram.eta_ne_zero
    (by rw [← mul_assoc]; exact hA.primitive)
    (by have := Nat.le_of_dvd hA.pos hA.four_dvd; omega)
  exact mul_left_cancel₀ hη (IsSpinPairValue.unique (M := X) hA
    (fun c => Fin.elim0 c) (isSpinPairValue_of_isSpinPartValue hy)
    (isSpinPairValue_of_isSpinPartValue ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩))

end WRT

end
