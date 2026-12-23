/-
The two spin variants of a bent cylinder and their sum as products of variants.
-/
import Canon.Bridge.Proofs.BHMV.LinkedSum
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderTracks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Marks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.JoinVariants
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Projection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.JoinSpan

/-!
# The junction relation

A filling of a disjoint union of two connected spin surfaces whose spin structures are known from
one part, as a bent cylinder is, has exactly two variants: itself and the one with the marks of
that part changed.  If its plain vector is a combination of fillings side by side, the sum of the
values of the two variants against every test is one combination of values of products.

## Main results

* `Canon.SpinLinkedBordism.exists_eq_gauge_of_comap_outFreeFrame`: one end of a cylinder
  determines the structure up to marks.
* `Canon.SpinLinkedBordism.inv_pow_mul_finsum_variantValue_pair`
* `Canon.SpinLinkedBordism.exists_junction`
* `Canon.LinkedBordism.exists_forall_eq_sum_sideOver`: relations from plain spanning.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [CommGroup G]

/-- Marks that fix a transport agree at the ends of every path. -/
theorem eq_of_gauge_eq_self {τ : PathTransport X G} {h : X → G} (e : τ.gauge h = τ) {a b : X}
    (γ : Path a b) : h a = h b := by
  have h1 := congrArg (fun ρ : PathTransport X G => ρ.toFun γ) e
  simp only [gauge_toFun] at h1
  rw [mul_comm _ (τ.toFun γ), mul_assoc, mul_eq_left, inv_mul_eq_one] at h1
  exact h1

/-- A change of marks keeps the values on loops. -/
theorem gauge_toFun_loop (τ : PathTransport X G) (h : X → G) {a : X} (γ : Path a a) :
    (τ.gauge h).toFun γ = τ.toFun γ := by
  rw [gauge_toFun, mul_comm _ (τ.toFun γ), mul_assoc, inv_mul_cancel, mul_one]

end PathTransport

namespace BordismB.ExtendedSpinSurface

variable (S T : ExtendedSpinSurface)

/-- The marks `-1` on the first part of a disjoint union and `1` on the second. -/
def inlSign : (S.disjointUnion T).toExtendedSurface.surface.carrier → ℤˣ :=
  Sum.elim (fun _ => -1) fun _ => 1

theorem isLocallyConstant_inlSign : IsLocallyConstant (inlSign S T) :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_const.sumElim continuous_const)

end BordismB.ExtendedSpinSurface

namespace Canon

namespace SpinLinkedBordism

open _root_.Manifold (RigidSpinStructure)
open _root_.Manifold.RigidSpinStructure (isPullback_id_iff gauge_gauge)
open BordismB.ExtendedSpinSurface (inlSign isLocallyConstant_inlSign)

/-- **A structure on a cylinder is determined up to marks by its restriction to one end.** -/
theorem exists_eq_gauge_of_comap_outFreeFrame {S T : BordismB.ExtendedSpinSurface}
    (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hg : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation g)
    {q q' : RigidSpinStructure (plainCylinder g hg).freeOrientation}
    (hout : q.transport.comap (plainCylinder g hg).outFreeFrame = T.spin.transport)
    (hout' : q'.transport.comap (plainCylinder g hg).outFreeFrame = T.spin.transport) :
    ∃ k, q' = q.gauge k := by
  refine RigidSpinStructure.exists_eq_gauge_of_forall_loop q q' fun z ℓ => ?_
  obtain ⟨u, -, e⟩ := (isProductSpin_gauge_trackMark g hg hout).exists_gauge (by norm_num)
    (isProductSpin_gauge_trackMark g hg hout')
  have hback : ∀ (r : RigidSpinStructure (plainCylinder g hg).freeOrientation) m,
      ((r.gauge m).transport.comap (pullCopy g hg)).toFun (ℓ.map (pushCopy g hg).continuous) =
        r.toFun ℓ := fun r m =>
    ((r.gauge m).transport.toFun_congr _ ℓ fun s => pullCopy_pushCopy g hg (ℓ s)).trans
      (PathTransport.gauge_toFun_loop r.transport m ℓ)
  refine (hback q (trackMark g hg q)).symm.trans (Eq.trans ?_ (hback q' (trackMark g hg q')))
  refine (PathTransport.gauge_toFun_loop _ u _).symm.trans ?_
  exact (congrArg (fun τ : PathTransport _ ℤˣ =>
    τ.toFun (ℓ.map (pushCopy g hg).continuous)) e).symm

variable {S T : BordismB.ExtendedSpinSurface}
  (η : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty (S.disjointUnion T))
  [ConnectedSpace η.bordism.carrier]
  [ConnectedSpace S.toExtendedSurface.surface.carrier]
  [ConnectedSpace T.toExtendedSurface.surface.carrier]
  (hdet : ∀ q q' : RigidSpinStructure η.freeOrientation,
    q.transport.comap (η.outFreeFrame.comp (push (_root_.Manifold.Orientation.preserves_inl
      S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation)
        ContMDiff.inl)) = S.spin.transport →
    q'.transport.comap (η.outFreeFrame.comp (push (_root_.Manifold.Orientation.preserves_inl
      S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation)
        ContMDiff.inl)) = S.spin.transport →
    ∃ k, q' = q.gauge k)

omit [ConnectedSpace S.toExtendedSurface.surface.carrier]
  [ConnectedSpace T.toExtendedSurface.surface.carrier] in
/-- The variant of a spin linked bordism. -/
theorem isSpinVariant (M : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty S) :
    M.toLinkedBordism.IsSpinVariant M.spin :=
  ⟨M.restricts_out, M.twisted⟩

include hdet in
/-- **Two variants.**  Every variant of such a filling is the filling or the filling with the
marks of the first part changed, and these two differ. -/
theorem spinVariant_pair :
    (Quotient.mk _ ⟨η.spin, η.isSpinVariant⟩ : η.toLinkedBordism.SpinVariant) ≠
        Quotient.mk _ ⟨_, (η.markOut (isLocallyConstant_inlSign S T)).isSpinVariant⟩ ∧
      ∀ v : η.toLinkedBordism.SpinVariant, v = Quotient.mk _ ⟨η.spin, η.isSpinVariant⟩ ∨
        v = Quotient.mk _ ⟨_, (η.markOut (isLocallyConstant_inlSign S T)).isSpinVariant⟩ := by
  let u := inlSign S T
  let g := η.toLinkedBordism.outMark u
  let il := push (_root_.Manifold.Orientation.preserves_inl
    S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation) ContMDiff.inl
  let ir := push (_root_.Manifold.Orientation.preserves_inr
    S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation) ContMDiff.inr
  have hgl : ∀ a, g (η.outFreeFrame (il a)) = -1 := fun a =>
    η.toLinkedBordism.outMark_outFreeFrame u _
  have hgr : ∀ a, g (η.outFreeFrame (ir a)) = 1 := fun a =>
    η.toLinkedBordism.outMark_outFreeFrame u _
  obtain ⟨a₀⟩ : Nonempty S.toExtendedSurface.surface.carrier := inferInstance
  obtain ⟨b₀⟩ : Nonempty T.toExtendedSurface.surface.carrier := inferInstance
  obtain ⟨fa, -⟩ := exists_proj_eq S.toExtendedSurface.surface.orientation
    (by rw [finrank_euclideanSpace_fin]; norm_num) a₀
  obtain ⟨fb, -⟩ := exists_proj_eq T.toExtendedSurface.surface.orientation
    (by rw [finrank_euclideanSpace_fin]; norm_num) b₀
  refine ⟨fun h => ?_, fun v => ?_⟩
  · obtain ⟨k, hk, e⟩ := isPullback_id_iff.1 (Quotient.exact h)
    have e' : η.spin.transport.gauge (fun p => g p * k p) = η.spin.transport := by
      conv_rhs => rw [show η.spin = (η.spin.gauge g).gauge k from e]
      exact (PathTransport.gauge_gauge _ g k).symm
    obtain ⟨t, ht⟩ := (η.toLinkedBordism.gauge_eq_self_iff η.spin.transport).1 e'
    have hlr := (congrFun ht (η.outFreeFrame (il fa))).trans
      ((congrArg t (Subsingleton.elim _ _)).trans (congrFun ht (η.outFreeFrame (ir fb))).symm)
    have h1 := ((congrArg₂ (· * ·) (hgl fa) (hk _ (Or.inr ⟨il fa, rfl⟩))).symm.trans hlr).trans
      (congrArg₂ (· * ·) (hgr fb) (hk _ (Or.inr ⟨ir fb, rfl⟩)))
    exact absurd h1 (by decide)
  · obtain ⟨⟨q, hq⟩, rfl⟩ := Quotient.exists_rep v
    obtain ⟨k, hk⟩ := hdet η.spin q
      ((PathTransport.comap_comp _ _ _).trans ((congrArg (fun τ : PathTransport _ ℤˣ =>
        τ.comap il) η.restricts_out).trans (BordismB.ExtendedSpinSurface.comap_inl_disjointUnion S T)))
      ((PathTransport.comap_comp _ _ _).trans ((congrArg (fun τ : PathTransport _ ℤˣ =>
        τ.comap il) hq.1).trans (BordismB.ExtendedSpinSurface.comap_inl_disjointUnion S T)))
    have hkeq : (S.disjointUnion T).spin.transport.gauge (k ∘ η.outFreeFrame) =
        (S.disjointUnion T).spin.transport := by
      conv_rhs => rw [← hq.1, hk, RigidSpinStructure.transport_gauge, PathTransport.comap_gauge,
        η.restricts_out]
    have hc₁ : ∀ a, k (η.outFreeFrame (il a)) = k (η.outFreeFrame (il fa)) := fun a =>
      PathTransport.eq_of_gauge_eq_self hkeq
        ((joined (o := S.toExtendedSurface.surface.orientation) a fa).somePath.map il.continuous)
    have hc₂ : ∀ a, k (η.outFreeFrame (ir a)) = k (η.outFreeFrame (ir fb)) := fun a =>
      PathTransport.eq_of_gauge_eq_self hkeq
        ((joined (o := T.toExtendedSurface.surface.orientation) a fb).somePath.map ir.continuous)
    set c₁ := k (η.outFreeFrame (il fa))
    set c₂ := k (η.outFreeFrame (ir fb))
    have hconst : ∀ m : _ → ℤˣ, η.spin.gauge (fun p => m p * c₂) = η.spin.gauge m := fun m =>
      RigidSpinStructure.transport_injective (PathTransport.gauge_mul_const _ m c₂)
    by_cases hc : c₁ = c₂
    · refine Or.inl (Quotient.sound (isPullback_id_iff.2 ⟨fun p => k p * c₂, fun p hp => ?_,
        hk.trans (hconst k).symm⟩))
      obtain ⟨r, rfl⟩ := LinkedBordism.mem_freeEndFrames_iff.1 hp
      rcases PathTransport.exists_frame_sum r with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · show k _ * c₂ = 1
        rw [hc₁ a, hc, Int.units_mul_self]
      · show k _ * c₂ = 1
        rw [hc₂ b, Int.units_mul_self]
    · refine Or.inr (Quotient.sound (isPullback_id_iff.2 ⟨fun p => g p * (k p * c₂),
        fun p hp => ?_, ?_⟩))
      · obtain ⟨r, rfl⟩ := LinkedBordism.mem_freeEndFrames_iff.1 hp
        rcases PathTransport.exists_frame_sum r with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · show g _ * (k _ * c₂) = 1
          rw [hgl a, hc₁ a]
          exact (show ∀ a b : ℤˣ, a ≠ b → -1 * (a * b) = 1 by decide) c₁ c₂ hc
        · show g _ * (k _ * c₂) = 1
          rw [hgr b, hc₂ b, Int.units_mul_self, one_mul]
      · refine hk.trans ((hconst k).symm.trans ?_)
        show _ = (η.spin.gauge g).gauge _
        rw [gauge_gauge]
        exact congrArg η.spin.gauge (funext fun p => by
          rw [← mul_assoc (g p), Int.units_mul_self, one_mul])

variable {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)

include hdet in
/-- **The normalised sum over the variants is the sum of the two values.** -/
theorem inv_pow_mul_finsum_variantValue_pair
    (y : SpinLinkedBordism (S.disjointUnion T) BordismB.ExtendedSpinSurface.empty) :
    ((2 : ℂ) ^ Nat.card η.toLinkedBordism.componentsOffEnd)⁻¹ *
        ∑ᶠ v, η.toLinkedBordism.variantValue y hZ v =
      Z (η.comp y) + Z (η.comp (y.markIn (isLocallyConstant_inlSign S T))) := by
  have : IsEmpty η.toLinkedBordism.componentsOffEnd := ⟨fun ⟨c, hc⟩ => by
    obtain ⟨a⟩ : Nonempty S.toExtendedSurface.surface.carrier := inferInstance
    exact hc (Sum.inl a) (Subsingleton.elim _ _)⟩
  obtain ⟨hne, hall⟩ := η.spinVariant_pair hdet
  rw [Nat.card_of_isEmpty, pow_zero, inv_one, one_mul, ← finsum_mem_univ,
    show (univ : Set η.toLinkedBordism.SpinVariant) = {_, _} from
      (eq_univ_of_forall hall).symm]
  exact (finsum_mem_pair hne).trans
    (congrArg₂ (· + ·) rfl (hZ _ _ (η.markOut_comp y (isLocallyConstant_inlSign S T))))

include hdet hZ in
/-- **Junction.**  If closed linked bordisms have the forward formula and the filling is for `θ` a
combination of fillings side by side, then the sum of the values of the filling and of its flip
on the first part is, for all tests, one combination of values of products. -/
theorem exists_junction
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ)
    (P : Polynomial ℂ)
    (hF : ∀ W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther, W.HasForwardFormula hZ θ P)
    (hrel : ∃ (n : ℕ) (c : Fin n → ℂ)
        (a : Fin n → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
          S.toExtendedSurface.toOther)
        (b : Fin n → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
          T.toExtendedSurface.toOther),
      ∀ t, θ (η.toLinkedBordism.comp t) = ∑ i, c i * θ (((a i).sideOver (b i)).comp t)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (A : ι → SpinLinkedBordism BordismB.ExtendedSpinSurface.empty S)
      (B : ι → SpinLinkedBordism BordismB.ExtendedSpinSurface.empty T),
      ∀ y : SpinLinkedBordism (S.disjointUnion T) BordismB.ExtendedSpinSurface.empty,
        Z (η.comp y) + Z (η.comp (y.markIn (isLocallyConstant_inlSign S T))) =
          ∑ i, c i * Z (((A i).side (B i)).comp y) := by
  obtain ⟨n, c, a, b, hrel⟩ := hrel
  rcases isEmpty_or_nonempty (SpinLinkedBordism (S.disjointUnion T) BordismB.ExtendedSpinSurface.empty) with
    _ | ⟨⟨y₀⟩⟩
  · exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, isEmptyElim⟩
  have hfin : ∀ i, Finite ((a i).sideOver (b i)).SpinVariant := fun i =>
    have := (hF (((a i).sideOver (b i)).comp y₀.toLinkedBordism)).1
    have : Finite (((a i).sideOver (b i)).GluedClass y₀) :=
      Finite.of_injective _ ((a i).sideOver (b i)).injective_toTwisted
    ((a i).sideOver (b i)).finite_spinVariant y₀
  have := fun i => @Fintype.ofFinite ((a i).sideOver (b i)).SpinVariant (hfin i)
  let e := fun i => Equiv.ofBijective _ ((a i).bijective_sideVariant (b i))
  let z := fun p : Σ i, ((a i).sideOver (b i)).SpinVariant => (e p.1).symm p.2
  refine ⟨Σ i, ((a i).sideOver (b i)).SpinVariant, inferInstance,
    fun p => c p.1 * ((2 : ℂ) ^ Nat.card ((a p.1).sideOver (b p.1)).componentsOffEnd)⁻¹,
    fun p => (a p.1).withSpin (Quotient.out (z p).1).2,
    fun p => (b p.1).withSpin (Quotient.out (z p).2).2, fun y => ?_⟩
  have hv : ∀ p : Σ i, ((a i).sideOver (b i)).SpinVariant,
      ((a p.1).sideOver (b p.1)).variantValue y hZ p.2 =
        Z ((((a p.1).withSpin (Quotient.out (z p).1).2).side
          ((b p.1).withSpin (Quotient.out (z p).2).2)).comp y) := by
    intro p
    rw [← LinkedBordism.variantValue_sideVariant (a p.1) (b p.1) hZ y (Quotient.out (z p).1).2
      (Quotient.out (z p).2).2]
    refine congrArg _ (((e p.1).apply_symm_apply p.2).symm.trans ?_)
    exact (congrArg₂ ((a p.1).sideVariant (b p.1)) (Quotient.out_eq (z p).1)
      (Quotient.out_eq (z p).2)).symm
  let x : Option (Fin n) → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      (S.disjointUnion T).toExtendedSurface.toOther :=
    fun o => o.elim η.toLinkedBordism fun i => (a i).sideOver (b i)
  have h := LinkedBordism.sum_variantValue_eq_zero_of_hasForwardFormula (y := y) (hZ := hZ) θ P x
    (fun o => o.elim (-1) c) (fun o => hF _) fun t => by
      rw [Fintype.sum_option]
      exact (congrArg (-1 * θ (η.toLinkedBordism.comp t) + ·) (hrel t).symm).trans
        (by rw [neg_mul, one_mul, neg_add_cancel])
  rw [Fintype.sum_option] at h
  replace h : -1 * (Z (η.comp y) + Z (η.comp (y.markIn (isLocallyConstant_inlSign S T)))) +
      ∑ i, c i * (((2 : ℂ) ^ Nat.card ((a i).sideOver (b i)).componentsOffEnd)⁻¹ *
        ∑ᶠ v, ((a i).sideOver (b i)).variantValue y hZ v) = 0 :=
    η.inv_pow_mul_finsum_variantValue_pair hdet hZ y ▸ h
  rw [neg_mul, one_mul, neg_add_eq_zero] at h
  rw [h, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← hv ⟨i, V⟩, mul_assoc]

end SpinLinkedBordism

namespace LinkedBordism

open BordismB.ExtendedSpinSurface (emptyTwo)

/-- Plain spanning by fillings side by side, for a source that is equal to the empty surface. -/
theorem exists_forall_eq_sum_of_joinSpan
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    {E P Q R : ExtendedSurface} [IsEmpty E.surface.carrier] (hE : E = ExtendedSurface.empty)
    (hR : R = P.disjointUnion Q) (hspan : bhmvSpace.joinSpan θ P Q = ⊤)
    (φ : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (E.disjointUnion E).surface.carrier)
    (hφ : IsOrientationPreserving E.surface.orientation (E.disjointUnion E).surface.orientation φ)
    (side : LinkedBordism E P → LinkedBordism E Q → LinkedBordism E R)
    (hside : ∀ a b, (cast (congrArg₂ LinkedBordism rfl hR) (side a b) :
      LinkedBordism E (P.disjointUnion Q)).IsEquivalent (precomp φ hφ (a.sum b)))
    (X : LinkedBordism E R) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (a : Fin n → LinkedBordism E P) (b : Fin n → LinkedBordism E Q),
      ∀ t : LinkedBordism R E, θ (X.comp t).withEmptySource.withEmptyTarget =
        ∑ i, c i * θ ((side (a i) (b i)).comp t).withEmptySource.withEmptyTarget := by
  subst hE hR
  have hclosed : ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ W.withEmptySource.withEmptyTarget = θ W := fun W =>
    hθ ((withEmptyTarget_isEquivalent _).trans W.withEmptySource_isEquivalent)
  have hjoin : ∀ a b, (side a b).IsEquivalent (a.join b) := fun a b => by
    refine (hside a b).trans ?_
    obtain rfl : φ = emptyDouble := Diffeomorph.ext fun z => isEmptyElim z
    exact ((cylinder_comp _ _ (preservesLagrangian_of_isEmpty (by infer_instance) _)
      (a.sum b))).symm
  have hmem : bhmvSpace.vector θ X ∈ bhmvSpace.joinSpan θ P Q := hspan ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  let e := f.support.equivFin.symm
  refine ⟨_, fun i => f (e i).1, fun i => (e i).1.1, fun i => (e i).1.2, fun t => ?_⟩
  have h := congrArg (bhmvSpace.evaluate θ t) hf
  rw [Finsupp.sum, map_sum, bhmvSpace.evaluate_vector] at h
  simp only [map_smul, bhmvSpace.evaluate_vector, smul_eq_mul] at h
  rw [hclosed, ← h, ← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [hclosed]
  exact (hθ ((hjoin _ _).comp (.refl t))).symm

/-- **The plain relation.**  When fillings side by side span the plain space of the two surfaces,
every filling is for `θ` a combination of fillings side by side. -/
theorem exists_forall_eq_sum_sideOver {S T : BordismB.ExtendedSpinSurface}
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hspan : bhmvSpace.joinSpan θ S.toExtendedSurface.toOther T.toExtendedSurface.toOther = ⊤)
    (X : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      (S.disjointUnion T).toExtendedSurface.toOther) :
    ∃ (n : ℕ) (c : Fin n → ℂ)
      (a : Fin n → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
        S.toExtendedSurface.toOther)
      (b : Fin n → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
        T.toExtendedSurface.toOther),
      ∀ t : LinkedBordism (S.disjointUnion T).toExtendedSurface.toOther
          BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther,
        θ (X.comp t).withEmptySource.withEmptyTarget =
        ∑ i, c i * θ (((a i).sideOver (b i)).comp t).withEmptySource.withEmptyTarget := by
  refine exists_forall_eq_sum_of_joinSpan hθ BordismB.ExtendedSurface.toOther_empty
    (BordismB.ExtendedSurface.toOther_sum _ _) hspan emptyTwo.toDiffeomorph
    (fun z => isEmptyElim z) sideOver (fun a b => ?_) X
  refine isEquivalent_castSurfaces rfl (BordismB.ExtendedSurface.toOther_sum _ _) rfl
    (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _) (eS := id) (fun _ => HEq.rfl)
    (eT := id) (fun _ => HEq.rfl) (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) ?_
  exact (congrArg (fun f => f '' _) tangentMap_id).trans (image_id _)

end LinkedBordism

end Canon

end
