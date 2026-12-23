/-
The two formulas for the value of a closed decorated cobordism.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.State.ValueComponents
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.SingularHomology.SumBetti
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalBetti
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.NormalisingConstants

/-!
# The two formulas for `Z`

The normalising constants of the two parts of the library agree, and so do the first Betti numbers, which add
up over components.  So a value of a closed decorated cobordism is the value of its closed image
as soon as values of triples are values of their readings.

## Main results

* `CGP.lambda_eq_other`, `CGP.eta_eq_other`, `CGP.lambda_mul_deltaPlus_eq_other`;
* `CGP.DecoratedCobordism.IsClosedImage.toNat_bettiNumber_eq`: the Betti numbers;
* `CGP.DecoratedCobordism.IsClosedImage.isZValue`: values are values.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

/-- In positive degrees Betti numbers add up over a finite disjoint union. -/
theorem bettiNumber_sigma_fin (k : ℕ) : ∀ {n : ℕ} (Y : Fin n → Type) [∀ i, TopologicalSpace (Y i)],
    bettiNumber (k + 1) (Σ i, Y i) = ∑ i, bettiNumber (k + 1) (Y i) := by
  intro n
  induction n with
  | zero => intro Y _; simp [bettiNumber_of_isEmpty]
  | succ n ih =>
    intro Y _
    let f : Y 0 ⊕ (Σ i : Fin n, Y i.succ) → Σ i, Y i :=
      Sum.elim (Sigma.mk 0) fun x => ⟨x.1.succ, x.2⟩
    have hf : Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
        · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
        · exact absurd (Sigma.mk.inj h).1.symm (Fin.succ_ne_zero j)
        · exact absurd (Sigma.mk.inj h).1 (Fin.succ_ne_zero i)
        · obtain rfl := Fin.succ_injective n (Sigma.mk.inj h).1
          exact congrArg Sum.inr (Sigma.ext rfl (Sigma.mk.inj h).2)
      · rintro ⟨i, a⟩
        cases i using Fin.cases with
        | zero => exact ⟨Sum.inl a, rfl⟩
        | succ i => exact ⟨Sum.inr ⟨i, a⟩, rfl⟩
    have hc : Continuous f :=
      continuous_sigmaMk.sumElim (continuous_sigma fun i => continuous_sigmaMk (i := i.succ))
    have ho : IsOpenMap f :=
      isOpenMap_sigmaMk.sumElim (isOpenMap_sigma.2 fun i => isOpenMap_sigmaMk (i := i.succ))
    let e := (⟨hc, ho, hf⟩ : IsHomeomorph f).homeomorph f
    rw [← bettiNumber_eq_of_homotopyEquiv (k + 1) e.toHomotopyEquiv, bettiNumber_sum,
      ih fun i => Y i.succ, Fin.sum_univ_succ]

end AlgebraicTopology

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 BordismB RibbonGraphB

/-- The order of the root used in `η` and `λ`. -/
theorem cast_halfOrder (r : ℕ) :
    ((Canon.halfOrder r : ℕ) : ℝ) = if Even r then (r : ℝ) / 2 else r := by
  unfold Canon.halfOrder
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [show (k + k) / 2 = k by omega]
    push_cast
    ring
  · rfl

/-- The constants `λ` agree. -/
theorem lambda_eq_other (r : ℕ) : lambda r = Canon.cgpLambda r := by
  rw [lambda, Canon.cgpLambda, cast_halfOrder]

/-- The constants `η` agree. -/
theorem eta_eq_other (r : ℕ) : eta r = Canon.cgpEta r := by
  rw [eta, Canon.cgpEta, cast_halfOrder]

variable {r : ℕ}

/-- The constants `δ` agree. -/
theorem lambda_mul_deltaPlus_eq_other [r.AtLeastTwo] (hr : ¬ 4 ∣ r) :
    lambda r * deltaPlus r = Canon.cgpDelta r := by
  rw [lambda_eq_other, ← Bridge.deltaPlus_eq, Canon.cgpLambda_mul_deltaPlus hr]

attribute [local instance] Bridge.weightRibbon

variable [NeZero r] [r.AtLeastTwo] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

namespace DecoratedCobordism.IsClosedImage

variable {X : DecoratedCobordism E E'}
  {C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (Canon.DecoratedSurface.empty r)}
  {J : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ C.Carrier}
  {n : ℕ} {Y : Fin n → Canon.ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → C.Carrier}

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- **The first Betti number is the sum of those of the components.** -/
theorem toNat_bettiNumber_eq (J : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1),
    Canon.collarModel 2⟯ C.Carrier) (hd : C.IsComponentDecomposition Y ι) :
    (bettiNumber 1 X.toBordismB.carrier).toNat =
      ∑ i, (Canon.bettiNumber ℚ 1 (Y i).manifold.carrier).toNat := by
  let f : (Σ i, (Y i).manifold.carrier) → C.Carrier := fun p => ι p.1 p.2
  have hb : Bijective f := hd.2.2.2.1
  have hc : Continuous f :=
    continuous_sigma fun i => (hd.isLocalDiffeomorph i).contMDiff.continuous
  have ho : IsOpenMap f := isOpenMap_sigma.2 fun i => (hd.isLocalDiffeomorph i).isOpenMap
  let e := J.toHomeomorph.trans
    ((⟨hc, ho, hb⟩ : IsHomeomorph f).homeomorph f).symm
  have hfin : ∀ i, bettiNumber 1 (Y i).manifold.carrier < Cardinal.aleph0 := fun i =>
    bettiNumber_lt_aleph0_of_compactSpace (𝓡 3) 1 _
  rw [bettiNumber_eq_of_homotopyEquiv 1 e.toHomotopyEquiv,
    bettiNumber_sigma_fin 0 fun i => (Y i).manifold.carrier,
    Finset.sum_congr rfl fun i _ => (Cardinal.cast_toNat_of_lt_aleph0 (hfin i)).symm,
    ← Nat.cast_sum, Cardinal.toNat_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toNat_bettiNumber_eq_finrank_other, Canon.toNat_bettiNumber_rat]

/-- **A value of a closed decorated cobordism is the value of its closed image**, when values of
triples are values of their readings. -/
theorem isZValue (h : X.IsClosedImage C J)
    (hext : ∀ (Z : Canon.ColouredTriple r), ConnectedSpace Z.manifold.carrier → Z.IsAdmissible →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
        [IsManifold (𝓡∂ (2 + 1)) ∞ M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
        {T : InManifold (WeightModuleB r) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        (f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier)
        {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther Z.manifold.orientation)}
        {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1},
        IsTripleDiffeomorphism f T w T₀ w₀ → IsTripleReading Z T₀ w₀ →
          ∀ {x : ℂ}, IsTripleValue T w x → Z.IsExtendedCGPInvariant x)
    {z : ℂ} (hz : X.IsValue z) : C.IsZValue z := by
  obtain ⟨-, hr, m, U, v, hUc, hUd, hUu, hU, rfl⟩ := hz
  obtain ⟨z₀, n, Y, ι, x, hd, hx, -⟩ :=
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr C).exists
  have hcl : ∀ i, IsClosed (U i : Set X.toBordismB.carrier) := fun i => by
    have e : (U i : Set X.toBordismB.carrier)ᶜ =
        ⋃ j ∈ ({i}ᶜ : Set (Fin m)), (U j : Set X.toBordismB.carrier) := by
      ext p
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hUu.symm.subset (mem_univ p))
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff]
      refine ⟨fun hp => ⟨l, fun e => hp (e ▸ hl), hl⟩, ?_⟩
      rintro ⟨j, hj, hpj⟩ hpi
      exact disjoint_left.1 (Opens.coe_disjoint.2 (hUd j i hj)) hpj hpi
    rw [← isOpen_compl_iff, e]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  choose σ hσ using fun i => exists_index (J := J) hd (U i) (hcl i) (hUc i)
  have hbij : Bijective σ := by
    refine ⟨fun i j e => by_contra fun hij => ?_, fun k => ?_⟩
    · obtain ⟨p, hp⟩ := (hUc i).nonempty
      obtain ⟨q, hq, he⟩ := (((hσ i).symm.trans (e ▸ hσ j)).subset (mem_image_of_mem J hp))
      exact disjoint_left.1 (Opens.coe_disjoint.2 (hUd i j hij)) hp (J.injective he ▸ hq)
    · have := hd.connectedSpace k
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hUu.symm.subset
        (mem_univ (J.symm (ι k (Classical.arbitrary _)))))
      obtain ⟨y, hy⟩ := (hσ l).superset (mem_image_of_mem J hl)
      rw [J.apply_symm_apply] at hy
      exact ⟨l, hd.eq_of_apply_eq hy⟩
  let e := Equiv.ofBijective σ hbij
  have hv : ∀ i, (Y (σ i)).IsExtendedCGPInvariant (v i) := by
    intro i
    obtain ⟨oU, T, w, hoU, hT, ⟨j, hj, hw⟩, hval⟩ := hU i
    obtain rfl := Manifold.Orientation.eq_restrictOpens_of_preserves hoU
    obtain ⟨g, hg, hgo⟩ := h.exists_diffeomorph hd (U i) (hσ i)
    obtain ⟨T₀, w₀, hread, htd⟩ :=
      h.exists_reading hd (U i) (hσ i) (hcl i) g hg hgo hT hj hw
    exact hext _ (hd.connectedSpace _) (hd.isAdmissible _) g.symm htd hread hval
  have hxv : ∀ i, x (σ i) = v i := fun i =>
    (Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant hr _ (hd.connectedSpace _)
      (hd.isAdmissible _)).unique (hx _) (hv i)
  refine ⟨n, Y, ι, x, hd, hx, ?_⟩
  rw [lambda_mul_deltaPlus_eq_other hr, toNat_bettiNumber_eq J hd, lambda_eq_other, eta_eq_other,
    h.weight, ← e.prod_comp x]
  simp only [e, Equiv.ofBijective_apply, hxv]
  rw [congrArg (Canon.cgpEta r ^ ·) (show m = n by simpa using Fintype.card_congr e)]
  ring

end DecoratedCobordism.IsClosedImage

end CGP

end
