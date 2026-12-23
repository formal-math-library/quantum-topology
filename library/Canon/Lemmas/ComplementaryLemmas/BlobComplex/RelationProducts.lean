/-
Over a field, combinations that restrict to local relations on two balls are sums of products.
-/
import Canon.Lemmas.QuantisationTheory.BlobPair.Surjective

/-!
# Products of local relations on two balls

The source labels the innermost blobs of a diagram by a product of local relations, one for each
of these blobs, together with a field on the rest of the manifold.  The library asks that the
combination of fields restrict to a local relation on every innermost blob.  With coefficients in
a field the two descriptions agree: for balls `P` and `Q` and a rest `R`, the combinations on
`P ⊔ Q ⊔ R` that restrict to local relations on `P` and on `Q` are the sums of products `u • v • r`
of a local relation `u` on `P`, a local relation `v` on `Q` and a field `r` on `R`.

## Main results

* `ComplementaryLemmas.RelationProducts.restrictionMem_inf_eq_span`: two balls.
-/

open Set BlobComplex BlobComplex.SystemOfFields BlobComplex.SystemOfFields.LocalRelations
  QuantisationTheory.BlobPair TensorProduct

universe w

noncomputable section

namespace ComplementaryLemmas.RelationProducts

variable {n : ℕ} {S : SystemOfFields (n + 1)}

/-- The homeomorphism that exchanges the first two of three parts. -/
abbrev exchange (P Q R : Manifold (n + 1)) : Q.sum (P.sum R) ≃ₜ P.sum (Q.sum R) :=
  (Manifold.assoc Q P R).symm.trans
    ((Manifold.sumMap (Manifold.swap Q P) (Homeomorph.refl R)).trans (Manifold.assoc P Q R))

theorem map_exchange (P Q R : Manifold (n + 1)) (p : S.Field P) (q : S.Field Q) (r : S.Field R) :
    S.map (exchange P Q R) (S.sumEquiv Q (P.sum R) (q, S.sumEquiv P R (p, r))) =
      S.sumEquiv P (Q.sum R) (p, S.sumEquiv Q R (q, r)) := by
  rw [S.map_trans, S.map_sumAssoc_symm, S.map_trans]
  refine (congrArg _ ((S.map_sumEquiv (Manifold.swap Q P) (Homeomorph.refl R) _ r).trans
    (congrArg _ (Prod.ext (y := (S.sumEquiv P Q (p, q), r)) (S.map_sumComm Q P q p)
      (S.map_refl _ r))))).trans (S.map_sumAssoc P Q R p q r)

section Ring

variable {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- A combination on `P ⊔ R` restricts to a local relation on `P` when its part with any given
field on `R` is one, up to the boundary values. -/
theorem mem_restrictionMem_refl_iff {P R : Manifold (n + 1)} (hP : P.IsBall)
    (y : S.LinearFields K (P.sum R)) :
    y ∈ S.restrictionMem K U.rel hP (Homeomorph.refl (P.sum R)) ↔
      ∀ r, S.slice K r y ∈ ⨆ b, U.rel P hP b := by
  have h : S.mapLinear K (Homeomorph.refl (P.sum R)).symm y = y :=
    (congrArg (Finsupp.mapDomain · y) (funext (S.map_refl _))).trans Finsupp.mapDomain_id
  refine (Submodule.mem_iInf _).trans (forall_congr' fun r => ?_)
  rw [Submodule.mem_comap, LinearMap.comp_apply, h]

/-- The products of a local relation on the ball `P`, a local relation on the ball `Q` and a field
on the rest `R`. -/
def relationProducts {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) : Set (S.LinearFields K (P.sum (Q.sum R))) :=
  {y | ∃ (b : S.Field P.boundary) (b' : S.Field Q.boundary) (r : S.Field R),
    ∃ u ∈ U.rel P hP b, ∃ v ∈ U.rel Q hQ b', y = pairFields P (Q.sum R) u (S.withField K r v)}

end Ring

section Field

variable {K : Type w} [Field K] (U : S.LocalRelations K)

/-- A combination on `P ⊔ Q ⊔ R` restricts to a local relation on `Q` when its part with given
fields on `P` and on `R` is one, up to the boundary values. -/
theorem mem_restrictionMem_exchange_iff {P Q R : Manifold (n + 1)} (hQ : Q.IsBall)
    (y : S.LinearFields K (P.sum (Q.sum R))) :
    y ∈ S.restrictionMem K U.rel hQ (exchange P Q R) ↔
      ∀ p r, S.slice K r (coslice p y) ∈ ⨆ b, U.rel Q hQ b := by
  have h : ∀ p r, S.slice K (S.sumEquiv P R (p, r)) (S.mapLinear K (exchange P Q R).symm y) =
      S.slice K r (coslice p y) := fun p r => Finsupp.ext fun q => by
    rw [slice_apply, slice_apply, coslice_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_equiv_apply, map_symm_symm, map_exchange]
  refine (Submodule.mem_iInf _).trans ⟨fun hy p r => h p r ▸ hy _, fun hy w => ?_⟩
  obtain ⟨⟨p, r⟩, rfl⟩ := (S.sumEquiv P R).surjective w
  rw [Submodule.mem_comap, LinearMap.comp_apply, h]
  exact hy p r

/-- **Over a field restricting to a local relation on two balls means being a sum of products of
local relations**: the combinations on `P ⊔ Q ⊔ R` that restrict to local relations on the ball `P`
and on the ball `Q` are the sums of products of a local relation on `P`, a local relation on `Q`
and a field on `R`. -/
theorem restrictionMem_inf_eq_span {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (R : Manifold (n + 1)) :
    S.restrictionMem K U.rel hP (Homeomorph.refl (P.sum (Q.sum R))) ⊓
        S.restrictionMem K U.rel hQ (exchange P Q R) =
      Submodule.span K (relationProducts U hP hQ R) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro y ⟨h₁, h₂⟩
    have hprod : ∀ (r : S.Field R), ∀ u ∈ ⨆ b, U.rel P hP b, ∀ v ∈ ⨆ b, U.rel Q hQ b,
        pairFields P (Q.sum R) u (S.withField K r v) ∈
          Submodule.span K (relationProducts U hP hQ R) := by
      intro r u hu v hv
      have h : ∀ b', ∀ v ∈ U.rel Q hQ b', (⨆ b, U.rel P hP b) ≤ (Submodule.span K
          (relationProducts U hP hQ R)).comap ((pairFields P (Q.sum R)).flip
            (S.withField K r v)) := fun b' v hv =>
        iSup_le fun b u hu => Submodule.subset_span ⟨b, b', r, u, hu, v, hv, rfl⟩
      exact (iSup_le fun b' v hv => h b' v hv hu : (⨆ b, U.rel Q hQ b) ≤ (Submodule.span K
        (relationProducts U hP hQ R)).comap (pairFields P (Q.sum R) u ∘ₗ S.withField K r)) hv
    obtain ⟨t, rfl⟩ := exists_lift_of_slices
      (W₂ := S.restrictionMem K U.rel hQ (Homeomorph.refl (Q.sum R)))
      ((mem_restrictionMem_refl_iff U hP y).1 h₁) fun p =>
        (mem_restrictionMem_refl_iff U hQ _).2 ((mem_restrictionMem_exchange_iff U hQ y).1 h₂ p)
    clear h₁ h₂
    induction t with
    | zero => rw [map_zero]; exact zero_mem _
    | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'
    | tmul u z =>
      obtain ⟨F, hF⟩ := S.exists_sum_withField K z.1
      change pairFields P (Q.sum R) u.1 z.1 ∈ _
      rw [hF, map_sum]
      exact Submodule.sum_mem _ fun r _ =>
        hprod r u.1 u.2 _ ((mem_restrictionMem_refl_iff U hQ _).1 z.2 r)
  · rintro _ ⟨b, b', r, u, hu, v, hv, rfl⟩
    refine ⟨(mem_restrictionMem_refl_iff U hP _).2 fun w => ?_,
      (mem_restrictionMem_exchange_iff U hQ _).2 fun p r' => ?_⟩
    · have h : S.slice K w (pairFields P (Q.sum R) u (S.withField K r v)) =
          S.withField K r v w • u := Finsupp.ext fun a => by
        rw [slice_apply, pairFields_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem b hu)
    · have h : coslice p (pairFields P (Q.sum R) u (S.withField K r v)) =
          u p • S.withField K r v := Finsupp.ext fun a => by
        rw [coslice_apply, pairFields_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [h, map_smul, S.slice_withField K r r' v]
      refine Submodule.smul_mem _ _ ?_
      split_ifs
      exacts [Submodule.mem_iSup_of_mem b' hv, zero_mem _]

end Field

end ComplementaryLemmas.RelationProducts

end
