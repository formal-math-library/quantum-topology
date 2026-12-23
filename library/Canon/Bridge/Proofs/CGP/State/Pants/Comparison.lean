/-
The scalars of the translated pants and unit ball against those of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.States
import Canon.Bridge.Proofs.CGP.State.Pants.Laws
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor
import Canon.CGP.Pants

/-!
# Translated pants and unit balls against the grading spheres

When a transport of cobordisms keeps the laws of pants, and the translations of the pants and of
the unit ball are, after relabelling the spheres, the transports of pants and unit balls between
grading spheres, the translated pants followed by the adaptor of the spheres act as multiples of
the adaptors followed by pants of the opposite degrees, and the translated ball followed by the
adaptor has a multiple of the class of a unit ball.

## Main results

* `CGP.Translation.exists_scalars`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (ActsClass CobordismTransport)
open Canon.DecoratedCobordism (IsComposite ActsAs isDiffeomorphic_refl exists_isComposite)
open Canon.DecoratedSurface (Relabelling gradingSphere)
open Canon.ActsClass

namespace CGP.Translation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

/-- **The scalars of the translated pants and unit ball.** -/
theorem exists_scalars (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P) (T : CobordismTransport r)
    (L : ∀ k : ℤ, Relabelling (sphere r k).toOther (T.obj (gradingSphere r k)))
    (hassoc : ∀ {k l p kl lp n : ℤ}
      {Q₁ : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r kl)}
      {Q₂ : Canon.DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
        (gradingSphere r n)}
      {Q₁' : Canon.DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
        (gradingSphere r lp)}
      {Q₂' : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
        (gradingSphere r n)} {R R'},
      Q₁.IsPants k l → Q₂.IsPants kl p → Q₁'.IsPants l p → Q₂'.IsPants k lp →
      IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R' →
      ActsAs P 1 (T.map R) (T.map (R'.relabelIn (Relabelling.sumAssoc _ _ _))))
    (hunit : ∀ {k : ℤ}
      {Bu : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0)}
      {Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r 0))
        (gradingSphere r k)} {R},
      Bu.IsUnitBall → Q.IsPants k 0 →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum Bu) Q R →
      ActsAs P 1
        (T.map (R.relabelIn (Relabelling.sumEmpty (gradingSphere r k)
          (Canon.DecoratedSurface.empty r)).symm))
        (T.map (gradingSphere r k).identityCylinder))
    (hsnake : ∀ {l : ℤ}, l ≠ 0 → ∀ {Q : Canon.DecoratedCobordism
      ((gradingSphere r l).disjointUnion (gradingSphere r (-l))) (gradingSphere r 0)},
      Q.IsPants l (-l) → ∃ (C : Canon.DecoratedCobordism (gradingSphere r 0)
          (Canon.DecoratedSurface.empty r))
        (E : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
          ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
        ∀ {R S}, IsComposite Q C R →
          IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
              (Relabelling.sumEmpty (gradingSphere r l) (Canon.DecoratedSurface.empty r)).symm)
            ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
              (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
                (gradingSphere r l)).symm) S →
          ActsAs P a (T.map S) (T.map ((gradingSphere r l).identityCylinder.relabel
            (Relabelling.ofEmptyLeft (Canon.DecoratedSurface.empty r) (gradingSphere r l)))))
    (hpants : ∀ (k l j : ℤ) (h : j = k + l)
      (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)), p.IsPants k l j h →
      ∀ Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
          (gradingSphere r j), Q.IsPants k l →
        (((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm).relabel
          (L j)).IsDiffeomorphic
          (((T.map Q).relabelIn (T.pair (gradingSphere r k) (gradingSphere r l))).relabelIn
            ((L k).sum (L l))))
    (hball : ∀ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall →
      ∀ Bu : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0),
        Bu.IsUnitBall →
          ((state F B).relabel (L 0)).IsDiffeomorphic ((T.map Bu).relabelIn T.empty)) :
    ∃ (c : ℤ → ℤ → ℂ) (β : ℂ), (∀ k l, c k l ≠ 0) ∧
      (∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) ∧
      (∀ k, c k 0 = c 0 0) ∧ (∀ l, c 0 l = c 0 0) ∧ c 0 0 * β = 1 ∧
      (∀ (k l j : ℤ) (h : j = k + l)
        (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)),
        p.IsPants k l j h → ∀ Q : Canon.DecoratedCobordism
            ((gradingSphere r (-k)).disjointUnion (gradingSphere r (-l))) (gradingSphere r (-j)),
          Q.IsPants (-k) (-l) → ∀ K L,
            IsComposite ((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm)
                (sphereAdaptor r j) K →
              IsComposite ((sphereAdaptor r k).disjointSum (sphereAdaptor r l)) Q L →
                ActsAs P (c (-k) (-l)) K L) ∧
      ∀ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall →
        ∀ C, IsComposite (state F B) (sphereAdaptor r 0) C →
          ∀ B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
              (gradingSphere r (-0)), B'.IsUnitBall →
            Canon.universalSpace.vector (P (gradingSphere r (-0))) C =
              β • Canon.universalSpace.vector (P (gradingSphere r (-0))) B' := by
  let A : ∀ k' k : ℤ, k = -k' →
      Canon.DecoratedCobordism (T.obj (gradingSphere r k')) (gradingSphere r k) :=
    fun k' k h ↦ h ▸ (sphereAdaptor r k').relabelIn (L k').symm
  let A' : ∀ k' k : ℤ, k = -k' →
      Canon.DecoratedCobordism (gradingSphere r k) (T.obj (gradingSphere r k')) :=
    fun k' k h ↦ h ▸ (sphereAdaptorInv r k').relabel (L k')
  have hJ : ∀ k, mk hr hP (sphereAdaptor r k) * mk hr hP (sphereAdaptorInv r k) =
      one hr hP (sphere r k).toOther := fun k ↦ by
    obtain ⟨K, hK⟩ := exists_isComposite (sphereAdaptor r k) (sphereAdaptorInv r k)
    rw [← mk_composite hK]
    exact mk_eq_iff.2 (actsAs_sphereAdaptor hr hP hK)
  have hJ' : ∀ k, mk hr hP (sphereAdaptorInv r k) * mk hr hP (sphereAdaptor r k) =
      one hr hP (gradingSphere r (-k)) := fun k ↦ by
    obtain ⟨K, hK⟩ := exists_isComposite (sphereAdaptorInv r k) (sphereAdaptor r k)
    rw [← mk_composite hK]
    exact mk_eq_iff.2 (actsAs_sphereAdaptorInv hr hP hK)
  obtain ⟨Bu, hBu⟩ := Canon.DecoratedCobordism.exists_isUnitBall r
  obtain ⟨Bu', hBu'⟩ := exists_isComposite ((T.map Bu).relabelIn T.empty) (A 0 0 neg_zero.symm)
  obtain ⟨c, β, hne, hco, hr0, hl0, hc0, hβ, hact⟩ :=
    CobordismTransport.exists_pantsScalar hr hP T A A' (fun k' k h K hK ↦ by
      subst h
      refine (mk_eq_iff (hr := hr) (hP := hP)).1 ((mk_composite hK).trans ?_)
      show mk hr hP ((sphereAdaptor r k').relabelIn (L k').symm) *
        mk hr hP ((sphereAdaptorInv r k').relabel (L k')) = one hr hP _
      rw [mk_relabelIn, mk_relabel, comp_assoc, ← comp_assoc (mk hr hP (sphereAdaptor r k')), hJ,
        one_comp, label_symm_comp]) (fun k' k h K hK ↦ by
      subst h
      refine (mk_eq_iff (hr := hr) (hP := hP)).1 ((mk_composite hK).trans ?_)
      show mk hr hP ((sphereAdaptorInv r k').relabel (L k')) *
        mk hr hP ((sphereAdaptor r k').relabelIn (L k').symm) = one hr hP _
      rw [mk_relabelIn, mk_relabel, comp_assoc, ← comp_assoc (label hr hP (L k')),
        label_comp_symm, one_comp, hJ'])
      hassoc hunit hsnake hBu hBu'
  refine ⟨c, β, hne, hco, hr0, hl0, hc0, fun k l j h p hp Q hQ K K' hK hK' ↦ ?_,
    fun B hB C hC B' hB' ↦ ?_⟩
  · obtain ⟨Q', hQ'⟩ := Canon.DecoratedCobordism.exists_isPants_degrees r k l j h
    obtain ⟨Y, hY⟩ := exists_isComposite ((A' k (-k) rfl).disjointSum (A' l (-l) rfl))
      ((T.map Q').relabelIn (T.pair (gradingSphere r k) (gradingSphere r l)))
    obtain ⟨X, hX⟩ := exists_isComposite Y (A j (-j) rfl)
    have key : Acts (c (-k) (-l)) (mk hr hP X) (mk hr hP Q) :=
      hact rfl rfl rfl (by rw [h, neg_add]) hQ' hQ hY hX
    have hp' := (sound (hr := hr) (hP := hP) (hpants k l j h p hp Q' hQ'))
    refine (acts_mk (hr := hr) (hP := hP)).1 ?_
    have e : mk hr hP K =
        ActsClass.sum (mk hr hP (sphereAdaptor r k)) (mk hr hP (sphereAdaptor r l)) *
          mk hr hP X := by
      rw [mk_composite hK, mk_composite hX, mk_composite hY, mk_disjointSum]
      show _ = _ * (ActsClass.sum (mk hr hP ((sphereAdaptorInv r k).relabel (L k)))
        (mk hr hP ((sphereAdaptorInv r l).relabel (L l))) * _ *
        mk hr hP ((sphereAdaptor r j).relabelIn (L j).symm))
      simp only [mk_relabel, mk_relabelIn] at hp'
      simp only [mk_relabel, mk_relabelIn]
      rw [← label_sum] at hp'
      rw [← comp_assoc (ActsClass.sum (mk hr hP (sphereAdaptor r k))
          (mk hr hP (sphereAdaptor r l))),
        ← comp_assoc (ActsClass.sum (mk hr hP (sphereAdaptor r k))
          (mk hr hP (sphereAdaptor r l))), sum_comp,
        ← comp_assoc (mk hr hP (sphereAdaptor r k)), ← comp_assoc (mk hr hP (sphereAdaptor r l)),
        hJ, hJ, one_comp, one_comp, ← hp', ← comp_assoc,
        comp_assoc _ (label hr hP (L j)), label_comp_symm, comp_one]
    rw [e, mk_composite hK', mk_disjointSum]
    exact key.comp_left _
  · have e : IsComposite ((state F B).relabel (L 0))
        ((sphereAdaptor r 0).relabelIn (L 0).symm) C :=
      IsComposite.relabel_left (L 0) (hC.of_isDiffeomorphic (isDiffeomorphic_refl _)
        (Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_symm (sphereAdaptor r 0) (L 0).symm)
        (isDiffeomorphic_refl _))
    have hBB : Bu.IsDiffeomorphic B' := hBu.isDiffeomorphic hB'
    rw [← hP.vector_eq_of_isDiffeomorphic
      (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr) hBB,
      hP.vector_eq_of_isDiffeomorphic (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
        ((e.of_isDiffeomorphic (hball B hB Bu hBu) (isDiffeomorphic_refl _)
          (isDiffeomorphic_refl _)).isDiffeomorphic hBu')]
    exact hβ

end CGP.Translation

end
