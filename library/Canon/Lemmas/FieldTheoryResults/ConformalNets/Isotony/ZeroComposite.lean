/-
When the fusion of two nonzero defects is zero.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.DefectSummand
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.FusionMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.OrthogonalFamilies
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# When the fusion of two nonzero defects is zero

Over an irreducible net the fusion of two nonzero defects is nonzero. Over any other finite
conformal net it can be zero: two orthogonal central families cut the identity defect into two
summands, and a fusion of these is zero on every interval. So the zero defect belongs to the
1-morphisms of the 3-category of conformal nets, as a composite of nonzero ones.

## Main results

* `ConformalNet.BicolouredNet.Fusion.nontrivial`: fusions over an irreducible net.
* `FieldTheoryResults.ConformalNets.exists_fusion_subsingleton`: fusions over any other finite conformal net.
-/

open VonNeumannAlgebra FurtherNotions.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net}

/-- An algebra with `1 = 0` acts on the zero space. -/
theorem subsingleton_of_one_eq_zero {M : VonNeumannAlgCat.{0}} (h : (1 : M.Elements) = 0) :
    Subsingleton M.space :=
  ⟨fun v w => by
    have h' (u : M.space) : u = 0 := congrArg (fun x : M.Elements => x.1 u) h
    rw [h' v, h' w]⟩

namespace BicolouredNet

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- **The fusion of two nonzero defects over an irreducible net is nonzero.** -/
theorem Fusion.nontrivial (φ : Fusion D E F) (hB : B.SatisfiesAxioms) (h : B.IsIrreducible)
    (hD : ∀ I, Nontrivial (D.alg I).space) (hE : ∀ I, Nontrivial (E.alg I).space)
    (I : BiInterval) : Nontrivial (F.alg I).space := by
  by_contra hF
  rw [not_nontrivial_iff_subsingleton] at hF
  have h₁ : (1 : (D.alg I.leftPart).Elements) = 0 :=
    φ.left_injective hB (fun g => injective_white E h g) I
      (Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _))
  exact not_subsingleton _ (subsingleton_of_one_eq_zero h₁)

/-- **A fusion is zero if a central family of the middle net acts as zero on the first defect and as
the identity on the second.** -/
theorem Fusion.subsingleton (φ : Fusion D E F) (p : Net.CentralFamily B)
    (hD : ∀ {J : Interval} {I : BiInterval} (g : BlackEmb J I), D.black g (p.proj J) = 0)
    (hE : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), E.white g (p.proj J) = 1)
    (I : BiInterval) : Subsingleton (F.alg I).space := by
  let L : Interval := ⟨1 / 6, 1 / 3, by norm_num⟩
  let M : Interval := ⟨-(1 / 3), -(1 / 6), by norm_num⟩
  have h := φ.left_black_eq_right_white p.commute p.map_proj (I := L) (J := M) (by norm_num [L])
    le_rfl le_rfl (by norm_num [M])
  rw [hD, hE] at h
  obtain ⟨f⟩ := nonempty_emb I (J := standard) le_rfl le_rfl
  refine subsingleton_of_one_eq_zero (F.map_injective f ((F.map_oriented f).map_one.trans ?_))
  exact (_root_.map_one (φ.right standard).toStarAlgHom).symm.trans (h.symm.trans
    ((_root_.map_zero (φ.left standard).toStarAlgHom).trans (_root_.map_zero _).symm))

end BicolouredNet

end ConformalNet

namespace FieldTheoryResults.ConformalNets

open ConformalNet VonNeumannAlgebra.Plane

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A central family of a net as a family of central projections of the identity defect. -/
def identityProjections {A : Net} (p : Net.CentralFamily A) :
    DefectProjections (BicolouredNet.identity A) where
  proj I := p.proj I.oriented
  commute I := p.commute I.oriented
  isStarProjection I := p.isStarProjection I.oriented
  map_proj f := p.map_proj f.oriented

variable {B : FiniteNet}

/-- The summand of the identity defect of a finite conformal net at a central family. -/
def Defect.summand (p : Net.CentralFamily B.net) : Defect B B where
  net := (identityProjections p).summand
  isDefect := (identityProjections p).isDefect_summand B.isConformal.toSatisfiesAxioms
    B.isConformal.toSatisfiesAxioms B.isConformal.isDefect_identity
  separable I := by
    have : TopologicalSpace.SeparableSpace ((BicolouredNet.identity B.net).alg I).space :=
      B.isConformal.separable I.oriented
    exact (TopologicalSpace.IsSeparable.of_separableSpace _).separableSpace

/-- The summand is nonzero if the central family is. -/
theorem Defect.nontrivial_summand {p : Net.CentralFamily B.net} (hp : ¬ ∀ I, p.proj I = 0)
    (I : BiInterval) : Nontrivial ((Defect.summand p).net.alg I).space := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h₀ : p.proj I.oriented = 0 := by
    refine (p.isStarProjection _).isIdempotentElem.eq.symm.trans
      (((identityProjections p).extend_projection _).symm.trans
        ((congrArg ((identityProjections p).extend I) ?_).trans (map_zero _)))
    exact Subtype.ext (ContinuousLinearMap.ext fun v => h.elim _ _)
  exact hp fun J => by
    rw [← p.map_proj (Interval.affine I.oriented J), h₀, map_zero]

/-- **Over a finite conformal net that is not irreducible the fusion of two nonzero defects can be
zero**, on every interval and for every choice of the fusion. -/
theorem exists_fusion_subsingleton (h : ¬ B.net.IsIrreducible) :
    ∃ D E : Defect B B, (∀ I, Nontrivial (D.net.alg I).space) ∧
      (∀ I, Nontrivial (E.net.alg I).space) ∧ ∀ F, BicolouredNet.Fusion D.net E.net F →
        ∀ I, Subsingleton (F.alg I).space := by
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q : Net.CentralFamily B.net,
      (∀ I, p.proj I * q.proj I = 0) ∧ (¬ ∀ I, p.proj I = 0) ∧ ¬ ∀ I, q.proj I = 0 := by
    by_contra! h'
    exact h (B.isFinite.isIrreducible_of_orthogonal fun p q hpq =>
      or_iff_not_imp_left.2 fun hp => by
        by_contra hq
        exact hq (h' p q hpq (by push Not at hp; exact hp)))
  refine ⟨.summand p, .summand q, Defect.nontrivial_summand hp, Defect.nontrivial_summand hq,
    fun F φ => φ.subsingleton q (fun {J I} g => ?_) fun {J I} g => ?_⟩
  · let P := identityProjections p
    refine (congrArg (P.projection I) (q.map_proj _)).trans ?_
    refine (one_mul (P.projection I (q.proj I.oriented))).symm.trans ?_
    rw [← P.projection_proj]
    exact (map_mul (P.projection I) _ _).symm.trans
      ((congrArg (P.projection I) (hpq I.oriented)).trans (map_zero _))
  · exact (congrArg ((identityProjections q).projection I) (q.map_proj _)).trans
      ((identityProjections q).projection_proj I)

/-- **There are finite conformal nets and nonzero defects between them whose fusion is zero**, for
every choice of the fusion: the diagonal operators on `ℂ²` are such a net. -/
theorem exists_defects_fusion_subsingleton : ∃ (B : FiniteNet) (D E : Defect B B),
    (∀ I, Nontrivial (D.net.alg I).space) ∧ (∀ I, Nontrivial (E.net.alg I).space) ∧
      ∀ F, BicolouredNet.Fusion D.net E.net F → ∀ I, Subsingleton (F.alg I).space := by
  refine ⟨⟨_, SmallExamples.isConformal_twoPointNet, SmallExamples.isFinite_twoPointNet⟩,
    exists_fusion_subsingleton fun h => ?_⟩
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 (h ⟨0, 1, one_pos⟩) first first_mem_diag
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val
      (diag_mul_comm ⟨g, hg⟩ ⟨first, first_mem_diag⟩))
  change first = c • (1 : Space →L[ℂ] Space) at hc
  have h₀ := congrFun (congrFun (congrArg mat hc) 0) 0
  have h₁ := congrFun (congrFun (congrArg mat hc) 1) 1
  simp [mat_smul, first] at h₀ h₁
  exact zero_ne_one (h₁.trans h₀.symm)

end FieldTheoryResults.ConformalNets
