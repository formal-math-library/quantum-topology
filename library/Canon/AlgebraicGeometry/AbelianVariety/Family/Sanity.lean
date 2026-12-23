import Canon.AlgebraicGeometry.AbelianVariety.Family
import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry

/-- Degenerate case: the trivial group scheme `V ⟶ V` is a family of abelian varieties of
dimension `0` over every nonsingular complex variety `V`. -/
theorem isFamilyOfAbelianVarieties_tensorUnit {V : Scheme.{0}} (s : V ⟶ Spec (.of ℂ))
    [IsNonsingularVariety s] : IsFamilyOfAbelianVarieties s (𝟙_ (Over V)) 0 := by
  have hc : GeometricallyConnected (𝟙 V) := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have : IsIso snd := h.isIso_snd_of_isIso
    exact (Homeomorph.connectedSpace_iff (Scheme.homeoOfIso (asIso snd))).2 inferInstance
  have hs : SmoothOfRelativeDimension 0 (𝟙 V) := inferInstance
  have ha : IsAbelianScheme (𝟙_ (Over V)) := @IsAbelianScheme.mk _ _ _
    (inferInstanceAs (Smooth (𝟙 V))) (inferInstanceAs (IsProper (𝟙 V))) hc
  exact ⟨inferInstance, ha, hs⟩

/-- Non-instance: the trivial group scheme over the point `Spec ℂ` is not a family of abelian
varieties of dimension `1`. Its fibre is a point, of dimension `0`. -/
theorem not_isFamilyOfAbelianVarieties_tensorUnit_one :
    ¬ IsFamilyOfAbelianVarieties (𝟙 (Spec (.of ℂ))) (𝟙_ (Over (Spec (.of ℂ)))) 1 := by
  intro h
  have hd : SmoothOfRelativeDimension 1 (𝟙 (Spec (.of ℂ))) := h.smoothOfRelativeDimension
  obtain ⟨U, -, W, -, hx, e, hf⟩ :=
    hd.exists_isStandardSmoothOfRelativeDimension (IsLocalRing.closedPoint ℂ)
  have hxU : (𝟙 (Spec (.of ℂ)) : Spec (.of ℂ) ⟶ _) (IsLocalRing.closedPoint ℂ) ∈ U := e hx
  have hWU : W = U := by
    ext y
    rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    exact iff_of_true hx hxU
  subst hWU
  have : Nonempty W := ⟨⟨_, hx⟩⟩
  have h1 : Scheme.Hom.appLE (𝟙 (Spec (.of ℂ))) W W e = 𝟙 _ :=
    Scheme.Hom.appLE_eq_app (𝟙 (Spec (.of ℂ)))
  rw [h1, CommRingCat.hom_id] at hf
  algebraize [RingHom.id Γ(Spec (.of ℂ), W)]
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := Γ(Spec (.of ℂ), W)) (S := Γ(Spec (.of ℂ), W)) 1
  have : Subsingleton Ω[Γ(Spec (.of ℂ), W)⁄Γ(Spec (.of ℂ), W)] :=
    KaehlerDifferential.subsingleton_of_surjective _ _ Function.surjective_id
  rw [rank_subsingleton'] at hr
  exact absurd hr (by simp)

/-- The constant family `A₀ ×_ℂ V ⟶ V`, for a fixed abelian variety `A₀` of dimension `g`
over `ℂ` (an abelian scheme over `Spec ℂ`, smooth of relative dimension `g`), is a family of
abelian varieties of dimension `g` over the nonsingular complex variety `V`. The group structure
on `A₀ ×_ℂ V` is the base change of that of `A₀`. -/
theorem isFamilyOfAbelianVarieties_constantFamily {V A₀ : Scheme.{0}} (s : V ⟶ Spec (.of ℂ))
    [IsNonsingularVariety s] (a : A₀ ⟶ Spec (.of ℂ)) [GrpObj (Over.mk a)]
    [IsAbelianScheme (Over.mk a)] (g : ℕ) [SmoothOfRelativeDimension g a] :
    letI : GrpObj (Over.mk (Scheme.constantFamily a s)) := Over.grpObjMkPullbackSnd
    IsFamilyOfAbelianVarieties s (Over.mk (Scheme.constantFamily a s)) g := by
  have h := (inferInstance : IsAbelianScheme (Over.mk a))
  have : Smooth a := h.toSmooth
  have : IsProper a := h.toIsProper
  have : GeometricallyConnected a := h.toGeometricallyConnected
  let : GrpObj (Over.mk (Scheme.constantFamily a s)) := Over.grpObjMkPullbackSnd
  refine ⟨inferInstance, ?_, ?_⟩
  · exact @IsAbelianScheme.mk _ _ _ (inferInstance : Smooth (pullback.snd a s))
      (inferInstance : IsProper (pullback.snd a s))
      (inferInstance : GeometricallyConnected (pullback.snd a s))
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback
      (IsPullback.of_hasPullback a s) ‹_›

/-- Characterisation (Milne: `f : A → V` is a regular map of nonsingular varieties): the total
space of a family of dimension `g` over a nonsingular `V` that is smooth of relative dimension `d`
over `ℂ` is smooth of relative dimension `g + d` over `ℂ`, separated and of finite type. -/
theorem IsFamilyOfAbelianVarieties.totalSpace {V : Scheme.{0}} {s : V ⟶ Spec (.of ℂ)}
    {A : Over V} [GrpObj A] {g d : ℕ} (h : IsFamilyOfAbelianVarieties s A g)
    [SmoothOfRelativeDimension d s] :
    SmoothOfRelativeDimension (g + d) (A.hom ≫ s) ∧ IsSeparated (A.hom ≫ s) ∧
      LocallyOfFiniteType (A.hom ≫ s) ∧ QuasiCompact (A.hom ≫ s) := by
  have := h.isNonsingularVariety
  have := h.isAbelianScheme
  have := h.smoothOfRelativeDimension
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The point `Spec ℂ` is a nonsingular complex variety. -/
theorem isNonsingularVariety_id_specComplex : IsNonsingularVariety (𝟙 (Spec (.of ℂ))) := by
  have hr : GeometricallyReduced (𝟙 (Spec (.of ℂ))) := by
    rw [geometricallyReduced_iff]
    intro K _ y Z fst snd h
    exact ObjectProperty.prop_of_iso _
      (h.isoPullback ≪≫ asIso (pullback.snd (𝟙 _) y)).symm inferInstance
  have : IsPrevariety (𝟙 (Spec (.of ℂ))) := ⟨⟩
  exact ⟨⟩

/-- Degenerate witness: the trivial group scheme over the point `Spec ℂ` is a family of abelian
varieties of dimension `0` (its one fibre is the zero-dimensional abelian variety). -/
theorem isFamilyOfAbelianVarieties_tensorUnit_specComplex :
    IsFamilyOfAbelianVarieties (𝟙 (Spec (.of ℂ))) (𝟙_ (Over (Spec (.of ℂ)))) 0 :=
  have := isNonsingularVariety_id_specComplex
  isFamilyOfAbelianVarieties_tensorUnit _

end AlgebraicGeometry
