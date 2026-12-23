import Canon.Lemmas.InfinityCat.Proofs.TensorSuspension
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SuspensionCriterion
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# An infinity-category with an action of a stable one is stable

Let `P : T ⊗ A ⟶ T` preserve small colimits in each variable, with `A` stable, and let a vertex
`s` of `A` act as the identity.  Then suspension of `T` is the action of the suspension of `s`,
so it has the action of the desuspension of `s` as inverse, and `T` is stable.

## Main results

* `FieldTheoryResults.SurfaceTFT.areNaturallyEquivalent_suspension_comm`: a map that preserves colimits in
  its second variable commutes with suspension.
* `FieldTheoryResults.SurfaceTFT.isStableCategory_of_unitalAction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FieldTheoryResults.SurfaceTFT

variable {C S T A : SSet.{u}}

/-- Suspension squares of `S` go to suspension squares of a pointed `T`, corner by corner, along
a map that preserves colimits in its second variable. -/
theorem exists_suspensionDiagrams_map [Quasicategory S] [Quasicategory T] {P : C ⊗ S ⟶ T}
    (hP : ∀ c : C _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const c) (𝟙 S) ≫ P))
    (hT : ∃ z, IsZeroVertex T z) :
    ∃ Z : C ⊗ (suspensionDiagrams S : SSet.{u}) ⟶ (suspensionDiagrams T : SSet.{u}),
      ∀ q, Z ≫ (suspensionDiagrams T).ι ≫ evalAt T q =
        (C ◁ ((suspensionDiagrams S).ι ≫ evalAt S q)) ≫ P := by
  let X : SSet.{u} := (suspensionDiagrams S : SSet.{u})
  let B : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (C ⊗ X) ⟶ T :=
    lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ MonoidalClosed.uncurry (suspensionDiagrams S).ι) ≫ P
  have hsq : ∀ k : (C ⊗ X) _⦋0⦌, homOfVertex ((MonoidalClosed.curry B).app _ k) =
      homOfVertex k.2.1 ≫ lift (SSet.const k.1) (𝟙 S) ≫ P := fun k => by
    have e : homOfVertex k.2.1 =
        lift (𝟙 _) (SSet.const k.2) ≫ MonoidalClosed.uncurry (suspensionDiagrams S).ι :=
      homOfVertex_app_eq (suspensionDiagrams S).ι k.2
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, e]
    simp only [B, ← Category.assoc]
    congr 1
  have hzero : ∀ (k : (C ⊗ X) _⦋0⦌) (i j : Fin 2), IsZeroVertex S (squareCorner S k.2.1 i j) →
      IsZeroVertex T (squareCorner T ((MonoidalClosed.curry B).app _ k) i j) := fun k i j h => by
    rw [squareCorner, hsq, NatTrans.comp_app_apply]
    exact isZeroVertex_of_isStronglyInitial hT
      (isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits (hP k.1) h.1))
  have hrange : Subcomplex.range (MonoidalClosed.curry B) ≤ suspensionDiagrams T :=
    range_le_fullSubcomplex (P := {F | IsCoexactTriangle T F ∧
        IsZeroVertex T (squareCorner T F 1 0)}) (MonoidalClosed.curry B) fun k => by
      obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := suspensionDiagram_spec k.2
      refine ⟨⟨hzero k 0 1 h₀₁, ?_⟩, hzero k 1 0 h₁₀⟩
      rw [hsq, isPushoutSquare_iff_isColimitCocone, NatTrans.comp_app_apply]
      have h := (preservesSmallColimits_iff _).1 (hP k.1) (Λ[2, 0] : SSet.{u})
        (fun n => inferInstance) _ _ ((isPushoutSquare_iff_isColimitCocone _).1 hpo)
      simp only [Category.assoc] at h ⊢
      exact h
  refine ⟨Subcomplex.lift _ hrange, fun q => ?_⟩
  rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry, comp_evalAt]
  simp only [B, ← Category.assoc]
  congr 1

/-- **A map that preserves colimits in its second variable commutes with suspension**, the
suspensions being read off sections of the first corner of suspension squares. -/
theorem areNaturallyEquivalent_suspension_comm [Quasicategory S] [Quasicategory T] {P : C ⊗ S ⟶ T}
    (hP : ∀ c : C _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const c) (𝟙 S) ≫ P))
    (hT : ∃ z, IsZeroVertex T z) {sT : T ⟶ (suspensionDiagrams T : SSet.{u})}
    (hsT : AreNaturallyEquivalent (𝟙 _)
      (((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)) ≫ sT))
    {sS : S ⟶ (suspensionDiagrams S : SSet.{u})}
    (hsS : AreNaturallyEquivalent (sS ≫ (suspensionDiagrams S).ι ≫ evalAt S (unitSquareVertex 0 0))
      (𝟙 S)) :
    AreNaturallyEquivalent (P ≫ sT ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1))
      ((C ◁ (sS ≫ (suspensionDiagrams S).ι ≫ evalAt S (unitSquareVertex 1 1))) ≫ P) := by
  obtain ⟨Z, hZ⟩ := exists_suspensionDiagrams_map hP hT
  have h₁ := ((hsT.comp_left ((C ◁ sS) ≫ Z)).comp_right
    ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)))
  simp only [Category.assoc, Category.comp_id] at h₁
  rw [hZ, reassoc_of% hZ (unitSquareVertex 0 0)] at h₁
  have h₂ := (whiskerLeft_areNaturallyEquivalent hsS C).comp_right
    (P ≫ sT ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1))
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
    Category.assoc, Category.id_comp] at h₁ h₂ ⊢
  exact (h₁.trans h₂).symm

/-- The initial object of an infinity-category acted on by a pointed one, with a vertex acting
as the identity, is a zero object. -/
theorem exists_isZeroVertex_of_unitalAction [Quasicategory T]
    (hA : ∃ z, IsZeroVertex A z) [Quasicategory A]
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    {P : T ⊗ A ⟶ T}
    (hP : ∀ x : T _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 A) ≫ P))
    {s : A _⦋0⦌} (hs : AreNaturallyEquivalent (lift (𝟙 T) (SSet.const s) ≫ P) (𝟙 T)) :
    ∃ z, IsZeroVertex T z := by
  obtain ⟨z₀, hz₀⟩ := hA
  obtain ⟨z, hz⟩ : ∃ z, IsHomInitial T z := by
    let O : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun x => x.2⟩
    obtain ⟨z, hz⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
      (hT O fun n => inferInstance)
    exact ⟨z, hz.isHomInitial⟩
  obtain ⟨H₀, h₀, h₁⟩ := exists_transformation_of_isStronglyFinal (𝟙 A) (SSet.const z₀)
    fun a ↦ by
      rw [SSet.const_app_vertex]
      exact (isStronglyFinal_iff_isHomTerminal z₀).2 hz₀.2
  let B : T ⊗ Δ[1] ⟶ T :=
    lift (𝟙 T) (SSet.const s) ▷ Δ[1] ≫ (α_ T A Δ[1]).hom ≫ (T ◁ H₀) ≫ P
  have hι : ∀ {j : A ⟶ A ⊗ Δ[1]} {i : T ⟶ T ⊗ Δ[1]},
      i ≫ lift (𝟙 T) (SSet.const s) ▷ Δ[1] ≫ (α_ T A Δ[1]).hom =
        lift (𝟙 T) (SSet.const s) ≫ (T ◁ j) →
      i ≫ B = lift (𝟙 T) (SSet.const s) ≫ (T ◁ (j ≫ H₀)) ≫ P := fun {j i} e => by
    simp only [B, ← Category.assoc] at e ⊢
    rw [e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hB₀ : ι₀ ≫ B = lift (𝟙 T) (SSet.const s) ≫ P := by
    rw [hι (j := ι₀) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        <;> simp [← comp_const] <;> rfl), h₀, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hB₁ : ι₁ ≫ B = lift (𝟙 T) (SSet.const z₀) ≫ P := by
    rw [hι (j := ι₁) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        <;> simp [← comp_const] <;> rfl), h₁, ← Category.assoc, lift_whiskerLeft, comp_const]
  obtain ⟨D, hD₀, hD₁⟩ := exists_transformation_of_isHomInitial
    (lift (𝟙 T) (SSet.const z₀) ≫ P) (SSet.const z) fun x ↦ by
      have h := isHomInitial_app_of_preservesSmallColimits (hP x) hz₀.1
      exact (show (lift (𝟙 T) (SSet.const z₀) ≫ P).app _ x =
          (lift (SSet.const x) (𝟙 A) ≫ P).app _ z₀ from
        congrArg (P.app _) (Prod.ext (SSet.const_app_vertex x z₀).symm
          (SSet.const_app_vertex z₀ x))) ▸ h
  obtain ⟨U, hU₀, hU₁, -⟩ := hs.symm
  obtain ⟨H, hH₀, hH₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls U hU₀ hU₁ ≫ MapEdge.cls B hB₀ hB₁ ≫ MapEdge.cls D hD₀ hD₁)
  exact ⟨z, hz, isHomTerminal_of_isHomInitial_of_transformation hz H hH₀ hH₁⟩

/-- **An infinity-category with colimits on which a stable one acts, compatibly with colimits
and with a vertex acting as the identity, is stable.** -/
theorem isStableCategory_of_unitalAction [Quasicategory T] (hA : IsStableCategory A)
    (hAc : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) A)
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    {P : T ⊗ A ⟶ T} (hP : PreservesColimitsInEachVariable.{w} P)
    {s : A _⦋0⦌} (hs : AreNaturallyEquivalent (lift (𝟙 T) (SSet.const s) ≫ P) (𝟙 T)) :
    IsStableCategory T := by
  have := hA.quasicategory
  have hT₀ := exists_isZeroVertex_of_unitalAction hA.exists_zero hT hP.2 hs
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) T := hT _ fun _ => inferInstance
  refine isStableCategory_of_suspension hT₀
    (fun g => exists_cofiber_of_hasColimitsOfShape hp hT₀ g) ?_
  have eT := isEquivalence_suspensionFirstCorner hT₀ hp
  have eA := isEquivalence_suspensionFirstCorner hA.exists_zero hAc
  have := eT.1
  have := eA.1
  obtain ⟨-, -, sT, hT', hT''⟩ := id eT
  obtain ⟨-, -, sA, hA', hA''⟩ := id eA
  let F := sT ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)
  let G := sA ≫ (suspensionDiagrams A).ι ≫ evalAt A (unitSquareVertex 1 1)
  have hG : IsEquivalence G := IsEquivalence.comp
    ⟨inferInstance, eA.1, _, hA''.symm, hA'.symm⟩ (isEquivalence_suspensionLastCorner hA)
  obtain ⟨-, -, G', -, hG'⟩ := hG
  let O := lift (𝟙 T) (SSet.const s) ≫ (T ◁ G') ≫ P
  have hO : SSet.PreservesSmallColimits.{w} O := by
    have e : O = lift (𝟙 T) (SSet.const (G'.app _ s)) ≫ P := by
      simp only [O]
      rw [lift_whiskerLeft_assoc, const_comp]
    rw [e]
    exact hP.1 _
  have h₁ : AreNaturallyEquivalent (O ≫ F) (𝟙 T) := by
    have k := (areNaturallyEquivalent_suspension_comm hP.2 hT₀ hT' hA'').comp_left
      (lift (𝟙 T) (SSet.const s) ≫ (T ◁ G'))
    have e := ((whiskerLeft_areNaturallyEquivalent hG' T).comp_left
      (lift (𝟙 T) (SSet.const s))).comp_right P
    simp only [O, F, G, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
      Category.assoc, Category.id_comp] at k e ⊢
    exact (k.trans e).trans hs
  have h₂ : AreNaturallyEquivalent (O ≫ F) (F ≫ O) := by
    have k := (areNaturallyEquivalent_suspension_comm (C := (Δ[0] : SSet.{u}))
      (P := snd _ _ ≫ O) (fun c => by rwa [lift_snd_assoc, Category.id_comp])
          hT₀ hT' hT'').comp_left
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T))
    simp only [O, F, Category.assoc, lift_snd_assoc, Category.id_comp,
      lift_whiskerLeft_assoc] at k ⊢
    exact k
  have hF : IsEquivalence F := ⟨inferInstance, inferInstance, O, h₁.symm.trans h₂, h₁⟩
  refine (IsEquivalence.comp eT hF).of_areNaturallyEquivalent ?_
  have h := hT'.symm.comp_right ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1))
  simpa only [F, Category.assoc, Category.id_comp] using h

end FieldTheoryResults.SurfaceTFT
