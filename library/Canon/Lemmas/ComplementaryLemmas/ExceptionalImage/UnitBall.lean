import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleDetection
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.CompactPieces
import Canon.Lemmas.FurtherNotions.VanishingExt.KernelDuality

/-!
# The exceptional inverse image along a projection, over the unit ball

Let `f : E × Y ⟶ Y` be the projection from the product with a Euclidean space of dimension `n`. Over
the open unit ball of `E` the exceptional inverse image along `f` is the inverse image shifted by
`n`.

## Main results

* `ComplementaryLemmas.nonempty_restrict_ball_iso`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open DerivedCategory MicrolocalSheaf.Transform FurtherNotions.VanishingExt

noncomputable section

namespace ComplementaryLemmas

section Universal

variable {P D P' D' : Type*} [Category* P] [Category* D] [Category* P'] [Category* D']
  {C : P ⥤ P} (u : 𝟭 P ⟶ C) {ι : P ⥤ D} {L : D ⥤ D'} {G : D' ⥤ D} (adj : L ⊣ G) {Q : P ⥤ P'}
  {ι' : P' ⥤ D'} [ι'.Full] [ι'.Faithful] (e : C ⋙ ι ⋙ L ≅ C ⋙ Q ⋙ ι') {S : P' ⥤ P}
  (adj' : C ⋙ Q ⊣ S)

include e adj adj' in
/-- Let two functors with right adjoints `G` and `S` agree on the objects with `K = C K`. Then
morphisms from such objects to `S N` and to `G N` correspond by a morphism from `S N` to `G N`. -/
theorem exists_bijective_comp (N : P') : ∃ τ : ι.obj (S.obj N) ⟶ G.obj (ι'.obj N),
    ∀ K, IsIso (u.app K) → Function.Bijective fun g : K ⟶ S.obj N ↦ ι.map g ≫ τ := by
  refine ⟨ι.map (u.app (S.obj N)) ≫ adj.homEquiv _ _
    (e.hom.app (S.obj N) ≫ ι'.map (adj'.counit.app N)), fun K hK ↦ ?_⟩
  let b : (K ⟶ S.obj N) ≃ (ι.obj K ⟶ G.obj (ι'.obj N)) :=
    (adj'.homEquiv K N).symm.trans <| (Functor.FullyFaithful.ofFullyFaithful ι').homEquiv.trans <|
      ((e.app K).homFromEquiv.symm.trans (adj.homEquiv _ _)).trans
        (ι.mapIso (asIso (u.app K))).homFromEquiv.symm
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp b.bijective
  change ι.map (u.app K) ≫ adj.homEquiv _ _
    (e.hom.app K ≫ ι'.map ((adj'.homEquiv K N).symm g)) = _
  have h₁ := e.hom.naturality g
  have h₂ := u.naturality g
  dsimp only [Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc,
    ← adj.homEquiv_naturality_left (ι.map (C.map g)), reassoc_of% h₁, adj'.homEquiv_counit,
    Functor.map_comp]
  rfl

end Universal

section Detection

variable {R : Type u} [Ring R] {V X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Let `j` be an open embedding with image in `S`. A morphism, into which the morphisms from
objects with stalks in `S` lift uniquely, is invertible on the subspace. -/
theorem isIso_restrict_of_bijective {j : V ⟶ X} (hj : IsOpenEmbedding j) {S : Set X}
    (hS : Set.range j ⊆ S) {M : DPlus R X} {N : DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (τ : Plus.ι.obj M ⟶ N) (h : ∀ K : DPlus R X, HasStalksInPlus S K →
      Function.Bijective fun g : K ⟶ M ↦ Plus.ι.map g ≫ τ) :
    IsIso ((pullback (ModuleCat.{u} R) j).mapDerivedCategory.map τ) := by
  refine isIso_of_bijective_single _ fun F n ↦ ?_
  let adj := (extendByZeroAdjunction (R := R) hj).mapDerived
  let K₀ : DPlus R V := (Plus.singleFunctor (V.Sheaf (ModuleCat.{u} R)) n).obj F
  let K : DPlus R X := (extendByZero hj).mapDerivedPlus.obj K₀
  have hK : HasStalksInPlus S K := fun x hx ↦ isZero_mapDerived_obj (moduleStalk R x)
    (fun G ↦ isZero_extendByZero_stalk hj (fun h ↦ hx (hS h)) G) K₀.obj
  let b := (adj.homEquiv (Plus.ι.obj K₀) (Plus.ι.obj M)).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful Plus.ι).homEquiv (X := K) (Y := M)).symm
  have hb := (adj.homEquiv (Plus.ι.obj K₀) N).bijective.comp ((h K hK).comp b.bijective)
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp hb
  have e : Plus.ι.map (b g) = (adj.homEquiv _ _).symm g :=
    (Functor.FullyFaithful.ofFullyFaithful Plus.ι).map_preimage _
  exact (congrArg (fun x ↦ adj.homEquiv (Plus.ι.obj K₀) N (x ≫ τ)) e).trans
    ((adj.homEquiv_naturality_right _ _).trans
      (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply g)))

end Detection

section Ball

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {E : Type u} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : TopCat.{u}} [T2Space Y]

/-- The exceptional inverse image along the projection from the product with a vector space of
dimension `n` is, over the open unit ball, the inverse image shifted by `n`. -/
theorem nonempty_restrict_ball_iso (a : ExceptionalInverseImage R (fibreProj E Y)) (N : DPlus R Y)
    {V : TopCat.{u}} {j : V ⟶ base E Y} (hj : IsOpenEmbedding j) (h : ∀ v, ‖(j v).1‖ < 1) :
    Nonempty ((pullback (ModuleCat.{u} R) j).mapDerivedCategory.obj
        (a.functor.obj (Plus.ι.obj N)) ≅
      Plus.ι.obj (((inverseImagePlus R (j ≫ fibreProj E Y)).obj N)⟦(Module.finrank ℝ E : ℤ)⟧)) := by
  obtain ⟨adj⟩ := nonempty_ballAdjunction R E Y
  let C := (closedRegion (0 : C(Y × E × E, ℝ))).preimage (fibreMap E (fibreZero E Y)).hom.continuous
  let U := (Opens.map (displacementDiagonal E Y)).obj (openRegion (0 : C(Y × E × E, ℝ)))
  have hU : ∀ v, j v ∈ U := fun v ↦ by
    change ‖(j v).1‖ ^ 2 < 1 + 0
    nlinarith [norm_nonneg (j v).1, h v]
  have hC : Set.range j ⊆ C := by
    rintro _ ⟨v, rfl⟩
    change ‖(j v).1‖ ^ 2 ≤ 1 + 0
    nlinarith [norm_nonneg (j v).1, h v]
  have hc : ∀ K : Set Y, IsCompact K → IsCompact ((closedIncl C ≫ fibreProj E Y) ⁻¹' K) := by
    intro K hK
    have e : (closedIncl C ≫ fibreProj E Y) ⁻¹' K =
        closedIncl C ⁻¹' (Metric.closedBall (0 : E) 1 ×ˢ K) := by
      refine Set.ext fun z ↦ ⟨fun hz ↦ ⟨mem_closedBall_zero_iff.2 ?_, hz⟩, fun hz ↦ hz.2⟩
      have hz₁ : ‖z.1.1‖ ^ 2 ≤ 1 + 0 := z.2
      change ‖z.1.1‖ ≤ 1
      nlinarith [norm_nonneg z.1.1]
    rw [e]
    exact (isClosedEmbedding_closedIncl C).isCompact_preimage ((isCompact_closedBall _ _).prod hK)
  obtain ⟨τ, hτ⟩ := exists_bijective_comp (cutClosedPlusMap R C) a.adj (cutLowerShriekIso a C hc)
    adj N
  have := isIso_restrict_of_bijective hj hC τ fun K hK ↦ hτ K (isIso_cutClosedPlusMap C hK)
  let M : DPlus R (base E Y) :=
    ((inverseImagePlus R (fibreProj E Y)).obj N)⟦(Module.finrank ℝ E : ℤ)⟧
  have : IsIso ((inverseImagePlus R j).map ((cutOpenPlusMap R U).app M)) :=
    (isIso_iff_stalkPlus _).2 fun v ↦
      (NatIso.isIso_map_iff (inverseImageStalkPlusIso j v) _).2
        (isIso_stalk_cutOpenPlusMap U (hU v) M)
  let e : (inverseImagePlus R j).obj ((cutOpenPlus R U).obj M) ≅
      ((inverseImagePlus R (j ≫ fibreProj E Y)).obj N)⟦(Module.finrank ℝ E : ℤ)⟧ :=
    asIso ((inverseImagePlus R j).map ((cutOpenPlusMap R U).app M)) ≪≫
      ((inverseImagePlus R j).commShiftIso _).app _ ≪≫
      (shiftFunctor _ _).mapIso ((inverseImagePlusCompIso j (fibreProj E Y)).app N)
  exact ⟨(asIso ((pullback (ModuleCat.{u} R) j).mapDerivedCategory.map τ)).symm ≪≫
    Plus.ι.mapIso e⟩

end Ball

end ComplementaryLemmas
