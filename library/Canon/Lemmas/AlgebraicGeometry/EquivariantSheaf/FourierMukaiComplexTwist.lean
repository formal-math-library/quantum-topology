/-
Transforms on complexes commute with twists.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiComplex
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural

/-!
# Transforms on complexes commute with twists

Each step of the transform of a kernel on complexes commutes with the twist `{m}`, and induces the
corresponding isomorphism of the derived step.  So the transform on complexes commutes with the
twist, and this isomorphism induces `fourierMukaiObjectTwistIso`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.fourierMukaiComplexTwistIso`
* `CategoryTheory.Functor.pullPushFactors_comp_commFactors`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace CategoryTheory.Functor

variable {W W' U U' : Type*} [Category* W] [Category* W'] [Category* U] [Category* U']
  {G : W ⥤ U} {G' : W' ⥤ U'} {LW : W ⥤ W'} {LU : U ⥤ U'} {T : W ⥤ W} {T' : W' ⥤ W'}
  {V : U ⥤ U} {V' : U' ⥤ U'}

/-- If a comparison respects endofunctors and so does the next functor, the composite does. -/
theorem map_comp_commFactors (σW : LW ⋙ T' ≅ T ⋙ LW) (σU : LU ⋙ V' ≅ V ⋙ LU)
    (ψ : LW ⋙ G' ≅ G ⋙ LU) (d : T ⋙ G ⟶ G ⋙ V) (d' : T' ⋙ G' ⟶ G' ⋙ V') {x z' : W'} {z : W}
    (u : x ⟶ T'.obj z') (φ : z' ⟶ LW.obj z) (v : x ⟶ LW.obj (T.obj z))
    (h : u ≫ T'.map φ ≫ σW.hom.app z = v)
    (hd : G'.map (σW.inv.app z) ≫ d'.app (LW.obj z) ≫ V'.map (ψ.hom.app z) ≫
        σU.hom.app (G.obj z) = ψ.hom.app (T.obj z) ≫ LU.map (d.app z)) :
    G'.map u ≫ d'.app z' ≫ V'.map (G'.map φ ≫ ψ.hom.app z) ≫ σU.hom.app (G.obj z) =
      G'.map v ≫ ψ.hom.app (T.obj z) ≫ LU.map (d.app z) := by
  have hn := d'.naturality φ
  simp only [Functor.comp_map] at hn
  rw [← h, ← hd]
  dsimp
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn]
  rw [← G'.map_comp_assoc (σW.hom.app z), Iso.hom_inv_id_app, G'.map_id, Category.id_comp]

/-- A comparison of bifunctors carries a change of the second variable, then a morphism that
respects endofunctors, to their composite. -/
theorem map_app_comp_factors₂ {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* D] [Category* D'] {Q₁ : A ⥤ A'} {Q₂ : B ⥤ B'} {Q₃ : D ⥤ D'}
    {E : A ⥤ B ⥤ D} {E' : A' ⥤ B' ⥤ D'}
    (ε : (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj E' ≅ E ⋙ (whiskeringRight _ _ _).obj Q₃)
    {U : D ⥤ D} {U' : D' ⥤ D'} (σU : Q₃ ⋙ U' ≅ U ⋙ Q₃)
    {a k : A} {s : A'} (σ : s ≅ Q₁.obj a) {b b₀ l : B} {y : B'} (z' : Q₂.obj b₀ ⟶ y)
    (τ : y ⟶ Q₂.obj b) (z : b₀ ⟶ b) (hz : z' ≫ τ = Q₂.map z)
    (e : (E.obj a).obj b ⟶ U.obj ((E.obj k).obj l)) :
    (E'.map σ.inv).app (Q₂.obj b₀) ≫ ((E'.obj s).map z' ≫ (E'.map σ.hom).app y ≫
        (E'.obj (Q₁.obj a)).map τ ≫ (ε.hom.app a).app b ≫ Q₃.map e ≫
          σU.inv.app ((E.obj k).obj l) ≫ U'.map ((ε.inv.app k).app l)) ≫
        U'.map ((ε.hom.app k).app l) ≫ σU.hom.app ((E.obj k).obj l) =
      (ε.hom.app a).app b₀ ≫ Q₃.map ((E.obj a).map z ≫ e) := by
  have hn := (ε.hom.app a).naturality z
  dsimp at hn ⊢
  simp only [Category.assoc, Functor.map_comp]
  rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← E'.map_comp, σ.inv_hom_id,
    E'.map_id, NatTrans.id_app, Category.id_comp, ← Functor.map_comp_assoc, hz, reassoc_of% hn]
  simp [← Functor.map_comp_assoc, ← NatTrans.comp_app]

/-- An endofunctor that passes through a bifunctor and through a functor after it passes through
their composite. -/
def whiskeringRightCommIso {A B D D₂ : Type*} [Category* A] [Category* B] [Category* D]
    [Category* D₂] {S : A ⥤ A} {E : A ⥤ B ⥤ D} {U : D ⥤ D} {Δ : D ⥤ D₂} {U₂ : D₂ ⥤ D₂}
    (e : S ⋙ E ≅ E ⋙ (whiskeringRight _ _ _).obj U) (d : U ⋙ Δ ≅ Δ ⋙ U₂) :
    S ⋙ E ⋙ (whiskeringRight _ _ _).obj Δ ≅
      (E ⋙ (whiskeringRight _ _ _).obj Δ) ⋙ (whiskeringRight _ _ _).obj U₂ :=
  isoWhiskerRight e ((whiskeringRight _ _ _).obj Δ) ≪≫
    isoWhiskerLeft E ((whiskeringRight _ _ _).mapIso d)

section Transform

variable {A A' W W' V V' Y Y' C C' : Type*} [Category* A] [Category* A'] [Category* W]
  [Category* W'] [Category* V] [Category* V'] [Category* Y] [Category* Y'] [Category* C]
  [Category* C'] {P : A ⥤ W} {P' : A' ⥤ W'} {E : W ⥤ W ⥤ V} {E' : W' ⥤ W' ⥤ V'} {Δ : V ⥤ Y}
  {Δ' : V' ⥤ Y'} {π : Y ⥤ C} {π' : Y' ⥤ C'} {LA : A ⥤ A'} {LW : W ⥤ W'} {LV : V ⥤ V'}
  {LY : Y ⥤ Y'} {LC : C ⥤ C'} {SA : A ⥤ A} {SA' : A' ⥤ A'} {SW : W ⥤ W} {SW' : W' ⥤ W'}
  {SV : V ⥤ V} {SV' : V' ⥤ V'} {SY : Y ⥤ Y} {SY' : Y' ⥤ Y'} {SC : C ⥤ C} {SC' : C' ⥤ C'}

/-- An endofunctor that passes through every step passes through the composite, naturally in both
variables. -/
def pullPushCommIso (p : SA ⋙ P ≅ P ⋙ SW) (e : SW ⋙ E ≅ E ⋙ (whiskeringRight _ _ _).obj SV)
    (d : SV ⋙ Δ ≅ Δ ⋙ SY) (q : SY ⋙ π ≅ π ⋙ SC) :
    pullPush (𝟭 W) P E Δ π ⋙ (whiskeringLeft _ _ _).obj SA ≅
      pullPush (𝟭 W) P E Δ π ⋙ (whiskeringRight _ _ _).obj SC :=
  associator _ _ _ ≪≫
    isoWhiskerLeft (𝟭 _) (transformCommIso (E ⋙ (whiskeringRight _ _ _).obj Δ) p
      (whiskeringRightCommIso e d) q) ≪≫
    (associator _ _ _).symm

/-- **If each step respects endofunctors compatibly with the comparisons, so does the whole.** -/
theorem pullPushFactors_comp_commFactors
    (σA : LA ⋙ SA' ≅ SA ⋙ LA) (σW : LW ⋙ SW' ≅ SW ⋙ LW) (σV : LV ⋙ SV' ≅ SV ⋙ LV)
    (σY : LY ⋙ SY' ≅ SY ⋙ LY) (σC : LC ⋙ SC' ≅ SC ⋙ LC)
    (εP : LA ⋙ P' ≅ P ⋙ LW)
    (εE : (((whiskeringLeft₂ V').obj LW).obj LW).obj E' ≅ E ⋙ (whiskeringRight _ _ _).obj LV)
    (εΔ : LV ⋙ Δ' ≅ Δ ⋙ LY) (επ : LY ⋙ π' ≅ π ⋙ LC)
    (p : SA ⋙ P ≅ P ⋙ SW) (p' : SA' ⋙ P' ≅ P' ⋙ SW')
    (e : SW ⋙ E ≅ E ⋙ (whiskeringRight _ _ _).obj SV)
    (e' : SW' ⋙ E' ≅ E' ⋙ (whiskeringRight _ _ _).obj SV')
    (d : SV ⋙ Δ ≅ Δ ⋙ SY) (d' : SV' ⋙ Δ' ≅ Δ' ⋙ SY')
    (t' : SW' ⋙ E' ⋙ (whiskeringRight _ _ _).obj Δ' ≅
      (E' ⋙ (whiskeringRight _ _ _).obj Δ') ⋙ (whiskeringRight _ _ _).obj SY')
    (q : SY ⋙ π ≅ π ⋙ SC) (q' : SY' ⋙ π' ≅ π' ⋙ SC')
    (hp : ∀ n, P'.map (σA.inv.app n) ≫ p'.hom.app (LA.obj n) ≫ SW'.map (εP.hom.app n) ≫
      σW.hom.app (P.obj n) = εP.hom.app (SA.obj n) ≫ LW.map (p.hom.app n))
    (he : ∀ w k, (E'.map (σW.inv.app w)).app (LW.obj k) ≫
      (e'.hom.app (LW.obj w)).app (LW.obj k) ≫ SV'.map ((εE.hom.app w).app k) ≫
      σV.hom.app ((E.obj w).obj k) =
        (εE.hom.app (SW.obj w)).app k ≫ LV.map ((e.hom.app w).app k))
    (hd : ∀ v, Δ'.map (σV.inv.app v) ≫ d'.hom.app (LV.obj v) ≫ SY'.map (εΔ.hom.app v) ≫
      σY.hom.app (Δ.obj v) = εΔ.hom.app (SV.obj v) ≫ LY.map (d.hom.app v))
    (ht : ∀ w k, (t'.hom.app w).app k =
      Δ'.map ((e'.hom.app w).app k) ≫ d'.hom.app ((E'.obj w).obj k))
    (hq : ∀ y, π'.map (σY.inv.app y) ≫ q'.hom.app (LY.obj y) ≫ SC'.map (επ.hom.app y) ≫
      σC.hom.app (π.obj y) = επ.hom.app (SY.obj y) ≫ LC.map (q.hom.app y))
    (K : W) (n : A) :
    (((E' ⋙ (whiskeringRight _ _ _).obj Δ').flip ⋙ (whiskeringLeft _ _ _).obj P' ⋙
        (whiskeringRight _ _ _).obj π').obj (LW.obj K)).map (σA.inv.app n) ≫
      ((transformCommIso (E' ⋙ (whiskeringRight _ _ _).obj Δ') p' t' q').hom.app
        (LW.obj K)).app (LA.obj n) ≫
      SC'.map (pullPushFactors (p' := 𝟭 _) (p := 𝟭 _)
        (rightUnitor _ ≪≫ (leftUnitor _).symm) εP εE εΔ επ K n).hom ≫
        σC.hom.app (π.obj (Δ.obj ((E.obj (P.obj n)).obj K))) =
      (pullPushFactors (p' := 𝟭 _) (p := 𝟭 _)
        (rightUnitor _ ≪≫ (leftUnitor _).symm) εP εE εΔ επ K (SA.obj n)).hom ≫
        LC.map (((pullPushCommIso p e d q).hom.app K).app n) := by
  let ψ : LW ⋙ E'.flip.obj (LW.obj K) ≅ E.flip.obj K ⋙ LV :=
    ((flipFunctor _ _ _).mapIso εE).app K
  have h₁ := map_comp_commFactors σW σV ψ (((flipFunctor _ _ _).map e.hom).app K)
    (((flipFunctor _ _ _).map e'.hom).app (LW.obj K))
    (P'.map (σA.inv.app n) ≫ p'.hom.app (LA.obj n)) (εP.hom.app n)
    (εP.hom.app (SA.obj n) ≫ LW.map (p.hom.app n)) (by simpa using hp n)
    (he (P.obj n) K)
  have n₁ := congr_app (εE.hom.naturality (p.hom.app n)) K
  dsimp [ψ] at h₁ n₁
  let u := (E'.map (P'.map (σA.inv.app n) ≫ p'.hom.app (LA.obj n))).app (LW.obj K) ≫
    (e'.hom.app (P'.obj (LA.obj n))).app (LW.obj K)
  let φ := (E'.map (εP.hom.app n)).app (LW.obj K) ≫ (εE.hom.app (P.obj n)).app K
  let v := ((E'.map (εP.hom.app (SA.obj n))).app (LW.obj K) ≫
    (εE.hom.app (P.obj (SA.obj n))).app K) ≫
      LV.map ((E.map (p.hom.app n)).app K ≫ (e.hom.app (P.obj n)).app K)
  have h₂ := map_comp_commFactors σV σY εΔ d.hom d'.hom u φ v
    (by dsimp [u, φ, v]
        simp only [Category.assoc] at h₁ ⊢
        rw [h₁]
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [reassoc_of% n₁])
    (hd ((E.obj (P.obj n)).obj K))
  have n₂ := εΔ.hom.naturality ((E.map (p.hom.app n)).app K ≫ (e.hom.app (P.obj n)).app K)
  have h₃ := map_comp_commFactors σY σC επ q.hom q'.hom
    (Δ'.map u ≫ d'.hom.app ((E'.obj (P'.obj (LA.obj n))).obj (LW.obj K)))
    (Δ'.map φ ≫ εΔ.hom.app ((E.obj (P.obj n)).obj K))
    (Δ'.map v ≫ εΔ.hom.app (SV.obj ((E.obj (P.obj n)).obj K)) ≫
      LY.map (d.hom.app ((E.obj (P.obj n)).obj K)))
    ((Category.assoc _ _ _).trans h₂) (hq (Δ.obj ((E.obj (P.obj n)).obj K)))
  have n₃ := επ.hom.naturality (Δ.map ((E.map (p.hom.app n)).app K ≫
    (e.hom.app (P.obj n)).app K) ≫ d.hom.app ((E.obj (P.obj n)).obj K))
  dsimp [pullPushFactors, pullPushCommIso, transformCommIso, whiskeringRightCommIso, u, φ, v]
    at h₃ n₂ n₃ ⊢
  simp only [ht, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Functor.map_comp, NatTrans.comp_app, Category.assoc] at h₃ n₂ n₃ ⊢
  rw [h₃]
  have n₄ := congrArg π'.map n₂
  simp only [Functor.map_comp] at n₄
  rw [reassoc_of% n₄, reassoc_of% n₃]
  simp

end Transform

end CategoryTheory.Functor

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (T : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [MapsQuasiIsos T]
  (H : C ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (H' : D ⥤ D) [H'.Additive] [PreservesFiniteLimits H'] [PreservesFiniteColimits H']

/-- A termwise exact functor descends to its derived functor, on complexes. -/
theorem descendMapIso_hom_app_Q (K : CochainComplex C ℤ) :
    (descendMapIso H).hom.app (DerivedCategory.Q.obj K) =
      (descendFactors (H.mapHomologicalComplex (up ℤ))).hom.app K ≫
        H.mapDerivedCategoryFactors.inv.app K := by
  simp [descendMapIso, Localization.Lifting.iso]

/-- **An isomorphism commuting a functor of complexes with exact functors induces one of the
derived functors**, compatibly with the factorisations. -/
theorem map_descendCommIso_hom_app_Q
    (e : H.mapHomologicalComplex (up ℤ) ⋙ T ≅ T ⋙ H'.mapHomologicalComplex (up ℤ))
    (K : CochainComplex C ℤ) :
    (descend T).map (H.mapDerivedCategoryFactors.inv.app K) ≫
      (Functor.isoWhiskerRight (descendMapIso H).symm _ ≪≫ (descendComp _ T).symm ≪≫
        descendNatIso e ≪≫ descendComp T _ ≪≫
          Functor.isoWhiskerLeft _ (descendMapIso H')).hom.app (DerivedCategory.Q.obj K) ≫
      H'.mapDerivedCategory.map ((descendFactors T).hom.app K) ≫
        H'.mapDerivedCategoryFactors.hom.app (T.obj K) =
      (descendFactors T).hom.app ((H.mapHomologicalComplex (up ℤ)).obj K) ≫
        DerivedCategory.Q.map (e.hom.app K) := by
  have hi : (descendMapIso H).inv.app (DerivedCategory.Q.obj K) =
      H.mapDerivedCategoryFactors.hom.app K ≫
        (descendFactors (H.mapHomologicalComplex (up ℤ))).inv.app K := by
    rw [← cancel_epi ((descendMapIso H).hom.app (DerivedCategory.Q.obj K)), Iso.hom_inv_id_app,
      descendMapIso_hom_app_Q]
    simp
  have hc : (descendComp (H.mapHomologicalComplex (up ℤ)) T).inv.app (DerivedCategory.Q.obj K) =
      (descend T).map ((descendFactors (H.mapHomologicalComplex (up ℤ))).hom.app K) ≫
        (descendFactors T).hom.app ((H.mapHomologicalComplex (up ℤ)).obj K) ≫
        (descendFactors (H.mapHomologicalComplex (up ℤ) ⋙ T)).inv.app K := by
    rw [← cancel_epi ((descendComp (H.mapHomologicalComplex (up ℤ)) T).hom.app
      (DerivedCategory.Q.obj K)), Iso.hom_inv_id_app, descendComp_hom_app]
    simp [← Functor.map_comp_assoc]
  have hn := (descendMapIso H').hom.naturality ((descendFactors T).hom.app K)
  simp only [Functor.comp_obj] at hn
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, hi, hc, Category.assoc]
  rw [descendComp_hom_app, show (descendNatIso e).hom.app (DerivedCategory.Q.obj K) =
    (descendFactors _).hom.app K ≫ DerivedCategory.Q.map (e.hom.app K) ≫
      (descendFactors _).inv.app K from descendNatTrans_app e.hom K]
  dsimp
  simp only [assoc, Functor.map_comp]
  rw [← reassoc_of% hn, descendMapIso_hom_app_Q]
  simp [← Functor.map_comp_assoc]

/-- If an exact functor is the identity on complexes, its derived functor is, compatibly. -/
theorem descendIdIso_inv_app_Q_comp (e : H.mapHomologicalComplex (up ℤ) ≅ 𝟭 (CochainComplex C ℤ))
    (K : CochainComplex C ℤ) :
    ((descendMapIso H).symm ≪≫ descendNatIso e ≪≫ descendId).inv.app (DerivedCategory.Q.obj K) ≫
        H.mapDerivedCategoryFactors.hom.app K =
      DerivedCategory.Q.map (e.inv.app K) := by
  have hi : (descendId (C := C)).inv.app (DerivedCategory.Q.obj K) =
      (descendFactors (𝟭 (CochainComplex C ℤ))).inv.app K := by
    rw [← cancel_epi ((descendId (C := C)).hom.app (DerivedCategory.Q.obj K)),
      Iso.hom_inv_id_app, descendId_hom_app]
    simp
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, hi, descendMapIso_hom_app_Q,
    show (descendNatIso e).inv.app (DerivedCategory.Q.obj K) =
      (descendFactors _).hom.app K ≫ DerivedCategory.Q.map (e.inv.app K) ≫
        (descendFactors _).inv.app K from descendNatTrans_app e.inv K]
  simp

end CochainComplex

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q]

section Steps

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} (φ : Map X Y) (m : ℤ)

/-- The twist of the derived pullback is induced by that of the totalised bar complex. -/
theorem derivedTwistPullbackIso_hom_app_Q (K : CochainComplex Y.Modules ℤ) :
    (derivedPullback φ).map ((Y.twist m).mapDerivedCategoryFactors.inv.app K) ≫
      (derivedTwistPullbackIso φ m).hom.app (DerivedCategory.Q.obj K) ≫
      (X.derivedTwist m).map ((pullbackFactors φ).hom.app K) ≫
        (X.twist m).mapDerivedCategoryFactors.hom.app ((pullbackComplex φ).obj K) =
      (pullbackFactors φ).hom.app (((Y.twist m).mapHomologicalComplex (up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((twistTotalisationBarIso φ m).hom.app K) :=
  CochainComplex.map_descendCommIso_hom_app_Q _ (Y.twist m) (X.twist m)
    (twistTotalisationBarIso φ m) K

end Steps

section Zero

variable (X : GradedRingDiagram P)

/-- The twist by zero of complexes is the identity. -/
def twistZeroComplexIso :
    (X.twist 0).mapHomologicalComplex (up ℤ) ≅ 𝟭 (CochainComplex X.Modules ℤ) :=
  NatIso.mapHomologicalComplex twistZeroFunctorIso (up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _

theorem derivedTwistZeroIso_inv_app_Q_comp (K : CochainComplex X.Modules ℤ) :
    (derivedTwistZeroIso X).inv.app (DerivedCategory.Q.obj K) ≫
        (X.twist 0).mapDerivedCategoryFactors.hom.app K =
      DerivedCategory.Q.map ((twistZeroComplexIso X).inv.app K) :=
  CochainComplex.descendIdIso_inv_app_Q_comp (X.twist 0) (twistZeroComplexIso X) K

end Zero

section External

variable (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) (m : ℤ)

/-- The total external product of a complex twisted by `m` is twisted by `m`. -/
def externalTotalTwistLeftIso :
    (X.twist m).mapHomologicalComplex (up ℤ) ⋙ externalTotal X Y ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj
        (((X.prod Y).twist m).mapHomologicalComplex (up ℤ)) :=
  (Functor.isoWhiskerLeft ((X.twist m).mapHomologicalComplex (up ℤ) ⋙ externalTotal X Y)
    ((Functor.whiskeringLeft _ _ _).mapIso (twistZeroComplexIso Y))).symm ≪≫
    externalTotalTwistIso X Y (add_zero m)

/-- The derived external product of an object twisted by `m` is twisted by `m`. -/
def derivedExternalProductTwistLeftIso :
    X.derivedTwist m ⋙ derivedExternalProduct X Y ≅
      derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist m) :=
  (Functor.isoWhiskerLeft (X.derivedTwist m ⋙ derivedExternalProduct X Y)
    ((Functor.whiskeringLeft _ _ _).mapIso (derivedTwistZeroIso Y))).symm ≪≫
    derivedExternalProductTwistIso X Y (add_zero m)

/-- The twist of the derived external product is induced by that of the total one. -/
theorem derivedExternalProductTwistLeftIso_hom_app_app_Q (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    ((derivedExternalProduct X Y).map ((X.twist m).mapDerivedCategoryFactors.inv.app K)).app
        (DerivedCategory.Q.obj L) ≫
      ((derivedExternalProductTwistLeftIso X Y m).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) ≫
      ((X.prod Y).derivedTwist m).map (((externalFactors X Y).hom.app K).app L) ≫
        ((X.prod Y).twist m).mapDerivedCategoryFactors.hom.app
          (((externalTotal X Y).obj K).obj L) =
      ((externalFactors X Y).hom.app (((X.twist m).mapHomologicalComplex (up ℤ)).obj K)).app L ≫
        DerivedCategory.Q.map (((externalTotalTwistLeftIso X Y m).hom.app K).app L) := by
  let F := (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (derivedExternalProduct X Y ⋙
      (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist m))
  let : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (X.derivedTwist m ⋙ derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (Y.derivedTwist 0)) :=
    ⟨derivedExternalProductTwistLiftIso X Y (add_zero m)⟩
  let : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist m)) :=
    ⟨Iso.refl _⟩
  have hd : ((derivedExternalProductTwistIso X Y (add_zero m)).hom.app
      (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      ((derivedExternalProductTwistLiftIso X Y (add_zero m)).hom.app K).app L := by
    refine (Localization.lift₂NatTrans_app_app DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F F _ _ (𝟙 F) K L).trans ?_
    show _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
  let Kt := ((X.twist m).mapHomologicalComplex (up ℤ)).obj K
  let Lt := ((Y.twist 0).mapHomologicalComplex (up ℤ)).obj L
  have hs : ((derivedExternalProductTwistLiftIso X Y (add_zero m)).hom.app K).app L =
      ((derivedExternalProduct X Y).map ((X.twist m).mapDerivedCategoryFactors.hom.app K)).app
        ((Y.derivedTwist 0).obj (DerivedCategory.Q.obj L)) ≫
      ((derivedExternalProduct X Y).obj (DerivedCategory.Q.obj Kt)).map
        ((Y.twist 0).mapDerivedCategoryFactors.hom.app L) ≫
      ((externalFactors X Y).hom.app Kt).app Lt ≫
      DerivedCategory.Q.map (((externalTotalTwistIso X Y (add_zero m)).hom.app K).app L) ≫
      ((X.prod Y).twist m).mapDerivedCategoryFactors.inv.app _ ≫
      ((X.prod Y).derivedTwist m).map (((externalFactors X Y).inv.app K).app L) := rfl
  refine Eq.trans ?_ (Functor.map_app_comp_factors₂ (externalFactors X Y)
    ((X.prod Y).twist m).mapDerivedCategoryFactors ((X.twist m).mapDerivedCategoryFactors.app K)
    _ _ _ (derivedTwistZeroIso_inv_app_Q_comp Y L)
    (((externalTotalTwistIso X Y (add_zero m)).hom.app K).app L))
  exact congrArg (fun t => _ ≫ (_ ≫ t) ≫ _ ≫ _) (hd.trans hs)

end External

section Tensor

variable (X : GradedRingDiagram P) (m : ℤ)

/-- The twist of the derived tensor product is that of the external product, then of the pullback
along the diagonal. -/
theorem derivedTensorTwistLeftIso_hom_app_app (A B : DerivedCategory X.Modules) :
    ((derivedTensorTwistLeftIso X m).hom.app A).app B =
      (derivedPullback (Map.diagonal X)).map
          (((derivedExternalProductTwistLeftIso X X m).hom.app A).app B) ≫
        (derivedTwistPullbackIso (Map.diagonal X) m).hom.app
          (((derivedExternalProduct X X).obj A).obj B) := by
  simp [derivedTensorTwistLeftIso, derivedTensorTwistIso, derivedExternalProductTwistLeftIso,
    derivedTensor]

end Tensor

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  (m : ℤ) (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- **The transform on complexes commutes with twists**, naturally in the kernel and the object. -/
def fourierMukaiComplexTwistIso :
    fourierMukaiComplex X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj ((X.twist m).mapHomologicalComplex (up ℤ)) ≅
      fourierMukaiComplex X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((Y.twist m).mapHomologicalComplex (up ℤ)) :=
  Functor.pullPushCommIso (twistTotalisationBarIso (Map.fst X Y) m)
    (externalTotalTwistLeftIso (X.prod Y) (X.prod Y) m)
    (twistTotalisationBarIso (Map.diagonal (X.prod Y)) m) (twistPushforwardComplexIso m X Y)

/-- The twist of the derived pushforward is induced by that of the Čech complexes. -/
theorem derivedTwistPushforwardSndIso_hom_app_Q (K : CochainComplex (X.prod Y).Modules ℤ) :
    (derivedPushforwardSnd X Y).map (((X.prod Y).twist m).mapDerivedCategoryFactors.inv.app K) ≫
      (derivedTwistPushforwardSndIso m X Y).hom.app (DerivedCategory.Q.obj K) ≫
      (Y.derivedTwist m).map ((CochainComplex.descendFactors (pushforwardComplex X Y)).hom.app K) ≫
        (Y.twist m).mapDerivedCategoryFactors.hom.app ((pushforwardComplex X Y).obj K) =
      (CochainComplex.descendFactors (pushforwardComplex X Y)).hom.app
          ((((X.prod Y).twist m).mapHomologicalComplex (up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((twistPushforwardComplexIso m X Y).hom.app K) :=
  CochainComplex.map_descendCommIso_hom_app_Q (pushforwardComplex X Y) ((X.prod Y).twist m)
    (Y.twist m) (twistPushforwardComplexIso m X Y) K

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
