import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitHomology
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The counit on homology at points, for a composite

For maps `a : U ⟶ W` and `b : W ⟶ Z` whose pushforwards are right adjoints of pullbacks, the
comparison of homology of a pushforward along `a ≫ b` is, up to the uniqueness of adjoints, that
along `b` followed by that along `a`.  So where the counit of `a` is invertible, the comparisons
along `b` and along the composite are bijective together.

## Main results

* `DerivedGeometry.Prestack.bijective_counitHomologyIn_comp_iff`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A'] {B : Type u₃}
  [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] {D : Type u₅} [Category.{v₅} D]
  {A'' : Type u₆} [Category.{v₆} A''] {B'' : Type u₇} [Category.{v₇} B'']
  {S : A × B ⥤ D} {S' : A' × B' ⥤ D} {S'' : A'' × B'' ⥤ D}

/-- A transfer along an invertible arrow with an invertible transformation is invertible. -/
theorem isIso_pairTransfer_app {f : A' ⥤ A} {P : B ⥤ B'}
    (h : f.prod (𝟭 B) ⋙ S = (𝟭 A').prod P ⋙ S') {G : B' ⥤ B} (ε : G ⋙ P ⟶ 𝟭 B') {z : A}
    {x : A'} (c : z ⟶ f.obj x) [IsIso c] (M : B') [IsIso (ε.app M)] :
    IsIso ((pairTransfer h ε c).app M) := by
  have hc : IsIso (Prod.mkHom c (𝟙 (G.obj M)) : (z, G.obj M) ⟶ _) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso c), inferInstanceAs (IsIso (𝟙 (G.obj M)))⟩
  have he : IsIso (Prod.mkHom (𝟙 x) (ε.app M) : (x, P.obj (G.obj M)) ⟶ (x, M)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 x)), inferInstanceAs (IsIso (ε.app M))⟩
  dsimp only [pairTransfer]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ S _ hc)
    (IsIso.comp_isIso' inferInstance (@Functor.map_isIso _ _ _ _ _ _ S' _ he))

/-- The transfer of a composite of adjunctions is the transfer of the one followed by that of the
other. -/
theorem pairTransfer_comp {fa : A'' ⥤ A'} {fb : A' ⥤ A} {Pa : B' ⥤ B''} {Pb : B ⥤ B'}
    (ha : fa.prod (𝟭 B') ⋙ S' = (𝟭 A'').prod Pa ⋙ S'')
    (hb : fb.prod (𝟭 B) ⋙ S = (𝟭 A').prod Pb ⋙ S')
    (hab : (fa ⋙ fb).prod (𝟭 B) ⋙ S = (𝟭 A'').prod (Pb ⋙ Pa) ⋙ S'')
    {G : B'' ⥤ B} (adj : Pb ⋙ Pa ⊣ G) {Ga : B'' ⥤ B'} (adja : Pa ⊣ Ga) {Gb : B' ⥤ B}
    (adjb : Pb ⊣ Gb) {z : A} {x : A''} (c : z ⟶ fb.obj (fa.obj x)) (M : B'') :
    (pairTransfer hab adj.counit c).app M =
      S.map (Prod.mkHom (𝟙 z) ((adj.rightAdjointUniq (adjb.comp adja)).hom.app M)) ≫
        (pairTransfer hb adjb.counit c).app (Ga.obj M) ≫
          (pairTransfer ha adja.counit (𝟙 (fa.obj x))).app M := by
  let α := (adj.rightAdjointUniq (adjb.comp adja)).hom.app M
  have hα : Pa.map (Pb.map α) ≫ Pa.map (adjb.counit.app (Ga.obj M)) ≫ adja.counit.app M =
      adj.counit.app M := by
    have h := Adjunction.rightAdjointUniq_hom_app_counit adj (adjb.comp adja) M
    rw [Adjunction.comp_counit_app] at h
    exact h
  simp only [pairTransfer]
  have hPb := Functor.congr_hom hb (Prod.mkHom (𝟙 (fa.obj x)) α)
  have hPab := Functor.congr_hom hab (Prod.mkHom (𝟙 x) α)
  have hPa := Functor.congr_hom ha (Prod.mkHom (𝟙 x) (adjb.counit.app (Ga.obj M)))
  have hPa' := Functor.congr_hom ha (Prod.mkHom (𝟙 x) (Pb.map α))
  simp only [Functor.comp_map, Functor.prod_map, Functor.map_id, Functor.id_map] at hPb hPab hPa hPa'
  have h₁ : (Prod.mkHom (𝟙 z) α : (z, G.obj M) ⟶ _) ≫ Prod.mkHom c (𝟙 _) =
      Prod.mkHom c (𝟙 _) ≫ Prod.mkHom (𝟙 _) α := by
    ext <;> simp
  have h₂ : (Prod.mkHom (𝟙 x) (Pa.map (Pb.map α)) : (x, Pa.obj (Pb.obj (G.obj M))) ⟶ _) ≫
      Prod.mkHom (𝟙 x) (Pa.map (adjb.counit.app (Ga.obj M))) ≫
        Prod.mkHom (𝟙 x) (adja.counit.app M) = Prod.mkHom (𝟙 x) (adj.counit.app M) := by
    ext
    · simp
    · exact hα
  have hid : S'.map (Prod.mkHom (𝟙 (fa.obj x)) (𝟙 (Ga.obj M))) =
      𝟙 (S'.obj (fa.obj x, Ga.obj M)) := S'.map_id _
  erw [hid, Category.id_comp]
  show S.map (Prod.mkHom c (𝟙 (G.obj M)) : (z, G.obj M) ⟶ _) ≫ _ =
    S.map (Prod.mkHom (𝟙 z) α : (z, G.obj M) ⟶ (z, Gb.obj (Ga.obj M))) ≫
      (S.map (Prod.mkHom c (𝟙 (Gb.obj (Ga.obj M))) : (z, Gb.obj (Ga.obj M)) ⟶ _) ≫ _) ≫ _
  refine Eq.symm ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((Functor.map_comp_assoc S _ _ _).symm.trans ((congrArg (fun t => S.map t ≫ _) h₁).trans
      ((Functor.map_comp_assoc S _ _ _).trans ?_))))
  erw [hPab, hPa]
  have key : ∀ {Q₁ Q₂ Q₃ Q₄ Q₆ R₁ R₂ R₃ : D} (e₁ : Q₁ = R₁) (p : R₁ ⟶ R₂) (e₂ : R₂ = Q₂)
      (e₃ : Q₂ = Q₃) (e₄ : Q₃ = R₂) (q : R₂ ⟶ R₃) (e₅ : R₃ = Q₄) (e₆ : Q₄ = R₃) (r : R₃ ⟶ Q₆)
      (e : Q₁ = R₁),
      (eqToHom e₁ ≫ p ≫ eqToHom e₂) ≫ (eqToHom e₃ ≫ eqToHom e₄ ≫ q ≫ eqToHom e₅) ≫
        eqToHom e₆ ≫ r = eqToHom e ≫ p ≫ q ≫ r := by
    intros
    subst_vars
    simp
  refine congrArg (_ ≫ ·) ((key _ _ _ _ _ _ _ _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (congrArg (_ ≫ ·) (Functor.map_comp S'' _ _).symm).trans
    ((Functor.map_comp S'' _ _).symm.trans (congrArg S''.map ?_))
  exact h₂

end CategoryTheory.Functor
namespace DerivedGeometry

/-- An invertible map of modules over algebras is bijective. -/
theorem RingModule.bijective_map_of_isIso {k : Type u} [CommRing k] {P Q : RingModule k}
    (f : P ⟶ Q) [IsIso f] : Function.Bijective f.map :=
  ⟨fun p q h => by
    have := congrArg (inv f).map h
    have hi := fun m => congrArg (fun t => RingModule.Hom.map t m) (IsIso.hom_inv_id f)
    exact (hi p).symm.trans (this.trans (hi q)),
    fun m => ⟨(inv f).map m, congrArg (fun t => RingModule.Hom.map t m) (IsIso.inv_hom_id f)⟩⟩

/-- A composite with invertible outer maps is bijective when the middle one is. -/
theorem RingModule.bijective_map_comp_iff {k : Type u} [CommRing k] {P Q R T : RingModule k}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ T) [IsIso f] [IsIso h] :
    Function.Bijective (f ≫ g ≫ h).map ↔ Function.Bijective g.map :=
  ((RingModule.bijective_map_of_isIso f).of_comp_iff (h.map ∘ g.map)).trans
    ((RingModule.bijective_map_of_isIso h).of_comp_iff' g.map)

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

/-- Transfers along a composite and along its outer part are bijective together when the inner
transformation is invertible. -/
theorem RingModule.bijective_pairTransfer_comp_iff {k : Type u} [CommRing k]
    {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A'] {B : Type u₃}
    [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] {A'' : Type u₅} [Category.{v₅} A'']
    {B'' : Type u₆} [Category.{v₆} B''] {S : A × B ⥤ RingModule k} {S' : A' × B' ⥤ RingModule k}
    {S'' : A'' × B'' ⥤ RingModule k} {fa : A'' ⥤ A'} {fb : A' ⥤ A} {f : A'' ⥤ A}
    (hf : f = fa ⋙ fb) {Pa : B' ⥤ B''} {Pb : B ⥤ B'} {P : B ⥤ B''} (hP : P = Pb ⋙ Pa)
    (ha : fa.prod (𝟭 B') ⋙ S' = (𝟭 A'').prod Pa ⋙ S'')
    (hb : fb.prod (𝟭 B) ⋙ S = (𝟭 A').prod Pb ⋙ S')
    (h : f.prod (𝟭 B) ⋙ S = (𝟭 A'').prod P ⋙ S'')
    {G : B'' ⥤ B} (adj : P ⊣ G) {Ga : B'' ⥤ B'} (adja : Pa ⊣ Ga) {Gb : B' ⥤ B} (adjb : Pb ⊣ Gb)
    {z : A} {x : A''} (c : z ⟶ f.obj x) (c' : z ⟶ fb.obj (fa.obj x))
    (e : fb.obj (fa.obj x) = f.obj x) (hc : c' ≫ eqToHom e = c) (M : B'')
    [IsIso (adja.counit.app M)] :
    Function.Bijective ((Functor.pairTransfer h adj.counit c).app M).map ↔
      Function.Bijective ((Functor.pairTransfer hb adjb.counit c').app (Ga.obj M)).map := by
  subst hf hP hc
  erw [eqToHom_refl, Category.comp_id, Functor.pairTransfer_comp ha hb h adj adja adjb c' M]
  have hA := Functor.isIso_pairTransfer_app ha adja.counit (𝟙 (fa.obj x)) M
  have hS : IsIso (S.map (Prod.mkHom (𝟙 z) ((adj.rightAdjointUniq (adjb.comp adja)).hom.app M))) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ ((isIso_prod_iff _ _).2
      ⟨inferInstanceAs (IsIso (𝟙 z)), inferInstanceAs (IsIso ((adj.rightAdjointUniq (adjb.comp adja)).hom.app M))⟩)
  exact @RingModule.bijective_map_comp_iff k _ _ _ _ _ _ _ _ hS hA

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U W Z : Prestack k} (a : U ⟶ W) (b : W ⟶ Z)

/-- **The comparisons along a map and along its composite with one of invertible counit are
bijective together.** -/
theorem bijective_counitHomologyIn_comp_iff {g : U ⟶ Z} (hg : a ≫ b = g)
    {G : ((SSet.truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    {Ga : ((SSet.truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (adja : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback a)) ⊣ Ga)
    {Gb : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
    (adjb : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback b)) ⊣ Gb)
    (n : ℤ) {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (c : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap g).app _ x))
    (c' : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap b).app _ ((dgPointsMap a).app _ x)))
    (hc : c' ≫ eqToHom (congrArg HomotopyCategory.mk (by
      rw [← hg, dgPointsMap_comp, NatTrans.comp_app_apply])) = c)
    (M : ((SSet.truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory)
    [IsIso (adja.counit.app M)] :
    Function.Bijective ((counitHomologyIn g G adj.counit n c).app M).map ↔
      Function.Bijective ((counitHomologyIn b Gb adjb.counit n c').app (Ga.obj M)).map := by
  let fa := mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap a))
  let fb := mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap b))
  have hf : mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap g)) = fa ⋙ fb := by
    rw [← hg, dgPointsMap_comp]
    exact congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  have hP : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) =
      mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback b)) ⋙
        mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback a)) := by
    rw [← hg, underlyingPullback_comp]
    exact congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  unfold counitHomologyIn
  exact RingModule.bijective_pairTransfer_comp_iff (fa := fa) (fb := fb) hf hP (prod_sheafHomology_pullback a n)
    (prod_sheafHomology_pullback b n) (prod_sheafHomology_pullback g n) adj adja adjb (x := HomotopyCategory.mk x) c c' _ hc M

end Prestack

end DerivedGeometry

end
