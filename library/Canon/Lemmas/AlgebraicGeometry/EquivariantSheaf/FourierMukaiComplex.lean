/-
Fourier–Mukai transforms on complexes.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.Algebra.Homology.AlternatingCech.TotalPreserves
import Canon.Lemmas.Algebra.Homology.TotalisationShortExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalTriangle
import Canon.Lemmas.CategoryTheory.PullPush
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Fourier–Mukai transforms on complexes

Pullback, external product and pushforward are given on complexes by functors that are exact and
keep quasi-isomorphisms.  So the transform of a kernel is induced by a bifunctor of complexes,
exact in each variable: a short exact sequence of kernels gives a natural short exact sequence of
exact functors of complexes, and connecting morphisms natural on the level of complexes.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.pullbackComplex`, `fourierMukaiComplex`
* `AlgebraicGeometry.GradedRingDiagram.fourierMukaiComplexIso`: it induces the transform, with
  `fourierMukaiComplexIso_naturality_left` and `fourierMukaiComplexIso_naturality_right`.
* `AlgebraicGeometry.GradedRingDiagram.shortExact_fourierMukaiComplex_map`
-/

noncomputable section

open CategoryTheory Category Limits ComplexShape

namespace CategoryTheory.Functor

/-- An additive functor between abelian categories that keeps short exact sequences preserves
finite limits and colimits. -/
theorem preservesFiniteLimits_and_colimits_of_shortExact {A B : Type*} [Category* A]
    [Category* B] [Abelian A] [Abelian B] (F : A ⥤ B) [F.Additive]
    (h : ∀ S : ShortComplex A, S.ShortExact → (S.map F).ShortExact) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ((exact_tfae F).out 0 3 :).1 h

section PullPush

variable {A B W V V' C : Type*} [Category* A] [Category* B] [Category* W] [Category* V]
  [Category* V'] [Category* C] (p : A ⥤ W) (q : B ⥤ W) (E : W ⥤ W ⥤ V) (Δ : V ⥤ V') (π : V' ⥤ C)

section Additive

variable [Preadditive A] [Preadditive B] [Preadditive W] [Preadditive V] [Preadditive V']
  [Preadditive C] [Δ.Additive] [π.Additive]

instance additive_pullPush_obj [q.Additive] [∀ L, (E.flip.obj L).Additive] (a : A) :
    ((pullPush p q E Δ π).obj a).Additive :=
  additive_of_iso (pullPushObjIso p q E Δ π a)

instance additive_pullPush_flip_obj [p.Additive] [∀ K, (E.obj K).Additive] (b : B) :
    ((pullPush p q E Δ π).flip.obj b).Additive :=
  additive_of_iso (pullPushFlipObjIso p q E Δ π b)

end Additive

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms W] [HasZeroMorphisms V]
  [HasZeroMorphisms V'] [HasZeroMorphisms C] [Δ.PreservesZeroMorphisms] [π.PreservesZeroMorphisms]

/-- With the first variable fixed such a composite keeps short exact sequences. -/
theorem shortExact_map_pullPush_obj [q.PreservesZeroMorphisms]
    [∀ L, (E.flip.obj L).PreservesZeroMorphisms]
    (hq : ∀ S : ShortComplex B, S.ShortExact → (S.map q).ShortExact)
    (hE : ∀ L (S : ShortComplex W), S.ShortExact → (S.map (E.flip.obj L)).ShortExact)
    (hΔ : ∀ S : ShortComplex V, S.ShortExact → (S.map Δ).ShortExact)
    (hπ : ∀ S : ShortComplex V', S.ShortExact → (S.map π).ShortExact) (a : A)
    [((pullPush p q E Δ π).obj a).PreservesZeroMorphisms]
    {S : ShortComplex B} (hS : S.ShortExact) : (S.map ((pullPush p q E Δ π).obj a)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (pullPushObjIso p q E Δ π a))
    (hπ _ (hΔ _ (hE _ _ (hq _ hS))))

/-- With the second variable fixed such a composite keeps short exact sequences. -/
theorem shortExact_map_pullPush_flip_obj [p.PreservesZeroMorphisms]
    [∀ K, (E.obj K).PreservesZeroMorphisms]
    (hp : ∀ S : ShortComplex A, S.ShortExact → (S.map p).ShortExact)
    (hE : ∀ K (S : ShortComplex W), S.ShortExact → (S.map (E.obj K)).ShortExact)
    (hΔ : ∀ S : ShortComplex V, S.ShortExact → (S.map Δ).ShortExact)
    (hπ : ∀ S : ShortComplex V', S.ShortExact → (S.map π).ShortExact) (b : B)
    [((pullPush p q E Δ π).flip.obj b).PreservesZeroMorphisms]
    {S : ShortComplex A} (hS : S.ShortExact) :
    (S.map ((pullPush p q E Δ π).flip.obj b)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (pullPushFlipObjIso p q E Δ π b))
    (hπ _ (hΔ _ (hE _ _ (hp _ hS))))

end PullPush

end CategoryTheory.Functor

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The pullback of complexes: the totalised bar complex. -/
abbrev pullbackComplex (φ : Map X Y) :
    CochainComplex Y.Modules ℤ ⥤ CochainComplex X.Modules ℤ :=
  HomologicalComplex₂.totalisation (Linear.RightModule.bar φ.bimodule)

instance preservesFiniteLimits_bar_eval (φ : Map X Y) (q : ℤ) : PreservesFiniteLimits
    (Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q) := by
  let G := Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q
  have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ h =>
    Linear.RightModule.exact_map_bar_eval _ h q
  exact G.preservesFiniteLimits_of_preservesHomology

instance preservesFiniteColimits_bar_eval (φ : Map X Y) (q : ℤ) : PreservesFiniteColimits
    (Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q) := by
  let G := Linear.RightModule.bar φ.bimodule ⋙ HomologicalComplex.eval X.Modules (up ℤ) q
  have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ h =>
    Linear.RightModule.exact_map_bar_eval _ h q
  exact G.preservesFiniteColimits_of_preservesHomology

instance (φ : Map X Y) : PreservesFiniteLimits (pullbackComplex φ) :=
  ((pullbackComplex φ).preservesFiniteLimits_and_colimits_of_shortExact fun _ hS =>
    HomologicalComplex₂.shortExact_map_totalisation _ hS).1

instance (φ : Map X Y) : PreservesFiniteColimits (pullbackComplex φ) :=
  ((pullbackComplex φ).preservesFiniteLimits_and_colimits_of_shortExact fun _ hS =>
    HomologicalComplex₂.shortExact_map_totalisation _ hS).2

instance (L : CochainComplex Y.Modules ℤ) (q : ℤ) : PreservesFiniteLimits
    (externalRight (X := X) L ⋙ HomologicalComplex.eval (X.prod Y).Modules (up ℤ) q) :=
  have : PreservesFiniteLimits ((externalProduct X Y).flip.obj (L.X q)) :=
    ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteLimits_of_preservesHomology
  preservesFiniteLimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
    (NatIso.ofComponents fun _ => Iso.refl _)

instance (L : CochainComplex Y.Modules ℤ) (q : ℤ) : PreservesFiniteColimits
    (externalRight (X := X) L ⋙ HomologicalComplex.eval (X.prod Y).Modules (up ℤ) q) :=
  have : PreservesFiniteColimits ((externalProduct X Y).flip.obj (L.X q)) :=
    ((externalProduct X Y).flip.obj (L.X q)).preservesFiniteColimits_of_preservesHomology
  preservesFiniteColimits_of_natIso (F := (externalProduct X Y).flip.obj (L.X q))
    (NatIso.ofComponents fun _ => Iso.refl _)

instance (K : CochainComplex X.Modules ℤ) (q : ℤ) : PreservesFiniteLimits
    (externalLeft (Y := Y) K ⋙ HomologicalComplex.eval (X.prod Y).Modules (up ℤ) q) :=
  have : PreservesFiniteLimits ((externalProduct X Y).obj (K.X q)) :=
    ((externalProduct X Y).obj (K.X q)).preservesFiniteLimits_of_preservesHomology
  preservesFiniteLimits_of_natIso (F := (externalProduct X Y).obj (K.X q))
    (NatIso.ofComponents fun _ => Iso.refl _)

instance (K : CochainComplex X.Modules ℤ) (q : ℤ) : PreservesFiniteColimits
    (externalLeft (Y := Y) K ⋙ HomologicalComplex.eval (X.prod Y).Modules (up ℤ) q) :=
  have : PreservesFiniteColimits ((externalProduct X Y).obj (K.X q)) :=
    ((externalProduct X Y).obj (K.X q)).preservesFiniteColimits_of_preservesHomology
  preservesFiniteColimits_of_natIso (F := (externalProduct X Y).obj (K.X q))
    (NatIso.ofComponents fun _ => Iso.refl _)

instance (K : CochainComplex X.Modules ℤ) : ((externalTotal X Y).obj K).Additive :=
  Functor.additive_of_iso (externalLeftIso K)

instance (L : CochainComplex Y.Modules ℤ) : ((externalTotal X Y).flip.obj L).Additive :=
  Functor.additive_of_iso (externalRightIso L)

/-- Short exact sequences stay short exact under the external product with a fixed complex. -/
theorem shortExact_map_externalTotal_obj (K : CochainComplex X.Modules ℤ)
    {S : ShortComplex (CochainComplex Y.Modules ℤ)} (hS : S.ShortExact) :
    (S.map ((externalTotal X Y).obj K)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (externalLeftIso K))
    (HomologicalComplex₂.shortExact_map_totalisation (externalLeft K) hS)

theorem shortExact_map_externalTotal_flip_obj (L : CochainComplex Y.Modules ℤ)
    {S : ShortComplex (CochainComplex X.Modules ℤ)} (hS : S.ShortExact) :
    (S.map ((externalTotal X Y).flip.obj L)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (externalRightIso L))
    (HomologicalComplex₂.shortExact_map_totalisation (externalRight L) hS)

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

theorem shortExact_map_pushforwardComplex {S : ShortComplex (CochainComplex (X.prod Y).Modules ℤ)}
    (hS : S.ShortExact) : (S.map (pushforwardComplex X Y)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    let G := pushforwardComplex X Y ⋙ HomologicalComplex.eval Y.Modules (up ℤ) n
    have : PreservesFiniteLimits G :=
      AlternatingCech.preservesFiniteLimits_comp_totalOn_eval _
        (AlternatingCech.isUpperFamily_nonemptyFamily ι) n (𝟭 _) fun _ _ _ => inferInstance
    have : PreservesFiniteColimits G := ⟨fun J _ _ =>
      AlternatingCech.preservesColimitsOfShape_comp_totalOn_eval _
        (AlternatingCech.isUpperFamily_nonemptyFamily ι) n (𝟭 _) J
        fun _ _ _ => inferInstance⟩
    exact hS.map_of_exact G

end Pushforward

/-- On complexes the derived pullback is the totalised bar complex. -/
abbrev pullbackFactors {P' Q' : Type} [Preorder P'] [Preorder Q'] {X' : GradedRingDiagram P'}
    {Y' : GradedRingDiagram Q'} (φ : Map X' Y') :
    DerivedCategory.Q ⋙ derivedPullback φ ≅ pullbackComplex φ ⋙ DerivedCategory.Q :=
  HomologicalComplex₂.derivedTotalisationFactors _ _

/-- On complexes the derived external product is the total one. -/
abbrev externalFactors {P' Q' : Type} [Preorder P'] [Preorder Q'] (X' : GradedRingDiagram P')
    (Y' : GradedRingDiagram Q') :=
  Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X'.Modules (up ℤ)) (HomologicalComplex.quasiIso Y'.Modules (up ℤ))
    (externalTotal X' Y' ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (Localization.lift₂ _ (isInvertedBy₂_externalTotal X' Y') DerivedCategory.Q DerivedCategory.Q)

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- **The transform of a kernel on complexes.** -/
abbrev fourierMukaiComplex :
    CochainComplex (X.prod Y).Modules ℤ ⥤
      CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  Functor.pullPush (𝟭 _) (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
    (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y)

/-- The transform of a kernel keeps short exact sequences. -/
theorem shortExact_map_fourierMukaiComplex (P : CochainComplex (X.prod Y).Modules ℤ)
    {S : ShortComplex (CochainComplex X.Modules ℤ)} (hS : S.ShortExact) :
    (S.map ((fourierMukaiComplex X Y).obj P)).ShortExact :=
  Functor.shortExact_map_pullPush_obj (𝟭 _) (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
    (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y) (fun _ h => h.map_of_exact _)
    (fun L _ => shortExact_map_externalTotal_flip_obj L) (fun _ h => h.map_of_exact _)
    (fun _ => shortExact_map_pushforwardComplex X Y) P hS

/-- **A short exact sequence of kernels gives a short exact sequence of transforms.** -/
theorem shortExact_fourierMukaiComplex_map {S : ShortComplex (CochainComplex (X.prod Y).Modules ℤ)}
    (hS : S.ShortExact) (L : CochainComplex X.Modules ℤ) :
    (S.map ((Functor.pullPush (𝟭 _) (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
    (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y)).flip.obj L)).ShortExact :=
  Functor.shortExact_map_pullPush_flip_obj (𝟭 _) (pullbackComplex (Map.fst X Y)) (externalTotal _ _)
    (pullbackComplex (Map.diagonal _)) (pushforwardComplex X Y) (fun _ h => h)
    (fun K _ => shortExact_map_externalTotal_obj K) (fun _ h => h.map_of_exact _)
    (fun _ => shortExact_map_pushforwardComplex X Y) L hS

instance (P : CochainComplex (X.prod Y).Modules ℤ) :
    PreservesFiniteLimits ((fourierMukaiComplex X Y).obj P) :=
  (((fourierMukaiComplex X Y).obj P).preservesFiniteLimits_and_colimits_of_shortExact fun _ hS =>
    shortExact_map_fourierMukaiComplex X Y P hS).1

instance (P : CochainComplex (X.prod Y).Modules ℤ) :
    PreservesFiniteColimits ((fourierMukaiComplex X Y).obj P) :=
  (((fourierMukaiComplex X Y).obj P).preservesFiniteLimits_and_colimits_of_shortExact fun _ hS =>
    shortExact_map_fourierMukaiComplex X Y P hS).2

/-- **The transform on complexes induces the transform.** -/
def fourierMukaiComplexIso (P : CochainComplex (X.prod Y).Modules ℤ)
    (L : CochainComplex X.Modules ℤ) :
    ((fourierMukai X Y).obj (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (((fourierMukaiComplex X Y).obj P).obj L) :=
  Functor.pullPushFactors (p' := 𝟭 _) (p := 𝟭 _)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) (pullbackFactors _)
    (externalFactors _ _) (pullbackFactors _)
    (CochainComplex.descendFactors (pushforwardComplex X Y)) P L

/-- The comparison is natural in the kernel. -/
theorem fourierMukaiComplexIso_naturality_left {P P' : CochainComplex (X.prod Y).Modules ℤ}
    (f : P ⟶ P') (L : CochainComplex X.Modules ℤ) :
    ((fourierMukai X Y).map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        (fourierMukaiComplexIso X Y P' L).hom =
      (fourierMukaiComplexIso X Y P L).hom ≫
        DerivedCategory.Q.map (((fourierMukaiComplex X Y).map f).app L) :=
  Functor.pullPushFactors_naturality_left (p' := 𝟭 _) (p := 𝟭 _)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) (pullbackFactors _)
    (externalFactors _ _) (pullbackFactors _)
    (CochainComplex.descendFactors (pushforwardComplex X Y)) f L

/-- The comparison is natural in the object. -/
theorem fourierMukaiComplexIso_naturality_right (P : CochainComplex (X.prod Y).Modules ℤ)
    {L L' : CochainComplex X.Modules ℤ} (g : L ⟶ L') :
    ((fourierMukai X Y).obj (DerivedCategory.Q.obj P)).map (DerivedCategory.Q.map g) ≫
        (fourierMukaiComplexIso X Y P L').hom =
      (fourierMukaiComplexIso X Y P L).hom ≫
        DerivedCategory.Q.map (((fourierMukaiComplex X Y).obj P).map g) :=
  Functor.pullPushFactors_naturality_right (p' := 𝟭 _) (p := 𝟭 _)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) (pullbackFactors _)
    (externalFactors _ _) (pullbackFactors _)
    (CochainComplex.descendFactors (pushforwardComplex X Y)) P g

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
