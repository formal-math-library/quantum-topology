import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.AlgebraicTopology.Spectrum.Diagram.Cone
import Canon.AlgebraicTopology.Spectrum.Diagram.DSpaceClosure
import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Canon.AlgebraicTopology.Spectrum.Diagram.StableModel
import Canon.Lemmas.AlgebraicTopology.MappingConeWeakHausdorff

universe w u u₁ v₁
open CategoryTheory Limits unitInterval

namespace HomotopicalAlgebra.DiagramSpace
section Level

variable {E : Type u₁} [Category.{v₁} E] {D : Type w} (ev : D → E ⥤ TopCat.{u})
/-- The level equivalences of `D`-spaces: maps `f` with every `f(d)` a weak homotopy equivalence
(`levelWeakEquivalences` for the weak homotopy equivalences of spaces).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.1(i)-(iii).
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
def levelEquivalences : MorphismProperty E :=
  letI : CategoryWithWeakEquivalences TopCat.{u} := ⟨TopCat.weakHomotopyEquivalences⟩
  levelWeakEquivalences ev

/-- The level fibrations of `D`-spaces: maps `f` with every `f(d)` a Serre fibration
(`HomotopicalAlgebra.levelFibrations` for the Serre fibrations).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.1(i)-(iii).
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
def levelFibrations : MorphismProperty E :=
  letI : CategoryWithFibrations TopCat.{u} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  HomotopicalAlgebra.levelFibrations ev

/-- The level acyclic fibrations: maps that are level equivalences and level fibrations.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.1(i)-(iii).
Catalogue: ht-def-level-weak-equivalence-level-fibration-projective-type-struc. -/
def levelAcyclicFibrations : MorphismProperty E := levelEquivalences ev ⊓ levelFibrations ev

/-- The q-cofibrations: the projective cofibrations with respect to the level acyclic fibrations
(`levelProjectiveCofibrations` for weak homotopy equivalences and Serre fibrations).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.1(iv)-(v).
Catalogue: ht-def-cofibration-model-category-2. -/
def qCofibrations : MorphismProperty E :=
  letI : CategoryWithWeakEquivalences TopCat.{u} := ⟨TopCat.weakHomotopyEquivalences⟩
  letI : CategoryWithFibrations TopCat.{u} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  levelProjectiveCofibrations ev

/-- The level acyclic q-cofibrations: q-cofibrations that are level equivalences.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.1(iv)-(v).
Catalogue: ht-def-cofibration-model-category-2. -/
def levelAcyclicQCofibrations : MorphismProperty E := levelEquivalences ev ⊓ qCofibrations ev

/-- `FI = {F_d i | d ∈ skD, i ∈ I}`, `I = TopCat.diskBoundaryInclusions` the maps `∂𝔻ⁿ → 𝔻ⁿ`,
`n ≥ 0` (`n = 0`: `∅ → ∗`), `F d ⊣ ev d` the free functors.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
def generatingQCofibrations (skD : Set D) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d) :
    MorphismProperty E :=
  generatingMapsOn ev skD F adj TopCat.diskBoundaryInclusions

/-- `FJ = {F_d j | d ∈ skD, j ∈ J}`, `J = TopCat.diskCylinderInclusions` the maps
`i₀ : 𝔻ⁿ → 𝔻ⁿ × I`, `x ↦ (x, 0)`, `n ≥ 0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-def-generating-cofibrations-acyclic-cofibrations-for-a-diagram-c. -/
def generatingAcyclicQCofibrations (skD : Set D) (F : D → TopCat.{u} ⥤ E)
    (adj : ∀ d, F d ⊣ ev d) : MorphismProperty E :=
  generatingMapsOn ev skD F adj TopCat.diskCylinderInclusions
end Level
section Positive
variable {E : Type u₁} [Category.{v₁} E] (ev : ℕ → E ⥤ TopCat.{u})
/-- The positive level equivalences: `f(n)` a weak homotopy equivalence for `n > 0` only.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
def positiveLevelEquivalences : MorphismProperty E :=
  levelEquivalences fun n : {n : ℕ // 0 < n} => ev n

/-- The positive level fibrations: `f(n)` a Serre fibration for `n > 0` only.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
def positiveLevelFibrations : MorphismProperty E := levelFibrations fun n : {n : ℕ // 0 < n} => ev n

/-- The positive q-cofibrations: left lifting against the positive level acyclic fibrations.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-def-positive-level-classes-of-maps-of-d-spectra. -/
def positiveQCofibrations : MorphismProperty E := qCofibrations fun n : {n : ℕ // 0 < n} => ev n

/-- `F⁺I`: the maps `F_n i` of `FI` with `n > 0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
def positiveGeneratingQCofibrations (F : ℕ → TopCat.{u} ⥤ E) (adj : ∀ n, F n ⊣ ev n) :
    MorphismProperty E := generatingQCofibrations ev {n | 0 < n} F adj

/-- `F⁺J`: the maps `F_n j` of `FJ` with `n > 0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
def positiveGeneratingAcyclicQCofibrations (F : ℕ → TopCat.{u} ⥤ E) (adj : ∀ n, F n ⊣ ev n) :
    MorphismProperty E := generatingAcyclicQCofibrations ev {n | 0 < n} F adj
end Positive

section Cofiber
variable {D : Type u₁} [Category.{u} D] [HasZeroMorphisms D]
  [∀ a b : D, TopologicalSpace (a ⟶ b)]

/-- The cone `X ∧ I` of a `D`-space, formed objectwise, is a `D`-space. -/
theorem isBasedContinuous_cone {X : D ⥤ PointedTopCat.{u}} (hX : IsBasedContinuous X) :
    IsBasedContinuous (X ⋙ PointedTopCat.cone) :=
  hX.of_quotient (Z := X ⋙ PointedTopCat.cone) (K := I) (fun _ p => Quot.mk _ p)
    (fun _ => isQuotientMap_quot_mk) (fun _ _ _ => rfl)
    (fun _ _ => Quot.sound ⟨.inl rfl, .inl rfl⟩)

/-- Glueing the reduced cone of `X(d)` on `Y(d)` along `f(d)` gives a weak Hausdorff space when
both are weak Hausdorff k-spaces: it maps injectively to the reduced mapping cone of `f(d)`. -/
theorem weakHausdorffSpace_pushout_cone {D : Type u₁} [Category.{v₁} D]
    {X Y : D ⥤ PointedTopCat.{u}} (f : X ⟶ Y) (d : D)
    [CompactlyGeneratedSpace (X.obj d).right] [CompactlyGeneratedSpace (Y.obj d).right]
    [WeakHausdorffSpace.{u} (X.obj d).right] [WeakHausdorffSpace.{u} (Y.obj d).right] :
    WeakHausdorffSpace.{u} ((pushout f (X.rightUnitor.inv ≫
      Functor.whiskerLeft X PointedTopCat.coneInclusion)).obj d).right := by
  let g := X.rightUnitor.inv ≫ Functor.whiskerLeft X PointedTopCat.coneInclusion
  let φ : C((X.obj d).right, (Y.obj d).right) := (f.app d).right.hom
  have hφ : φ (X.obj d).pt = (Y.obj d).pt :=
    ConcreteCategory.congr_hom (Under.w (f.app d)) PUnit.unit
  let r := ContinuousMap.ReducedConeRel φ (X.obj d).pt
  let R : PointedTopCat.{u} := PointedTopCat.of (ContinuousMap.ReducedCone φ (X.obj d).pt)
    (Quot.mk r (.inr (Y.obj d).pt))
  have hc : ∀ p : (X.obj d).right × I, (p.1 = (X.obj d).pt ∨ p.2 = 1) →
      Quot.mk r (.inl (σ p.2, p.1)) = Quot.mk r (.inr (Y.obj d).pt) := by
    rintro ⟨x, t⟩ (rfl | rfl)
    · exact Quot.sound (r := r) (a := .inl (σ t, _)) (.inr (.inl ⟨rfl, hφ.symm⟩))
    · exact Quot.sound (r := r) (a := .inl (σ 1, x)) (.inl ⟨symm_one, hφ.symm⟩)
  let a : Y.obj d ⟶ R := Under.homMk (TopCat.ofHom
    ⟨fun y => Quot.mk r (.inr y), continuous_quot_mk.comp continuous_inr⟩) (by ext ⟨⟩; rfl)
  let b : PointedTopCat.cone.obj (X.obj d) ⟶ R := Under.homMk (TopCat.ofHom
    ⟨Quot.lift (fun p => Quot.mk r (.inl (σ p.2, p.1)))
        fun p q h => (hc p h.1).trans (hc q h.2).symm,
      continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inl.comp
        ((continuous_symm.comp continuous_snd).prodMk continuous_fst)))⟩)
    (by ext ⟨⟩; exact hc ((X.obj d).pt, 1) (.inr rfl))
  have hp : IsPushout (f.app d) (g.app d) ((pushout.inl f g).app d)
      ((pushout.inr f g).app d) :=
    (IsPushout.of_hasPushout f g).map ((evaluation D PointedTopCat.{u}).obj d)
  have hw : f.app d ≫ a = g.app d ≫ b := by
    ext x
    exact (Quot.sound (r := r) (a := .inl (σ 0, x)) (b := .inr (φ x))
      (.inr (.inr ⟨symm_zero, rfl⟩))).symm
  let inl := ((pushout.inl f g).app d).right.hom
  let inr := ((pushout.inr f g).app d).right.hom
  have hinl : inl (Y.obj d).pt = ((pushout f g).obj d).pt :=
    ConcreteCategory.congr_hom (Under.w ((pushout.inl f g).app d)) PUnit.unit
  have hinr : inr (PointedTopCat.cone.obj (X.obj d)).pt = ((pushout f g).obj d).pt :=
    ConcreteCategory.congr_hom (Under.w ((pushout.inr f g).app d)) PUnit.unit
  let back : I × (X.obj d).right ⊕ (Y.obj d).right → ((pushout f g).obj d).right :=
    Sum.elim (fun p => inr (Quot.mk _ (p.2, σ p.1))) inl
  have hback : ∀ p q, r p q → back p = back q := by
    rintro (⟨t, x⟩ | y) (q | y') h
    · exact h.elim
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (congrArg inr (Quot.sound ⟨.inr symm_zero, .inr rfl⟩)).trans
          (hinr.trans (hinl.symm.trans (congrArg inl hφ.symm)))
      · exact (congrArg inr (Quot.sound ⟨.inl rfl, .inl rfl⟩)).trans
          (hinr.trans (hinl.symm.trans (congrArg inl hφ.symm)))
      · refine (congrArg inr (congrArg (Quot.mk _)
          (show (x, σ (1 : I)) = (x, 0) by rw [symm_one]))).trans ?_
        exact (congrArg (fun k : X.obj d ⟶ _ => k.right.hom x) hp.w).symm
    all_goals exact h.elim
  let j : R ⟶ (pushout f g).obj d := Under.homMk (TopCat.ofHom ⟨Quot.lift back hback,
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨inr.continuous.comp (continuous_quot_mk.comp
      (continuous_snd.prodMk (continuous_symm.comp continuous_fst))), inl.continuous⟩)⟩)
    (by ext ⟨⟩; exact hinl)
  let m := hp.desc a b hw
  have hm : m ≫ j = 𝟙 _ := by
    apply hp.hom_ext
    · rw [hp.inl_desc_assoc]
      ext y
      rfl
    · rw [hp.inr_desc_assoc]
      ext q
      induction q using Quot.ind with | mk p => ?_
      change inr (Quot.mk _ (p.1, σ (σ p.2))) = inr (Quot.mk _ p)
      rw [symm_symm]
  have hmz : ∀ z, j.right.hom (m.right.hom z) = z := fun z =>
    congrArg (fun k : (pushout f g).obj d ⟶ (pushout f g).obj d => k.right.hom z) hm
  have hinj : Function.Injective m.right.hom := fun p q h =>
    (hmz p).symm.trans ((congrArg j.right.hom h).trans (hmz q))
  have hR := MappingConeClasses.weakHausdorffSpace_mappingCone φ (X.obj d).pt
  refine ⟨fun K k => ?_⟩
  convert (hR.isClosed_range K (m.right.hom.comp k)).preimage m.right.hom.continuous using 1
  ext z
  exact ⟨fun ⟨s, hs⟩ => ⟨s, congrArg m.right.hom hs⟩, fun ⟨s, hs⟩ => ⟨s, hinj hs⟩⟩

/-- The homotopy cofiber `Cf = Y ∪_f CX` of a map `f : X → Y` of `D`-spaces: the `D`-space that
is the pushout of `f` along the cone inclusion `i : X → CX`, `CX = X ∧ I` formed objectwise. It
is formed in the functors from `D` to all based spaces, so objectwise, and is again based and
continuous, with compactly generated weak Hausdorff values.
See more: mmss-diagram-spectra p.21
See more: mmss-diagram-spectra p.21 -/
noncomputable def homotopyCofiber {X Y : DSpace D} (f : X ⟶ Y) : DSpace D :=
  ⟨pushout f.hom (X.obj.rightUnitor.inv ≫ Functor.whiskerLeft X.obj PointedTopCat.coneInclusion),
    X.property.1.pushout Y.property.1 (isBasedContinuous_cone X.property.1) _ _, fun d =>
    have := X.property.1.compactlyGenerated_obj d
    have := Y.property.1.compactlyGenerated_obj d
    have := X.property.2 d
    have := Y.property.2 d
    weakHausdorffSpace_pushout_cone f.hom d⟩
end Cofiber
end HomotopicalAlgebra.DiagramSpace

namespace PointedCGWHTop
open HomotopicalAlgebra TopCat.modelCategoryQuillen
/-- Weak equivalences of span diagrams `Xⱼ ← Xᵢ → Xₖ` in `T*`: `fᵢ`, `fⱼ`, `fₖ` weak equivalences.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 72, prose (inside the proof of Lemma 6.3.9).
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
def spanWeakEquivalences : MorphismProperty (WalkingSpan ⥤ PointedCGWHTop.{u, w}) :=
  levelWeakEquivalences fun j : WalkingSpan => (evaluation WalkingSpan _).obj j

/-- Fibrations of span diagrams in `T*`: `fᵢ`, `fⱼ`, `fₖ` fibrations.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 72, prose (inside the proof of Lemma 6.3.9).
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
def spanFibrations : MorphismProperty (WalkingSpan ⥤ PointedCGWHTop.{u, w}) :=
  levelFibrations fun j : WalkingSpan => (evaluation WalkingSpan _).obj j

/-- Cofibrations of span diagrams in `T*`: left lifting against the levelwise acyclic fibrations.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 72, prose (inside the proof of Lemma 6.3.9).
Catalogue: ht-con-model-structure-on-pointed-space-diagrams-of-pushout-span-sh. -/
def spanCofibrations : MorphismProperty (WalkingSpan ⥤ PointedCGWHTop.{u, w}) :=
  levelProjectiveCofibrations fun j : WalkingSpan => (evaluation WalkingSpan _).obj j
end PointedCGWHTop

namespace MatrixGroupSpectrum
open HomotopicalAlgebra
variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- `K⁺ = F⁺J ∪ ⋃_{n>0} Kₙ`: MMSS's `K` (`I`, `J` as above) without `k₀ □ i`, `F⁺J` for `FJ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §14, unnumbered (p. 41,
prose, before Theorem 14.1).
Catalogue: ht-con-generating-sets-f-i-f-j-k-of-positive-acyclic-q-cofibrations. -/
def positiveStableGeneratingAcyclicQCofibrations (T : SpaceTensor.{u} G)
    (P : ∀ n, FreeOnSphere.{u} G (n + 1) 1) (Q : ∀ n, FreeOnSphere.{u} G n 0)
    (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n) :
    MorphismProperty (MatrixGroupSpectrum.{u} ℝ G) :=
  DiagramSpace.positiveGeneratingAcyclicQCofibrations (fun n => spaceEval n) F adj ⊔
    fun _ _ f => ∃ n, 0 < n ∧ ∃ (M : MatrixGroupSpectrum.{u} ℝ G) (inl : _ ⟶ M)
      (inr : (Q n).obj ⟶ M), IsPushout (T.endInclusion (P n).obj 0) (lambda (P n) (Q n)) inl inr ∧
      ∃ (A B : TopCat.{u}) (i : A ⟶ B), TopCat.diskBoundaryInclusions i ∧
        ∃ po : T.obj.PushoutObjObj (T.endInclusion (P n).obj 1 ≫ inl) i, Arrow.mk po.ι = Arrow.mk f
end MatrixGroupSpectrum
