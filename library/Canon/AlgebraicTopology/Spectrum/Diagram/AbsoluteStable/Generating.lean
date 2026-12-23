import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable
import Canon.Lemmas.ComplementaryLemmas.WSpace.Instances

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval PointedTop MatrixGroupSpectrum

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace

variable (hS : ∀ n, IsFiniteCW ((sphere ℝ).level n))

/-- The free W-space `F_A K` on a based space `K` at a finite based CW complex `A`: a W-space with a
based map from `K` to its value at `A`, through which every based map from `K` to the value at `A`
of a W-space `Y` extends uniquely to a map `F_A K → Y`. It is unique up to isomorphism. For a
locally compact Hausdorff space `K` its value at `B` is the smash product `W(A, B) ∧ K`
(`ComplementaryLemmas.WSpaceRepresented.freeHomeomorph`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Lemma 17.1).
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
structure FreeOn (A : FiniteCW.{0}) (K : PointedTop.{0}) where
  /-- The W-space `F_A K`. -/
  obj : WT
  /-- The map from `K` to the value at `A`. -/
  unit : K ⟶ obj.obj A
  /-- The extension of a based map from `K` to the value at `A` of a W-space. -/
  lift {Y : WT} : (K ⟶ Y.obj A) → (obj ⟶ Y)
  lift_unit {Y : WT} (g : K ⟶ Y.obj A) : unit ≫ (lift g).hom.app A = g
  lift_unique {Y : WT} (g : K ⟶ Y.obj A) (φ : obj ⟶ Y) : unit ≫ φ.hom.app A = g → φ = lift g

/-- Auxiliary: the map `F_BS¹ → F_AS⁰` adjoint to `S¹ → (F_AS⁰)(B)`, `v ↦ σ(η(1), v)` (`1 ∈ S⁰`
not `∞`), `σ` the assembly along any based pairing `φ : A ∧ S¹ → B`. It is `λ_A` only when `φ` is
universal (`B = ΣA`): that instance is `suspensionLambda`; for other `φ` it is not MMSS's map.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Lemma 17.1) (auxiliary; the printed notion is `suspensionLambda`).
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
def lambda {A B : FiniteCW.{0}} (φ : Pairing A.obj ((sphere ℝ).level 1) B.obj)
    (P : FreeOn B ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0)) : P.obj ⟶ Q.obj :=
  P.lift ((Q.obj.assembly φ).swap.slice (Q.unit.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))

/-- The prespectrum `{Sⁿ ∧ A}` of `A ∈ W`: levels in `W`, universal pairings `Sⁿ ∧ A → Eₙ`, and
structure maps `(u ∧ a) ∧ v ↦ (u ∧ v) ∧ a`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
structure SuspensionPrespectrum (A : FiniteCW.{0}) where
  spec : MatrixGroupSpectrum.{0} ℝ natGroup
  isFiniteCW : ∀ n, IsFiniteCW (spec.level n)
  smash : ∀ n, Pairing ((sphere ℝ).level n) A.obj (spec.level n)
  isUniversal : ∀ n, (smash n).IsUniversal
  σ_smash : ∀ n m (u : (sphere ℝ).X n) (a : A.obj) (v : OnePoint (Fin m → ℝ)),
    spec.σ n m (n + m) rfl ((smash n).toFun u a) v =
      (smash (n + m)).toFun ((sphere ℝ).σ n m (n + m) rfl u v) a

/-- `X[A]`: `X[A]ₙ = X(Sⁿ ∧ A)`, structure maps `X(Sⁿ ∧ A) ∧ Sᵐ → X(Sⁿ⁺ᵐ ∧ A)` by assembly.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
def bracket (X : WT) {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) :
    MatrixGroupSpectrum.{0} ℝ natGroup :=
  onSpectrum X E.spec E.isFiniteCW

/-- `σ[A]ₙ : X(Sⁿ) ∧ A → X(Sⁿ ∧ A)`, the assembly along `Sⁿ ∧ A → Eₙ`: level `n` of
`σ[A] : X[S⁰] ∧ A → X[A]` (`X[S⁰] = X(S)`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
def bracketComparison (X : WT) {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) (n : ℕ) :
    Pairing ((evS X hS).level n) A.obj ((bracket X E).level n) :=
  X.assembly (K := ⟨_, hS n⟩) (M := ⟨_, E.isFiniteCW n⟩) (E.smash n)

/-- `ΣA = A ∧ S¹`: level `1` of `{Sⁿ ∧ A}`, with the pairing `A ∧ S¹ → S¹ ∧ A` swapped.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Theorem 17.2).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def SuspensionPrespectrum.suspension {A : FiniteCW.{0}} (E : SuspensionPrespectrum A) :
    FiniteCW.{0} :=
  ⟨E.spec.level 1, E.isFiniteCW 1⟩

/-- The map `λ_A : F_{ΣA}S¹ → F_AS⁰` for a finite based CW complex `A`: the map of W-spaces for
which composition with it is `σ̃ : Y(A) → ΩY(ΣA)` for all W-spaces `Y`. At a finite based CW complex
`B` it is the map `W(ΣA, B) ∧ S¹ → W(A, B)` which sends `f ∧ v` to `a ↦ f(a ∧ v)`
(`ComplementaryLemmas.WSpaceRepresented.suspensionLambda_apply`). Here `ΣA = A ∧ S¹` is level `1` of a
choice `E` of the prespectrum `{Sⁿ ∧ A}`, and `P` and `Q` are choices of the free W-spaces; other
choices give an isomorphic map (`ComplementaryLemmas.WSpaceRepresented.exists_iso_suspensionLambda`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Lemma 17.1).
Catalogue: ht-def-the-map-a-for-a-finite-based-cw-complex-a. -/
def suspensionLambda {A : FiniteCW.{0}} (E : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0)) :
    P.obj ⟶ Q.obj :=
  lambda (E.smash 1).swap P Q

/-- The smash `X ∧ K₊` of a W-space with a compact Hausdorff space `K`: a bifunctor with natural
homeomorphisms `(X ∧ K₊)(B) ≅ X(B) ∧ K₊` (natural in `X`, `K`, `B`) and `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`
levelwise. Only `X ∧ K₊` for compact Hausdorff spaces `K` is rendered, as MMSS's `I` and `∗` are.
The smash product of a W-space with an arbitrary based space (p. 49's `X ∧ B → X(− ∧ B)`, p. 50's
`(F_BS⁰) ∧ C`) is a W-space too (`ComplementaryLemmas.smashBasedW`); the cotensor is not rendered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Theorem 17.2).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure Tensor where
  obj : WT ⥤ CompHaus.{0} ⥤ WT
  levelHomeo (X : WT) (K : CompHaus.{0}) (B : FiniteCW.{0}) :
    ((obj.obj X).obj K).obj B ≃ₜ SmashProduct (X.obj B).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1})
  levelHomeo_mapLeft {X Y : WT} (f : X ⟶ Y) (K : CompHaus.{0}) (B : FiniteCW.{0}) w :
    levelHomeo Y K B ((((obj.map f).app K).hom.app B).1 w) =
      SmashProduct.map (f.hom.app B).1 id (f.hom.app B).2 rfl (levelHomeo X K B w)
  levelHomeo_mapRight (X : WT) {K L : CompHaus.{0}} (g : K ⟶ L) (B : FiniteCW.{0}) w :
    levelHomeo X L B ((((obj.obj X).map g).hom.app B).1 w) =
      SmashProduct.map id (Sum.map (ConcreteCategory.hom g) id) rfl rfl (levelHomeo X K B w)
  levelHomeo_mapW (X : WT) (K : CompHaus.{0}) {B B' : FiniteCW.{0}} (g : B ⟶ B') w :
    levelHomeo X K B' ((((obj.obj X).obj K).map g).1 w) =
      SmashProduct.map (X.map g).1 id (X.map g).2 rfl (levelHomeo X K B w)
  unit : 𝟭 _ ≅ obj.flip.obj (CompHaus.of PUnit.{1})
  levelHomeo_unit (X : WT) (B : FiniteCW.{0}) (x : X.obj B) :
    levelHomeo X _ B (((unit.hom.app X).hom.app B).1 x) = SmashProduct.mk _ _ x (Sum.inl PUnit.unit)

/-- The end inclusion `X ≅ X ∧ ∗₊ → X ∧ I₊`, `x ↦ x ∧ t` (`I` compact Hausdorff).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Theorem 17.2).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def Tensor.endInclusion (T : Tensor) (X : WT) (t : I) : X ⟶ (T.obj.obj X).obj (CompHaus.of I) :=
  T.unit.hom.app X ≫ (T.obj.obj X).map (CompHausLike.ofHom _ (ContinuousMap.const _ t))

/-- Auxiliary, the parametrised `K`-operator: `FJ ∪ ⋃_{A ∈ Sk} {k_A □ i | i ∈ I}` for any classes
`I = Igen`, `J = Jgen` and any set `Sk`: `k_A : F_{ΣA}S¹ → Mλ_A` is the end at `1` of a mapping
cylinder `Mλ_A = (F_{ΣA}S¹ ∧ I₊) ∪_{λ_A} F_AS⁰` (any pushout, glued at `0`), `k_A □ i` any Leibniz
pushout, `FJ = {F_A j | A ∈ Sk, j ∈ J}`. `Igen` is a class of maps of compact Hausdorff spaces, the
space variable of `Tensor`. MMSS's `K` is its instance `absoluteGeneratingSetK`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Theorem 17.2) (auxiliary; the printed notion is `absoluteGeneratingSetK`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def absoluteGeneratingAcyclicQCofibrations (Sk : Set FiniteCW.{0}) (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) (Igen : MorphismProperty CompHaus.{0})
    (Jgen : MorphismProperty TopCat.{0}) : MorphismProperty WT :=
  generatingMapsOn eval Sk F adj Jgen ⊔
    fun _ _ f => ∃ A ∈ Sk, ∃ (M : WT) (inl : _ ⟶ M) (inr : (Q A).obj ⟶ M),
      IsPushout (T.endInclusion (P A).obj 0) (lambda ((E A).smash 1).swap (P A) (Q A)) inl inr ∧
      ∃ (K L : CompHaus.{0}) (i : K ⟶ L), Igen i ∧
        ∃ po : T.obj.PushoutObjObj (T.endInclusion (P A).obj 1 ≫ inl) i, Arrow.mk po.ι = Arrow.mk f

/-- The boundary `∂Dⁿ = Sⁿ⁻¹` of the `n`-disk as a compact Hausdorff space (`∂D⁰ = ∅`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def diskBoundaryCompHaus (n : ℕ) : CompHaus.{0} :=
  haveI : T2Space (TopCat.diskBoundary.{0} n) := by unfold TopCat.diskBoundary; infer_instance
  CompHaus.of (TopCat.diskBoundary.{0} n)

/-- The `n`-disk `Dⁿ` as a compact Hausdorff space (`D⁰ = ∗`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def diskCompHaus (n : ℕ) : CompHaus.{0} :=
  haveI : T2Space (TopCat.disk.{0} n) := by unfold TopCat.disk; infer_instance
  CompHaus.of (TopCat.disk.{0} n)

/-- MMSS's `I`, before base points are added: the boundary inclusions `Sⁿ⁻¹ → Dⁿ`, `n ≥ 0`, as maps
of compact Hausdorff spaces (`∅ → ∗` for `n = 0`, which is `∗ → S⁰` once `(−)₊` is applied, as
`Tensor` does).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def sphereDiskInclusions : MorphismProperty CompHaus.{0} :=
  MorphismProperty.ofHoms fun n : ℕ => (ConcreteCategory.ofHom
    (TopCat.diskBoundaryInclusion.{0} n).hom : diskBoundaryCompHaus n ⟶ diskCompHaus n)

/-- MMSS's `J`, before base points are added: the end inclusions `i₀ : Dⁿ → Dⁿ × I`, `x ↦ (x, 0)`,
`n ≥ 0` (`F_A` is the free functor on unbased spaces, so `F_A j` is MMSS's `F_A(j₊)`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.2.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def diskCylinderInclusions : MorphismProperty TopCat.{0} :=
  MorphismProperty.ofHoms fun n : ℕ => (TopCat.ofHom ⟨fun x => (x, 0), by fun_prop⟩ :
    TopCat.disk.{0} n ⟶ TopCat.of (TopCat.disk.{0} n × I))

/-- `Sk` is a skeleton of `W`: every finite based CW complex is isomorphic to a member of `Sk`, and
isomorphic members of `Sk` are equal (one representative of each isomorphism class).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 48,
prose, before Lemma 17.1).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def IsSkeletonW (Sk : Set FiniteCW.{0}) : Prop :=
  (∀ A : FiniteCW.{0}, ∃ B ∈ Sk, Nonempty (A ≅ B)) ∧
    ∀ A ∈ Sk, ∀ B ∈ Sk, Nonempty (A ≅ B) → A = B

/-- MMSS's `K = FJ ∪ ⋃_{A ∈ Sk} {k_A □ i | i ∈ I}` for a skeleton `Sk` of `W`, with `I` the boundary
inclusions `Sⁿ⁻¹ → Dⁿ` (`sphereDiskInclusions`) and `J` the end inclusions `Dⁿ → Dⁿ × I`
(`diskCylinderInclusions`); `k_A` is built on `λ_A` (`suspensionLambda`), glued at `0`, free end
`1`.
Not claimed here: independence of the chosen `T`, `E`, `P`, `Q`, `F` and of the skeleton.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49,
prose, before Theorem 17.2).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def absoluteGeneratingSetK (Sk : Set FiniteCW.{0}) (_hSk : IsSkeletonW Sk) (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) : MorphismProperty WT :=
  absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj sphereDiskInclusions
    diskCylinderInclusions

end WSpace
