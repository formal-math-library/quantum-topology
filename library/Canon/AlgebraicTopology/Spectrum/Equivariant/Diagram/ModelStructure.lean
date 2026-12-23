import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Pullback.GPrespectrum

open CategoryTheory Limits HomotopicalAlgebra ContAction ContAction.Based CoordinateFree OnePoint
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace ContAction
variable (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Level equivalences of `GO^op`-spaces: every `f(G/H)` is a weak equivalence of spaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition III.1.11.
Catalogue: ht-def-level-projective-model-structure-data-for-diagram-spaces. -/
def orbitDiagramLevelEquivalences [CategoryWithWeakEquivalences TopCat.{0}] :
    MorphismProperty ((OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})) :=
  levelWeakEquivalences fun H : OrbitCat G =>
    (CategoryTheory.evaluation _ _).obj (Opposite.op H) ⋙ Under.forget _

/-- Level fibrations of `GO^op`-spaces: every `f(G/H)` is a (Serre) fibration of spaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition III.1.11.
Catalogue: ht-def-level-projective-model-structure-data-for-diagram-spaces. -/
def orbitDiagramLevelFibrations [CategoryWithFibrations TopCat.{0}] :
    MorphismProperty ((OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})) :=
  levelFibrations fun H : OrbitCat G =>
    (CategoryTheory.evaluation _ _).obj (Opposite.op H) ⋙ Under.forget _

/-- `GOI` (`GOJ` for `K = J`): the maps `Φ(k)`, `k ∈ K`, for a class `K` of based `G`-maps; for
`K = I` these are `Φ((G/H × S^{n-1})₊ → (G/H × D^n)₊) ≅ Φ(G/H₊) ∧ i`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition III.1.11.
Catalogue: ht-def-level-projective-model-structure-data-for-diagram-spaces. -/
def orbitDiagramGenerating (K : MorphismProperty (Based G)) :
    MorphismProperty ((OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})) :=
  MorphismProperty.strictMap K (fixedPointDiagram G ⋙ ObjectProperty.ι _)

/-- Relative `GO`-cell complexes: relative cell complexes built from the cells of `GOI`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition III.1.11.
Catalogue: ht-def-level-projective-model-structure-data-for-diagram-spaces. -/
def orbitDiagramCellComplexes :
    MorphismProperty ((OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})) := fun _ _ f =>
  IsRelativeCellComplex.{0, 0} (fun p : ℕ × ClosedSubgroup G => (fixedPointDiagram G ⋙
      ObjectProperty.ι _).map
    (addBasepoint.map ((orbitProd p.2.toSubgroup).map (TopCat.diskBoundaryInclusion.{0} p.1)))) f

end ContAction

namespace OrthogonalGSpectrum
variable {G : Type} [Group G] [TopologicalSpace G]

/-- The positive levels: `V` with `V^G ≠ 0`, a nonzero `v` with `ρ(g) v = v` for all `g`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8 (Chapter III, §2).
Catalogue: ht-def-positive-analogues-of-the-level-model-structure-classes. -/
def positiveLevels : Set (Σ n, OrthRep G n) :=
  {V | ∃ v : Fin V.1 → ℝ, v ≠ 0 ∧ ∀ g, (V.2.ρ g : Matrix (Fin V.1) (Fin V.1) ℝ) *ᵥ v = v}

/-- The `𝒱`-levels: the representations isomorphic (by an intertwiner) to one in `𝒱`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variants 2.11 (Chapter III, §2).
Catalogue: ht-con-v-level-model-structure-variant. -/
def indexingLevels (𝒱 : Set (Σ n, OrthRep G n)) : Set (Σ n, OrthRep G n) :=
  {V | ∃ (n : ℕ) (ρ ρ' : OrthRep G n), V = ⟨n, ρ⟩ ∧ ⟨n, ρ'⟩ ∈ 𝒱 ∧ Nonempty (ρ ≅ ρ')}

section Level
variable [CategoryWithWeakEquivalences TopCat.{0}] [CategoryWithFibrations TopCat.{0}]
  (P : Set (Σ n, OrthRep G n))

/-- Level equivalences on `P`: `f(V)` is a weak equivalence of `G`-spaces for every `V ∈ P`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3 (Chapter III, §2).
Catalogue: ht-def-level-model-structure-classes-of-maps. -/
def levelEquivalencesOn : MorphismProperty (OrthogonalGSpectrum.{0} G) := fun _ _ f =>
  ∀ V ∈ P, familyWeakEquivalences TopCat G Set.univ ((evaluation V.2.ρ V.2.continuous).map f).right

/-- Level fibrations on `P`: `f(V)` is a Serre fibration of `G`-spaces for every `V ∈ P`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3 (Chapter III, §2).
Catalogue: ht-def-level-model-structure-classes-of-maps. -/
def levelFibrationsOn : MorphismProperty (OrthogonalGSpectrum.{0} G) := fun _ _ f =>
  ∀ V ∈ P, familyFibrations TopCat G Set.univ ((evaluation V.2.ρ V.2.continuous).map f).right

/-- Level acyclic fibrations on `P`: level fibrations that are level equivalences.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3 (Chapter III, §2).
Catalogue: ht-def-level-model-structure-classes-of-maps. -/
def levelAcyclicFibrationsOn : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  levelFibrationsOn P ⊓ levelEquivalencesOn P

/-- q-cofibrations on `P`: the left lifting property against the level acyclic fibrations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3 (Chapter III, §2).
Catalogue: ht-def-level-model-structure-classes-of-maps. -/
def qCofibrationsOn : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  (levelAcyclicFibrationsOn P).llp

/-- Level acyclic q-cofibrations on `P`: q-cofibrations that are level equivalences.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3 (Chapter III, §2).
Catalogue: ht-def-level-model-structure-classes-of-maps. -/
def levelAcyclicQCofibrationsOn : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  qCofibrationsOn P ⊓ levelEquivalencesOn P

end Level

variable [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]

/-- `F_P K = {F_V k | V ∈ P, k ∈ K}`: `FI` for `K = I`, `FJ` for `K = J` (`P = univ`), `F⁺I`,
`F⁺J` for `P = positiveLevels`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.2 (Chapter III, §2).
Catalogue: ht-def-generating-sets-fi-and-fj-for-orthogonal-g-spectra. -/
def generatingOn (P : Set (Σ n, OrthRep G n)) (K : MorphismProperty (Based G)) :
    MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  generatingMapsOn (fun V : (Σ n, OrthRep G n) => evaluation V.2.ρ V.2.continuous) P
    (fun V => shiftDesuspension V.2.ρ V.2.continuous) (fun _ => Adjunction.ofIsRightAdjoint _) K

/-- `λ_{V,W} : F_{V⊕W} S^W → F_V S⁰`, `τ = ρ ⊕ σ` in block form, `S ≅ 𝕊 m` by `e`: the map whose
adjoint `S^W → (F_V S⁰)(V ⊕ W)` is `w ↦ σ(η(1), w)`, the class of `e ∧ w`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.3.
Catalogue: ht-def-the-structure-map-v-w-f-v-w-s-w-f-v-s-0. -/
structure LambdaMap {n m : ℕ} (ρ : OrthRep G n) (σ : OrthRep G m) (τ : OrthRep G (n + m))
    (S : Based G) (e : S.right.obj.V ≃ₜ 𝕊 m) where
  e_pt : e (pt S) = ∞
  e_act : ∀ g x, e (act S g x) = OnePoint.map ((σ.ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) (e x)
  block : ∀ g, (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) = Matrix.reindex finSumFinEquiv
    finSumFinEquiv (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))
  hom : (shiftDesuspension τ.ρ τ.continuous).obj S ⟶ represented ρ.ρ ρ.continuous
  hom_adjoint : ∀ x, ((Adjunction.ofIsRightAdjoint _).homEquiv _ _ hom).right.hom.hom.hom x =
    (represented ρ.ρ ρ.continuous).obj.V.σ n m (n + m) rfl (((Adjunction.ofIsRightAdjoint
      (evaluation ρ.ρ ρ.continuous)).unit.app (addBasepoint.obj (point G))).right.hom.hom.hom
        (Sum.inl PUnit.unit)) (e x)

variable (G) in
/-- The smash `X ∧ A` of orthogonal `G`-spectra with based `G`-spaces as a functor in both
variables: a bifunctor with isomorphisms `iso X A` to the library's `Tensor X A` (levelwise
`X n ∧ A`), under which `f ∧ k` is `x ∧ a ↦ f x ∧ k a` at every level.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
Catalogue: ht-con-mapping-cylinder-factorization-of-v-w-and-the-generating-set. -/
structure SmashTensor where
  functor : OrthogonalGSpectrum.{0} G ⥤ Based G ⥤ OrthogonalGSpectrum.{0} G
  t : ∀ (X : OrthogonalGSpectrum.{0} G) (A : Based G), Tensor X A
  iso : ∀ X A, (functor.obj X).obj A ≅ (t X A).obj
  map_e : ∀ {X Y : OrthogonalGSpectrum.{0} G} {A B : Based G} (f : X ⟶ Y) (k : A ⟶ B) (n : ℕ)
    (x : X.obj.V.X n) (a : A.right.obj.V),
    (t Y B).e n (((iso X A).inv ≫ (functor.map f).app A ≫ (functor.obj Y).map k ≫
      (iso Y B).hom).hom.hom.f n (((t X A).e n).symm (SmashProduct.mk _ _ x a))) =
      SmashProduct.mk _ _ (f.hom.hom.f n x) (k.right.hom.hom a)

variable (T : SmashTensor G) (ε : T.functor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 _)

/-- The mapping cylinder `M l = (A ∧ I₊) ∪_{A ∧ 0₊} B` of `l : A → B` for the smash tensor `T`, a
pushout of `i₀` along `l`, with `j = j_{V,W} : B → M l` (for `l = λ_{V,W}`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6.
Catalogue: ht-con-mapping-cylinder-factorization-of-v-w-and-the-generating-set. -/
structure MappingCylinder {A B : OrthogonalGSpectrum.{0} G} (l : A ⟶ B) where
  pt : OrthogonalGSpectrum.{0} G
  inl : (T.functor.obj A).obj (addBasepoint.obj (trivial G (TopCat.of (ULift unitInterval)))) ⟶ pt
  j : B ⟶ pt
  isPushout : IsPushout
    (ε.inv.app A ≫ (T.functor.obj A).map (addBasepoint.map (cylinderEnd G 0))) l inl j

variable {T ε} {A B : OrthogonalGSpectrum.{0} G} {l : A ⟶ B}

/-- `k : A → M l`, `a ↦ (a, 1)`, the first factor of `l = r ∘ k`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6.
Catalogue: ht-con-mapping-cylinder-factorization-of-v-w-and-the-generating-set. -/
def MappingCylinder.k (M : MappingCylinder T ε l) : A ⟶ M.pt :=
  ε.inv.app A ≫ (T.functor.obj A).map (addBasepoint.map (cylinderEnd G 1)) ≫ M.inl

/-- `r : M l → B`, `(a, t) ↦ l(a)`, `b ↦ b`: the deformation retraction, `r ∘ j = 1`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6.
Catalogue: ht-con-mapping-cylinder-factorization-of-v-w-and-the-generating-set. -/
noncomputable def MappingCylinder.r (M : MappingCylinder T ε l) : M.pt ⟶ B :=
  let p : trivial G (TopCat.of (ULift unitInterval)) ⟶ point G :=
    ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩, fun _ => rfl⟩
  M.isPushout.desc ((T.functor.obj A).map (addBasepoint.map p) ≫ ε.hom.app A ≫ l) (𝟙 B) (by
    have h : ∀ t, cylinderEnd G t ≫ p = 𝟙 _ := fun _ => rfl
    rw [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, Category.comp_id])

variable (T ε) [ContinuousMul G]

/-- `K = FJ ∪ {i □ k_{V,W} | i ∈ I}`, `k_{V,W}` the cylinder inclusion of `λ_{V,W}` (all `V, W`),
cylinders and `□` for the smash tensor `T`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6.
Catalogue: ht-con-mapping-cylinder-factorization-of-v-w-and-the-generating-set. -/
def generatingSetK : MorphismProperty (OrthogonalGSpectrum.{0} G) := fun _ _ f =>
  generatingOn Set.univ (generatingAcyclicCofibrations G) f ∨ ∃ (n m : ℕ) (ρ : OrthRep G n)
    (σ : OrthRep G m) (τ : OrthRep G (n + m)) (S : Based G) (e : S.right.obj.V ≃ₜ 𝕊 m)
    (L : LambdaMap ρ σ τ S e) (M : MappingCylinder T ε L.hom) (A' B' : Based G)
    (i : A' ⟶ B') (_ : generatingCofibrations G i) (sq : T.functor.flip.PushoutObjObj i M.k),
    Arrow.mk sq.ι = Arrow.mk f

end OrthogonalGSpectrum

namespace ContAction.Based
variable {G : Type} [Group G] [TopologicalSpace G] {C : Type*} [Category C]
  (tensor : C ⥤ Based G ⥤ C) (ε : tensor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 C)

variable (G) in
/-- `S⁰ → I`, `I` based at `1`: the non-base point goes to `0` (the cone `CE = E ∧ I` on it).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.2(iii).
Catalogue: ht-def-generating-cofibration. -/
def zeroToInterval : addBasepoint.obj (point G) ⟶ Under.mk (cylinderEnd G 1) :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨Sum.elim (fun _ => ULift.up 0)
    fun _ => ULift.up 1, continuous_const.sumElim continuous_const⟩,
      fun _ => TopCat.ext fun x => by rcases x with _ | _ <;> rfl⟩) rfl

/-- Generating q-cofibrations `E → CE = E ∧ I` (`E ≅ E ∧ S⁰`), `E` a (generalized) sphere in `S`,
for a tensoring `X ∧ A` of `C` over based `G`-spaces: each `X ∧ -` preserves the initial object
(`X ∧ ∗ = ∗`, the empty colimit), with unit `ε : X ∧ S⁰ ≅ X`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.2(iii).
Catalogue: ht-def-generating-cofibration. -/
@[nolint unusedArguments]
def generatingQCofibrationsOf [∀ X, PreservesColimit (Functor.empty.{0} (Based G)) (tensor.obj X)]
    (S : ObjectProperty C) : MorphismProperty C :=
  MorphismProperty.ofHoms fun E : S.FullSubcategory =>
    ε.inv.app E.obj ≫ (tensor.obj E.obj).map (zeroToInterval G)

/-- Generating acyclic q-cofibrations `i₀ : CE → CE ∧ I₊`, `E` a (generalized) sphere in `S`,
for a tensoring as in `generatingQCofibrationsOf` (each `X ∧ -` preserves the initial object).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.2(iv).
Catalogue: ht-def-generating-acyclic-cofibration. -/
@[nolint unusedArguments]
def generatingAcyclicQCofibrationsOf
    [∀ X, PreservesColimit (Functor.empty.{0} (Based G)) (tensor.obj X)]
    (S : ObjectProperty C) : MorphismProperty C :=
  MorphismProperty.ofHoms fun E : S.FullSubcategory =>
    ε.inv.app ((tensor.obj E.obj).obj (Under.mk (cylinderEnd G 1))) ≫
      (tensor.obj _).map (addBasepoint.map (cylinderEnd G 0))

end ContAction.Based

namespace CoordinateFree.GPrespectrum
universe w u v
variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- `π^H_q(X) = colim_{W ⊇ T} [S^{W-T} ∧ S^{max q 0}, X_W]^H`, `T ⊆ U^G` of dimension
`max (-q) 0` (`T = 0` for `q ≥ 0`, `T = ℝ^{-q}` for `q < 0`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 3.2 (Chapter III, §3).
See more: Schwede, Global homotopy theory, (3.1.11).
Catalogue: ht-def-equivariant-stable-homotopy-groups. -/
@[nolint unusedArguments]
def stableHomotopyGroup (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G) (q : ℤ)
    (T : 𝒰.indexingSet) (_hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (_hq : Module.finrank ℝ T.1 = (-q).toNat) : Type _ :=
  X.homotopyGroup H T q.toNat

/-- `π^H_q(X)`, `q ∈ ℤ`, is an abelian group: the group of `homotopyGroup` on the frame
`(T, max q 0)`, by cases on `q.toNat` (`0`: `q ≤ 0`; `1`: `q = 1`; `n + 2`: `q ≥ 2`). One instance
path in every degree; the sum at `q = n + 1` is that of `homotopyGroup` on `(T, n + 1)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 3.2 (Chapter III, §3).
Catalogue: ht-def-equivariant-stable-homotopy-groups. -/
noncomputable instance instAddCommGroupStableHomotopyGroup (X : GPrespectrum.{w, u, v} 𝒰)
    (H : Subgroup G) (q : ℤ) (T : 𝒰.indexingSet) (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (hq : Module.finrank ℝ T.1 = (-q).toNat) :
    AddCommGroup (X.stableHomotopyGroup H q T hT hq) :=
  Nat.casesOn (motive := fun k => AddCommGroup (X.homotopyGroup H T k)) q.toNat
    instAddCommGroupHomotopyGroupZero fun k =>
      { instAddGroupHomotopyGroup with
        add_comm := Nat.casesOn (motive := fun k => ∀ a b : X.homotopyGroup H T (k + 1),
            a + b = b + a) k
          instAddCommGroupHomotopyGroupOne.add_comm
          fun n => (instAddCommGroupHomotopyGroup (n := n)).add_comm }

/-- `π∗`-isomorphisms: `f_* : π^H_q(X) → π^H_q(Y)` bijective for all closed `H`, all `q ∈ ℤ`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 3.2 (π∗-isomorphism
clause), Chapter III, §3.
Catalogue: ht-def-stable-equivalence-isomorphism-of-spectra. -/
def piStarIsomorphisms : MorphismProperty (GPrespectrum.{w, u, v} 𝒰) := fun X Y f =>
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ (q : ℤ) (T : 𝒰.indexingSet) hT hq,
    Function.Bijective (StableClasses.map f :
      X.stableHomotopyGroup H q T hT hq → Y.stableHomotopyGroup H q T hT hq)

end CoordinateFree.GPrespectrum

/-- `π∗`-isomorphisms of orthogonal `G`-spectra: those of the underlying `G`-prespectra.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 3.2 (π∗-isomorphism
clause), Chapter III, §3.
Catalogue: ht-def-stable-equivalence-isomorphism-of-spectra. -/
def OrthogonalGSpectrum.piStarIsomorphisms {G U : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
    (F : OrthogonalGSpectrum.PrespectrumForget 𝒰) : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  MorphismProperty.inverseImage GPrespectrum.piStarIsomorphisms F.functor
