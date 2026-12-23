import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer

universe u v w

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]

/-- `[X, Y]_G`: the maps `X → Y` in the homotopy category `Ho GC`, Mathlib's localization of `C` at
its weak equivalences (for `GC` with the stable model structure, the `G`-equivalences).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose.
Catalogue: ht-not-notation-x-y-g-for-maps-in-the-stable-homotopy-category. -/
abbrev HoHom (X Y : C) : Type _ := (weakEquivalences C).Q.obj X ⟶ (weakEquivalences C).Q.obj Y

variable {D : Type w} [Category D] (smash : D ⥤ C ⥤ C) (E : D)

/-- The `E`-equivalences: maps `f : X → Y` with `id ∧ f : E ∧ X → E ∧ Y` a weak equivalence
(a `G`-equivalence), `E ∧ -` being `smash.obj E`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.2(i)
(Chapter IV).
Catalogue: ht-def-f-local-equivalence-bousfield-localization. -/
def smashEquivalences : MorphismProperty C :=
  (weakEquivalences C).inverseImage (smash.obj E)

/-- `Z` is `E`-local: `f* : [Y, Z]_G → [X, Z]_G` is a bijection for every `E`-equivalence
`f : X → Y`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.2(iii)
(Chapter IV).
Catalogue: ht-def-local-object-bousfield-localization. -/
def IsSmashLocal (Z : C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), smashEquivalences smash E f →
    Function.Bijective fun g : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z =>
      (weakEquivalences C).Q.map f ≫ g

/-- `l : X → Y` is an `E`-localization of `X`: an `E`-equivalence to an `E`-local object.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.2(iv)
(Chapter IV).
Catalogue: ht-def-bousfield-localization-5. -/
def IsSmashLocalization {X Y : C} (l : X ⟶ Y) : Prop :=
  smashEquivalences smash E l ∧ IsSmashLocal smash E Y

end HomotopicalAlgebra

namespace ContAction

section Subgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [CategoryWithWeakEquivalences TopCat.{u}]

/-- The `H`-equivalences: `G`-maps that are weak equivalences of `H`-spaces after restricting the
action along `H ↪ G` (`f^K` a weak equivalence for every closed subgroup `K` of `H`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose.
Catalogue: ht-def-h-equivalence. -/
def subgroupEquivalences (H : ClosedSubgroup G) : MorphismProperty (ContAction TopCat.{u} G) :=
  (familyWeakEquivalences TopCat.{u} H.toSubgroup Set.univ).inverseImage
    (res TopCat.{u} ⟨H.toSubgroup.subtype, continuous_subtype_val⟩)

end Subgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]
  (F : Set (ClosedSubgroup G)) (E : ContAction TopCat.{u} G)
  (hE : IsUniversalSpace TopCat.{u} G F E)

/-- `ẼF`: for a universal space `E = EF` of the family `F`, the cofibre of `EF₊ → S⁰`, i.e. the
unreduced suspension `collapseCofiber G E`, based at the pole `1`. `(ẼF)^H` is `S⁰` for `H ∉ F`
and contractible for `H ∈ F`; `Ẽ∅ = S⁰`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose.
See more: Greenlees–May, Equivariant stable homotopy theory (handbook), §3, unnumbered, prose.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §9, unnumbered, p. 103.
Catalogue: ht-con-the-cofibre-of-e-s. -/
@[nolint unusedArguments]
def familyCofiber (_hE : IsUniversalSpace TopCat.{u} G F E) : Based G :=
  collapseCofiber G E

/-- `η : S⁰ → ẼF`, induced by the inclusion of the poles: the basepoint of `S⁰ = ∗₊` goes to the
basepoint of `ẼF`, the other point to the pole `0` (the class of `.inr false`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose.
See more: Greenlees–May, Equivariant stable homotopy theory (handbook), §3, unnumbered, prose.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §9, unnumbered, p. 103.
Catalogue: ht-con-the-cofibre-of-e-s. -/
def familyCofiber.unit : addBasepoint.obj (point G) ⟶ familyCofiber F E hE :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨Sum.elim
      (fun _ => (Quot.mk _ (.inr false) : (familyCofiber F E hE).right.obj.V))
      fun _ => Quot.mk _ (.inr true), continuous_const.sumElim continuous_const⟩,
    fun _ => TopCat.ext fun x => by rcases x with _ | _ <;> rfl⟩) rfl

namespace Based

variable {C : Type*} [Category C] [CategoryWithWeakEquivalences C] (T : C ⥤ Based G ⥤ C)

/-- The `F'`-equivalences (`F'` the cofamily of `F`): the `ẼF`-equivalences, maps `f` with
`X ∧ ẼF → Y ∧ ẼF` a `G`-equivalence, for `GC` tensored over based `G`-spaces by `T`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.12(i)
(Chapter IV).
Catalogue: ht-def-f-equivalence-2. -/
def cofamilyEquivalences : MorphismProperty C :=
  smashEquivalences T.flip (familyCofiber F E hE)

/-- `X` is an `F'`-object: `λ : X ≅ X ∧ S⁰ → X ∧ ẼF`, induced by `η : S⁰ → ẼF`, is a
`G`-equivalence (`ε : X ∧ S⁰ ≅ X` the unit of the tensoring `T`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.12(ii)
(Chapter IV).
Catalogue: ht-def-f-object-2. -/
def IsCofamilyObject (ε : T.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 C) (X : C) : Prop :=
  weakEquivalences C (ε.inv.app X ≫ (T.obj X).map (familyCofiber.unit F E hE))

end Based

end ContAction

namespace OrthogonalGSpectrum

section Subgroup

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The `H`-equivalences of orthogonal `G`-spectra: maps `f` whose restriction `res^G_H f` along
`H ↪ G` is a weak equivalence of orthogonal `H`-spectra (the weak equivalences of `H`-spectra
are the instance parameter; for `H = G` these are the `G`-equivalences).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose.
Catalogue: ht-def-h-equivalence. -/
def subgroupEquivalences (H : ClosedSubgroup G)
    [CategoryWithWeakEquivalences (OrthogonalGSpectrum.{0} H.toSubgroup)] :
    MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  (weakEquivalences (OrthogonalGSpectrum.{0} H.toSubgroup)).inverseImage
    (restrict H.toSubgroup)

end Subgroup

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]
  (P : Set (Σ n, OrthRep G n)) (F : Set (ClosedSubgroup G))

/-- The generating `F`-cofibrations: `F_V((G/H × ∂D^n)₊ → (G/H × D^n)₊)` for `V ∈ P`, `n ≥ 0` and
`H ∈ F` only (the generating q-cofibrations restricted to the family).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose before
Theorem 6.5.
Catalogue: ht-def-f-cofibration. -/
def familyGeneratingCofibrations : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  generatingOn P ((ContAction.familyGeneratingCofibrations F).strictMap ContAction.addBasepoint)

/-- The `F`-cofibrations: retracts of relative cell complexes built from the generating
`F`-cofibrations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §6 (Chapter IV), prose before
Theorem 6.5.
Catalogue: ht-def-f-cofibration. -/
def familyCofibrations : MorphismProperty (OrthogonalGSpectrum.{0} G) :=
  MorphismProperty.retracts fun _ _ f => IsRelativeCellComplex.{0, 0}
    (fun c : {a : Arrow (OrthogonalGSpectrum.{0} G) // familyGeneratingCofibrations P F a.hom} =>
      c.1.hom) f

end OrthogonalGSpectrum

end
