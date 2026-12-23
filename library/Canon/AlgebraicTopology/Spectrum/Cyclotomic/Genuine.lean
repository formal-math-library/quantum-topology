import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints

universe u

open CategoryTheory

noncomputable section

namespace OrthogonalSpectrum

/-- The geometric fixed points `Φ^{C_n}_U : TSp^O ⥤ (T/C_n)Sp^O ≃ TSp^O` for the complete
`T`-universe `U`, `n ≥ 1`, as a family of functors with: `Φ^{C_1}_U ≅ id`; natural
`F`-equivalences `μ : Φ^{C_n}_U ∘ Φ^{C_m}_U ⟶ Φ^{C_mn}_U`, unital and associative; each
`Φ^{C_n}_U` preserving `F`-equivalences (Proposition II.2.12, so the family descends to the
`N>0`-action on `TSp^F`, p. 47); and for `C_n ⊆ T` the natural zig-zag
`Φ^{C_n} X → M X ← Φ^{C_n}_U X` of stable equivalences of underlying orthogonal spectra to the
classical geometric fixed points of Definition II.2.3.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
structure CyclotomicGeometricFixedPoints where
  /-- `Φ^{C_n}_U`, the residual `T/C_n`-action made a `T`-action through `z ↦ zⁿ`. -/
  obj : ℕ+ → (CircleSpectrum.{u} ⥤ CircleSpectrum.{u})
  /-- The canonical map `Φ^{C_n}_U (Φ^{C_m}_U X) ⟶ Φ^{C_mn}_U X`. -/
  μ (m n : ℕ+) : obj m ⋙ obj n ⟶ obj (m * n)
  /-- `Φ^{C_1}_U ≅ id` (the only `V ∈ U` with `V^{C_1} = 0` is `0`). -/
  unitIso : obj 1 ≅ 𝟭 _
  /-- Each `μ` is an `F`-equivalence. -/
  μ_fEquivalence (m n : ℕ+) (X : CircleSpectrum.{u}) : fEquivalence ((μ m n).app X)
  /-- Each `Φ^{C_n}_U` takes `F`-equivalences to `F`-equivalences (Proposition II.2.12; by
  inverting `F`-equivalences this gives the action of `N>0` on `TSp^F`, p. 47). -/
  map_fEquivalence (n : ℕ+) {X Y : CircleSpectrum.{u}} (f : X ⟶ Y) :
    fEquivalence f → fEquivalence ((obj n).map f)
  /-- Left unitality of `μ`. -/
  μ_one_left (n : ℕ+) (X : CircleSpectrum.{u}) :
    (obj n).map (unitIso.inv.app X) ≫ (μ 1 n).app X = eqToHom (by rw [one_mul]; rfl)
  /-- Right unitality of `μ`. -/
  μ_one_right (n : ℕ+) (X : CircleSpectrum.{u}) :
    unitIso.inv.app ((obj n).obj X) ≫ (μ n 1).app X = eqToHom (by rw [mul_one]; rfl)
  /-- Associativity of `μ`. -/
  μ_assoc (l m n : ℕ+) (X : CircleSpectrum.{u}) :
    (obj n).map ((μ l m).app X) ≫ (μ (l * m) n).app X =
      (μ m n).app ((obj l).obj X) ≫ (μ l (m * n)).app X ≫ eqToHom (by rw [mul_assoc])
  /-- Lemma II.2.11: a zig-zag of natural stable equivalences to the classical `Φ^{C_n}`. -/
  comparison (n : ℕ+) (H : Subgroup Circle) [Finite H] (hH : ∀ z, z ∈ H ↔ z ^ (n : ℕ) = 1)
      (Ψ : GeometricFixedPoints.{u} H) :
    ∃ (M : CircleSpectrum.{u} ⥤ OrthogonalSpectrum.{u})
      (a : ObjectProperty.ι _ ⋙ Action.res _ H.subtype ⋙ Ψ.functor ⟶ M)
      (b : obj n ⋙ ObjectProperty.ι _ ⋙ Action.forget _ Circle ⟶ M),
      ∀ X, stableEquivalences (a.app X) ∧ stableEquivalences (b.app X)

/-- An *orthogonal cyclotomic spectrum*: an orthogonal `T`-spectrum `X` with `F`-equivalences
`Φ_n : Φ^{C_n}_U X ⟶ X` for all `n ≥ 1` such that `Φ_n ∘ Φ^{C_n}_U(Φ_m) = Φ_{mn} ∘ μ`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
structure OrthogonalCyclotomicSpectrum (Φ : CyclotomicGeometricFixedPoints.{u}) where
  /-- The underlying orthogonal `T`-spectrum. -/
  X : CircleSpectrum.{u}
  /-- The structure map `Φ_n : Φ^{C_n}_U X ⟶ X`. -/
  frob (n : ℕ+) : (Φ.obj n).obj X ⟶ X
  /-- Each `Φ_n` is an `F`-equivalence. -/
  frob_fEquivalence (n : ℕ+) : fEquivalence (frob n)
  /-- The square of Definition II.3.6 commutes. -/
  frob_comm (m n : ℕ+) : (Φ.obj n).map (frob m) ≫ frob n = (Φ.μ m n).app X ≫ frob (m * n)

namespace OrthogonalCyclotomicSpectrum

variable {Φ : CyclotomicGeometricFixedPoints.{u}}

/-- A map of orthogonal cyclotomic spectra: a map `f` of orthogonal `T`-spectra with
`f ∘ Φ_n = Φ_n ∘ Φ^{C_n}_U(f)` for all `n ≥ 1`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
@[ext]
structure Hom (A B : OrthogonalCyclotomicSpectrum Φ) where
  /-- The underlying map of orthogonal `T`-spectra. -/
  hom : A.X ⟶ B.X
  /-- Compatibility with the structure maps. -/
  comm (n : ℕ+) : (Φ.obj n).map hom ≫ B.frob n = A.frob n ≫ hom

/-- The category `CycSp^O` of orthogonal cyclotomic spectra.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
instance : Category (OrthogonalCyclotomicSpectrum Φ) where
  Hom := Hom
  id A := ⟨𝟙 A.X, fun n => by rw [(Φ.obj n).map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n => by
    rw [(Φ.obj n).map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying map of a composite is the composite of the underlying maps.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
@[simp]
theorem comp_hom {A B C : OrthogonalCyclotomicSpectrum Φ} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g :=
  rfl

variable (Φ) in
/-- The *equivalences* of orthogonal cyclotomic spectra: the maps whose underlying map of
orthogonal `T`-spectra is an `F`-equivalence.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.3.6.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
def equivalences : MorphismProperty (OrthogonalCyclotomicSpectrum Φ) :=
  fun _ _ f => fEquivalence (Hom.hom f)

end OrthogonalCyclotomicSpectrum

/-- The ∞-category `CycSp^gen` of genuine cyclotomic spectra: `N(CycSp^O)` with the equivalences
of orthogonal cyclotomic spectra inverted.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 5, prose.
Catalogue: ht-def-genuine-cyclotomic-spectra. -/
abbrev GenuineCyclotomicSpectra (Φ : CyclotomicGeometricFixedPoints.{u}) :=
  SSet.NerveLocalization (OrthogonalCyclotomicSpectrum Φ)
    (OrthogonalCyclotomicSpectrum.equivalences Φ)

end OrthogonalSpectrum
