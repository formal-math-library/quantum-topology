import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.GContinuity

universe u

namespace OrthogonalSpectrum

open CategoryTheory OrthogonalSpectrum.ShiftBuild

/-- The shift functor `sh_m`: the level `n` of `sh_m X` is `X_{n+m}`, on which `A ∈ O(n)` acts
as `A ⊕ 1_m` and whose structure maps are those of `X` followed by the coordinate permutation
`1 ⊕ τ_{ℝᵐ,ℝᵖ}`; the level `n` of `sh_m f` is `f_{n+m}`.
Convention: in the source the structure maps act from the left, `S^U ∧ X(W) → X(U ⊕ W)`, so its
`σ^{sh}_{U,W} = σ_{U,W⊕V}` needs no permutation; here they act from the right,
`Xₙ ∧ Sᵖ → X_{n+p}`, and `ℝᵐ` is added on the right of `ℝⁿ`, so `σ^X` lands in coordinates
`ℝⁿ ⊕ ℝᵐ ⊕ ℝᵖ` and `1 ⊕ τ_{ℝᵐ,ℝᵖ}` moves them to `ℝⁿ ⊕ ℝᵖ ⊕ ℝᵐ`, the level `(n + p) + m`.
See more: Schwede, Global homotopy theory, Construction 3.1.21, (3.1.22).
Catalogue: ht-con-shift-of-a-spectrum. -/
def shiftFunctor (m : ℕ) : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj X := ShiftBuild.shift (shiftAxioms X m)
  map f := (shiftMap_homFields m f (shiftAxioms _ m) (shiftAxioms _ m)).hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The suspension functor `- ∧ Sᵐ`: the level `n` of `X ∧ Sᵐ` is `Xₙ ∧ Sᵐ`, with `O(n)` and
the structure maps acting on the first factor; `f ∧ Sᵐ` sends `x ∧ v` to `f x ∧ v`.
See more: Schwede, Global homotopy theory, p. 238, prose before Construction 3.1.21 (case A = S^W
of Construction 3.1.19).
Catalogue: ht-con-suspension-and-loop-functor-by-a-representation-sphere. -/
def smashSphereFunctor (m : ℕ) : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj X := ShiftBuild.smashSphere (smashAxioms X m)
  map f := (smashMap_homFields m f (smashAxioms _ m) (smashAxioms _ m)).hom
  map_id X := hom_ext' (funext fun n => funext fun z => by
    induction z using Quot.ind with
    | mk q => rfl)
  map_comp f g := hom_ext' (funext fun n => funext fun z => by
    induction z using Quot.ind with
    | mk q => rfl)

/-- The natural transformation `λ^m : - ∧ Sᵐ ⟶ sh_m`: its component at `X` sends `x ∧ v` in
level `n` to the opposite structure map `σ_{n,m}(x, v) ∈ X_{n+m}`, which is
`OrthogonalSpectrum.lambda`.
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
def lambdaNatTrans (m : ℕ) : smashSphereFunctor.{u} m ⟶ shiftFunctor.{u} m where
  app X := (lambdaStatement X m (shiftAxioms X m) (smashAxioms X m)).hom
  naturality _ _ f := hom_ext' (funext fun n => funext fun z => lambdaFun_natural m f n z)

/-- The isomorphism `τ_{k,m} : sh_k (sh_m X) ≅ sh_m (sh_k X)`: in level `n` it is the action of
the coordinate permutation `1_n ⊕ τ_{ℝᵏ,ℝᵐ}` on `X_{n+k+m}`, which is `OrthogonalSpectrum.twist`
read through `n + k + m = n + (k + m) = n + m + k`; its inverse is `τ_{m,k}`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
def twistIso (X : OrthogonalSpectrum.{u}) (k m : ℕ) :
    (shiftFunctor k).obj ((shiftFunctor m).obj X) ≅ (shiftFunctor m).obj ((shiftFunctor k).obj X)
    where
  hom := (tauFun_homFields X k m (shiftAxioms X m) (shiftAxioms X k) (shiftAxioms _ k)
    (shiftAxioms _ m)).hom
  inv := (tauFun_homFields X m k (shiftAxioms X k) (shiftAxioms X m) (shiftAxioms _ m)
    (shiftAxioms _ k)).hom
  hom_inv_id := hom_ext' (funext fun n => funext fun x => tauFun_tauFun X k m n x)
  inv_hom_id := hom_ext' (funext fun n => funext fun x => tauFun_tauFun X m k n x)

section Equivariant

variable {G : Type} [Group G] [TopologicalSpace G]
  (X : OrthogonalGSpectrum.{u} G) {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The shift `sh_k` of orthogonal `G`-spectra by `ℝᵏ` with the trivial action of `G`: the
level `n` of `sh_k X` is `X_{n+k}`, on which `g` acts as on `X_{n+k}`.
See more: Schwede, Global homotopy theory, (3.1.26) and p. 243, prose after (3.1.26).
Catalogue: ht-con-shift-of-a-spectrum. -/
def shiftTrivialG (k : ℕ) : OrthogonalGSpectrum.{u} G ⥤ OrthogonalGSpectrum.{u} G :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (shiftFunctor k).mapAction G)
    fun Y n => Y.property (n + k)

/-- The shift `sh_V X` of an orthogonal `G`-spectrum `X`, `V = (ℝᵐ, ρ)` with `ρ` continuous:
the spectrum `sh_m X`, on whose level `X_{n+m}` the element `g` acts as `X(1_n ⊕ ρ g) ∘ (g · -)`,
continuously on `G × X_{n+m}`.
See more: Schwede, Global homotopy theory, printed p. 239 (pdf p. 256).
Catalogue: ht-con-diagonal-g-actions-on-x-s-v-and-sh-v-x. -/
def shiftG (hρ : Continuous ρ) : OrthogonalGSpectrum.{u} G where
  obj :=
    { V := (shiftFunctor m).obj X.obj.V
      ρ :=
        { toFun g := (shiftGAct_homFields X.obj ρ (shiftAxioms X.obj.V m) g).hom
          map_one' := hom_ext' (funext fun n => funext fun x => shiftGAct_one X.obj ρ n x)
          map_mul' g h :=
            hom_ext' (funext fun n => funext fun x => shiftGAct_mul X.obj ρ g h n x) } }
  property := continuous_shiftGAct X.obj ρ hρ X.property

/-- The suspension `X ∧ S^V` of an orthogonal `G`-spectrum `X`, `V = (ℝᵐ, ρ)` with `ρ`
continuous and `G` locally compact: the spectrum `X ∧ Sᵐ`, on which `g` acts diagonally,
`x ∧ v ↦ g x ∧ ρ(g) v`, continuously on `G × (Xₙ ∧ Sᵐ)`. Local compactness of `G` enters as
the instance argument `[LocallyCompactSpace G]`; it is not used in the construction.
See more: Schwede, Global homotopy theory, printed p. 239 (pdf p. 256).
Catalogue: ht-con-diagonal-g-actions-on-x-s-v-and-sh-v-x. -/
def smashG [LocallyCompactSpace G] (hρ : Continuous ρ) : OrthogonalGSpectrum.{u} G where
  obj :=
    { V := (smashSphereFunctor m).obj X.obj.V
      ρ :=
        { toFun g := (smashGAct_homFields X.obj ρ (smashAxioms X.obj.V m) g).hom
          map_one' := hom_ext' (funext fun n => funext fun z => smashGAct_one X.obj ρ n z)
          map_mul' g h :=
            hom_ext' (funext fun n => funext fun z => smashGAct_mul X.obj ρ g h n z) } }
  property := continuous_smashGAct X.obj ρ hρ X.property

/-- The morphism `λ^V_X : X ∧ S^V ⟶ sh_V X` of orthogonal `G`-spectra: the component of `λ^m`
at the underlying spectrum, which commutes with the actions of `G`. Local compactness of `G`
enters as the instance argument `[LocallyCompactSpace G]`; it is not used in the construction.
See more: Schwede, Global homotopy theory, printed p. 239 (pdf p. 256).
Catalogue: ht-con-diagonal-g-actions-on-x-s-v-and-sh-v-x. -/
def lambdaG [LocallyCompactSpace G] (hρ : Continuous ρ) : smashG X ρ hρ ⟶ shiftG X ρ hρ :=
  ObjectProperty.homMk
    { hom := (lambdaNatTrans m).app X.obj.V
      comm g := hom_ext' (funext fun n => funext fun z => lambdaGStatement X.obj ρ g n z) }

/-- The isomorphism `τ_{k,V} : sh_k (sh_V X) ≅ sh_V (sh_k X)` of orthogonal `G`-spectra, `ℝᵏ`
with the trivial action: `τ_{k,m}` of the underlying spectrum, which commutes with the actions
of `G`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
def twistG (hρ : Continuous ρ) (k : ℕ) :
    (shiftTrivialG k).obj (shiftG X ρ hρ) ≅ shiftG ((shiftTrivialG k).obj X) ρ hρ :=
  ObjectProperty.isoMk _ (Action.mkIso (twistIso X.obj.V k m) fun g =>
    hom_ext' (funext fun n => funext fun x => twistGStatement X.obj ρ k g n x))

end Equivariant

end OrthogonalSpectrum
