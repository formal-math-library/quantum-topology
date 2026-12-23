import Canon.AlgebraicTopology.Spectrum.Thom.RLine

universe u v

open CategoryTheory Simplicial SSet

noncomputable section

namespace SSet

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits

/-- *restriction of cocones* along `φ : K' ⟶ K`. A cocone under `p : K ⟶ C` (an apex `x`
and legs `K ⟶ C^{Δ¹}` from `p` to the constant diagram at `x`) gives the cocone under
`q = φ ≫ p` with the same apex and the legs precomposed with `φ`: a map `C^{p/} ⟶ C^{q/}` of
cocone quasi-categories.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.20.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
def coconeRestrict {K' K C : SSet.{u}} (φ : K' ⟶ K) {p : K ⟶ C} {q : K' ⟶ C}
    (h : φ ≫ p = q) : coconeSpace p ⟶ coconeSpace q :=
  pullback.map _ _ _ _ ((pre φ).app _) (𝟙 C) ((pre φ).app _ ⊗ₘ (pre φ).app _)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd] <;>
        exact (pre φ).naturality _)
    (by
      subst h
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd, Category.id_comp, curry_pre_app, whiskerRight_snd_assoc]
      rw [const_comp]
      congr 1)

end SSet

namespace CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- The *Thom `R`-module spectrum* of a bundle of `R`-lines `f : X^op ⟶ R-line`: a colimit cocone
under the composite `X^op ⟶ R-line ⟶ R-mod` of `f` with the inclusion `i` of `R`-lines into
`R`-modules, i.e. a left Kan extension `p_!(i ∘ f)` along `p : X^op ⟶ ∗`. Its apex is
`Mf` (`ThomSpectrum.pt`); being a colimit means the cocone is an initial vertex of the
quasi-category of cocones.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.20.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 3.13.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §3.4,
prose, equation (3.14).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 4, prose, below diagram.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equation (1.18), p. 5.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
structure ThomSpectrum {X : SSet} (f : 𝓜.LineBundle X) where
  /-- A cocone under `X^op ⟶ R-line ⟶ R-mod`: an apex and legs from the fibres of `f`. -/
  cocone : (coconeSpace (LineBundle.toBundle f)) _⦋0⦌
  /-- The cocone is a colimit: an initial vertex of the cocone quasi-category. -/
  isColimit : IsColimitCocone cocone

variable {𝓜} in
/-- The Thom `R`-module spectrum `Mf`, an object of `R`-mod: the apex of the colimit cocone.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.20.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 3.13.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §3.4,
prose, equation (3.14).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 4, prose, below diagram.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equation (1.18), p. 5.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
def ThomSpectrum.pt {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f) :
    𝓜.carrier _⦋0⦌ :=
  coconeApex M.cocone

variable {𝓜} in
/-- The *action of the Thom spectrum on a map* `g : Y ⟶ X` over `R`-line (`g^op ≫ f = f'`,
`g^op = opFunctor.map g`): for Thom spectra `M'` of `f'` and `M` of `f`, the mapping space, in the
cocone quasi-category of `f'`, from `M'` to the restriction of `M` along `g^op`
(`coconeRestrict`). Its points are the induced edges `Mf' ⟶ Mf` of `R`-mod under the cocones;
it is contractible because `M'` is initial, so `M(g)` is determined up to contractible choice.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.20.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
def ThomSpectrum.map {X Y : SSet} (g : Y ⟶ X) {f : 𝓜.LineBundle X} {f' : 𝓜.LineBundle Y}
    (hg : opFunctor.map g ≫ f = f') (M' : 𝓜.ThomSpectrum f') (M : 𝓜.ThomSpectrum f) : SSet :=
  homSpace (coconeSpace (LineBundle.toBundle f')) M'.cocone
    ((coconeRestrict (opFunctor.map g) (by subst hg; exact (Category.assoc _ _ _).symm)).app _
      M.cocone)

/-- The `R`-module attached by a self-map `k : BGL₁R ⟶ BGL₁R` (here `R-line ⟶ R-line`) to a space
`f : X ⟶ BGL₁R` over `BGL₁R` (here `f : X^op ⟶ R-line`): a colimit of the composite
`X^op ⟶ R-line ⟶ R-line ⟶ R-mod` of `f`, `k` and the inclusion, i.e. the Thom spectrum of `f ≫ k`
(display (3.22)); for `k` the identity it is `Mf`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
Remark 3.21, equation (3.22).
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
abbrev ThomSpectrumAlong (k : (𝓜.lines : SSet) ⟶ (𝓜.lines : SSet)) {X : SSet}
    (f : 𝓜.LineBundle X) : Type _ :=
  𝓜.ThomSpectrum (f ≫ k)

variable {𝓜} in
/-- The action of the construction (3.22) along `k` on a map `g : Y ⟶ X` over `R`-line
(`g^op ≫ f = f'`): postcomposition with `k` is a functor on spaces over `R`-line, so `g` is also a
map from `f' ≫ k` to `f ≫ k` over `R`-line (`g^op ≫ (f ≫ k) = f' ≫ k`), and the action is that of
the Thom spectrum (`ThomSpectrum.map`) on it.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
Remark 3.21, equation (3.22).
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
def ThomSpectrumAlong.map (k : (𝓜.lines : SSet) ⟶ (𝓜.lines : SSet)) {X Y : SSet} (g : Y ⟶ X)
    {f : 𝓜.LineBundle X} {f' : 𝓜.LineBundle Y} (hg : opFunctor.map g ≫ f = f')
    (M' : 𝓜.ThomSpectrumAlong k f') (M : 𝓜.ThomSpectrumAlong k f) : SSet :=
  ThomSpectrum.map g (by rw [← Category.assoc, hg]) M' M

/-- A *suspension datum* for `R` in the stable ∞-category `R`-mod: vertices `Σ^n R` for `n ∈ ℤ`,
with `Σ^0 R = R` and each `Σ^{n+1} R` a suspension of `Σ^n R`, the corner `y` of a pushout square
`τ₁ : g ∘ f'' = h`, `τ₂ : f ∘ g'' = h` with `x'' = Σ^n R` whose corners `x` and `y''` are zero
objects (`IsZeroVertex`, `IsPushoutSquare`). Suspensions are unique up to equivalence; the datum
fixes a choice, as the source does by writing `Σ^n R`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.27.
Catalogue: ht-def-twisted-r-cohomology. -/
structure Suspensions where
  /-- The vertex `Σ^n R` of `R`-mod. -/
  obj : ℤ → 𝓜.carrier _⦋0⦌
  /-- `Σ^0 R = R`. -/
  obj_zero : obj 0 = 𝓜.unit
  /-- `Σ^{n+1} R` is a suspension of `Σ^n R`: a pushout of `0 ⟵ Σ^n R ⟶ 0'`. -/
  isSuspension (n : ℤ) : ∃ (x y'' : 𝓜.carrier _⦋0⦌) (f'' : Edge (obj n) y'')
    (g : Edge y'' (obj (n + 1))) (g'' : Edge (obj n) x) (f : Edge x (obj (n + 1)))
    (h : Edge (obj n) (obj (n + 1))) (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h),
    IsZeroVertex 𝓜.carrier x ∧ IsZeroVertex 𝓜.carrier y'' ∧ IsPushoutSquare τ₁ τ₂

variable {𝓜} in
/-- The *`f`-twisted `R`-homology* `R_f(X) = Map_R(R, Mf)` of `X`, as the mapping space of `R`-mod
from `R` to the Thom spectrum `Mf` (the infinite loop space of the mapping spectrum, `≃ Ω∞Mf`);
its `π_n` is `R_{f,n}(X) = π_n Mf` for `n ≥ 0`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.27.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equations (1.9)-(1.10), p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted cohomology).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted homology).
Catalogue: ht-def-twisted-r-cohomology. -/
def ThomSpectrum.twistedHomology {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f) : SSet :=
  homSpace 𝓜.carrier 𝓜.unit M.pt

variable {𝓜} in
/-- The *`f`-twisted `R`-cohomology* `R^f(X) = Map_R(Mf, R)` of `X`, as the mapping space of
`R`-mod from the Thom spectrum `Mf` to `R` (the infinite loop space of the mapping spectrum); its
`π_0` is `R^0_f(X)` and its `π_n` is `R^{-n}_f(X)` for `n ≥ 0`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.27.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equations (1.9)-(1.10), p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted cohomology).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted homology).
Catalogue: ht-def-twisted-r-cohomology. -/
def ThomSpectrum.twistedCohomology {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f) :
    SSet :=
  homSpace 𝓜.carrier M.pt 𝓜.unit

variable {𝓜} in
/-- The `n`-th space of the *`f`-twisted `R`-homology* spectrum `R_f(X)`, for a suspension datum
`S` of `R`: the mapping space `Map_R(Σ^n R, Mf)` of `R`-mod, for every `n ∈ ℤ`; its `π_0` is
`R_{f,n}(X) = π_0 map_R(Σ^n R, Mf) ≅ π_n Mf` (negative `n` included).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.27.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equations (1.9)-(1.10), p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted homology).
Catalogue: ht-def-twisted-r-cohomology. -/
def ThomSpectrum.twistedHomologyDeg {X : SSet} {f : 𝓜.LineBundle X} (S : 𝓜.Suspensions)
    (M : 𝓜.ThomSpectrum f) (n : ℤ) : SSet :=
  homSpace 𝓜.carrier (S.obj n) M.pt

variable {𝓜} in
/-- The `n`-th space of the *`f`-twisted `R`-cohomology* spectrum `R^f(X)`, for a suspension
datum `S` of `R`: the mapping space `Map_R(Mf, Σ^n R)` of `R`-mod, for every `n ∈ ℤ`; its `π_0` is
`R^n_f(X) = π_0 map_R(Mf, Σ^n R)` (positive `n` included).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.27.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
equations (1.9)-(1.10), p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 7, prose (twisted cohomology).
Catalogue: ht-def-twisted-r-cohomology. -/
def ThomSpectrum.twistedCohomologyDeg {X : SSet} {f : 𝓜.LineBundle X} (S : 𝓜.Suspensions)
    (M : 𝓜.ThomSpectrum f) (n : ℤ) : SSet :=
  homSpace 𝓜.carrier M.pt (S.obj n)

end CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory
