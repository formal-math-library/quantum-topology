/-
Godement's resolution of a presheaf of rational vector spaces.
-/
import Canon.FurtherNotions.DeligneWeight.DiscontinuousSections
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Topology.Sheaves.Abelian

/-!
# Godement's resolution

The discontinuous sections of a presheaf `F` of rational vector spaces, the families of germs of
`F`, form a flabby sheaf `G F`, and `F` maps to it.  So `G F → G (G F) → …` is a flabby resolution
of the sheaf associated with `F`.  It is functorial, also along continuous maps.  Its global
sections give the cohomology of a space with coefficients in a presheaf or in a complex of these.

## Main definitions

* `ComparisonTheorems.DeligneWeight.godementCoboundary F n`: the maps of Godement's resolution of `F`,
  between the sheaves `godement F n`.
* `ComparisonTheorems.DeligneWeight.DerivedSections A`: the total complex `RΓ(X, A)` of the global
  sections of the resolutions of a complex `A` of presheaves, with `DerivedSections.coboundary`.
* `ComparisonTheorems.DeligneWeight.DerivedSections.truncation K m`: the canonical truncation `τ≤m K` of a
  complex `K` of presheaves.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X Y : TopCat.{0}}

/-- The map `F → G F`, which sends a section to its germs. -/
def toDiscontinuous (F : RationalPresheaf X) : F ⟶ discontinuous F where
  app U := ModuleCat.ofHom (LinearMap.pi fun x => (F.germ U.unop x.1 x.2).hom)
  naturality U V i := by
    ext s
    exact funext fun x => F.germ_res_apply i.unop x.1 x.2 s

/-- The map `G F → G F'` of a map of presheaves, applied to each germ. -/
def discontinuousMap {F F' : RationalPresheaf X} (φ : F ⟶ F') :
    discontinuous F ⟶ discontinuous F' where
  app U := ModuleCat.ofHom
    (LinearMap.pi fun x => ((stalkFunctor _ x.1).map φ).hom ∘ₗ LinearMap.proj x)

/-- The pull-back of discontinuous sections along a continuous map `f`: its germ at `x` comes from
the one at `f x`. -/
def discontinuousPullback (f : X ⟶ Y) (F : RationalPresheaf X) :
    discontinuous (f _* F) ⟶ f _* discontinuous F where
  app V := ModuleCat.ofHom (LinearMap.pi fun x =>
    (F.stalkPushforward _ f x.1).hom ∘ₗ LinearMap.proj (⟨f x.1, x.2⟩ : Subtype _))

/-- The coboundary of Godement's resolution, the alternating sum of the `n + 1` maps that pass to
germs at one of the steps. -/
def godementCoboundary (F : RationalPresheaf X) : ∀ n, godement F n ⟶ godement F (n + 1)
  | 0 => toDiscontinuous F
  | n + 1 => toDiscontinuous (discontinuous (godement F n)) -
      discontinuousMap (godementCoboundary F n)

/-- The map of resolutions of a map of presheaves. -/
def godementMap {F F' : RationalPresheaf X} (φ : F ⟶ F') : ∀ n, godement F n ⟶ godement F' n
  | 0 => φ
  | n + 1 => discontinuousMap (godementMap φ n)

/-- The pull-back of resolutions along a continuous map. -/
def godementPullback (f : X ⟶ Y) (F : RationalPresheaf X) :
    ∀ n, godement (f _* F) n ⟶ f _* godement F n
  | 0 => 𝟙 _
  | n + 1 => discontinuousMap (godementPullback f F n) ≫ discontinuousPullback f (godement F n)

/-- The cochains of the complex `RΓ(X, A)`, for a complex `A` of presheaves: the global sections of
the sheaves of Godement's resolutions, one for each step `b` and each term `A q`. -/
abbrev DerivedSections (A : ℕ → RationalPresheaf X) : Type :=
  ∀ b q : ℕ, (godement (A q) (b + 1)).obj (op ⊤)

namespace DerivedSections

variable {A : ℕ → RationalPresheaf X} (d : ∀ q, A q ⟶ A (q + 1))

/-- The coboundary of `A`, on the global sections of the resolutions. -/
def coefficientCoboundary (b q : ℕ) :
    (godement (A q) (b + 1)).obj (op ⊤) →ₗ[ℚ] (godement (A (q + 1)) (b + 1)).obj (op ⊤) :=
  ((godementMap (d q) (b + 1)).app (op ⊤)).hom

/-- The **derived global sections** `RΓ(X, A)` of a complex `A` of presheaves with the coboundary
`d`: the total complex of the double complex of the global sections of Godement's resolutions of the
terms of `A`.  Its cohomology is that of `X` with coefficients in `A`.

See more: decataldo-migliorini-decomposition p.10
Convention: the cochains of all degrees are taken together; in the step `b` and the term `A q` the degree is `b + q`. -/
def coboundary : DerivedSections A →ₗ[ℚ] DerivedSections A :=
  LinearMap.pi fun b => LinearMap.pi fun q =>
    (match q with
      | 0 => 0
      | q + 1 => coefficientCoboundary d b q ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj b) +
    (-1 : ℚ) ^ q • (match b with
      | 0 => 0
      | b + 1 => ((godementCoboundary (A q) (b + 1)).app (op ⊤)).hom ∘ₗ
          LinearMap.proj q ∘ₗ LinearMap.proj b)

/-- The map `RΓ(X, A) → RΓ(X, B)` of a map of complexes, which is applied to each term. -/
def map {B : ℕ → RationalPresheaf X} (φ : ∀ q, A q ⟶ B q) :
    DerivedSections A →ₗ[ℚ] DerivedSections B :=
  LinearMap.pi fun b => LinearMap.pi fun q =>
    ((godementMap (φ q) (b + 1)).app (op ⊤)).hom ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj b

variable (K : CochainComplex (RationalPresheaf X) ℕ) (m : ℤ)

/-- The sections of the terms of the canonical truncation `τ≤m K`: those of `K q` for `q < m`, those
that the differential kills for `q = m`, and zero for `q > m`. -/
def truncatedSections (q : ℕ) (U : (Opens X)ᵒᵖ) : Submodule ℚ ((K.X q).obj U) where
  carrier := {s | (m < q → s = 0) ∧ (m = q → (K.d q (q + 1)).app U s = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => map_zero ((K.d q (q + 1)).app U).hom⟩
  add_mem' hs ht := ⟨fun h => by rw [hs.1 h, ht.1 h, add_zero], fun h =>
    (map_add ((K.d q (q + 1)).app U).hom _ _).trans (by rw [hs.2 h, ht.2 h, add_zero])⟩
  smul_mem' a s hs := ⟨fun h => by rw [hs.1 h, smul_zero], fun h =>
    (map_smul ((K.d q (q + 1)).app U).hom a s).trans (by rw [hs.2 h, smul_zero])⟩

/-- The terms of the canonical truncation `τ≤m K`. -/
def truncatedTerm (q : ℕ) : RationalPresheaf X where
  obj U := ModuleCat.of ℚ (truncatedSections K m q U)
  map i := ModuleCat.ofHom (((K.X q).map i).hom.restrict fun s hs =>
    ⟨fun h => (congrArg _ (hs.1 h)).trans (map_zero ((K.X q).map i).hom), fun h =>
      (NatTrans.naturality_apply (K.d q (q + 1)) i s).trans ((congrArg _ (hs.2 h)).trans
        (map_zero ((K.X (q + 1)).map i).hom))⟩)
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun s =>
    Subtype.ext (ConcreteCategory.congr_hom ((K.X q).map_id U) s.1))
  map_comp i j := ModuleCat.hom_ext (LinearMap.ext fun s =>
    Subtype.ext (ConcreteCategory.congr_hom ((K.X q).map_comp i j) s.1))

/-- The inclusions of the terms of the canonical truncation `τ≤m K` in those of `K`. -/
def truncatedTermInclusion (q : ℕ) : truncatedTerm K m q ⟶ K.X q where
  app U := ModuleCat.ofHom (truncatedSections K m q U).subtype

/-- Two differentials in a row kill each section. -/
theorem d_d_apply (q : ℕ) (U : (Opens X)ᵒᵖ) (s : (K.X q).obj U) :
    (K.d (q + 1) (q + 2)).app U ((K.d q (q + 1)).app U s) = 0 :=
  congrArg (fun φ : K.X q ⟶ K.X (q + 2) => φ.app U s) (K.d_comp_d q (q + 1) (q + 2))

/-- The differentials of the canonical truncation `τ≤m K`, the restrictions of those of `K`. -/
def truncatedDifferential (q : ℕ) : truncatedTerm K m q ⟶ truncatedTerm K m (q + 1) where
  app U := ModuleCat.ofHom (((K.d q (q + 1)).app U).hom.restrict fun s hs =>
    ⟨fun h => (Int.lt_add_one_iff.1 (Nat.cast_succ (R := ℤ) q ▸ h)).lt_or_eq.elim
      (fun h => (congrArg _ (hs.1 h)).trans (map_zero ((K.d q (q + 1)).app U).hom)) hs.2,
    fun _ => d_d_apply K q U s⟩)
  naturality _ _ i := ModuleCat.hom_ext (LinearMap.ext fun s =>
    Subtype.ext (ConcreteCategory.congr_hom ((K.d q (q + 1)).naturality i) s.1))

/-- The **canonical truncation** `τ≤m K` of a complex `K` of presheaves: the terms of `K` in the
degrees `q < m`, the kernel of the differential in the degree `q = m`, and zero in the degrees
`q > m`, with the differentials of `K`.

See more: decataldo-migliorini-decomposition p.84
Convention: the complexes start in the degree zero. Godement's resolution is exact in the presheaf, so what the coboundary of `K` kills are the sections of the resolution of its kernel. -/
def truncation : CochainComplex (RationalPresheaf X) ℕ :=
  .of (truncatedTerm K m) (truncatedDifferential K m) fun q => NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (d_d_apply K q U s.1)))

/-- The inclusion of the canonical truncation in the complex. -/
def truncationInclusion : truncation K m ⟶ K where
  f := truncatedTermInclusion K m
  comm' q _ h := by
    subst h
    exact (congrArg (· ≫ truncatedTermInclusion K m (q + 1))
      (CochainComplex.of_d _ (truncatedDifferential K m) q)).symm

end DerivedSections

end ComparisonTheorems.DeligneWeight
