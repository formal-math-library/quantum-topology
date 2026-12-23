import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

/-- A morphism of schemes `f : X ⟶ Y` is schematically dominant if `𝒪_Y → f_* 𝒪_X` is injective,
i.e. `f^♯ : Γ(Y, U) → Γ(X, f⁻¹ U)` is injective for every open `U ⊆ Y`. Equivalently, for every
open `U`, a closed subscheme of `U` through which `f⁻¹ U → U` factors is `U` itself.
Original citation: Poonen, Rational Points on Varieties, §2.3.
See more: First, Highly versal torsors, arXiv:2301.09426, §1 (before Example 1.1) and §4; Edixhoven,
van der Geer and Moonen, Abelian Varieties, (5.30).
Catalogue: nt-def-scheme-theoretically-dominant-morphism. -/
def IsSchematicallyDominant {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ U : Y.Opens, Function.Injective (f.app U)

/-- A morphism `f : X ⟶ Y` is a Zariski open covering morphism if, up to an isomorphism of
sources over `Y`, it is the morphism `∐ Xᵢ → Y` induced by open immersions `Xᵢ → Y` whose images
cover `Y`.
Original citation: Poonen, Rational Points on Varieties, §3.8.
See more: Stacks Project, Lemma 3.2.
Catalogue: nt-def-zariski-open-covering-morphism. -/
def Scheme.Hom.IsZariskiOpenCovering {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (𝒰 : Scheme.OpenCover.{u} Y) (e : X ≅ ∐ 𝒰.X), f = e.hom ≫ Sigma.desc 𝒰.f

/-- A property `P` of morphisms of schemes is local on the base (for the Zariski topology) if for
every `f : X ⟶ S` and every family of opens `(Sᵢ)` covering `S`, `f` has `P` if and only if every
restriction `f⁻¹ Sᵢ → Sᵢ` has `P`.
Original citation: Poonen, Rational Points on Varieties.
See more: Edixhoven, van der Geer and Moonen, Abelian Varieties.
Catalogue: nt-def-local-on-the-base. -/
def IsLocalOnBase (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ ⦃X S : Scheme.{u}⦄ (f : X ⟶ S) (ι : Type u) (U : ι → S.Opens), iSup U = ⊤ →
    (P f ↔ ∀ i, P (f ∣_ U i))

/-- The inverse limit of the projective system of affine schemes `(Spec Aⱼ)` attached to a
diagram of rings `A`: the scheme `Spec (colim Aⱼ)` with the projections
`Spec (colim Aⱼ) → Spec Aⱼ` induced by the colimit injections.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, Limits of Schemes, Lemma 32.2.1.
Catalogue: nt-con-inverse-limit-of-a-projective-system-of-schemes-with-affine. -/
noncomputable def Scheme.specColimitCone {J : Type u} [SmallCategory J]
    (A : J ⥤ CommRingCat.{u}) : Cone (A.op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (colimit.cocone A).op

end AlgebraicGeometry

namespace TopologicalSpace.Opens

variable {S : Type*} [TopologicalSpace S] {ι : Type*} (U : ι → Opens S)

/-- The open covering morphism `π : ⊔ᵢ Sᵢ → S` of a family of opens `Sᵢ` of `S`: the inclusion
on each summand.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def sigmaCoverMap : C(Σ i, U i, S) where
  toFun p := p.2
  continuous_toFun := continuous_sigma fun _ => continuous_subtype_val

/-- The map `⊔ₖ Vₖ → ⊔ᵢ Uᵢ` induced by inclusions `Vₖ ⊆ U_{τ k}`; the projections between the
fibre powers of the open covering morphism are of this form.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def sigmaInclusion {κ : Type*} (V : κ → Opens S) (τ : κ → ι) (h : ∀ k, V k ≤ U (τ k)) :
    C(Σ k, V k, Σ i, U i) where
  toFun := Sigma.map τ fun k => Set.inclusion (h k)
  continuous_toFun := continuous_sigma_map.2 fun k => continuous_inclusion (h k)

/-- The pairwise intersections `S_{ij} = Sᵢ ∩ Sⱼ`; `⊔_{ij} S_{ij}` is `S' ×_S S'`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def coverOverlap (p : ι × ι) : Opens S := U p.1 ⊓ U p.2

/-- The first projection `p₁ : S' ×_S S' → S'`, sending the summand `S_{ij}` into `Sᵢ`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def overlapFst : C(Σ p, coverOverlap U p, Σ i, U i) :=
  sigmaInclusion U (coverOverlap U) Prod.fst fun _ => inf_le_left

/-- The second projection `p₂ : S' ×_S S' → S'`, sending the summand `S_{ij}` into `Sⱼ`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def overlapSnd : C(Σ p, coverOverlap U p, Σ i, U i) :=
  sigmaInclusion U (coverOverlap U) Prod.snd fun _ => inf_le_right

/-- The triple intersections `S_{ijk}`; `⊔_{ijk} S_{ijk}` is `S' ×_S S' ×_S S'`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def coverTripleOverlap (t : ι × ι × ι) : Opens S := U t.1 ⊓ U t.2.1 ⊓ U t.2.2

/-- The projection `p₁₂ : S''' → S''`, sending `S_{ijk}` into `S_{ij}`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def tripleOverlapFstSnd : C(Σ t, coverTripleOverlap U t, Σ p, coverOverlap U p) :=
  sigmaInclusion (coverOverlap U) (coverTripleOverlap U) (fun t => (t.1, t.2.1))
    fun _ => inf_le_left

/-- The projection `p₁₃ : S''' → S''`, sending `S_{ijk}` into `S_{ik}`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def tripleOverlapFstThd : C(Σ t, coverTripleOverlap U t, Σ p, coverOverlap U p) :=
  sigmaInclusion (coverOverlap U) (coverTripleOverlap U) (fun t => (t.1, t.2.2))
    fun _ => le_inf (inf_le_left.trans inf_le_left) inf_le_right

/-- The projection `p₂₃ : S''' → S''`, sending `S_{ijk}` into `S_{jk}`.
Original citation: Poonen, Rational Points on Varieties, §4.1.3.
See more: Stacks Project, Tag 020N (Definition 34.3.1).
Catalogue: nt-con-open-covering-morphism-and-its-fiber-products. -/
def tripleOverlapSndThd : C(Σ t, coverTripleOverlap U t, Σ p, coverOverlap U p) :=
  sigmaInclusion (coverOverlap U) (coverTripleOverlap U) (fun t => (t.2.1, t.2.2))
    fun _ => le_inf (inf_le_left.trans inf_le_right) inf_le_right

end TopologicalSpace.Opens
