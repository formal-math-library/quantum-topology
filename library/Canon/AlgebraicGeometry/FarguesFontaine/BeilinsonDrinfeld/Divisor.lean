import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Data.Sym.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

universe u v w

open CategoryTheory Opposite

noncomputable section

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (d : ℕ)

/-- The `d`-th symmetric power `F^d/Σ_d` of a presheaf `F`: `S ↦ Sym (F S) d`, unordered `d`-tuples
of sections. `F = Spd O_E`, `Spd E`, `Spd E/φ^ℤ` give `Div^d_Y`, `Div^d_{Y̸}`, `Div^d_X = Div^d`.
See more: fargues-scholze-geometrization, Definition VI.1.1.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
@[simps obj]
def symmetricPower : Cᵒᵖ ⥤ Type w where
  obj S := Sym (F.obj S) d
  map f := TypeCat.ofHom (Sym.map fun x => F.map f x)
  map_id S := by
    ext s
    simp only [CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Sym.map_id']
  map_comp f g := by
    ext s
    simp only [Functor.map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk, Sym.coe_map, Sym.map_map, Function.comp_apply]

/-- The `d`-th power `F^d`: `S ↦ F(S)^d`, labelled `d`-tuples of sections (`(Div¹)^d`).
See more: fargues-scholze-geometrization, p. 215, prose, unnumbered.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
@[simps obj]
def tuplePower : Cᵒᵖ ⥤ Type w where
  obj S := Fin d → F.obj S
  map f := TypeCat.ofHom fun v i => F.map f (v i)
  map_id S := by
    ext
    simp only [CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
  map_comp f g := by
    ext
    simp only [Functor.map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk]

variable (P : ObjectProperty C)

/-- The locus `(F^d/Σ_d)_{≠}` of unordered tuples whose members are pairwise distinct at every
geometric point `T → S` (`P` picks the geometric points `Spa(C, C⁺)`): `(Div^d_Y)_{≠}`.
See more: fargues-scholze-geometrization, p. 215, prose, unnumbered.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
def symmetricPowerDistinct : Subfunctor (F.symmetricPower d) where
  obj S := {s | ∀ ⦃T : C⦄ (g : T ⟶ S.unop), P T →
    (Sym.map (fun x => F.map g.op x) s : Multiset (F.obj (op T))).Nodup}
  map {S S'} i := fun (s : Sym (F.obj S) d) hs T g hT => by
    have h := hs (g ≫ i.unop) hT
    simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    show ((Sym.map (fun x => F.map g.op x) (Sym.map (fun x => F.map i x) s) : Sym _ d) :
      Multiset (F.obj (op T))).Nodup
    rwa [Sym.map_map, Function.comp_def]

/-- The locus `(F^d)_{≠}` of labelled tuples pairwise distinct at every geometric point:
`(Div¹_Y)^d_{≠}`, to which `(Div^d_Y)_{≠}` lifts finite-étale locally.
See more: fargues-scholze-geometrization, p. 215, prose, unnumbered.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
def tuplePowerDistinct : Subfunctor (F.tuplePower d) where
  obj S := {v | ∀ ⦃T : C⦄ (g : T ⟶ S.unop), P T → Function.Injective fun i => F.map g.op (v i)}
  map {S S'} i v hv T g hT := by
    have h := hv (g ≫ i.unop) hT
    simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

/-- `q` exhibits the `J`-sheaf `D` as the `d`-th symmetric power `F^d/Σ_d` of `F` taken in
`J`-sheaves: `D` is a `J`-sheaf and `q : F.symmetricPower d ⟶ D` from the presheaf quotient is
locally surjective and locally injective, so `D` is the sheafification of `F.symmetricPower d`.
No sheafification functor is needed: for `J` the v-topology on `Perf` and `F = Spd O_E`, `Spd E`,
`Spd E/φ^ℤ`, `D` is `Div^d_Y`, `Div^d_{Y̸}`, `Div^d_X = Div^d`.
See more: fargues-scholze-geometrization, Definition VI.1.1.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
structure IsSymmetricPowerSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type w) (d : ℕ) (D : Cᵒᵖ ⥤ Type w) (q : F.symmetricPower d ⟶ D) : Prop where
  isSheaf : Presieve.IsSheaf J D
  locallySurjective : Presheaf.IsLocallySurjective J q
  locallyInjective : Presheaf.IsLocallyInjective J q

/-- The `d`-th symmetric power `F^d/Σ_d` of `F` taken in `J`-sheaves, constructed as Mathlib's
sheafification of the presheaf quotient `F.symmetricPower d`, on sites with
`[HasSheafify J (Type w)]`. This does not include the library's `Perf.{u} p` with the v-topology
and values in `Type u` (the instance is not synthesised on that large site); there `Div^d` is
given by `IsSymmetricPowerSheaf`.
See more: fargues-scholze-geometrization, Definition VI.1.1.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
abbrev symmetricPowerSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) (d : ℕ) : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (F.symmetricPower d)

/-- The locus `(F^d/Σ_d)_{≠}` in a sheaf quotient `q : F.symmetricPower d ⟶ D`
(`IsSymmetricPowerSheaf J F d D q`): the sections of `D` that are `J`-locally the image under `q`
of unordered tuples pairwise distinct at every geometric point, i.e. the `J`-sheafified image of
`symmetricPowerDistinct` under `q`. A subsheaf of `D` when `D` is a `J`-sheaf: `(Div^d_Y)_{≠}`.
No sheafification functor is needed; with `HasSheafify`, `q = toSheafify J (F.symmetricPower d)`.
See more: fargues-scholze-geometrization, p. 215, prose, unnumbered.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
def symmetricPowerDistinctSheaf (J : GrothendieckTopology C) {D : Cᵒᵖ ⥤ Type w}
    (q : F.symmetricPower d ⟶ D) : Subfunctor D :=
  ((F.symmetricPowerDistinct d P).image q).sheafify J

end CategoryTheory.Functor

namespace FarguesFontaine

variable {A : Type u} [CommRing A]

/-- `I` is a relative Cartier divisor of degree `d`: it is generated by a non-zero-divisor, and at
every geometric point `x` (`f x : A → A_x`) its pullback `I A_x` is a product of `d` maximal ideals
with regular generators (degree-`1` divisors, untilts of `C_x`).
See more: fargues-scholze-geometrization, Remark VI.1.3.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
def IsRelativeCartierDivisor (d : ℕ) {X : Type*} {Ax : X → Type*} [∀ x, CommRing (Ax x)]
    (f : ∀ x, A →+* Ax x) (I : Ideal A) : Prop :=
  (∃ ξ ∈ nonZeroDivisors A, I = Ideal.span {ξ}) ∧ ∀ x, ∃ m : Fin d → Ideal (Ax x),
    (∀ i, (m i).IsMaximal ∧ ∃ ζ ∈ nonZeroDivisors (Ax x), m i = Ideal.span {ζ}) ∧
      I.map (f x) = ∏ i, m i

end FarguesFontaine

namespace PeriodSheaf

variable {A : Type u} [CommRing A]

/-- `B⁺_{Div^d}(S)`: the completion `lim_n A/Iⁿ` of `O` along the ideal `I` of `D_S`. For `d = 1`,
`I = ker θ`, this is `B_dR⁺`.
See more: fargues-scholze-geometrization, p. 192, prose (before Definition VI.1.5).
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s,
nt-con-completion-b-along-a-degree-d-divisor-and-its-localization-b. -/
abbrev BDivPlus (I : Ideal A) : Type u := AdicCompletion I A

/-- `B_{Div^d}(S) = B⁺_{Div^d}(S)[1/I]`, for `I = (ξ)`: the localisation inverting `ξ`.
See more: fargues-scholze-geometrization, p. 192, prose (before Definition VI.1.5).
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s,
nt-con-completion-b-along-a-degree-d-divisor-and-its-localization-b. -/
abbrev BDiv (ξ : A) : Type u := Localization.Away (algebraMap A (BDivPlus (Ideal.span {ξ})) ξ)

end PeriodSheaf

open PeriodSheaf

namespace FarguesFontaine

variable {A : Type u} [CommRing A] (O : Type u) [CommRing O] [Algebra O A] (H : Type*) [CommRing H]
  [Algebra O H]

/-- The positive loop space `L⁺_{Div^d} Z` of `Z = Spec H` at `S`: `Z(B⁺_{Div^d}(S))`.
See more: fargues-scholze-geometrization, Definition VI.1.5.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
abbrev positiveLoopSpace (I : Ideal A) : Type _ := H →ₐ[O] BDivPlus I

/-- The loop space `L_{Div^d} Z` of `Z = Spec H` at `S`: `Z(B_{Div^d}(S))`, `I = (ξ)`.
See more: fargues-scholze-geometrization, Definition VI.1.5.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
abbrev loopSpace (ξ : A) : Type _ := H →ₐ[O] BDiv ξ

open AlgebraicGeometry in
/-- `T_Z(S)`: maps `D_S → Z` over `O` from the divisor to a scheme `Z → Spec O`, i.e. `O`-maps
`Spec A/I → Z` (`D_S` affinoid with `O(D_S) = A/I`).
See more: fargues-scholze-geometrization, p. 195, prose (within Proposition VI.1.12).
Catalogue: nt-con-the-sheaf-t-z-of-maps-from-the-cartier-divisor-to-a-scheme-z. -/
def divisorMaps (I : Ideal A) (Z : Scheme.{u}) (s : Z ⟶ Spec (CommRingCat.of O)) : Type u :=
  {g : Spec (CommRingCat.of (A ⧸ I)) ⟶ Z //
    g ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O (A ⧸ I)))}

end FarguesFontaine

namespace AlgebraicGroup

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A]

/-- The positive loop group over `Div^d` at `S`: `L⁺_{Div^d} G(S) = G(B⁺_{Div^d}(S))`.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-loop-group-positive-loop-group-2. -/
abbrev positiveLoopGroupDiv (I : Ideal A) : GrpCat.{u} := G.obj (CommAlgCat.of O (BDivPlus I))

/-- The loop group over `Div^d` at `S`: `L_{Div^d} G(S) = G(B_{Div^d}(S))`, `I = (ξ)`.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-con-loop-group-positive-loop-group-2. -/
abbrev loopGroupDiv (ξ : A) : GrpCat.{u} := G.obj (CommAlgCat.of O (BDiv ξ))

/-- The principal congruence subgroup `(L⁺_{Div^d} G)_{≥m}`: the kernel of
`G(B⁺) → G(B⁺/Iᵐ B⁺)`. For `m = 0` the target is `G(0)`, so this is all of `G(B⁺)` only when
`G(0)` is trivial (e.g. `G` representable).
See more: fargues-scholze-geometrization, p. 194, prose (before Proposition VI.1.10).
Catalogue: nt-con-principal-congruence-subgroups. -/
def principalCongruenceSubgroupDiv (I : Ideal A) (m : ℕ) :
    Subgroup (G.obj (CommAlgCat.of O (BDivPlus I))) :=
  (G.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ O (I.map (algebraMap A (BDivPlus I)) ^ m)))).hom.ker

end AlgebraicGroup
