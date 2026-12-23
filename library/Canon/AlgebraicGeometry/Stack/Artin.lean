import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Mod

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

/-- An Artin (algebraic) stack over `S`, recorded by a smooth groupoid presentation: schemes
`U` (objects) and `R` (arrows) over `S`, source and target `R → U`, identities, inverses and
composition `R ×_U R → R` with the groupoid laws, with source and target smooth. The stack is
the quotient `[U/R]`; objects have positive-dimensional automorphism groups in general (e.g.
`B𝔾ₘ`), as opposed to Deligne–Mumford stacks, where `src` and `tgt` are étale.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.3, p. 39.
Catalogue: rt-def-artin-stack. -/
structure ArtinStack (S : Scheme.{u}) where
  /-- The atlas `U`. -/
  obj : Scheme.{u}
  /-- The scheme of arrows `R = U ×_{[U/R]} U`. -/
  arr : Scheme.{u}
  /-- The structure morphism `U → S`. -/
  toBase : obj ⟶ S
  /-- The source of an arrow. -/
  src : arr ⟶ obj
  /-- The target of an arrow. -/
  tgt : arr ⟶ obj
  /-- The identity arrow at an object. -/
  unit : obj ⟶ arr
  /-- The inverse of an arrow. -/
  inv : arr ⟶ arr
  /-- Composition `(f, g) ↦ f ∘ g` of arrows with `src f = tgt g`. -/
  comp : pullback src tgt ⟶ arr
  src_toBase : src ≫ toBase = tgt ≫ toBase
  unit_src : unit ≫ src = 𝟙 obj
  unit_tgt : unit ≫ tgt = 𝟙 obj
  inv_src : inv ≫ src = tgt
  inv_tgt : inv ≫ tgt = src
  comp_src : comp ≫ src = pullback.snd src tgt ≫ src
  comp_tgt : comp ≫ tgt = pullback.fst src tgt ≫ tgt
  unit_comp : pullback.lift (tgt ≫ unit) (𝟙 arr)
    (by rw [Category.assoc, unit_src, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 arr
  comp_unit : pullback.lift (𝟙 arr) (src ≫ unit)
    (by rw [Category.assoc, unit_tgt, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 arr
  inv_comp : pullback.lift inv (𝟙 arr) (by rw [inv_src, Category.id_comp]) ≫ comp = src ≫ unit
  comp_inv : pullback.lift (𝟙 arr) inv (by rw [inv_tgt, Category.id_comp]) ≫ comp = tgt ≫ unit
  assoc : pullback.lift (pullback.fst (pullback.snd src tgt ≫ src) tgt ≫ comp)
      (pullback.snd (pullback.snd src tgt ≫ src) tgt)
      (by rw [Category.assoc, comp_src]; exact pullback.condition) ≫ comp =
    pullback.lift (pullback.fst (pullback.snd src tgt ≫ src) tgt ≫ pullback.fst src tgt)
      (pullback.lift (pullback.fst (pullback.snd src tgt ≫ src) tgt ≫ pullback.snd src tgt)
        (pullback.snd (pullback.snd src tgt ≫ src) tgt)
        (by rw [Category.assoc]; exact pullback.condition) ≫ comp)
      (by
        simp only [Category.assoc, comp_tgt, pullback.lift_fst_assoc]
        rw [pullback.condition (f := src) (g := tgt)]) ≫ comp
  smooth_src : Smooth src
  smooth_tgt : Smooth tgt

namespace ArtinStack

variable {S : Scheme.{u}}

/-- An Artin stack `[U/R]` over `S` has affine diagonal if its diagonal `[U/R] → [U/R] ×_S [U/R]`
is affine; its base change along `U ×_S U → [U/R] ×_S [U/R]` is `(tgt, src) : R → U ×_S U`, and,
working locally in the smooth topology, the condition is that this morphism is affine
(Beilinson–Drinfeld's condition (310)).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.1, condition (310).
Catalogue: rt-def-algebraic-stack-affine-diagonal. -/
def HasAffineDiagonal (𝒳 : ArtinStack S) : Prop :=
  IsAffineHom (pullback.lift 𝒳.tgt 𝒳.src 𝒳.src_toBase.symm)

/-- A smooth quasi-compact Artin stack over `S` with affine diagonal, the standing hypotheses of
Beilinson–Drinfeld §7.3.1: the atlas `U → S` is smooth (so `[U/R] → S` is), some quasi-compact
open `V ⊆ U` meets every `R`-orbit (so `|[U/R]|` is quasi-compact), and condition (310) holds.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.3.1, condition (310).
Catalogue: rt-def-algebraic-stack-affine-diagonal. -/
structure IsSmoothQuasiCompactAffineDiagonal (𝒳 : ArtinStack S) : Prop where
  smooth : Smooth 𝒳.toBase
  quasiCompact : ∃ V : 𝒳.obj.Opens, IsCompact (V : Set 𝒳.obj) ∧
    ∀ x : 𝒳.obj, ∃ r : 𝒳.arr, 𝒳.src r ∈ V ∧ 𝒳.tgt r = x
  affineDiagonal : 𝒳.HasAffineDiagonal

/-- A morphism of presentations `𝒳 → 𝒴` over `S` (a morphism of groupoids in schemes over `S`):
maps `U → U'` on objects and `R → R'` on arrows commuting with the structure maps to `S`, with
source and target, with identities and with composition. It induces a 1-morphism of quotient
stacks `[U/R] → [U'/R']`; compatibility with inverses follows from the groupoid laws.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.3, p. 39
(stacks as quotients); Moerdijk, Orbifolds as groupoids: an introduction (morphisms of groupoids),
transcribed from Lie groupoids to smooth groupoids in schemes.
Catalogue: rt-def-artin-stack. -/
structure Hom (𝒳 𝒴 : ArtinStack S) where
  /-- The map on objects `U → U'`. -/
  obj : 𝒳.obj ⟶ 𝒴.obj
  /-- The map on arrows `R → R'`. -/
  arr : 𝒳.arr ⟶ 𝒴.arr
  obj_toBase : obj ≫ 𝒴.toBase = 𝒳.toBase
  src_obj : 𝒳.src ≫ obj = arr ≫ 𝒴.src
  tgt_obj : 𝒳.tgt ≫ obj = arr ≫ 𝒴.tgt
  unit_arr : 𝒳.unit ≫ arr = obj ≫ 𝒴.unit
  comp_arr : 𝒳.comp ≫ arr =
    pullback.map 𝒳.src 𝒳.tgt 𝒴.src 𝒴.tgt arr arr obj src_obj tgt_obj ≫ 𝒴.comp

/-- A morphism of presentations `φ : 𝒳 → 𝒴` is a weak (Morita) equivalence if it is fully
faithful, i.e. the square `R → R'` over `φ × φ : U ×_S U → U' ×_S U'` (vertical maps
`(tgt, src)`) is cartesian, so that `R` is the pullback of `R'`; and essentially surjective
smooth-locally, i.e. `U ×_{φ, U', src} R' → U'`, `(x, r) ↦ tgt r`, is smooth and surjective.
Exactly then `[U/R] → [U'/R']` is an isomorphism of stacks.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.3, p. 39
(stacks as quotients); Moerdijk, Orbifolds as groupoids: an introduction (weak equivalences of
groupoids), transcribed from Lie groupoids (surjective submersions) to smooth groupoids in schemes.
Catalogue: rt-def-artin-stack. -/
structure Hom.IsWeakEquivalence {𝒳 𝒴 : ArtinStack S} (φ : 𝒳.Hom 𝒴) : Prop where
  isPullback : IsPullback φ.arr (pullback.lift 𝒳.tgt 𝒳.src 𝒳.src_toBase.symm)
    (pullback.lift 𝒴.tgt 𝒴.src 𝒴.src_toBase.symm)
    (pullback.map 𝒳.toBase 𝒳.toBase 𝒴.toBase 𝒴.toBase φ.obj φ.obj (𝟙 S)
      (by rw [Category.comp_id, φ.obj_toBase]) (by rw [Category.comp_id, φ.obj_toBase]))
  smooth : Smooth (pullback.snd φ.obj 𝒴.src ≫ 𝒴.tgt)
  surjective : Surjective (pullback.snd φ.obj 𝒴.src ≫ 𝒴.tgt)

/-- Two presentations are Morita equivalent if they are linked by a span `𝒳 ← 𝒵 → 𝒴` of weak
equivalences; exactly then they present equivalent stacks `[U/R] ≃ [U'/R']`. `ArtinStack S` is
the type of presentations, and an Artin stack is a presentation read modulo this relation.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §3.3, p. 39
(stacks as quotients); Moerdijk, Orbifolds as groupoids: an introduction (Morita equivalence of
groupoids), transcribed from Lie groupoids to smooth groupoids in schemes.
Catalogue: rt-def-artin-stack. -/
def MoritaEquiv (𝒳 𝒴 : ArtinStack S) : Prop :=
  ∃ (𝒵 : ArtinStack S) (f : 𝒵.Hom 𝒳) (g : 𝒵.Hom 𝒴), f.IsWeakEquivalence ∧ g.IsWeakEquivalence

end ArtinStack

/-- An action of a group scheme `G` on `Z` over `S` (a `ModObj G Z` in `Over S` with action map
`a`) is proper if `Ψ = (a, pr₂) : G ×_S Z → Z ×_S Z`, `(g, z) ↦ (g z, z)`, is a proper morphism
of schemes. Simpson applies this to the properly stable locus `Z^s` of a GIT problem.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, §Slice theorems (p. 73).
Catalogue: rt-def-proper-group-action. -/
def IsProperAction {S : Scheme.{u}} (G Z : Over S) [GrpObj G] [ModObj G Z] : Prop :=
  IsProper (lift (ModObj.smul (M := G) (X := Z)) (snd G Z)).left

end AlgebraicGeometry
