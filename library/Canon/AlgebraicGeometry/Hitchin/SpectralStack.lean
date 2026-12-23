import Canon.AlgebraicGeometry.Hitchin.Map
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Spectral data on a cameral cover

Let `𝒢` be a reductive group over a curve `X`, with maximal torus `𝒯` and Weyl group `W`. A section
`b` of `A//𝒢` has a cameral cover `C̃ → X` with an action of `W`. Higgs bundles on `X` with this
cover are compared with `𝒯`-bundles on `C̃` on which `W` acts.

## Main definitions

* `ComplementaryLemmas.SpectralDatum`: a `W`-equivariant `𝒯`-bundle on the cameral cover, framed along the
  ramification.
* `ComplementaryLemmas.SpectralStack`: the stack of spectral data.
* `CategoryTheory.SpectralDataIdentification`: its identification with the stack of Higgs bundles
  with the given cameral cover.
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped MonObj

namespace ComplementaryLemmas

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}
  {Q : A.ChevalleyQuotient} {W : Type v} [Group W] [Finite W] (D : Q.CameralPresentation W)
  (b : Over.mk (𝟙 X) ⟶ Q.quot)

/-- The cameral cover `C̃ → X` of a section `b` of `A//𝒢`: the pull-back of `ω ⊗ 𝔱 → A//𝒢` along
`b`, with its action of the Weyl group. -/
def cameralCover : Action (Over X) W :=
  ((Over.pullback b.left).mapAction W).obj D.cover

/-- The tautological map from the cameral cover to `ω ⊗ 𝔱 ⊆ A`. -/
def cameralCover.field : (cameralCover D b).V ⟶ A.tot :=
  Over.homMk (pullback.fst _ _ ≫ D.incl.left) (by
    have h := Over.w D.incl
    have h' := Over.w b
    change (_ ≫ D.incl.left) ≫ A.tot.hom = pullback.snd _ _
    erw [Category.assoc, h]
    change pullback.fst _ _ ≫ D.cover.V.hom ≫ Q.quot.hom = _
    rw [pullback.condition_assoc, h']
    exact Category.comp_id _)

/-- The section `g` of `𝒢` commutes with every section of `𝒢` that fixes the point `x` of `A`. -/
def IsCentralAt {Z : Over X} (x : Z ⟶ A.tot) (g : Z ⟶ 𝒢) : Prop :=
  ∀ ⦃Z' : Over X⦄ (f : Z' ⟶ Z) (h : Z' ⟶ 𝒢), h • (f ≫ x) = f ≫ x → h * (f ≫ g) = (f ≫ g) * h

/-- A spectral datum on the cameral cover `C̃` of `b`, over an `X`-scheme `Y`: a `𝒯`-bundle `L` on
`C̃ ×_X Y`, an action of `W` on `L` over that on `C̃` and semilinear for that on `𝒯`, and a framing
along the ramification of `C̃`.

The framing trivialises, for each root `α`, the line bundle `α(L)` on the divisor of `C̃` that the
reflection in `α` fixes. It is given by the points of `L` at which these trivialisations have the
value `1`, called framed. Two framed points over `x ∈ C̃` differ by an element of `𝒯` that is
central in the stabilizer of `x`, and elements of `W` that fix `x` fix the framed points over it. -/
structure SpectralDatum (Y : Over X) where
  /-- The `𝒯`-bundle `L`. -/
  torsor : Scheme.Torsor D.torus.X ((cameralCover D b).V ⊗ Y)
  /-- The action of `W` on `L`. -/
  act : W →* End torsor.tot
  act_proj (w : W) : act w ≫ torsor.proj = torsor.proj ≫ (cameralCover D b).ρ w ▷ Y
  /-- `w(t l) = (n t n⁻¹) w(l)` for a representative `n` of `w` in the normalizer of `𝒯`. -/
  smul_act (w : W) {Z : Over X} (n : Z ⟶ 𝒢) (t t' : Z ⟶ D.torus.X) (l : Z ⟶ torsor.tot) :
    HiggsCoefficient.ActsAs D.incl n ((Over.map Q.quot.hom).map (D.cover.ρ w)) →
    n * (t ≫ D.torus.incl) = (t' ≫ D.torus.incl) * n → (t • l) ≫ act w = t' • (l ≫ act w)
  /-- The framed points of `L`. -/
  framed : Subfunctor (yoneda.obj torsor.tot)
  smul_mem_framed_iff {Z : Over X} (t : Z ⟶ D.torus.X) (l : Z ⟶ torsor.tot) :
    l ∈ framed.obj (op Z) → (t • l ∈ framed.obj (op Z) ↔
      IsCentralAt (l ≫ torsor.proj ≫ fst _ _ ≫ cameralCover.field D b) (t ≫ D.torus.incl))
  act_mem_framed (w : W) {Z : Over X} (l : Z ⟶ torsor.tot) :
    l ∈ framed.obj (op Z) → l ≫ act w ∈ framed.obj (op Z)
  act_eq_of_mem_framed (w : W) {Z : Over X} (l : Z ⟶ torsor.tot) :
    l ∈ framed.obj (op Z) → (l ≫ act w) ≫ torsor.proj = l ≫ torsor.proj → l ≫ act w = l
  /-- Every point of `L` has a framed translate, locally. -/
  exists_smul_mem_framed {Z : Over X} (l : Z ⟶ torsor.tot) : ∃ (Z' : Over X) (f : Z' ⟶ Z)
    (t : Z' ⟶ D.torus.X), Flat f.left ∧ Surjective f.left ∧ LocallyOfFinitePresentation f.left ∧
      t • (f ≫ l) ∈ framed.obj (op Z')
  /-- A point of `L` that is framed locally is framed. -/
  mem_framed_of_cover {Z Z' : Over X} (f : Z' ⟶ Z) (l : Z ⟶ torsor.tot) : Flat f.left →
    Surjective f.left → LocallyOfFinitePresentation f.left → f ≫ l ∈ framed.obj (op Z') →
      l ∈ framed.obj (op Z)

variable (p) in
/-- The stack over `Sch/S` of spectral data on the cameral cover `C̃` of `b`: pairs of an `S`-scheme
`T` and a spectral datum on `C̃ ×_S T`. -/
structure SpectralStack where
  /-- The test scheme `T`. -/
  base : Over S
  /-- The spectral datum on `C̃ ×_S T`. -/
  datum : SpectralDatum D b ((Over.pullback p).obj base)

variable {D b}

namespace SpectralStack

/-- A morphism of spectral data over `f : T' → T`: an isomorphism of `L'` with the pull-back of `L`
that respects the actions of `W` and the framings. -/
@[ext]
structure Hom (a c : SpectralStack p D b) where
  /-- The map of test schemes. -/
  base : a.base ⟶ c.base
  /-- The map of total spaces. -/
  tot : a.datum.torsor.tot ⟶ c.datum.torsor.tot
  [isModHom : IsModHom D.torus.X tot]
  isPullback : IsPullback tot a.datum.torsor.proj c.datum.torsor.proj
    ((cameralCover D b).V ◁ (Over.pullback p).map base)
  act_tot (w : W) : a.datum.act w ≫ tot = tot ≫ c.datum.act w
  tot_mem_framed {Z : Over X} (l : Z ⟶ a.datum.torsor.tot) :
    l ∈ a.datum.framed.obj (op Z) → l ≫ tot ∈ c.datum.framed.obj (op Z)

attribute [local instance] Hom.isModHom

instance : Category (SpectralStack p D b) where
  Hom := Hom
  id a :=
    { base := 𝟙 _
      tot := 𝟙 _
      isPullback := by
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
        exact IsPullback.id_horiz _
      act_tot w := by rw [Category.comp_id, Category.id_comp]
      tot_mem_framed l hl := by rwa [Category.comp_id] }
  comp f g :=
    { base := f.base ≫ g.base
      tot := f.tot ≫ g.tot
      isPullback := by
        rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
        exact f.isPullback.paste_horiz g.isPullback
      act_tot w := by rw [reassoc_of% (f.act_tot w), g.act_tot, Category.assoc]
      tot_mem_framed l hl := by
        rw [← Category.assoc]
        exact g.tot_mem_framed _ (f.tot_mem_framed l hl) }
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.id_comp f.tot)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.comp_id f.tot)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base) (Category.assoc f.tot g.tot h.tot)

/-- The structure functor `(T, L) ↦ T` of the stack of spectral data. -/
def toBase : SpectralStack p D b ⥤ Over S where
  obj a := a.base
  map f := Hom.base f

end SpectralStack

variable (p Q b) in
/-- The stack of Higgs bundles with Hitchin section `b`, that is, with the cameral cover of `b`. -/
abbrev HiggsFibre :=
  hitchinFiber p Q (T := Over.mk (𝟙 S)) (Over.mkIdTerminal.from _ ≫ b)

end ComplementaryLemmas

namespace CategoryTheory

open ComplementaryLemmas

variable {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}
  {Q : A.ChevalleyQuotient} {W : Type v} [Group W] [Finite W] (D : Q.CameralPresentation W)
  (b : Over.mk (𝟙 X) ⟶ Q.quot)

/-- The identification of the stack of Higgs bundles with cameral cover `C̃` with the stack of
spectral data on `C̃`, for a Higgs bundle `o` on `X` with that cover.

A point `l` over `x ∈ C̃` of the `𝒯`-bundle `L` of a Higgs bundle `h` maps the points of `o` at
which the Higgs field is `x` to the points of `h` at which the Higgs field is `x`. Such points exist
where `C̃ → X` is not ramified, and there `L` consists of the isomorphisms of `𝒯`-bundles between
them.

Donagi and Gaitsgory attach to `h` a `𝒯`-bundle twisted by the ramification, on which the normalizer
of `𝒯` acts. Here the bundle of `h` is divided by that of `o`: the twists cancel, `W` acts, and `o`
has the trivial datum. The source takes the topologically trivial Higgs bundles only, that is, the
component of `o` for a topologically trivial `o`.
See more: donagi-pantev-langlands-hitchin, §4.7.2, unnumbered.
Catalogue: rt-con-identification-higgs-0-c-topologically-trivial-g-spectral-da. -/
structure SpectralDataIdentification (o : HiggsFibre p Q b) where
  /-- The bundle `o` lies over `S`. -/
  isIso_base : IsIso o.left.toBun.base.hom
  /-- The equivalence. -/
  equiv : HiggsFibre p Q b ≌ SpectralStack p D b
  /-- It lies over `Sch/S`. -/
  overBase : equiv.functor ⋙ SpectralStack.toBase ≅
    CostructuredArrow.proj _ _ ⋙ Bun.WithEquivariantSection.forget ⋙ Bun.toBase
  /-- The value of a point `l` of the `𝒯`-bundle of `h` at a point `e` of `o`. -/
  eval (h : HiggsFibre p Q b) {Z : Over X} (l : Z ⟶ (equiv.functor.obj h).datum.torsor.tot)
    (e : Z ⟶ o.left.toBun.torsor.tot) (he : e ≫ o.left.sec =
      l ≫ (equiv.functor.obj h).datum.torsor.proj ≫ fst _ _ ≫ cameralCover.field D b) :
    Z ⟶ h.left.toBun.torsor.tot
  eval_proj (h) {Z : Over X} (l : Z ⟶ _) (e he) : eval h l e he ≫ h.left.toBun.torsor.proj =
    l ≫ (equiv.functor.obj h).datum.torsor.proj ≫ snd _ _ ≫
      (Over.pullback p).map (overBase.hom.app h)
  eval_sec (h) {Z : Over X} (l : Z ⟶ _) (e he) : eval h l e he ≫ h.left.sec = e ≫ o.left.sec
  comp_eval (h) {Z Z' : Over X} (f : Z' ⟶ Z) (l : Z ⟶ _) (e he he') :
    eval h (f ≫ l) (f ≫ e) he' = f ≫ eval h l e he
  eval_smul (h) {Z : Over X} (t : Z ⟶ D.torus.X) (l : Z ⟶ _) (e he he') :
    eval h (t • l) e he' = (t ≫ D.torus.incl) • eval h l e he
  eval_act (h) (w : W) {Z : Over X} (g : Z ⟶ 𝒢) (l : Z ⟶ _) (e he he') :
    eval h (l ≫ (equiv.functor.obj h).datum.act w) (g • e) he' = g • eval h l e he
  eval_map {h h' : HiggsFibre p Q b} (f : h ⟶ h') {Z : Over X} (l : Z ⟶ _) (e he he') :
    eval h' (l ≫ SpectralStack.Hom.tot (equiv.functor.map f)) e he' =
      eval h l e he ≫ Bun.Hom.tot (Subtype.val f.left)
  /-- The datum of `o` is trivial: it has an invariant framed section that evaluates to the
  identity. -/
  exists_section : ∃ s : _ ⟶ (equiv.functor.obj o).datum.torsor.tot,
    s ≫ (equiv.functor.obj o).datum.torsor.proj = 𝟙 _ ∧
    s ∈ (equiv.functor.obj o).datum.framed.obj (op _) ∧
    (∀ w, s ≫ (equiv.functor.obj o).datum.act w = (cameralCover D b).ρ w ▷ _ ≫ s) ∧
    ∀ {Z : Over X} (x : Z ⟶ _) (e he), eval o (x ≫ s) e he = e

end CategoryTheory
