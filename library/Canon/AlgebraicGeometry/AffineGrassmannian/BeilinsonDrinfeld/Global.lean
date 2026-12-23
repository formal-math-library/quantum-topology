import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

universe u

open CategoryTheory Limits Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-- An ind-scheme is reasonable if it is a union `colim X_α` of reasonable closed subschemes `X_α`.
See more: beilinson-drinfeld-hitchin, §7.11.1, unnumbered.
Catalogue: rt-def-reasonable-ind-scheme. -/
def IsReasonableIndScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, IsReasonableClosedSubscheme (X.ι.app i)

/-- An ind-scheme `Y → S` is ind-`P` over `S`: some presentation `colim X_i` has every `X_i → S`
in `P`, compatibly with `Y → S`.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
def IsIndOver (P : MorphismProperty Scheme.{u}) {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, ∃ q : X.X.obj i ⟶ S,
    P q ∧ Scheme.affinePoints.map q = X.ι.app i ≫ p

/-- `Y` is ind-of-finite-type over `S`: pieces of finite type (quasi-compact, locally of finite
type).
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
abbrev IsIndFiniteType {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop := IsIndOver (@LocallyOfFiniteType ⊓ @QuasiCompact) p

/-- `Y` is ind-proper over `S`: pieces proper over `S`.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
abbrev IsIndProper {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop := IsIndOver @IsProper p

/-- Projective space `ℙⁿ_S = S ×_ℤ Proj ℤ[x₀, …, xₙ]`.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
abbrev relativeProjectiveSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S)
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))

/-- `q : X → S` is projective: a closed immersion `X → ℙⁿ_S` over `S`, for some `n`.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
def IsProjectiveHom : MorphismProperty Scheme.{u} := fun X S q =>
  ∃ (n : ℕ) (i : X ⟶ relativeProjectiveSpace n S), IsClosedImmersion i ∧ i ≫ pullback.fst _ _ = q

/-- `Y` is ind-projective over `S`: pieces projective over `S`.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
abbrev IsIndProjective {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop := IsIndOver IsProjectiveHom p

/-- `Y` is reduced: some presentation has reduced pieces.
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
abbrev IsIndReduced (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop := IsIndP (fun X => IsReduced X) Y

/-- `Y_red = colim (X_i)_red ⊆ Y`: the points of `Y` factoring through `X_i` via a reduced scheme
(every map from a reduced scheme factors through `(X_i)_red`, and filtered colimits of monos are
unions).
See more: zhu-intro-affine-grassmannians, Definition 0.3.7.
Catalogue: rt-def-ind-affine-ind-finite-type-ind-proper-ind-projective-reduced. -/
def IndPresentation.red {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (X : IndPresentation Scheme.affinePoints Y) : Subfunctor Y :=
  ⨆ (i : X.I) (R : Scheme.{u}) (_ : IsReduced R) (z : R ⟶ X.X.obj i),
    Subfunctor.range (F := Y) (Scheme.affinePoints.map z ≫ X.ι.app i)

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- The graph `Γ_x : T → X ×_S T` of a point `x ∈ X(T)`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
def graph {T : Over S} (x : T ⟶ Over.mk p) : T.left ⟶ pullback T.hom p :=
  pullback.lift (𝟙 T.left) x.left (by rw [Category.id_comp]; exact (Over.w x).symm)

/-- The union `Γ_x = ⋃ᵢ Γ_{xᵢ} ⊆ X_T` of the graphs (closed for `X → S` separated).
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
def graphs {I : Type*} {T : Over S} (x : I → (T ⟶ Over.mk p)) :
    TopologicalSpace.Closeds (pullback T.hom p : Scheme.{u}) :=
  ⟨closure (⋃ i, Set.range (graph p (x i))), isClosed_closure⟩

/-- A section of a torsor `P` over an open `U`, i.e. a trivialisation `P|_U ≅ 𝒢|_U`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
structure Scheme.Torsor.Section {Y : Over X} (P : Scheme.Torsor 𝒢 Y) (U : Y.left.Opens) where
  /-- The section `U → P`. -/
  toHom : U.toScheme ⟶ P.tot.left
  toHom_proj : toHom ≫ P.proj.left = U.ι

variable {p 𝒢} in
/-- A morphism of `Bun_𝒢` carries a section over `U ⊆ X_{T'}` to one over `V ⊆ X_T`: `X ×_S f` maps
`U` into `V`, compatibly with the sections.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
def Bun.Hom.Restricts {a b : Bun p 𝒢} (f : Bun.Hom a b) {U V}
    (s : Scheme.Torsor.Section 𝒢 a.torsor U) (t : Scheme.Torsor.Section 𝒢 b.torsor V) : Prop :=
  ∃ g : U.toScheme ⟶ V.toScheme, g ≫ V.ι = U.ι ≫ ((Over.pullback p).map f.base).left ∧
    s.toHom ≫ f.tot.left = g ≫ t.toHom

/-- The Beilinson–Drinfeld Grassmannian `Gr_{𝒢,X^I}`, for `I` finite and `X → S` separated: points
`(x, E, β)` over `T`, `x ∈ X^I(T)`, `E` a `𝒢`-torsor on `X_T` and `β` a trivialisation of `E` on
`X_T − Γ_x`; `q_I` is `x`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
structure BeilinsonDrinfeldGrassmannian (I : Type*) [Finite I] [IsSeparated p] extends
    Bun p 𝒢 where
  /-- The points `x = (xᵢ) ∈ X^I(T)`. -/
  x : I → (base ⟶ Over.mk p)
  /-- The trivialisation `β` of `E` off the graphs. -/
  triv : Scheme.Torsor.Section 𝒢 torsor (graphs p x).compl

namespace BeilinsonDrinfeldGrassmannian

variable {p 𝒢} [IsSeparated p] {I : Type*} [Finite I]

/-- A morphism of `Gr_{𝒢,X^I}`: a morphism of `Bun_𝒢` over `f : T' → T` with `x' = x ∘ f`,
`β' = f^*β`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
@[ext]
structure Hom (a b : BeilinsonDrinfeldGrassmannian p 𝒢 I) where
  /-- The underlying morphism of `Bun_𝒢`. -/
  toHom : a.toBun ⟶ b.toBun
  x_comp : ∀ i, Bun.Hom.base toHom ≫ b.x i = a.x i
  triv_comp : Bun.Hom.Restricts toHom a.triv b.triv

/-- The identity morphism of `(x, E, β)`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
def Hom.id (a : BeilinsonDrinfeldGrassmannian p 𝒢 I) : Hom a a where
  toHom := 𝟙 a.toBun
  x_comp _ := Category.id_comp _
  triv_comp := by
    refine ⟨𝟙 _, ?_, ?_⟩
    · show 𝟙 _ ≫ Scheme.Opens.ι (graphs p a.x).compl = Scheme.Opens.ι (graphs p a.x).compl ≫
        ((Over.pullback p).map (𝟙 a.base)).left
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id a.triv.toHom).trans (Category.id_comp a.triv.toHom).symm

/-- The composite of morphisms of `Gr_{𝒢,X^I}`.
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
def Hom.comp {a b c : BeilinsonDrinfeldGrassmannian p 𝒢 I} (f : Hom a b) (g : Hom b c) : Hom a c :=
  Hom.mk (f.toHom ≫ g.toHom) (fun i => by
    show (Bun.Hom.base f.toHom ≫ Bun.Hom.base g.toHom) ≫ c.x i = a.x i
    rw [Category.assoc, g.x_comp, f.x_comp]) (by
    obtain ⟨v, hv, sv⟩ := g.triv_comp
    obtain ⟨u, hu, su⟩ := f.triv_comp
    refine ⟨u ≫ v, ?_, ?_⟩
    · show (u ≫ v) ≫ Scheme.Opens.ι (graphs p c.x).compl = Scheme.Opens.ι (graphs p a.x).compl ≫
        ((Over.pullback p).map (Bun.Hom.base f.toHom ≫ Bun.Hom.base g.toHom)).left
      rw [Category.assoc, hv, reassoc_of% hu, Functor.map_comp, Over.comp_left]
    · show a.triv.toHom ≫ (Bun.Hom.tot f.toHom ≫ Bun.Hom.tot g.toHom).left =
        (u ≫ v) ≫ c.triv.toHom
      rw [Over.comp_left, reassoc_of% su, sv, Category.assoc])

/-- `Gr_{𝒢,X^I}` as a category (fibred in groupoids over `Sch/S`, for `I` finite and `X → S`
separated).
See more: zhu-intro-affine-grassmannians, Definition 3.1.1.
Catalogue: rt-def-beilinson-drinfeld-grassmannian-3. -/
instance : Category (BeilinsonDrinfeldGrassmannian p 𝒢 I) where
  Hom := Hom
  id a := Hom.id a
  comp f g := Hom.comp f g
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The forgetful map `u_{X^I} : Gr_{𝒢,X^I} → Bun_𝒢`, `(x, E, β) ↦ E` (`I` finite, `X → S`
separated).
See more: zhu-intro-affine-grassmannians, (3.1.15).
Catalogue: rt-con-forgetful-map-beilinson-drinfeld-grassmannian-bun-g. -/
def forgetToBun : BeilinsonDrinfeldGrassmannian p 𝒢 I ⥤ Bun p 𝒢 where
  obj a := a.toBun
  map f := Hom.toHom f

/-- `Gr_{x₀} ⊆ Gr_{𝒢,X}`, for `X → S` separated and a point `x₀ ∈ X(S)` (a section of `p`): the
points `(x, E, β)` with `x` constant at `x₀` (`E` on `X_T`, `β` off the graph of `x₀`).
See more: mirkovic-vilonen-geometric-satake, §5, p. 16, prose.
Catalogue: rt-con-moduli-description-affine-grassmannian. -/
def atPoint (x₀ : Over.mk (𝟙 S) ⟶ Over.mk p) :
    ObjectProperty (BeilinsonDrinfeldGrassmannian p 𝒢 Unit) :=
  fun a => (a.x ()).left = a.base.hom ≫ x₀.left

end BeilinsonDrinfeldGrassmannian

variable {p} in
/-- `X ×_S f : X_{T'} → X_T` lies over `X`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
lemma pullbackMap_snd {T' T : Over S} (f : T' ⟶ T) :
    ((Over.pullback p).map f).left ≫ pullback.snd T.hom p = pullback.snd T'.hom p :=
  Over.w ((Over.pullback p).map f)

/-- `G_{X^I,O}(T)` over a fixed `x ∈ X^I(T)`: the sections `μ` of `𝒢` over the formal neighbourhood
of `Γ_x`, i.e. maps `V → 𝒢` over `X`, natural in the affine `V → X_T` with image in `Γ_x`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
@[ext]
structure GlobalArcGroup.Arc {I : Type*} (T : Over S) (x : I → (T ⟶ Over.mk p)) where
  /-- The section over the formal neighbourhood. -/
  μ : ∀ (V : Scheme.{u}) [IsAffine V] (v : V ⟶ pullback T.hom p),
    Set.range v ⊆ (graphs p x : Set _) → (V ⟶ 𝒢.left)
  μ_hom : ∀ (V : Scheme.{u}) [IsAffine V] v h, μ V v h ≫ 𝒢.hom = v ≫ pullback.snd _ _
  μ_natural : ∀ (V W : Scheme.{u}) [IsAffine V] [IsAffine W] (w : W ⟶ V) v h h',
    μ W (w ≫ v) h' = w ≫ μ V v h

/-- `G_{X^I,O}(T)`: `x ∈ X^I(T)` with a section `μ` of `𝒢` over the formal neighbourhood of `Γ_x`
(the group scheme `G_{X^I,O}` over `X^I`; its group law over each `x` is `GlobalArcGroup.Arc`'s).
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
structure GlobalArcGroup (I : Type*) where
  /-- The test scheme `T → S`. -/
  base : Over S
  /-- The points `x ∈ X^I(T)`. -/
  x : I → (base ⟶ Over.mk p)
  /-- The section over the formal neighbourhood of `Γ_x`. -/
  arc : GlobalArcGroup.Arc p 𝒢 base x

namespace GlobalArcGroup.Arc

attribute [local instance] CategoryTheory.Hom.monoid CategoryTheory.Hom.group

variable {p 𝒢} {I : Type*} {T : Over S} {x : I → (T ⟶ Over.mk p)}

/-- `μ(v)` as a map over `X`, from `V` over `X` through `v`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
def toOver (a : Arc p 𝒢 T x) (V : Scheme.{u}) [IsAffine V] (v : V ⟶ pullback T.hom p)
    (h : Set.range v ⊆ (graphs p x : Set _)) : Over.mk (v ≫ pullback.snd T.hom p) ⟶ 𝒢 :=
  Over.homMk (a.μ V v h) (a.μ_hom V v h)

omit [GrpObj 𝒢] in
/-- The naturality of `μ` as maps over `X`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
lemma toOver_natural (a : Arc p 𝒢 T x) {V W : Scheme.{u}} [IsAffine V] [IsAffine W] (w : W ⟶ V)
    (v : V ⟶ pullback T.hom p) (h h') :
    (Over.homMk w (Category.assoc _ _ _).symm :
      Over.mk ((w ≫ v) ≫ pullback.snd T.hom p) ⟶ Over.mk (v ≫ pullback.snd T.hom p)) ≫
        a.toOver V v h = a.toOver W (w ≫ v) h' :=
  Over.OverMorphism.ext (a.μ_natural V W w v h h').symm

/-- The product `μ₁ μ₂`: pointwise, through the multiplication of `𝒢` over `X`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
def mul (a b : Arc p 𝒢 T x) : Arc p 𝒢 T x where
  μ V _ v h := (a.toOver V v h * b.toOver V v h).left
  μ_hom V _ v h := Over.w (a.toOver V v h * b.toOver V v h)
  μ_natural V W _ _ w v h h' := by
    show (a.toOver W _ h' * b.toOver W _ h').left = w ≫ (a.toOver V v h * b.toOver V v h).left
    rw [← a.toOver_natural w v h h', ← b.toOver_natural w v h h', ← MonObj.comp_mul]
    rfl

/-- The product of `G_{X^I,O}(T)` over `x` is `mul`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
instance : Mul (Arc p 𝒢 T x) := ⟨mul⟩

/-- The unit: pointwise the unit section of `𝒢`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
def one : Arc p 𝒢 T x where
  μ _ _ v _ := (1 : Over.mk (v ≫ pullback.snd T.hom p) ⟶ 𝒢).left
  μ_hom _ _ v _ := Over.w (1 : Over.mk (v ≫ pullback.snd T.hom p) ⟶ 𝒢)
  μ_natural _ _ _ _ w v _ _ := (congrArg CommaMorphism.left (MonObj.comp_one
    (Over.homMk w (Category.assoc _ _ _).symm :
      Over.mk ((w ≫ v) ≫ pullback.snd T.hom p) ⟶ Over.mk (v ≫ pullback.snd T.hom p)))).symm

/-- The unit of `G_{X^I,O}(T)` over `x` is `one`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
instance : One (Arc p 𝒢 T x) := ⟨one⟩

/-- The inverse `μ⁻¹`: pointwise, through the inverse of `𝒢`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
def inv (a : Arc p 𝒢 T x) : Arc p 𝒢 T x where
  μ V _ v h := (a.toOver V v h)⁻¹.left
  μ_hom V _ v h := Over.w (a.toOver V v h)⁻¹
  μ_natural V W _ _ w v h h' := by
    show (a.toOver W _ h')⁻¹.left = w ≫ (a.toOver V v h)⁻¹.left
    rw [← a.toOver_natural w v h h', ← GrpObj.comp_inv]
    rfl

/-- The inverse of `G_{X^I,O}(T)` over `x` is `inv`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
instance : Inv (Arc p 𝒢 T x) := ⟨inv⟩

/-- `G_{X^I,O}(T)` over `x` is a group under the pointwise product, unit and inverse of `𝒢`.
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
instance : Group (Arc p 𝒢 T x) where
  mul_assoc a b c := by
    ext V _ v h
    exact congrArg CommaMorphism.left
      (mul_assoc (a.toOver V v h) (b.toOver V v h) (c.toOver V v h))
  one_mul a := by
    ext V _ v h
    exact congrArg CommaMorphism.left (one_mul (a.toOver V v h))
  mul_one a := by
    ext V _ v h
    exact congrArg CommaMorphism.left (mul_one (a.toOver V v h))
  inv_mul_cancel a := by
    ext V _ v h
    exact congrArg CommaMorphism.left (inv_mul_cancel (a.toOver V v h))

/-- The pullback `f^*μ` along `f : T' → T`, over `x ∘ f`: `μ` restricted along `X ×_S f`, which
maps `Γ_{x ∘ f}` into `Γ_x` (it carries the graph of `xᵢ ∘ f` to the graph of `xᵢ`).
See more: mirkovic-vilonen-geometric-satake, §5, eq. (5.5).
Catalogue: rt-def-global-positive-loop-group-scheme-g-x-n-o. -/
def comap {T' : Over S} (f : T' ⟶ T) (a : Arc p 𝒢 T x) : Arc p 𝒢 T' (fun i => f ≫ x i) :=
  have hΓ : ∀ z ∈ graphs p (fun i => f ≫ x i), ((Over.pullback p).map f).left z ∈ graphs p x := by
    refine closure_minimal (s := ⋃ i, Set.range (graph p (f ≫ x i)))
      (t := ((Over.pullback p).map f).left ⁻¹' (graphs p x : Set (pullback T.hom p : Scheme.{u})))
      ?_ ((graphs p x).isClosed.preimage ((Over.pullback p).map f).left.continuous)
    rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
    have hg : graph p (f ≫ x i) ≫ ((Over.pullback p).map f).left = f.left ≫ graph p (x i) := by
      apply pullback.hom_ext
      · simp only [graph, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, Category.id_comp, Category.comp_id]
      · simp only [graph, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
          Over.comp_left]
    show ((Over.pullback p).map f).left (graph p (f ≫ x i) t) ∈ graphs p x
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
    exact subset_closure (Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩)
  { μ V _ v h := a.μ V (v ≫ ((Over.pullback p).map f).left) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact hΓ _ (h ⟨z, rfl⟩))
    μ_hom V _ v h := (a.μ_hom V _ _).trans (by rw [Category.assoc, pullbackMap_snd])
    μ_natural V W _ _ w v h h' := by
      refine Eq.trans ?_ (a.μ_natural V W w _ _ ?_)
      · congr 1
      · rintro _ ⟨z, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact hΓ _ (h ⟨w z, rfl⟩) }

end GlobalArcGroup.Arc

/-- `X^{(d)}(T)`: closed `D ⊂ X_T` finite, flat, of finite presentation over `T`, of rank `d` at
every point of `T` (Mathlib's `Scheme.Hom.finrank`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-def-symmetric-product-curve. -/
structure SymmetricProduct (d : ℕ) (T : Over S) where
  /-- The ideal sheaf of `D ⊂ X_T`. -/
  ideal : (pullback T.hom p).IdealSheafData
  finite : IsFinite (ideal.subschemeι ≫ pullback.fst _ _)
  flat : Flat (ideal.subschemeι ≫ pullback.fst _ _)
  finitePresentation : LocallyOfFinitePresentation (ideal.subschemeι ≫ pullback.fst _ _)
  rank : ∀ t : T.left, (ideal.subschemeι ≫ pullback.fst _ _).finrank t = d

/-- `Gr^{(d)} → X^{(d)}`: triples `(D, E, β)`, `D ∈ X^{(d)}(T)`, `β` a trivialisation of `E` on
`X_T − D`.
See more: zhu-intro-affine-grassmannians, (3.1.24).
Catalogue: rt-def-symmetrized-beilinson-drinfeld-grassmannian. -/
structure SymmetrizedBeilinsonDrinfeldGrassmannian (d : ℕ) extends Bun p 𝒢 where
  /-- The divisor `D`. -/
  divisor : SymmetricProduct p d base
  /-- The trivialisation `β` of `E` off `D`. -/
  triv : Scheme.Torsor.Section 𝒢 torsor divisor.ideal.support.compl

namespace SymmetrizedBeilinsonDrinfeldGrassmannian

variable {p 𝒢} {d : ℕ}

/-- A morphism of `Gr^{(d)}`: a morphism of `Bun_𝒢` over `f : T' → T` with `D' = f^*D`, `β' = f^*β`.
See more: zhu-intro-affine-grassmannians, (3.1.24).
Catalogue: rt-def-symmetrized-beilinson-drinfeld-grassmannian. -/
@[ext]
structure Hom (a b : SymmetrizedBeilinsonDrinfeldGrassmannian p 𝒢 d) where
  /-- The underlying morphism of `Bun_𝒢`. -/
  toHom : a.toBun ⟶ b.toBun
  divisor_comp : a.divisor.ideal =
    b.divisor.ideal.comap ((Over.pullback p).map (Bun.Hom.base toHom)).left
  triv_comp : Bun.Hom.Restricts toHom a.triv b.triv

/-- The identity morphism of `(D, E, β)`.
See more: zhu-intro-affine-grassmannians, (3.1.24).
Catalogue: rt-def-symmetrized-beilinson-drinfeld-grassmannian. -/
def Hom.id (a : SymmetrizedBeilinsonDrinfeldGrassmannian p 𝒢 d) : Hom a a where
  toHom := 𝟙 a.toBun
  divisor_comp := by
    show a.divisor.ideal = a.divisor.ideal.comap ((Over.pullback p).map (𝟙 a.base)).left
    simp only [Over.pullback_obj_left, CategoryTheory.Functor.map_id, Over.id_left,
      Scheme.IdealSheafData.comap_id]
  triv_comp := by
    refine ⟨𝟙 _, ?_, ?_⟩
    · show 𝟙 _ ≫ Scheme.Opens.ι a.divisor.ideal.support.compl = Scheme.Opens.ι
        a.divisor.ideal.support.compl ≫ ((Over.pullback p).map (𝟙 a.base)).left
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id a.triv.toHom).trans (Category.id_comp a.triv.toHom).symm

/-- The composite of morphisms of `Gr^{(d)}`.
See more: zhu-intro-affine-grassmannians, (3.1.24).
Catalogue: rt-def-symmetrized-beilinson-drinfeld-grassmannian. -/
def Hom.comp {a b c : SymmetrizedBeilinsonDrinfeldGrassmannian p 𝒢 d} (f : Hom a b) (g : Hom b c) :
    Hom a c :=
  Hom.mk (f.toHom ≫ g.toHom) (by
    show a.divisor.ideal = c.divisor.ideal.comap
      ((Over.pullback p).map (Bun.Hom.base f.toHom ≫ Bun.Hom.base g.toHom)).left
    rw [Functor.map_comp, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← g.divisor_comp]
    exact f.divisor_comp) (by
    obtain ⟨v, hv, sv⟩ := g.triv_comp
    obtain ⟨u, hu, su⟩ := f.triv_comp
    refine ⟨u ≫ v, ?_, ?_⟩
    · show (u ≫ v) ≫ Scheme.Opens.ι c.divisor.ideal.support.compl = Scheme.Opens.ι
        a.divisor.ideal.support.compl ≫
          ((Over.pullback p).map (Bun.Hom.base f.toHom ≫ Bun.Hom.base g.toHom)).left
      rw [Category.assoc, hv, reassoc_of% hu, Functor.map_comp, Over.comp_left]
    · show a.triv.toHom ≫ (Bun.Hom.tot f.toHom ≫ Bun.Hom.tot g.toHom).left =
        (u ≫ v) ≫ c.triv.toHom
      rw [Over.comp_left, reassoc_of% su, sv, Category.assoc])

/-- `Gr^{(d)}` as a category (fibred in groupoids over `Sch/S`).
See more: zhu-intro-affine-grassmannians, (3.1.24).
Catalogue: rt-def-symmetrized-beilinson-drinfeld-grassmannian. -/
instance : Category (SymmetrizedBeilinsonDrinfeldGrassmannian p 𝒢 d) where
  Hom := Hom
  id a := Hom.id a
  comp f g := Hom.comp f g
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

end SymmetrizedBeilinsonDrinfeldGrassmannian

end AlgebraicGeometry
