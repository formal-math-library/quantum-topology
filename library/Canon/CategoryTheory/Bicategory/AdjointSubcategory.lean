import Canon.CategoryTheory.Bicategory.Basic
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Geometry.Manifold.Bordism.Halation

universe w v u

open CategoryTheory
open Set Topology Manifold
open scoped ContDiff

noncomputable section

namespace CategoryTheory
namespace Bicategory

variable (K : Type u) [Bicategory.{w, v} K]

/-- A predicate on the 1-morphisms of a bicategory which holds for identities and is stable under
composition. This is what one needs to cut out a sub-2-category that keeps every object and every
2-morphism between the selected 1-morphisms.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
structure MorphismClass where
  /-- Membership of a 1-morphism. -/
  mem : ∀ {x y : K}, (x ⟶ y) → Prop
  id_mem : ∀ x : K, mem (𝟙 x)
  comp_mem : ∀ {x y z : K} {k : x ⟶ y} {l : y ⟶ z},
    mem k → mem l → mem (k ≫ l)

variable {K}

/-- Auxiliary: a wrapper around the objects of `K`, serving as the carrier of the sub-2-category
cut out by an arbitrary class `Q` (every object, the 1-morphisms in `Q`, every 2-morphism between
them). With `Q` arbitrary this is not `C^L`; the printed `C^L` is the special case
`LeftAdjointSub K = (leftAdjoints K).Sub`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered (auxiliary; the printed notion is `C^L`,
`LeftAdjointSub`).
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
@[nolint unusedArguments]
structure MorphismClass.Sub (_Q : MorphismClass K) : Type u where
  /-- The underlying object of `B`. -/
  as : K

/-- A 1-morphism of `Q.Sub` is a 1-morphism of `K` lying in `Q`; identities and composites are
taken in `K`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
instance MorphismClass.Sub.categoryStruct (Q : MorphismClass K) :
    CategoryStruct.{v} Q.Sub where
  Hom x y := {k : x.as ⟶ y.as // Q.mem k}
  id x := ⟨𝟙 x.as, Q.id_mem x.as⟩
  comp k l :=
    ⟨Subtype.val k ≫ Subtype.val l, Q.comp_mem (Subtype.property k) (Subtype.property l)⟩

/-- Between two 1-morphisms of `Q.Sub`, the 2-morphisms are all those of `K`. Thus the word
⸤full⸥ of the source is taken to mean locally full: no 2-morphism is discarded, in contrast with
the core of Definition 2.14, where only invertible ones survive.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
instance MorphismClass.Sub.homCategory (Q : MorphismClass K) (x y : Q.Sub) :
    Category.{w} (x ⟶ y) where
  Hom k l := Subtype.val k ⟶ Subtype.val l
  id k := 𝟙 (Subtype.val k)
  comp σ τ := σ ≫ τ
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Auxiliary: for any class `Q`, the bicategory `Q.Sub`, whose whiskerings, associators and
unitors are inherited from `K`. Taking `Q = leftAdjoints K` gives the printed `C^L`
(`LeftAdjointSub K`). Other choices, such as all 1-morphisms or `rightAdjoints K`, generally give
something else, though the classes may agree, for instance if `K` admits duals for 1-morphisms
(Definition A.8).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered (auxiliary; the printed notion is `C^L`,
`LeftAdjointSub`).
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
instance MorphismClass.Sub.bicategory (Q : MorphismClass K) :
    Bicategory.{w, v} Q.Sub where
  whiskerLeft k _ _ σ := Subtype.val k ◁ σ
  whiskerRight σ l := σ ▷ Subtype.val l
  associator k l m :=
    let c := α_ (Subtype.val k) (Subtype.val l) (Subtype.val m)
    ⟨c.hom, c.inv, c.hom_inv_id, c.inv_hom_id⟩
  leftUnitor k :=
    let c := λ_ (Subtype.val k)
    ⟨c.hom, c.inv, c.hom_inv_id, c.inv_hom_id⟩
  rightUnitor k :=
    let c := ρ_ (Subtype.val k)
    ⟨c.hom, c.inv, c.hom_inv_id, c.inv_hom_id⟩
  whiskerLeft_id k l := Bicategory.whiskerLeft_id (Subtype.val k) (Subtype.val l)
  whiskerLeft_comp k _ _ _ σ τ := Bicategory.whiskerLeft_comp (Subtype.val k) σ τ
  id_whiskerLeft σ := Bicategory.id_whiskerLeft σ
  comp_whiskerLeft k l _ _ σ := Bicategory.comp_whiskerLeft (Subtype.val k) (Subtype.val l) σ
  id_whiskerRight k l := Bicategory.id_whiskerRight (Subtype.val k) (Subtype.val l)
  comp_whiskerRight σ τ m := Bicategory.comp_whiskerRight σ τ (Subtype.val m)
  whiskerRight_id σ := Bicategory.whiskerRight_id σ
  whiskerRight_comp σ l m := Bicategory.whiskerRight_comp σ (Subtype.val l) (Subtype.val m)
  whisker_assoc k _ _ σ m := Bicategory.whisker_assoc (Subtype.val k) σ (Subtype.val m)
  whisker_exchange σ τ := Bicategory.whisker_exchange σ τ
  pentagon k l m p :=
    Bicategory.pentagon (Subtype.val k) (Subtype.val l) (Subtype.val m) (Subtype.val p)
  triangle k l := Bicategory.triangle (Subtype.val k) (Subtype.val l)

variable (K)

/-- The left adjoints of `K`, that is, the 1-morphisms satisfying `IsLeftAdjoint`, as a class
`K_L`: identities are left adjoints, and so are composites of left adjoints. It is the class
defining `C^L`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
def leftAdjoints : MorphismClass K where
  mem k := IsLeftAdjoint k
  id_mem x := IsLeftAdjoint.mk (Adjunction.id x)
  comp_mem := by
    rintro _ _ _ _ _ ⟨⟨r⟩⟩ ⟨⟨s⟩⟩
    exact IsLeftAdjoint.mk (r.adj.comp s.adj)

/-- The full subcategory `C^L` of `C` on the left adjoints, defined as `(leftAdjoints K).Sub`. Its
structure comes from the instances `MorphismClass.Sub.categoryStruct`,
`MorphismClass.Sub.homCategory` and `MorphismClass.Sub.bicategory`. A 1-morphism is one of `K`
that has a right adjoint in `K`, and "full" means locally full: all 2-morphisms of `K` are kept.
An arbitrary bicategory `K` plays the role of the source's 2-category `C`. Not claimed: that `C^L`
is symmetric monoidal.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.3, unnumbered.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
abbrev LeftAdjointSub : Type u :=
  (leftAdjoints K).Sub

/-- The class `K_R` of right adjoints of `K`: those 1-morphisms that have a left adjoint in `K`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def rightAdjoints : MorphismClass K where
  mem k := IsRightAdjoint k
  id_mem x := IsRightAdjoint.mk (Adjunction.id x)
  comp_mem := by
    rintro _ _ _ _ _ ⟨⟨l⟩⟩ ⟨⟨m⟩⟩
    exact IsRightAdjoint.mk (m.adj.comp l.adj)

variable {K}

/-- The existence in `K` of a chain `f ⊣ f₁ ⊣ ⋯ ⊣ fₙ` of `n` successive right adjoints starting
at `f`; for `n = 0` nothing is required.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def HasRightAdjointChain :
    ℕ → ∀ {x y : K}, (x ⟶ y) → Prop
  | 0, _, _, _ => True
  | m + 1, _, _, k => ∃ r, Nonempty (k ⊣ r) ∧ HasRightAdjointChain m r

/-- The existence in `K` of a chain `fₙ ⊣ ⋯ ⊣ f₁ ⊣ f` of `n` successive left adjoints ending
at `f`; for `n = 0` nothing is required.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def HasLeftAdjointChain :
    ℕ → ∀ {x y : K}, (x ⟶ y) → Prop
  | 0, _, _, _ => True
  | m + 1, _, _, k => ∃ l, Nonempty (l ⊣ k) ∧ HasLeftAdjointChain m l

variable (K)

/-- The iterated class `K_L^N = ((K_L)_L ⋯)_L`, consisting of the 1-morphisms from which a chain
of `N` successive right adjoints starts.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def leftAdjointsIter (N : ℕ) : MorphismClass K where
  mem k := HasRightAdjointChain N k
  id_mem x := by
    induction N with
    | zero => exact True.intro
    | succ m hm => exact ⟨𝟙 x, ⟨Adjunction.id x⟩, hm⟩
  comp_mem := by
    induction N with
    | zero =>
      intros
      exact True.intro
    | succ m hm =>
      intro _ _ _ _ _ hk hl
      obtain ⟨r, ⟨adj⟩, hr⟩ := hk
      obtain ⟨s, ⟨adj'⟩, hs⟩ := hl
      refine ⟨s ≫ r, ⟨adj.comp adj'⟩, ?_⟩
      exact hm hs hr

/-- The iterated class `K_R^N`, consisting of the 1-morphisms at which a chain of `N` successive
left adjoints ends.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def rightAdjointsIter (N : ℕ) : MorphismClass K where
  mem k := HasLeftAdjointChain N k
  id_mem x := by
    induction N with
    | zero => exact True.intro
    | succ m hm => exact ⟨𝟙 x, ⟨Adjunction.id x⟩, hm⟩
  comp_mem := by
    induction N with
    | zero =>
      intros
      exact True.intro
    | succ m hm =>
      intro _ _ _ _ _ hk hl
      obtain ⟨r, ⟨adj⟩, hr⟩ := hk
      obtain ⟨s, ⟨adj'⟩, hs⟩ := hl
      refine ⟨s ≫ r, ⟨adj'.comp adj⟩, ?_⟩
      exact hm hs hr

/-- The intersection `K_L^∞ = ⋂ₙ K_L^n`: 1-morphisms having chains of successive right adjoints of
every finite length `n`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def leftAdjointsInfty : MorphismClass K where
  mem k := ∀ m, HasRightAdjointChain m k
  id_mem x := fun m => (leftAdjointsIter K m).id_mem x
  comp_mem hk hl := fun m => (leftAdjointsIter K m).comp_mem (hk m) (hl m)

/-- The intersection `K_R^∞ = ⋂ₙ K_R^n`: 1-morphisms having chains of successive left adjoints of
every finite length `n`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose before Definition A.8).
Catalogue: qt-con-iterated-sub-2-categories-b-l-n-b-l-b-r-n-b-r-of-successive. -/
def rightAdjointsInfty : MorphismClass K where
  mem k := ∀ m, HasLeftAdjointChain m k
  id_mem x := fun m => (rightAdjointsIter K m).id_mem x
  comp_mem hk hl := fun m => (rightAdjointsIter K m).comp_mem (hk m) (hl m)

/-- The largest sub-2-category of `K` that admits duals for 1-morphisms, written `K^{d1}` and
constructed as `(K_L^∞)_R^∞`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.4, unnumbered (prose after Lemma A.10).
Catalogue: qt-not-notation-b-d1-for-the-maximal-sub-2-category-of-b-admitting. -/
abbrev DualsForOneMorphisms : Type u := MorphismClass.Sub <|
  rightAdjointsInfty (MorphismClass.Sub (leftAdjointsInfty K))

end Bicategory
end CategoryTheory

local notation "𝓑" d:max =>
  ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)
local notation "𝔽" d:max =>
  EuclideanSpace ℝ (Fin (d + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))

/-- An object of `Bord^fr⟨n, n+1⟩`: a closed smooth `n`-manifold with a framing of `(1) ⊕ TY`.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
structure ClosedFramedManifold (d : ℕ) where
  /-- The underlying manifold. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier] [chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  [isManifold : IsManifold (𝓡 d) ∞ carrier]
  [compactSpace : CompactSpace carrier] [t2Space : T2Space carrier]
  /-- The framing of `(1) ⊕ TY`. -/
  framing : DFraming (𝓡 d) carrier (d + 1)

namespace ClosedFramedManifold

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space

variable {n : ℕ} {W W' Y : Type*}
variable [TopologicalSpace W] [ChartedSpace
  (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W] [IsManifold (𝓑 n) ∞ W]
variable [TopologicalSpace W'] [ChartedSpace
  (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W'] [IsManifold (𝓑 n) ∞ W']
variable [TopologicalSpace Y]
variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]

/-- `ψ` (on `TW`) restricts along `ι : Y → ∂W` to `φ` (on `(1) ⊕ TY`): for a smooth normal
field `ν` with `s ·` (last chart coordinate) `> 0` (`s = 1` inward, `s = -1` outward),
`ψ(t ν + dι v)` is `φ(t, v)` with the `(1)`-coordinate moved to the normal (last) slot. Smoothness
of `ν` makes it the velocity at `∂W` of some collar, along which two bordisms can be glued.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def RestrictsTo (τ : DFraming (𝓑 n) W (n + 1))
    (σ : DFraming (𝓡 n) Y (n + 1)) (e : Y → W) (c : ℝ) : Prop :=
  ∃ ν : ∀ p, TangentSpace (𝓑 n) (e p),
    ContMDiff (𝓡 n) (𝓑 n).tangent ∞ (fun p => (⟨e p, ν p⟩ : TangentBundle (𝓑 n) W)) ∧
    (∀ p, 0 < c * WithLp.ofLp (Prod.snd (ν p)) 0) ∧
    ∀ p (t : 𝔽 n) (v : TangentSpace (𝓡 n) p),
      (τ.toFraming.toTrivialization
          ⟨e p, (0, (∑ j, WithLp.ofLp t j) • ν p + mfderiv (𝓡 n) (𝓑 n) e p v)⟩).2.2 =
        ((σ.toFraming.toTrivialization ⟨p, (t, v)⟩).2.2,
          WithLp.toLp 2 fun _ => ∑ j, WithLp.ofLp (σ.toFraming.toTrivialization ⟨p, (t, v)⟩).2.1 j)

/-- `f : W → W'` carries the framing `ψ` of `TW` to `ψ'`: `ψ'(df w) = ψ(w)`.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def IsCarriedBy (τ : DFraming (𝓑 n) W (n + 1))
    (τ' : DFraming (𝓑 n) W' (n + 1)) (g : W → W') : Prop :=
  ∀ p v, (τ'.toFraming.toTrivialization ⟨g p, (0, mfderiv (𝓑 n) (𝓑 n) g p v)⟩).2 =
    (τ.toFraming.toTrivialization ⟨p, (0, v)⟩).2

/-- A morphism of framed closed manifolds `M → N`, before passing to classes: a compact smooth
`(n+1)`-manifold `W` whose boundary is the disjoint union of smoothly embedded copies of `M` and
`N`, together with a framing of `TW` itself (no stabilization). On the boundary this framing
restricts to those of `M` and `N`, using an inward normal at `M` and an outward one at `N`. Unlike
in the source, there are no collars on which the framing is a product: it is prescribed only at the
points of the ends.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
structure Cobordism
    (M N : ClosedFramedManifold.{u} n) where
  /-- The total space. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W] [chartedSpace : ChartedSpace
    (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [isManifold : IsManifold (𝓑 n) ∞ W] [compactSpace : CompactSpace W] [t2Space : T2Space W]
  /-- The framing of `TX`. -/
  framing :
    DFraming (𝓑 n) W (n + 1)
  /-- The incoming end. -/
  inclIn : M.carrier → W
  /-- The outgoing end. -/
  inclOut : N.carrier → W
  isSmoothEmbedding_inclIn :
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ inclIn
  isSmoothEmbedding_inclOut :
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ inclOut
  disjoint_range :
    Disjoint (Set.range inclIn) (Set.range inclOut)
  range_union :
    Set.range inclIn ∪ Set.range inclOut = (𝓑 n).boundary W
  restrictsTo_in :
    RestrictsTo framing M.framing inclIn 1
  restrictsTo_out :
    RestrictsTo framing N.framing inclOut (-1)

attribute [instance]
  Cobordism.topologicalSpace Cobordism.chartedSpace
  Cobordism.isManifold Cobordism.compactSpace Cobordism.t2Space

/-- `X ≈ X'`: a diffeomorphism compatible with the ends carrying a framing `ψ` of `X` to that of
`X'`, with an isotopy of framings from the framing of `X` to `ψ` (`Manifold.DFraming.Isotopy`)
through framings each restricting to the framings of the ends.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def Cobordism.Diffeomorphic {M N : ClosedFramedManifold.{u} n}
    (A B : Cobordism M N) : Prop :=
  ∃ (g : Diffeomorph (𝓑 n) (𝓑 n) A.W B.W ∞) (θ : DFraming (𝓑 n) A.W (n + 1))
    (H : A.framing.Isotopy θ),
    g ∘ A.inclIn = B.inclIn ∧
    g ∘ A.inclOut = B.inclOut ∧
    IsCarriedBy θ B.framing g ∧
    ∀ s,
      RestrictsTo (H.toFun s) M.framing A.inclIn 1 ∧
      RestrictsTo (H.toFun s) N.framing A.inclOut (-1)

/-- `X` is glued from `X₁ : Y₀ → Y₁` and `X₂ : Y₁ → Y₂`: smooth closed embeddings with injective
derivative carrying the framings, covering `X`, meeting exactly in `Y₁`, restricting to the ends.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def Cobordism.IsGluing {M N P : ClosedFramedManifold.{u} n}
    (A : Cobordism M N) (B : Cobordism N P) (C : Cobordism M P) : Prop :=
  ∃ (i : A.W → C.W) (j : B.W → C.W),
    ContMDiff (𝓑 n) (𝓑 n) ∞ i ∧
    IsClosedEmbedding i ∧
    (∀ a, Function.Injective (mfderiv (𝓑 n) (𝓑 n) i a)) ∧
    ContMDiff (𝓑 n) (𝓑 n) ∞ j ∧
    IsClosedEmbedding j ∧
    (∀ b, Function.Injective (mfderiv (𝓑 n) (𝓑 n) j b)) ∧
    IsCarriedBy A.framing C.framing i ∧
    IsCarriedBy B.framing C.framing j ∧
    range i ∪ range j = univ ∧
    range i ∩ range j = range (i ∘ A.inclOut) ∧
    i ∘ A.inclOut = j ∘ B.inclIn ∧
    i ∘ A.inclIn = C.inclIn ∧
    j ∘ B.inclOut = C.inclOut

/-- A morphism `Y₀ ⟶ Y₁` of `Bord^fr⟨n, n+1⟩`: a class of framed bordisms under `Diffeomorphic`.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
def CobordismClass
    (M N : ClosedFramedManifold.{u} n) : Type (u + 1) :=
  Quot (@Cobordism.Diffeomorphic n M N)

end ClosedFramedManifold

open ClosedFramedManifold in
/-- The structure of the framed bordism category `Bord^fr⟨d, d+1⟩`, which is Freed's
`Bordfr⟨n-1,n⟩` with `n = d + 1`. It consists of identities and a composition on
classes of framed bordisms, subject to the category laws and to the requirement that every
composite be represented by a gluing. As gluing of manifolds is not available in Mathlib, the
composition is given as data and its properties are fields.

For `d ≥ 1` no such structure exists. Bordisms have no collars here, so the framings of two of them,
while agreeing along the common end, can have different derivatives there; they are then not the
parts of one smooth framing, and `exists_isGluing` fails. The category of the source needs bordisms
with collars.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
structure UnstablyFramedBordismCategory (d : ℕ) where
  /-- The identity `1_Y`. -/
  id (M : ClosedFramedManifold.{u} d) : CobordismClass M M
  /-- Composition, `X₁` then `X₂`. -/
  comp {M N P : ClosedFramedManifold.{u} d} :
    CobordismClass M N → CobordismClass N P → CobordismClass M P
  exists_isGluing {M N P : ClosedFramedManifold.{u} d}
    (A : Cobordism M N) (B : Cobordism N P) :
    ∃ C, A.IsGluing B C ∧ comp (Quot.mk _ A) (Quot.mk _ B) = Quot.mk _ C
  id_comp {M N : ClosedFramedManifold.{u} d} (a : CobordismClass M N) :
    comp (id M) a = a
  comp_id {M N : ClosedFramedManifold.{u} d} (a : CobordismClass M N) :
    comp a (id N) = a
  assoc {M N P Q : ClosedFramedManifold.{u} d}
    (a : CobordismClass M N) (b : CobordismClass N P) (c : CobordismClass P Q) :
    comp (comp a b) c = comp a (comp b c)

/-- The Mathlib category determined by `S`: its objects are the closed framed `d`-manifolds and
its morphisms the classes of framed bordisms, that is, `Bord^fr⟨d, d+1⟩`. For `d ≥ 1` there is no
such `S`, as bordisms have no collars here.
See more: Freed, The cobordism hypothesis, p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
@[instance_reducible]
def UnstablyFramedBordismCategory.toCategory {d : ℕ}
    (S : UnstablyFramedBordismCategory.{u} d) : Category (ClosedFramedManifold.{u} d) where
  Hom := @ClosedFramedManifold.CobordismClass d
  id := S.id
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc
