import Canon.Geometry.Manifold.Bordism.Halation
import Canon.Geometry.Manifold.Bordism.Bicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.DoubleCategory.Pseudo
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

open Set Topology Manifold CategoryTheory Module TopologicalSpace MonoidalCategory
open scoped ContDiff

noncomputable section

namespace SmoothManifoldCat

variable {X Y : SmoothManifoldCat} {k n : ℕ}

/-- Two maps defined on open sets around `K` have the same germ along `K`: some neighbourhood of
`K` exists on which they agree wherever both are defined.

See more: standard textbooks -/
def GermEq {P Z : Type} [TopologicalSpace P] (K : Set P) {U U' : Opens P} (f : U → Z)
    (g : U' → Z) : Prop :=
  K ⊆ U ∧ K ⊆ U' ∧ ∃ O ∈ 𝓝ˢ K, ∀ y ∈ O, ∀ (h₁ : y ∈ U) (h₂ : y ∈ U'), f ⟨y, h₁⟩ = g ⟨y, h₂⟩

def GermCompEq {P Q Z : Type} [TopologicalSpace P] [TopologicalSpace Q] (K : Set P)
    {U : Opens P} (f : U → Q) {U' : Opens Q} (χ : U' → Z) {U'' : Opens P} (g : U'' → Z) : Prop :=
  ∃ O ∈ 𝓝ˢ K, ∀ y ∈ O, ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ U''),
    χ ⟨_, h₂⟩ = g ⟨y, h₃⟩

def GermChainEq {P Q R R' Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace R'] (K : Set P) {U : Opens P} (f : U → Q)
    {U' : Opens Q} (χ : U' → Z) {V : Opens P} (g : V → R) {V' : Opens R} (g' : V' → R')
    {V'' : Opens R'} (ψ : V'' → Z) : Prop :=
  ∃ O ∈ 𝓝ˢ K, ∀ y ∈ O, ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ V)
    (h₄ : g ⟨y, h₃⟩ ∈ V') (h₅ : g' ⟨_, h₄⟩ ∈ V''), χ ⟨_, h₂⟩ = ψ ⟨_, h₅⟩

/-- A representative of a map of halations from that of `X` in `h.Y` to `Y` over `f`: an embedding
of an open neighbourhood of `X`, restricting to `f` on `X`.

See more: schommer-pries-thesis-2d-extended-tqft p.226
See more: pstragowski-dualizable-objects-bicategories p.47
Convention: a map of pro-manifolds is given by a representative on some neighbourhood; representatives with the same germ along `X`, in the sense of `GermEq`, give the same map, and the classes are taken in `HaloedObject.HaloIso`. -/
structure CoorientedHalation.Germ (h : X.CoorientedHalation k) (Y : SmoothManifoldCat)
    (f : X.M → Y.M) where
  nbhd : h.emb.NbhdIndex
  toEmb : InteriorEmbedding (h.Y.ofOpens nbhd.1) Y
  apply_emb : ∀ x, toEmb.toFun ⟨h.emb.toFun x, nbhd.2.1 ⟨x, rfl⟩⟩ = f x

def CoorientedHalation.Germ.refl (h : X.CoorientedHalation k) : h.Germ h.Y h.emb.toFun where
  nbhd := ⟨⟨h.Y.I.interior h.Y.M, h.Y.I.isOpen_interior (n := ∞)
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])⟩,
    h.emb.range_subset_interior, subset_rfl⟩
  toEmb := ⟨Subtype.val, (IsSmoothEmbedding.of_opens (I := h.Y.I) (M := h.Y.M) (n := ∞) _ :),
    fun _ ⟨y, hy⟩ => hy ▸ y.2⟩
  apply_emb _ := rfl

def CoorientedHalation.Germ.IsNormalTo {h : X.CoorientedHalation k} {f : X.M → Y.M}
    (ψ : h.Germ Y f) (R : Set Y.M) (s : ℝ) : Prop :=
  ∀ x, ∃ b : Basis (Fin h.emb.codim) ℝ (h.emb.normalSpace x),
    b.orientation = h.coorientation.orientation x ∧ ∀ i, ∃ v : TangentSpace h.Y.I (h.emb.toFun x),
      b i = Submodule.Quotient.mk v ∧ ∃ γ : ℝ → Y.M, γ 0 = f x ∧ ContMDiff 𝓘(ℝ, ℝ) Y.I ∞ γ ∧
        mfderiv 𝓘(ℝ, ℝ) Y.I γ 0 (1 : ℝ) =
          mfderiv h.Y.I Y.I ψ.toEmb.toFun ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩ v ∧
        ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ (s * t) ∈ R

def CoorientedHalation.Germ.PreservesCoorientation {h : X.CoorientedHalation k}
    {h' : Y.CoorientedHalation k} {f : X.M → Y.M} (ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)) : Prop :=
  ∀ x, ∃ (b : Basis (Fin h.emb.codim) ℝ (h.emb.normalSpace x))
    (c : Basis (Fin h'.emb.codim) ℝ (h'.emb.normalSpace (f x))),
    b.orientation = h.coorientation.orientation x ∧
      c.orientation = h'.coorientation.orientation (f x) ∧
      ∀ i j, i.val = j.val → ∃ v : TangentSpace h.Y.I (h.emb.toFun x),
        b i = Submodule.Quotient.mk v ∧ c j = Submodule.Quotient.mk
          (mfderiv h.Y.I h'.Y.I ψ.toEmb.toFun ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩ v)

/-- A halo of a manifold: a cooriented halation of dimension `n + 1` with a map into one of
dimension `n + 2`. This is the halo alone. The bicategory of haloed bordisms is described by
`HaloedBordism.BicategoryData`, without a proof that it exists. -/
structure HaloPair (X : SmoothManifoldCat) (n : ℕ) where
  low : X.CoorientedHalation (n + 1)
  top : X.CoorientedHalation (n + 2)
  incl : low.Germ top.Y top.emb.toFun

/-- A representative of a map of haloed manifolds over `φ`: representatives of maps of the two
halations which commute with the inclusions where all are defined.

See more: schommer-pries-thesis-2d-extended-tqft p.226
See more: pstragowski-dualizable-objects-bicategories p.47
Convention: the maps of halations are given by representatives on neighbourhoods, as for `CoorientedHalation.Germ`, and are identified when their germs along `X` agree; `φ` may be any map, and co-orientations are the predicate `HaloPair.Hom.PreservesCoorientation`. -/
structure HaloPair.Hom (hX : X.HaloPair n) (hY : Y.HaloPair n) (φ : X.M → Y.M) where
  low : hX.low.Germ hY.low.Y (hY.low.emb.toFun ∘ φ)
  top : hX.top.Germ hY.top.Y (hY.top.emb.toFun ∘ φ)
  incl_comm : ∀ y (h₁ : y ∈ hX.incl.nbhd.1) (h₂ : hX.incl.toEmb.toFun ⟨y, h₁⟩ ∈ top.nbhd.1)
    (h₃ : y ∈ low.nbhd.1) (h₄ : low.toEmb.toFun ⟨y, h₃⟩ ∈ hY.incl.nbhd.1),
    top.toEmb.toFun ⟨_, h₂⟩ = hY.incl.toEmb.toFun ⟨_, h₄⟩

def HaloPair.Hom.refl (hX : X.HaloPair n) : hX.Hom hX id where
  low := CoorientedHalation.Germ.refl hX.low
  top := CoorientedHalation.Germ.refl hX.top
  incl_comm _ _ _ _ _ := rfl

def HaloPair.Hom.PreservesCoorientation {hX : X.HaloPair n} {hY : Y.HaloPair n}
    {φ : X.M → Y.M} (H : hX.Hom hY φ) : Prop :=
  H.low.PreservesCoorientation ∧ H.top.PreservesCoorientation

def HaloPair.Hom.IsTopNormalTo {hX : X.HaloPair n} {hY : Y.HaloPair n} {φ : X.M → Y.M}
    (H : hX.Hom hY φ) (s : ℝ) : Prop :=
  ∀ x, ∃ b : Basis (Fin hX.top.emb.codim) ℝ (hX.top.emb.normalSpace x),
    b.orientation = hX.top.coorientation.orientation x ∧ ∀ i,
    ∃ v : TangentSpace hX.top.Y.I (hX.top.emb.toFun x), b i = Submodule.Quotient.mk v ∧
      (i.val = 0 → ∃ γ : ℝ → hY.top.Y.M, γ 0 = hY.top.emb.toFun (φ x) ∧
        ContMDiff 𝓘(ℝ, ℝ) hY.top.Y.I ∞ γ ∧ mfderiv 𝓘(ℝ, ℝ) hY.top.Y.I γ 0 (1 : ℝ) =
          mfderiv hX.top.Y.I hY.top.Y.I H.top.toEmb.toFun
            ⟨hX.top.emb.toFun x, H.top.nbhd.2.1 ⟨x, rfl⟩⟩ v ∧
        ∃ ε > (0 : ℝ), (∀ t ∈ Ioo (-ε) ε, γ t ∈ range hY.incl.toEmb.toFun) ∧
          ∀ t ∈ Ioo 0 ε, γ (s * t) ∈ range hY.top.emb.toFun) ∧
      (i.val = 1 → ∃ c : Basis (Fin hY.top.emb.codim) ℝ (hY.top.emb.normalSpace (φ x)),
        c.orientation = hY.top.coorientation.orientation (φ x) ∧ ∀ j,
          c j = Submodule.Quotient.mk (mfderiv hX.top.Y.I hY.top.Y.I H.top.toEmb.toFun
            ⟨hX.top.emb.toFun x, H.top.nbhd.2.1 ⟨x, rfl⟩⟩ v))

/-- `K ∘ H` and `K' ∘ H'` are equal as maps of haloed manifolds: over the same map, and with the
same germs on both halations. -/
def HaloPair.Hom.Commutes {Y' Z : SmoothManifoldCat} {hX : X.HaloPair n} {hY : Y.HaloPair n}
    {hY' : Y'.HaloPair n} {hZ : Z.HaloPair n} {φ : X.M → Y.M} {ψ : Y.M → Z.M}
    {φ' : X.M → Y'.M} {ψ' : Y'.M → Z.M} (H : hX.Hom hY φ) (K : hY.Hom hZ ψ)
    (H' : hX.Hom hY' φ') (K' : hY'.Hom hZ ψ') : Prop :=
  ψ ∘ φ = ψ' ∘ φ' ∧
    GermChainEq (range hX.low.emb.toFun) H.low.toEmb.toFun K.low.toEmb.toFun H'.low.toEmb.toFun
      (Subtype.val : (⊤ : Opens hY'.low.Y.M) → hY'.low.Y.M) K'.low.toEmb.toFun ∧
    GermChainEq (range hX.top.emb.toFun) H.top.toEmb.toFun K.top.toEmb.toFun H'.top.toEmb.toFun
      (Subtype.val : (⊤ : Opens hY'.top.Y.M) → hY'.top.Y.M) K'.top.toEmb.toFun

/-- `L` is the composite `K ∘ H` of maps of haloed manifolds. -/
def HaloPair.Hom.IsComp {Z : SmoothManifoldCat} {hX : X.HaloPair n} {hY : Y.HaloPair n}
    {hZ : Z.HaloPair n} {φ : X.M → Y.M} {ψ : Y.M → Z.M} {θ : X.M → Z.M} (H : hX.Hom hY φ)
    (K : hY.Hom hZ ψ) (L : hX.Hom hZ θ) : Prop :=
  H.Commutes K (HaloPair.Hom.refl hX) L

def TwoHalo.toHaloPair (t : X.TwoHalo) (hX : finrank ℝ X.E < 2) : X.HaloPair 0 :=
  match t with
  | .ofLt _ h₁ h₂ U₁ incl hincl => ⟨h₁, h₂, ⟨U₁, incl, hincl⟩⟩
  | .ofEq h _ => absurd hX (by omega)

end SmoothManifoldCat

open SmoothManifoldCat

/-- A haloed `n`-manifold: a closed `n`-manifold with a halo. Its halations carry no further
structure, such as an orientation or a framing; the variant that does is `FHaloedObject`. -/
structure HaloedObject (n : ℕ) where
  X : SmoothManifoldCat
  finrank_eq : finrank ℝ X.E = n
  compactSpace : CompactSpace X.M
  boundaryless : BoundarylessManifold X.I X.M
  halo : X.HaloPair n

namespace HaloedObject

variable {n : ℕ}

/-- `V''` is the disjoint union of `V` and `V'` over some inclusions of their sources into its source
and of their targets into its target. The inclusions are not part of the statement: a bordism that
joins the same end points in another order is a disjoint union too, over other inclusions. Over
given ones this is `HaloedBordism.IsDisjointUnionAlong`. -/
def IsDisjointUnion (A B C : HaloedObject n) : Prop :=
  ∃ (i : A.X.M → C.X.M) (j : B.X.M → C.X.M), IsSmoothEmbedding A.X.I C.X.I ∞ i ∧
    IsSmoothEmbedding B.X.I C.X.I ∞ j ∧ IsCompl (range i) (range j) ∧
    (∃ H : A.halo.Hom C.halo i, H.PreservesCoorientation) ∧
    ∃ H : B.halo.Hom C.halo j, H.PreservesCoorientation

/-- A representative of an isomorphism of haloed manifolds: a diffeomorphism with representatives
of coorientation-preserving maps of the halations over it.

See more: pstragowski-dualizable-objects-bicategories p.49
See more: pstragowski-dualizable-objects-bicategories p.50
See more: pstragowski-dualizable-objects-bicategories p.61
Convention: an isomorphism is the class of a representative under equality of germs along the manifold, `HaloDiffeo.GermRel`; the set of isomorphisms is `HaloIso`. -/
structure HaloDiffeo (A B : HaloedObject n) where
  toDiffeo : Diffeomorph A.X.I B.X.I A.X.M B.X.M ∞
  hom : A.halo.Hom B.halo toDiffeo
  preservesCoorientation : hom.PreservesCoorientation

def HaloDiffeo.refl (A : HaloedObject n) : A.HaloDiffeo A where
  toDiffeo := Diffeomorph.refl _ _ _
  hom := HaloPair.Hom.refl A.halo
  preservesCoorientation := by
    have hd : ∀ (Y : SmoothManifoldCat) (U : Opens Y.M) (y : U),
        HasMFDerivAt Y.I Y.I (Subtype.val : U → Y.M) y (ContinuousLinearMap.id ℝ Y.E) := by
      intro Y U y
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := Y.I) y] with z hz
        rw [extChartAt_target] at hz
        obtain ⟨hz₁, hz₂⟩ := hz
        have h₁ : Y.I.symm z ∈ ((chartAt Y.H (y : Y.M)).subtypeRestr ⟨y⟩).target := by
          simpa only [Opens.chartAt_eq, mem_preimage] using hz₁
        have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₁
        simp only [Function.comp_apply] at this
        simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq]
        rw [this, (chartAt Y.H (y : Y.M)).right_inv
          ((chartAt Y.H (y : Y.M)).subtypeRestr_target_subset ⟨y⟩ h₁), Y.I.right_inv hz₂]
      · have h₀ := (chartAt Y.H (y : Y.M)).map_subtype_source (hs := ⟨y⟩)
          (mem_chart_source Y.H (y : Y.M))
        have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₀
        simp only [Function.comp_apply] at this
        simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq,
          Y.I.left_inv]
        rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, this,
          (chartAt Y.H (y : Y.M)).left_inv (mem_chart_source Y.H _)]
    have hp : ∀ {k : ℕ} (h : A.X.CoorientedHalation k),
        (CoorientedHalation.Germ.refl h).PreservesCoorientation (h' := h) (f := id) := by
      intro k h x
      obtain ⟨_, hU, _, -, -, hb⟩ := h.coorientation.exists_frame x
      obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
      refine ⟨b, b, hbo, hbo, fun i j hij => ?_⟩
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
      refine ⟨v, hv.symm, ?_⟩
      have hd' : mfderiv h.Y.I h.Y.I (CoorientedHalation.Germ.refl h).toEmb.toFun
          ⟨h.emb.toFun x, (CoorientedHalation.Germ.refl h).nbhd.2.1 ⟨x, rfl⟩⟩ =
          ContinuousLinearMap.id ℝ h.Y.E := (hd _ _ _).mfderiv
      rw [hd', ← Fin.ext hij]
      exact hv.symm
    exact ⟨hp _, hp _⟩

def HaloDiffeo.IsComp {A B C : HaloedObject n} (p : A.HaloDiffeo B) (q : B.HaloDiffeo C)
    (r : A.HaloDiffeo C) : Prop :=
  r.toDiffeo = p.toDiffeo.trans q.toDiffeo ∧
    GermCompEq (range A.halo.low.emb.toFun) p.hom.low.toEmb.toFun q.hom.low.toEmb.toFun
      r.hom.low.toEmb.toFun ∧
    GermCompEq (range A.halo.top.emb.toFun) p.hom.top.toEmb.toFun q.hom.top.toEmb.toFun
      r.hom.top.toEmb.toFun

def HaloDiffeo.GermRel {A B : HaloedObject n} (p q : A.HaloDiffeo B) : Prop :=
  p.toDiffeo = q.toDiffeo ∧
    GermEq (range A.halo.low.emb.toFun) p.hom.low.toEmb.toFun q.hom.low.toEmb.toFun ∧
    GermEq (range A.halo.top.emb.toFun) p.hom.top.toEmb.toFun q.hom.top.toEmb.toFun

def HaloIso (A B : HaloedObject n) : Type :=
  Quot (HaloDiffeo.GermRel (A := A) (B := B))

def HaloIso.toDiffeo {A B : HaloedObject n} (f : A.HaloIso B) :
    Diffeomorph A.X.I B.X.I A.X.M B.X.M ∞ :=
  Quot.lift HaloDiffeo.toDiffeo (fun _ _ h => h.1) f

end HaloedObject

/-- An embedding over `f` of a neighbourhood of `A × {0} × I` in `A × ℝ²`, which carries the points
near `A × {0} × I` with first coordinate of the sign of `s` into `R`.

This is less than an isomorphism of cooriented halations along a vertical side of a 2-bordism: it is
one map and not its germ, and the conditions at the two ends of the side stand in
`HaloedBordism.TwoBordism`.

Convention: a map of halations is given by a representative on some neighbourhood, as for `CoorientedHalation.Germ`; the class of a 2-bordism, `TwoBordismClass`, does not depend on it. -/
structure HaloedObject.VerticalGerm {n : ℕ} (A : HaloedObject n) (Y : SmoothManifoldCat)
    (f : A.X.M × unitInterval → Y.M) (R : Set Y.M) (s : ℝ) where
  nbhd : Opens (A.X.M × (ℝ × ℝ))
  mem_nbhd : ∀ a (t : unitInterval), (a, ((0 : ℝ), (t : ℝ))) ∈ nbhd
  toEmb : InteriorEmbedding
    (⟨_, _, A.X.I.prod 𝓘(ℝ, ℝ × ℝ), nbhd⟩ : SmoothManifoldCat) Y
  apply_zero : ∀ a (t : unitInterval), toEmb.toFun ⟨_, mem_nbhd a t⟩ = f (a, t)
  mem : ∀ a (t : unitInterval), ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
    ∀ h : (a, (s * r, (t : ℝ))) ∈ nbhd, toEmb.toFun ⟨_, h⟩ ∈ R

/-- A haloed 1-bordism from `A` to `B`: a compact manifold of dimension `n + 1` with a halo, whose
boundary is the disjoint union of `A` and `B`. The halations of `A` and `B` are carried to those of
`W`, so that the first normal of `A` points into `W` and that of `B` out of it. -/
structure HaloedBordism {n : ℕ} (A B : HaloedObject n) where
  W : SmoothManifoldCat
  finrank_eq : finrank ℝ W.E = n + 1
  compactSpace : CompactSpace W.M
  halo : W.HaloPair n
  inclIn : A.X.M → W.M
  inclOut : B.X.M → W.M
  injective : Function.Injective inclIn ∧ Function.Injective inclOut
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  range_union : range inclIn ∪ range inclOut = W.I.boundary W.M
  idIn : A.halo.Hom halo inclIn
  idIn_normal : idIn.low.IsNormalTo (range halo.low.emb.toFun) 1
  idIn_top_normal : idIn.IsTopNormalTo 1
  idOut : B.halo.Hom halo inclOut
  idOut_normal : idOut.low.IsNormalTo (range halo.low.emb.toFun) (-1)
  idOut_top_normal : idOut.IsTopNormalTo (-1)

namespace HaloedBordism

variable {n : ℕ} {A B A' B' A'' B'' : HaloedObject n}

/-- `Φ` shows `V` to be the cylinder of `f`: `A × I`, with top halation that of
`A × {0} × I` in `A × ℝ²`, its in-end at time `0` and its out-end at time `1` shifted by `f`.

Only the top halations are compared with `A × ℝ²`. The maps `ψ` and `θ` may both reverse the first
coordinate of `ℝ²`, so `θ` is not asked to be an isomorphism of haloed manifolds.

See more: schommer-pries-thesis-2d-extended-tqft p.227
Convention: the out-end is parametrised through `f`, so that `V` runs from the source of `f` to its target. -/
def IsCylinderAlong (V : HaloedBordism A B) (f : A.HaloDiffeo B)
    (Φ : Diffeomorph (A.X.I.prod (𝓡∂ 1)) V.W.I (A.X.M × unitInterval) V.W.M ∞) : Prop :=
  (∀ a, Φ (a, 0) = V.inclIn a) ∧ (∀ a, Φ (a, 1) = V.inclOut (f.toDiffeo a)) ∧
    ∃ (ψ : A.VerticalGerm V.halo.top.Y (V.halo.top.emb.toFun ∘ Φ) univ 1)
      (θ : A.halo.top.Germ ⟨_, _, A.X.I.prod 𝓘(ℝ, ℝ × ℝ), A.X.M × (ℝ × ℝ)⟩
        (fun a => (a, ((0 : ℝ), (0 : ℝ))))),
      GermChainEq (range A.halo.top.emb.toFun) θ.toEmb.toFun ψ.toEmb.toFun
        (Subtype.val : (⊤ : Opens A.halo.top.Y.M) → A.halo.top.Y.M) V.idIn.top.toEmb.toFun
        (Subtype.val : (⊤ : Opens V.halo.top.Y.M) → V.halo.top.Y.M) ∧
      GermChainEq (range A.halo.top.emb.toFun)
        (fun y => ((θ.toEmb.toFun y).1, ((θ.toEmb.toFun y).2.1, (θ.toEmb.toFun y).2.2 + 1)))
        ψ.toEmb.toFun f.hom.top.toEmb.toFun V.idOut.top.toEmb.toFun
        (Subtype.val : (⊤ : Opens V.halo.top.Y.M) → V.halo.top.Y.M)

/-- `V` is a cylinder of `f`. -/
def IsCylinderOf (V : HaloedBordism A B) (f : A.HaloDiffeo B) : Prop :=
  ∃ Φ, V.IsCylinderAlong f Φ

def IsIdCylinder (V : HaloedBordism A A) : Prop :=
  V.IsCylinderOf (HaloedObject.HaloDiffeo.refl A)

/-- `V''` is the pushout of `V : A → B` and `V' : B → C` along the halations of `B`: `H₁`, `H₂` are
maps of haloed manifolds that cover it, meet in `B` alone, agree there as germs and carry the
outer ends of `V`, `V'` to those of `V''`. That any two bordisms have a gluing is not proved; two
gluings of the same bordisms are diffeomorphic in exactly one way that respects the pieces.

See more: schommer-pries-thesis-2d-extended-tqft p.223
Convention: maps of halations are germ representatives; the pushout is characterised by covering maps that agree along `B`. -/
def IsHaloGluing {C : HaloedObject n} (V : HaloedBordism A B) (V' : HaloedBordism B C)
    (V'' : HaloedBordism A C) {k₁ : V.W.M → V''.W.M} {k₂ : V'.W.M → V''.W.M}
    (H₁ : V.halo.Hom V''.halo k₁) (H₂ : V'.halo.Hom V''.halo k₂) : Prop :=
  Bordism.IsSmoothClosedEmbedding V.W.I V''.W.I k₁ ∧
    Bordism.IsSmoothClosedEmbedding V'.W.I V''.W.I k₂ ∧
    range k₁ ∪ range k₂ = univ ∧ range k₁ ∩ range k₂ = range (k₁ ∘ V.inclOut) ∧
    H₁.PreservesCoorientation ∧ H₂.PreservesCoorientation ∧
    V.idOut.Commutes H₁ V'.idIn H₂ ∧ V.idIn.IsComp H₁ V''.idIn ∧
    V'.idOut.IsComp H₂ V''.idOut ∧
    range H₁.low.toEmb.toFun ∪ range H₂.low.toEmb.toFun ∈
      𝓝ˢ (range V''.halo.low.emb.toFun) ∧
    range H₁.top.toEmb.toFun ∪ range H₂.top.toEmb.toFun ∈
      𝓝ˢ (range V''.halo.top.emb.toFun)

/-- `V''` is the disjoint union of `V` and `V'` through `K`, `K'`, compatibly with the maps `a`,
`a'` of the sources and `b`, `b'` of the targets. Isomorphic bordisms have the same disjoint unions,
whatever local models describe them. -/
def IsDisjointUnionAlong (V : HaloedBordism A B) (V' : HaloedBordism A' B')
    (V'' : HaloedBordism A'' B'') {i : A.X.M → A''.X.M} {i' : A'.X.M → A''.X.M}
    {j : B.X.M → B''.X.M} {j' : B'.X.M → B''.X.M} (a : A.halo.Hom A''.halo i)
    (a' : A'.halo.Hom A''.halo i') (b : B.halo.Hom B''.halo j) (b' : B'.halo.Hom B''.halo j')
    {k : V.W.M → V''.W.M} {k' : V'.W.M → V''.W.M} (K : V.halo.Hom V''.halo k)
    (K' : V'.halo.Hom V''.halo k') : Prop :=
  Bordism.IsSmoothClosedEmbedding V.W.I V''.W.I k ∧
    Bordism.IsSmoothClosedEmbedding V'.W.I V''.W.I k' ∧
    IsCompl (range k) (range k') ∧ K.PreservesCoorientation ∧ K'.PreservesCoorientation ∧
    V.idIn.Commutes K a V''.idIn ∧ V'.idIn.Commutes K' a' V''.idIn ∧
    V.idOut.Commutes K b V''.idOut ∧ V'.idOut.Commutes K' b' V''.idOut

/-- `g` is isotopic to the identity of `V` through embeddings that fix the points of `S`. -/
def IsIsotopicToId (V : HaloedBordism A B) (g : V.W.M → V.W.M) (S : Set V.W.M) : Prop :=
  ∃ H : V.W.M × unitInterval → V.W.M, ContMDiff (V.W.I.prod (𝓡∂ 1)) V.W.I ∞ H ∧
    (∀ t, Bordism.IsSmoothClosedEmbedding V.W.I V.W.I fun x => H (x, t)) ∧
    (∀ x, H (x, 0) = g x ∧ H (x, 1) = x) ∧ ∀ x ∈ S, ∀ t, H (x, t) = x

/-- A haloed 2-bordism from `V` to `W`, twisted by isomorphisms `hA` of the sources and `hB` of the
targets: a compact manifold `S` with a halation, whose boundary consists of `V` and `W` and of the
vertical sides `A × I` and `B × I`. The halations of `V` and `W`, and those of the sides in `A × ℝ²`
and `B × ℝ²`, are carried to that of `S`: the positive normals of `V` and `A × I` point into `S`,
those of `W` and `B × I` out of it. At the corners these maps agree up to the twists. -/
structure TwoBordism (V : HaloedBordism A B) (W : HaloedBordism A' B') (hA : A.HaloDiffeo A')
    (hB : B.HaloDiffeo B') where
  S : SmoothManifoldCat
  finrank_eq : finrank ℝ S.E = n + 2
  compactSpace : CompactSpace S.M
  halo : S.CoorientedHalation (n + 2)
  gV : V.W.M → S.M
  gW : W.W.M → S.M
  fA : A.X.M × unitInterval → S.M
  fB : B.X.M × unitInterval → S.M
  isEmbedding : Bordism.IsSmoothClosedEmbedding V.W.I S.I gV ∧
    Bordism.IsSmoothClosedEmbedding W.W.I S.I gW ∧
    Bordism.IsSmoothClosedEmbedding (A.X.I.prod (𝓡∂ 1)) S.I fA ∧
    Bordism.IsSmoothClosedEmbedding (B.X.I.prod (𝓡∂ 1)) S.I fB
  disjoint : Disjoint (range gV) (range gW) ∧ Disjoint (range fA) (range fB)
  union_eq : range gV ∪ range gW ∪ (range fA ∪ range fB) = S.I.boundary S.M
  inter_eq : (range gV ∪ range gW) ∩ (range fA ∪ range fB) =
    gV '' V.W.I.boundary V.W.M ∪ gW '' W.W.I.boundary W.W.M
  corner : (∀ a, gV (V.inclIn a) = fA (a, 0) ∧ gW (W.inclIn (hA.toDiffeo a)) = fA (a, 1)) ∧
    ∀ b, gV (V.inclOut b) = fB (b, 0) ∧ gW (W.inclOut (hB.toDiffeo b)) = fB (b, 1)
  germV : V.halo.top.Germ halo.Y (halo.emb.toFun ∘ gV)
  germV_normal : germV.IsNormalTo (range halo.emb.toFun) 1
  germW : W.halo.top.Germ halo.Y (halo.emb.toFun ∘ gW)
  germW_normal : germW.IsNormalTo (range halo.emb.toFun) (-1)
  germA : A.VerticalGerm halo.Y (halo.emb.toFun ∘ fA) (range halo.emb.toFun) 1
  germB : B.VerticalGerm halo.Y (halo.emb.toFun ∘ fB) (range halo.emb.toFun) (-1)
  germ_corner_A : ∃ θ : A.halo.top.Germ ⟨_, _, A.X.I.prod 𝓘(ℝ, ℝ × ℝ), A.X.M × (ℝ × ℝ)⟩
      (fun a => (a, ((0 : ℝ), (0 : ℝ)))),
    GermChainEq (range A.halo.top.emb.toFun) θ.toEmb.toFun germA.toEmb.toFun
      (Subtype.val : (⊤ : Opens A.halo.top.Y.M) → A.halo.top.Y.M) V.idIn.top.toEmb.toFun
      germV.toEmb.toFun ∧
    GermChainEq (range A.halo.top.emb.toFun)
      (fun y => ((θ.toEmb.toFun y).1, ((θ.toEmb.toFun y).2.1, (θ.toEmb.toFun y).2.2 + 1)))
      germA.toEmb.toFun hA.hom.top.toEmb.toFun W.idIn.top.toEmb.toFun germW.toEmb.toFun
  germ_corner_B : ∃ θ : B.halo.top.Germ ⟨_, _, B.X.I.prod 𝓘(ℝ, ℝ × ℝ), B.X.M × (ℝ × ℝ)⟩
      (fun b => (b, ((0 : ℝ), (0 : ℝ)))),
    GermChainEq (range B.halo.top.emb.toFun) θ.toEmb.toFun germB.toEmb.toFun
      (Subtype.val : (⊤ : Opens B.halo.top.Y.M) → B.halo.top.Y.M) V.idOut.top.toEmb.toFun
      germV.toEmb.toFun ∧
    GermChainEq (range B.halo.top.emb.toFun)
      (fun y => ((θ.toEmb.toFun y).1, ((θ.toEmb.toFun y).2.1, (θ.toEmb.toFun y).2.2 + 1)))
      germB.toEmb.toFun hB.hom.top.toEmb.toFun W.idOut.top.toEmb.toFun germW.toEmb.toFun

/-- Isomorphism relative to the boundary: a diffeomorphism that commutes with the four boundary
parametrisations, with a map of halations over it. The germs over the parametrisations are not
compared: two germs over one parametrisation differ by a germ of the model halation that fixes the
parametrised face, so they carry no information on the 2-bordism. -/
def TwoBordism.Isomorphic {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} (α β : V.TwoBordism W hA hB) : Prop :=
  ∃ (φ : Diffeomorph α.S.I β.S.I α.S.M β.S.M ∞)
    (χ : α.halo.Germ β.halo.Y (β.halo.emb.toFun ∘ φ)), χ.PreservesCoorientation ∧
    φ ∘ α.gV = β.gV ∧ φ ∘ α.gW = β.gW ∧ φ ∘ α.fA = β.fA ∧ φ ∘ α.fB = β.fB

def TwoBordismClass (V : HaloedBordism A B) (W : HaloedBordism A' B') (hA : A.HaloDiffeo A')
    (hB : B.HaloDiffeo B') : Type 1 :=
  Quot (TwoBordism.Isomorphic (V := V) (W := W) (hA := hA) (hB := hB))

def TwoBordism.toClass {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} (α : V.TwoBordism W hA hB) :
    TwoBordismClass V W hA hB :=
  Quot.mk _ α

/-- `T` is `α` stacked below `β` along their common 1-bordism: both embed in it, they cover it and
meet in that 1-bordism, the sides are joined by a monotone reparametrisation of the interval, and
their halations cover that of `T`.

See more: schommer-pries-thesis-2d-extended-tqft p.228
Convention: any identification of two stacked intervals with one that fixes the ends is allowed, as the class of the composite does not depend on it. -/
def TwoBordism.IsVerticalGluing {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {U : HaloedBordism A'' B''} {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'}
    {hA' : A'.HaloDiffeo A''} {hB' : B'.HaloDiffeo B''} {hA'' : A.HaloDiffeo A''}
    {hB'' : B.HaloDiffeo B''} (α : V.TwoBordism W hA hB) (β : W.TwoBordism U hA' hB')
    (T : V.TwoBordism U hA'' hB'') : Prop :=
  hA.IsComp hA' hA'' ∧ hB.IsComp hB' hB'' ∧ ∃ (j₁ : α.S.M → T.S.M) (j₂ : β.S.M → T.S.M),
    Bordism.IsSmoothClosedEmbedding α.S.I T.S.I j₁ ∧
    Bordism.IsSmoothClosedEmbedding β.S.I T.S.I j₂ ∧
    range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = range (j₁ ∘ α.gW) ∧
    j₁ ∘ α.gW = j₂ ∘ β.gV ∧ j₁ ∘ α.gV = T.gV ∧ j₂ ∘ β.gW = T.gW ∧
    (∃ σ₁ σ₂ : unitInterval → unitInterval, Continuous σ₁ ∧ Continuous σ₂ ∧ StrictMono σ₁ ∧
      StrictMono σ₂ ∧ σ₁ 0 = 0 ∧ σ₁ 1 = σ₂ 0 ∧ σ₂ 1 = 1 ∧
      (∀ a t, j₁ (α.fA (a, t)) = T.fA (a, σ₁ t)) ∧
      (∀ a t, j₂ (β.fA (hA.toDiffeo a, t)) = T.fA (a, σ₂ t)) ∧
      (∀ b t, j₁ (α.fB (b, t)) = T.fB (b, σ₁ t)) ∧
      ∀ b t, j₂ (β.fB (hB.toDiffeo b, t)) = T.fB (b, σ₂ t)) ∧
    ∃ (χ₁ : α.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₁))
      (χ₂ : β.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₂)),
      χ₁.PreservesCoorientation ∧ χ₂.PreservesCoorientation ∧
      range χ₁.toEmb.toFun ∪ range χ₂.toEmb.toFun ∈ 𝓝ˢ (range T.halo.emb.toFun)

variable {C C' : HaloedObject n}

/-- `T` is the side-by-side gluing of `α` and `β` along their common vertical face `B × I`, over
the inclusions `k₁`, `k₂` of the sources and `l₁`, `l₂` of the targets: its boundary
parametrisations are those of the pieces and their halations cover its halation.

The twists `hB`, `hB'` of the common side, those of the outer sides, and the 1-bordisms `V''`, `W''`
are not compared here: `BicategoryData` uses the predicate for equal twists and for gluings
`V''`, `W''` of the pieces.

See more: schommer-pries-thesis-2d-extended-tqft p.228
Convention: since 2-bordisms count up to isomorphism relative to the boundary, the germs along the common face are not compared. -/
def TwoBordism.IsSideGluing {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {V' : HaloedBordism B C} {W' : HaloedBordism B' C'} {V'' : HaloedBordism A C}
    {W'' : HaloedBordism A' C'} {hA hA'' : A.HaloDiffeo A'} {hB hB' : B.HaloDiffeo B'}
    {hC hC'' : C.HaloDiffeo C'} (α : V.TwoBordism W hA hB) (β : V'.TwoBordism W' hB' hC)
    (T : V''.TwoBordism W'' hA'' hC'') (k₁ : V.W.M → V''.W.M) (k₂ : V'.W.M → V''.W.M)
    (l₁ : W.W.M → W''.W.M) (l₂ : W'.W.M → W''.W.M) : Prop :=
  ∃ (j₁ : α.S.M → T.S.M) (j₂ : β.S.M → T.S.M),
    Bordism.IsSmoothClosedEmbedding α.S.I T.S.I j₁ ∧
    Bordism.IsSmoothClosedEmbedding β.S.I T.S.I j₂ ∧
    range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = range (j₁ ∘ α.fB) ∧
    j₁ ∘ α.fB = j₂ ∘ β.fA ∧ j₁ ∘ α.fA = T.fA ∧ j₂ ∘ β.fB = T.fB ∧
    T.gV ∘ k₁ = j₁ ∘ α.gV ∧ T.gV ∘ k₂ = j₂ ∘ β.gV ∧
    T.gW ∘ l₁ = j₁ ∘ α.gW ∧ T.gW ∘ l₂ = j₂ ∘ β.gW ∧
    ∃ (χ₁ : α.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₁))
      (χ₂ : β.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₂)),
      χ₁.PreservesCoorientation ∧ χ₂.PreservesCoorientation ∧
      range χ₁.toEmb.toFun ∪ range χ₂.toEmb.toFun ∈ 𝓝ˢ (range T.halo.emb.toFun)

/-- `T` is the disjoint union of `α` and `β`, over the inclusions `k`, `k'` of the sources, `l`,
`l'` of the targets and `i`, `i'`, `j`, `j'` of the corners.

See more: schommer-pries-thesis-2d-extended-tqft p.228
Convention: the disjoint union is taken over given inclusions of the boundary pieces. -/
def TwoBordism.IsDisjointUnionAlong {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {A₁ B₁ A₁' B₁' A₂ B₂ A₂' B₂' : HaloedObject n} {V₁ : HaloedBordism A₁ B₁}
    {W₁ : HaloedBordism A₁' B₁'} {V₂ : HaloedBordism A₂ B₂} {W₂ : HaloedBordism A₂' B₂'}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} {hA₁ : A₁.HaloDiffeo A₁'}
    {hB₁ : B₁.HaloDiffeo B₁'} {hA₂ : A₂.HaloDiffeo A₂'} {hB₂ : B₂.HaloDiffeo B₂'}
    (α : V.TwoBordism W hA hB) (β : V₁.TwoBordism W₁ hA₁ hB₁) (T : V₂.TwoBordism W₂ hA₂ hB₂)
    (k : V.W.M → V₂.W.M) (k' : V₁.W.M → V₂.W.M) (l : W.W.M → W₂.W.M) (l' : W₁.W.M → W₂.W.M)
    (i : A.X.M → A₂.X.M) (i' : A₁.X.M → A₂.X.M) (j : B.X.M → B₂.X.M) (j' : B₁.X.M → B₂.X.M) :
    Prop :=
  ∃ (m : α.S.M → T.S.M) (m' : β.S.M → T.S.M),
    Bordism.IsSmoothClosedEmbedding α.S.I T.S.I m ∧
    Bordism.IsSmoothClosedEmbedding β.S.I T.S.I m' ∧
    IsCompl (range m) (range m') ∧ m ∘ α.gV = T.gV ∘ k ∧ m' ∘ β.gV = T.gV ∘ k' ∧
    m ∘ α.gW = T.gW ∘ l ∧ m' ∘ β.gW = T.gW ∘ l' ∧
    (∀ a t, m (α.fA (a, t)) = T.fA (i a, t)) ∧ (∀ a t, m' (β.fA (a, t)) = T.fA (i' a, t)) ∧
    (∀ b t, m (α.fB (b, t)) = T.fB (j b, t)) ∧ (∀ b t, m' (β.fB (b, t)) = T.fB (j' b, t)) ∧
    (∃ χ : α.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ m), χ.PreservesCoorientation) ∧
    ∃ χ : β.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ m'), χ.PreservesCoorientation

/-- `α` is the mapping cylinder of `p : V → W`: it is `V × I`, with `V` at time `0`, `W` at
time `1` by `p`, and the sides over the ends of `V`. -/
def TwoBordism.IsMappingCylinder {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} (α : V.TwoBordism W hA hB)
    (p : Diffeomorph V.W.I W.W.I V.W.M W.W.M ∞) : Prop :=
  ∃ Φ : Diffeomorph (V.W.I.prod (𝓡∂ 1)) α.S.I (V.W.M × unitInterval) α.S.M ∞,
    (∀ x, Φ (x, 0) = α.gV x ∧ Φ (x, 1) = α.gW (p x)) ∧
    (∀ a t, Φ (V.inclIn a, t) = α.fA (a, t)) ∧ ∀ b t, Φ (V.inclOut b, t) = α.fB (b, t)

/-- The class `c` is that of a mapping cylinder of `p`. -/
def TwoBordismClass.IsMappingCylinder {V : HaloedBordism A B} {W : HaloedBordism A' B'}
    {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'} (c : TwoBordismClass V W hA hB)
    (p : Diffeomorph V.W.I W.W.I V.W.M W.W.M ∞) : Prop :=
  ∃ α : V.TwoBordism W hA hB, c = α.toClass ∧ α.IsMappingCylinder p

/-- A haloed 1-bordism together with its source and its target. -/
structure Cell (n : ℕ) where
  src : HaloedObject n
  tgt : HaloedObject n
  bord : HaloedBordism src tgt

/-- An arrow from the 1-bordism `V` to `W`: isomorphisms `f`, `g` of the sources and of the
targets, and a class of 2-bordisms from `V` to `W` twisted by them. Equal germs give the same
2-bordisms, so the chosen representatives of `f` and `g` do not matter. -/
def Cell.Square (V W : Cell n) : Type 1 :=
  Σ (f : V.src.HaloIso W.src) (g : V.tgt.HaloIso W.tgt),
    TwoBordismClass V.bord W.bord f.out g.out

/-- The arrow `s` is the class of the mapping cylinder of `p`. -/
def Cell.Square.IsMappingCylinder {V W : Cell n} (s : V.Square W)
    (p : Diffeomorph V.bord.W.I W.bord.W.I V.bord.W.M W.bord.W.M ∞) : Prop :=
  s.2.2.IsMappingCylinder p

/-- The symmetric monoidal groupoid of haloed `n`-manifolds and their isomorphisms, with disjoint
union as tensor product through inclusions of haloed manifolds and the canonical bijections of
disjoint unions as structure isomorphisms. These are laws on given data: no such groupoid is
constructed here, and disjoint unions are known by their inclusions alone.

See more: schommer-pries-thesis-2d-extended-tqft p.225, entries p.5830
Convention: the empty manifold is the unit and morphisms are germ classes `HaloedObject.HaloIso`. -/
structure ObjectGroupoid (n : ℕ) where
  [category₀ : Category.{1} (HaloedObject n)] [monoidal₀ : MonoidalCategory (HaloedObject n)]
  [symmetric₀ : SymmetricCategory (HaloedObject n)]
  hom₀ : ∀ {A B : HaloedObject n}, (A ⟶ B) ≃ A.HaloIso B
  inl : ∀ A B : HaloedObject n, A.X.M → (A ⊗ B).X.M
  inr : ∀ A B : HaloedObject n, B.X.M → (A ⊗ B).X.M
  inlHom : ∀ A B : HaloedObject n, A.halo.Hom (A ⊗ B).halo (inl A B)
  inrHom : ∀ A B : HaloedObject n, B.halo.Hom (A ⊗ B).halo (inr A B)
  isIso : ∀ {A B : HaloedObject n} (f : A ⟶ B), IsIso f
  hom₀_id : ∀ A : HaloedObject n, hom₀ (𝟙 A) = Quot.mk _ (HaloedObject.HaloDiffeo.refl A)
  hom₀_comp : ∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C), ∃ (p : A.HaloDiffeo B)
      (q : B.HaloDiffeo C) (r : A.HaloDiffeo C), hom₀ f = Quot.mk _ p ∧ hom₀ g = Quot.mk _ q ∧
        hom₀ (f ≫ g) = Quot.mk _ r ∧ p.IsComp q r
  isEmpty_tensorUnit : IsEmpty (𝟙_ (HaloedObject n)).X.M
  isDisjointUnion_tensorObj : ∀ A B : HaloedObject n,
      IsSmoothEmbedding A.X.I (A ⊗ B).X.I ∞ (inl A B) ∧
      IsSmoothEmbedding B.X.I (A ⊗ B).X.I ∞ (inr A B) ∧
      IsCompl (range (inl A B)) (range (inr A B)) ∧
      (inlHom A B).PreservesCoorientation ∧ (inrHom A B).PreservesCoorientation
  tensorHom₀ : ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
      ∃ (p : A.HaloDiffeo A') (q : B.HaloDiffeo B') (r : (A ⊗ B).HaloDiffeo (A' ⊗ B')),
        hom₀ f = Quot.mk _ p ∧ hom₀ g = Quot.mk _ q ∧ hom₀ (f ⊗ₘ g) = Quot.mk _ r ∧
        (inlHom A B).Commutes r.hom p.hom (inlHom A' B') ∧
        (inrHom A B).Commutes r.hom q.hom (inrHom A' B')
  associator₀ : ∀ A B C : HaloedObject n,
      ∃ (r : ((A ⊗ B) ⊗ C).HaloDiffeo (A ⊗ B ⊗ C))
        (a : A.halo.Hom ((A ⊗ B) ⊗ C).halo (inl (A ⊗ B) C ∘ inl A B))
        (b : B.halo.Hom ((A ⊗ B) ⊗ C).halo (inl (A ⊗ B) C ∘ inr A B))
        (b' : B.halo.Hom (A ⊗ B ⊗ C).halo (inr A (B ⊗ C) ∘ inl B C)),
        hom₀ (α_ A B C).hom = Quot.mk _ r ∧ (inlHom A B).IsComp (inlHom (A ⊗ B) C) a ∧
        (inrHom A B).IsComp (inlHom (A ⊗ B) C) b ∧ (inlHom B C).IsComp (inrHom A (B ⊗ C)) b' ∧
        a.IsComp r.hom (inlHom A (B ⊗ C)) ∧ b.IsComp r.hom b' ∧
        (inrHom (A ⊗ B) C).Commutes r.hom (inrHom B C) (inrHom A (B ⊗ C))
  leftUnitor₀ : ∀ A : HaloedObject n, ∃ r : (𝟙_ (HaloedObject n) ⊗ A).HaloDiffeo A,
      hom₀ (λ_ A).hom = Quot.mk _ r ∧
        (inrHom (𝟙_ (HaloedObject n)) A).IsComp r.hom (HaloPair.Hom.refl A.halo)
  rightUnitor₀ : ∀ A : HaloedObject n, ∃ r : (A ⊗ 𝟙_ (HaloedObject n)).HaloDiffeo A,
      hom₀ (ρ_ A).hom = Quot.mk _ r ∧
        (inlHom A (𝟙_ (HaloedObject n))).IsComp r.hom (HaloPair.Hom.refl A.halo)
  braiding₀ : ∀ A B : HaloedObject n, ∃ r : (A ⊗ B).HaloDiffeo (B ⊗ A),
      hom₀ (β_ A B).hom = Quot.mk _ r ∧ (inlHom A B).IsComp r.hom (inrHom B A) ∧
        (inrHom A B).IsComp r.hom (inlHom B A)

open Bicategory HaloedObject in
open scoped CategoryTheory.Prod in
/-- Identities are cylinders, composition glues along the halations, 2-cells compose by stacking
    and side by side, and the associator and unitors are mapping cylinders of the canonical diffeomorphisms. -/
def BicategoryData.IsGluing [Bicategory.{1, 1} (HaloedObject n)]
    (hom : ∀ {A B : HaloedObject n}, (A ⟶ B) ≃ HaloedBordism A B)
    (hom₂ : ∀ {A B : HaloedObject n} {f g : A ⟶ B},
      (f ⟶ g) ≃ TwoBordismClass (hom f) (hom g) (HaloDiffeo.refl A) (HaloDiffeo.refl B))
    (glueFst : ∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C),
      (hom f).W.M → (hom (f ≫ g)).W.M)
    (glueSnd : ∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C),
      (hom g).W.M → (hom (f ≫ g)).W.M) : Prop :=
  (∀ A : HaloedObject n, (hom (𝟙 A)).IsIdCylinder) ∧
  (∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C),
      ∃ (H₁ : (hom f).halo.Hom (hom (f ≫ g)).halo (glueFst f g))
        (H₂ : (hom g).halo.Hom (hom (f ≫ g)).halo (glueSnd f g)),
        (hom f).IsHaloGluing (hom g) (hom (f ≫ g)) H₁ H₂) ∧
  (∀ {A B : HaloedObject n} (f : A ⟶ B),
      (hom₂ (𝟙 f)).IsMappingCylinder (Diffeomorph.refl _ _ _)) ∧
  (∀ {A B : HaloedObject n} {f g h : A ⟶ B}
      (α : (hom f).TwoBordism (hom g) (HaloDiffeo.refl A) (HaloDiffeo.refl B))
      (β : (hom g).TwoBordism (hom h) (HaloDiffeo.refl A) (HaloDiffeo.refl B)),
      ∃ T : (hom f).TwoBordism (hom h) (HaloDiffeo.refl A) (HaloDiffeo.refl B),
        α.IsVerticalGluing β T ∧
        hom₂ (hom₂.symm α.toClass ≫ hom₂.symm β.toClass) = T.toClass) ∧
  (∀ {A B C : HaloedObject n} {f f' : A ⟶ B} {g g' : B ⟶ C}
      (α : (hom f).TwoBordism (hom f') (HaloDiffeo.refl A) (HaloDiffeo.refl B))
      (β : (hom g).TwoBordism (hom g') (HaloDiffeo.refl B) (HaloDiffeo.refl C)),
      ∃ T : (hom (f ≫ g)).TwoBordism (hom (f' ≫ g')) (HaloDiffeo.refl A) (HaloDiffeo.refl C),
        α.IsSideGluing β T (glueFst f g) (glueSnd f g) (glueFst f' g') (glueSnd f' g') ∧
        hom₂ (whiskerRight (hom₂.symm α.toClass) g ≫ whiskerLeft f' (hom₂.symm β.toClass)) =
          T.toClass) ∧
  (∀ {A B C D : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C)
      (h : C ⟶ D),
      ∃ p, (∀ x, p (glueFst (f ≫ g) h (glueFst f g x)) = glueFst f (g ≫ h) x) ∧
        (∀ x, p (glueFst (f ≫ g) h (glueSnd f g x)) = glueSnd f (g ≫ h) (glueFst g h x)) ∧
        (∀ x, p (glueSnd (f ≫ g) h x) = glueSnd f (g ≫ h) (glueSnd g h x)) ∧
        (hom₂ (α_ f g h).hom).IsMappingCylinder p) ∧
  (∀ {A B : HaloedObject n} (f : A ⟶ B),
      ∃ p, (hom f).IsIsotopicToId (fun x => p (glueSnd (𝟙 A) f x)) (range (hom f).inclOut) ∧
        (hom₂ (Bicategory.leftUnitor f).hom).IsMappingCylinder p) ∧
  (∀ {A B : HaloedObject n} (f : A ⟶ B),
      ∃ p, (hom f).IsIsotopicToId (fun x => p (glueFst f (𝟙 B) x)) (range (hom f).inclIn) ∧
        (hom₂ (Bicategory.rightUnitor f).hom).IsMappingCylinder p)

open Bicategory HaloedObject in
open scoped CategoryTheory.Prod in
/-- The tensor product is disjoint union on objects, 1-cells and 2-cells. -/
def BicategoryData.IsTensor [Bicategory.{1, 1} (HaloedObject n)]
    (hom : ∀ {A B : HaloedObject n}, (A ⟶ B) ≃ HaloedBordism A B)
    (hom₂ : ∀ {A B : HaloedObject n} {f g : A ⟶ B},
      (f ⟶ g) ≃ TwoBordismClass (hom f) (hom g) (HaloDiffeo.refl A) (HaloDiffeo.refl B))
    (tensor : TensorAssociator (HaloedObject n))
    (inl : ∀ A B : HaloedObject n, A.X.M → (tensor.tensorObj A B).X.M)
    (inr : ∀ A B : HaloedObject n, B.X.M → (tensor.tensorObj A B).X.M)
    (inlHom : ∀ A B : HaloedObject n, A.halo.Hom (tensor.tensorObj A B).halo (inl A B))
    (inrHom : ∀ A B : HaloedObject n, B.halo.Hom (tensor.tensorObj A B).halo (inr A B))
    (inlHor : ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
      (hom f).W.M → (hom (tensor.tensorHom f g)).W.M)
    (inrHor : ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
      (hom g).W.M → (hom (tensor.tensorHom f g)).W.M) : Prop :=
  (∀ A B : HaloedObject n,
      IsSmoothEmbedding A.X.I (tensor.tensorObj A B).X.I ∞ (inl A B) ∧
      IsSmoothEmbedding B.X.I (tensor.tensorObj A B).X.I ∞ (inr A B) ∧
      IsCompl (range (inl A B)) (range (inr A B)) ∧
      (inlHom A B).PreservesCoorientation ∧ (inrHom A B).PreservesCoorientation) ∧
  (∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
      ∃ (K : (hom f).halo.Hom (hom (tensor.tensorHom f g)).halo (inlHor f g))
        (K' : (hom g).halo.Hom (hom (tensor.tensorHom f g)).halo (inrHor f g)),
        (hom f).IsDisjointUnionAlong (hom g) (hom (tensor.tensorHom f g)) (inlHom A B) (inrHom A B)
          (inlHom A' B') (inrHom A' B') K K') ∧
  (∀ {A A' B B' : HaloedObject n} {f f' : A ⟶ A'} {g g' : B ⟶ B'}
      (α : (hom f).TwoBordism (hom f') (HaloDiffeo.refl A) (HaloDiffeo.refl A'))
      (β : (hom g).TwoBordism (hom g') (HaloDiffeo.refl B) (HaloDiffeo.refl B')),
      ∃ T : (hom (tensor.tensorHom f g)).TwoBordism (hom (tensor.tensorHom f' g'))
          (HaloDiffeo.refl _) (HaloDiffeo.refl _),
        α.IsDisjointUnionAlong β T (inlHor f g) (inrHor f g) (inlHor f' g') (inrHor f' g')
          (inl A B) (inr A B) (inl A' B') (inr A' B') ∧
        hom₂ (tensor.tensor.map₂ (hom₂.symm α.toClass ×ₘ hom₂.symm β.toClass)) = T.toClass)

open Bicategory HaloedObject in
open scoped CategoryTheory.Prod in
/-- The associator, unitors and braiding are cylinders of the canonical bijections of disjoint
    unions and their modifications are mapping cylinders. -/
def BicategoryData.IsCanonical [Bicategory.{1, 1} (HaloedObject n)]
    (hom : ∀ {A B : HaloedObject n}, (A ⟶ B) ≃ HaloedBordism A B)
    (hom₂ : ∀ {A B : HaloedObject n} {f g : A ⟶ B},
      (f ⟶ g) ≃ TwoBordismClass (hom f) (hom g) (HaloDiffeo.refl A) (HaloDiffeo.refl B))
    (tensor : TensorAssociator (HaloedObject n))
    (pentagonator : Pentagonator tensor)
    (associahedron : pentagonator.Associahedron)
    (unit : TensorUnit tensor)
    (unitors : TwoUnitors unit)
    (symmetric : SymmetricMonoidalBicategory tensor pentagonator associahedron unit unitors)
    (inl : ∀ A B : HaloedObject n, A.X.M → (tensor.tensorObj A B).X.M)
    (inr : ∀ A B : HaloedObject n, B.X.M → (tensor.tensorObj A B).X.M)
    (inlHom : ∀ A B : HaloedObject n, A.halo.Hom (tensor.tensorObj A B).halo (inl A B))
    (inrHom : ∀ A B : HaloedObject n, B.halo.Hom (tensor.tensorObj A B).halo (inr A B)) : Prop :=
  (∀ A B C : HaloedObject n,
      ∃ (σ : (tensor.tensorObj (tensor.tensorObj A B) C).HaloDiffeo
          (tensor.tensorObj A (tensor.tensorObj B C)))
        (a : A.halo.Hom (tensor.tensorObj (tensor.tensorObj A B) C).halo
          (inl (tensor.tensorObj A B) C ∘ inl A B))
        (b : B.halo.Hom (tensor.tensorObj (tensor.tensorObj A B) C).halo
          (inl (tensor.tensorObj A B) C ∘ inr A B))
        (b' : B.halo.Hom (tensor.tensorObj A (tensor.tensorObj B C)).halo
          (inr A (tensor.tensorObj B C) ∘ inl B C)),
        (inlHom A B).IsComp (inlHom (tensor.tensorObj A B) C) a ∧
        (inrHom A B).IsComp (inlHom (tensor.tensorObj A B) C) b ∧
        (inlHom B C).IsComp (inrHom A (tensor.tensorObj B C)) b' ∧
        a.IsComp σ.hom (inlHom A (tensor.tensorObj B C)) ∧ b.IsComp σ.hom b' ∧
        (inrHom (tensor.tensorObj A B) C).Commutes σ.hom (inrHom B C)
          (inrHom A (tensor.tensorObj B C)) ∧
        (hom (tensor.assocApp A B C)).IsCylinderOf σ) ∧
  (∀ A : HaloedObject n,
      ∃ σ : (tensor.tensorObj unit.unit A).HaloDiffeo A,
        (inrHom unit.unit A).IsComp σ.hom (HaloPair.Hom.refl A.halo) ∧
        (hom (unit.lApp A)).IsCylinderOf σ) ∧
  (∀ A : HaloedObject n,
      ∃ σ : (tensor.tensorObj A unit.unit).HaloDiffeo A,
        (inlHom A unit.unit).IsComp σ.hom (HaloPair.Hom.refl A.halo) ∧
        (hom (unit.rApp A)).IsCylinderOf σ) ∧
  (∀ A B : HaloedObject n,
      ∃ σ : (tensor.tensorObj A B).HaloDiffeo (tensor.tensorObj B A),
        (inlHom A B).IsComp σ.hom (inrHom B A) ∧ (inrHom A B).IsComp σ.hom (inlHom B A) ∧
        (hom (symmetric.braiding.bApp A B)).IsCylinderOf σ) ∧
  (∀ A B C D : HaloedObject n,
      ∃ p, (hom₂ (pentagonator.app A B C D).hom).IsMappingCylinder p) ∧
  (∀ A B : HaloedObject n,
      (∃ p, (hom₂ (unitors.lambda A B).hom).IsMappingCylinder p) ∧
        ∃ p, (hom₂ (unitors.mu A B).hom).IsMappingCylinder p) ∧
  (∀ A B C : HaloedObject n,
      (∃ p, (hom₂ (symmetric.hexagonators.hexR A B C).hom).IsMappingCylinder p) ∧
        ∃ p, (hom₂ (symmetric.hexagonators.hexS A B C).hom).IsMappingCylinder p) ∧
  (∀ A B : HaloedObject n,
      ∃ p, (hom₂ (symmetric.syllepsis.app A B).hom).IsMappingCylinder p)

open Bicategory HaloedObject in
/-- The symmetric monoidal bordism bicategory in dimension `n + 2`: haloed `n`-manifolds, haloed
1-bordisms, and classes of untwisted 2-bordisms. Composition glues along the halations, identity
cells are cylinders, the tensor is disjoint union, its structural 1-cells are cylinders of the
canonical bijections and the coherence 2-cells mapping cylinders. These are laws on given data: no
such bicategory is constructed here. The bordism bicategory that the library constructs, with
collars in place of halations, is `Unoriented.BordismBicat`.

See more: standard textbooks
Convention: classes are taken relative to the boundary parametrisations. -/
structure BicategoryData (n : ℕ) where
  [bicategory : Bicategory.{1, 1} (HaloedObject n)]
  hom : ∀ {A B : HaloedObject n}, (A ⟶ B) ≃ HaloedBordism A B
  hom₂ : ∀ {A B : HaloedObject n} {f g : A ⟶ B},
    (f ⟶ g) ≃ TwoBordismClass (hom f) (hom g) (HaloDiffeo.refl A) (HaloDiffeo.refl B)
  glueFst : ∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C),
    (hom f).W.M → (hom (f ≫ g)).W.M
  glueSnd : ∀ {A B C : HaloedObject n} (f : A ⟶ B) (g : B ⟶ C),
    (hom g).W.M → (hom (f ≫ g)).W.M
  isGluing : BicategoryData.IsGluing hom hom₂ glueFst glueSnd
  tensor : TensorAssociator (HaloedObject n)
  pentagonator : Pentagonator tensor
  associahedron : pentagonator.Associahedron
  unit : TensorUnit tensor
  /-- The 2-unitors with the two unit axioms (SM2.i) and (SM2.ii). -/
  unitors : {ν : TwoUnitors unit // ν.UnitPrism₂ pentagonator ∧ ν.UnitPrism₃ pentagonator}
  symmetric : SymmetricMonoidalBicategory tensor pentagonator associahedron unit unitors.1
  isEmpty_unit : IsEmpty unit.unit.X.M
  inl : ∀ A B : HaloedObject n, A.X.M → (tensor.tensorObj A B).X.M
  inr : ∀ A B : HaloedObject n, B.X.M → (tensor.tensorObj A B).X.M
  inlHom : ∀ A B : HaloedObject n, A.halo.Hom (tensor.tensorObj A B).halo (inl A B)
  inrHom : ∀ A B : HaloedObject n, B.halo.Hom (tensor.tensorObj A B).halo (inr A B)
  inlHor : ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
    (hom f).W.M → (hom (tensor.tensorHom f g)).W.M
  inrHor : ∀ {A A' B B' : HaloedObject n} (f : A ⟶ A') (g : B ⟶ B'),
    (hom g).W.M → (hom (tensor.tensorHom f g)).W.M
  isTensor : BicategoryData.IsTensor hom hom₂ tensor inl inr inlHom inrHom inlHor inrHor
  isCanonical : BicategoryData.IsCanonical hom hom₂ tensor pentagonator associahedron unit unitors.1
    symmetric inl inr inlHom inrHom

end HaloedBordism
