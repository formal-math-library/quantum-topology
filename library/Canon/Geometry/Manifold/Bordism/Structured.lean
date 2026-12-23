import Canon.Geometry.Manifold.Bordism.HalationStack
import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.CategoryTheory.Bicategory.Monoidal.Cofibrancy
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.CategoryTheory.Sites.Descent.IsStack

open Set Topology Manifold CategoryTheory Module TopologicalSpace MonoidalCategory Opposite
open scoped ContDiff

universe v u

noncomputable section

namespace SmoothManifoldCat

/-- Halations of `X` of codimension `0, …, k`, each included in the next. -/
structure HaloTower (X : SmoothManifoldCat) (k : ℕ) where
  halo (i : Fin (k + 1)) : X.CoorientedHalation (finrank ℝ X.E + i)
  incl (i : Fin k) : (halo i.castSucc).Germ (halo i.succ).Y (halo i.succ).emb.toFun

end SmoothManifoldCat

/-- A `d`-manifold without boundary among all smooth manifolds. -/
abbrev ManifoldWithInclusions.toSmoothManifoldCat {d : ℕ} (M : ManifoldWithInclusions.{0} d) :
    SmoothManifoldCat :=
  ⟨EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d), 𝓡 d, M⟩

namespace SmoothManifoldCat.CoorientedHalation

variable {d : ℕ}
  (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u})
  {X Y : SmoothManifoldCat}

/-- An `F`-structure on a `d`-dimensional halation `h` of `X`: an embedding of a neighbourhood of
`X` in `h` into a `d`-manifold `M` with an `F`-structure `s`. -/
structure FStructure (h : X.CoorientedHalation d) where
  M : ManifoldWithInclusions.{0} d
  s : F.obj ⟨op M⟩
  toFun : X.M → M
  germ : h.Germ M.toSmoothManifoldCat toFun

variable {F}

/-- A map of `F`-structures over the map `g` of halations: an isomorphism `iso` between the two
structures, restricted to a neighbourhood `U` of `X`. -/
structure FStructure.Restriction {h : X.CoorientedHalation d} {h' : Y.CoorientedHalation d}
    {φ : X.M → Y.M} (σ : h.FStructure F) (τ : h'.FStructure F)
    (g : h.Germ h'.Y (h'.emb.toFun ∘ φ)) where
  U : ManifoldWithInclusions.{0} d
  i : U ⟶ σ.M
  j : U ⟶ τ.M
  range_subset : range σ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun i)
  germ_comm : ∀ (u : U) (y : h.Y.M) (h₁ : y ∈ σ.germ.nbhd.1) (h₂ : y ∈ g.nbhd.1)
    (h₃ : g.toEmb.toFun ⟨y, h₂⟩ ∈ τ.germ.nbhd.1),
    ManifoldWithInclusions.Hom.toFun i u = σ.germ.toEmb.toFun ⟨y, h₁⟩ →
      ManifoldWithInclusions.Hom.toFun j u = τ.germ.toEmb.toFun ⟨_, h₃⟩
  iso : (F.map i.op.toLoc).toFunctor.obj σ.s ≅ (F.map j.op.toLoc).toFunctor.obj τ.s

/-- The `F`-structure `τ` restricts to `σ` along the map `g` of halations. -/
def FStructure.Restricts {h : X.CoorientedHalation d} {h' : Y.CoorientedHalation d}
    {φ : X.M → Y.M} (σ : h.FStructure F) (τ : h'.FStructure F)
    (g : h.Germ h'.Y (h'.emb.toFun ∘ φ)) : Prop :=
  Nonempty (σ.Restriction τ g)

variable {X₀ X₁ X₂ : SmoothManifoldCat} {h₀ : X₀.CoorientedHalation d}
  {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d}

/-- The isomorphism of `r`, restricted to a smaller neighbourhood. -/
def FStructure.Restriction.pull {φ : X₀.M → X₁.M} {σ : h₀.FStructure F} {τ : h₁.FStructure F}
    {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} (r : σ.Restriction τ g)
    {U' : ManifoldWithInclusions.{0} d} (k : U' ⟶ r.U) :
    (F.map (k ≫ r.i).op.toLoc).toFunctor.obj σ.s ≅
      (F.map (k ≫ r.j).op.toLoc).toFunctor.obj τ.s :=
  (Cat.Hom.toNatIso (F.mapComp' r.i.op.toLoc k.op.toLoc (k ≫ r.i).op.toLoc rfl)).app σ.s ≪≫
    (F.map k.op.toLoc).toFunctor.mapIso r.iso ≪≫
    ((Cat.Hom.toNatIso (F.mapComp' r.j.op.toLoc k.op.toLoc (k ≫ r.j).op.toLoc rfl)).app τ.s).symm

/-- The isomorphism of `s` followed by that of `r`, on a neighbourhood where both are defined. -/
def FStructure.Restriction.compOver {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {ρ : h₀.FStructure F}
    {σ : h₁.FStructure F} {τ : h₂.FStructure F} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)}
    {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)} (s : ρ.Restriction σ g) (r : σ.Restriction τ g')
    {U' : ManifoldWithInclusions.{0} d} (k₁ : U' ⟶ s.U) (k₂ : U' ⟶ r.U)
    (e : k₁ ≫ s.j = k₂ ≫ r.i) :
    (F.map (k₁ ≫ s.i).op.toLoc).toFunctor.obj ρ.s ≅
      (F.map (k₂ ≫ r.j).op.toLoc).toFunctor.obj τ.s :=
  s.pull k₁ ≪≫ eqToIso (by rw [e]) ≪≫ r.pull k₂

variable {X₃ : SmoothManifoldCat} {h₃ : X₃.CoorientedHalation d}

/-- The composites `r₁ ∘ s₁` and `r₂ ∘ s₂` of maps of `F`-structures agree near `X₀`, and so do the
maps of halations beneath them. -/
def FStructure.Restriction.AgreeOn {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {ρ : h₀.FStructure F} {σ₁ : h₁.FStructure F} {σ₂ : h₂.FStructure F}
    {τ : h₃.FStructure F} {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} (s₁ : ρ.Restriction σ₁ g₁)
    (r₁ : σ₁.Restriction τ χ₁) (s₂ : ρ.Restriction σ₂ g₂) (r₂ : σ₂.Restriction τ χ₂) : Prop :=
  ∃ (U' : ManifoldWithInclusions.{0} d) (k₁ : U' ⟶ s₁.U) (k₂ : U' ⟶ r₁.U) (k₃ : U' ⟶ s₂.U)
    (k₄ : U' ⟶ r₂.U) (e₁ : k₁ ≫ s₁.j = k₂ ≫ r₁.i) (e₂ : k₃ ≫ s₂.j = k₄ ≫ r₂.i)
    (eρ : k₁ ≫ s₁.i = k₃ ≫ s₂.i) (eτ : k₂ ≫ r₁.j = k₄ ≫ r₂.j),
    range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s₁.i)) ∧
    s₁.compOver r₁ k₁ k₂ e₁ ≪≫ eqToIso (by rw [eτ]) =
      eqToIso (by rw [eρ]) ≪≫ s₂.compOver r₂ k₃ k₄ e₂

/-- The map `t` of `F`-structures is `r ∘ s` near `X₀`, as is the map of halations beneath it. -/
def FStructure.Restriction.Factors {φ : X₀.M → X₁.M} {ψ : X₁.M → X₂.M} {θ : X₀.M → X₂.M}
    {ρ : h₀.FStructure F} {σ : h₁.FStructure F} {τ : h₂.FStructure F}
    {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₂.Y (h₂.emb.toFun ∘ ψ)}
    {g'' : h₀.Germ h₂.Y (h₂.emb.toFun ∘ θ)} (s : ρ.Restriction σ g) (r : σ.Restriction τ g')
    (t : ρ.Restriction τ g'') : Prop :=
  ∃ (U' : ManifoldWithInclusions.{0} d) (k₁ : U' ⟶ s.U) (k₂ : U' ⟶ r.U) (k₃ : U' ⟶ t.U)
    (e : k₁ ≫ s.j = k₂ ≫ r.i) (eρ : k₁ ≫ s.i = k₃ ≫ t.i) (eτ : k₂ ≫ r.j = k₃ ≫ t.j),
    range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s.i)) ∧
    s.compOver r k₁ k₂ e ≪≫ eqToIso (by rw [eτ]) = eqToIso (by rw [eρ]) ≪≫ t.pull k₃

/-- The identity of an `F`-structure, over the identity of its halation. -/
def FStructure.Restriction.refl {h : X.CoorientedHalation d} (σ : h.FStructure F) :
    σ.Restriction (φ := id) σ (Germ.refl h) where
  U := σ.M
  i := 𝟙 _
  j := 𝟙 _
  range_subset x _ := ⟨x, rfl⟩
  germ_comm _ _ _ _ _ hu := hu
  iso := Iso.refl _

/-- The two composites `r₁ ∘ s₁ ∘ s₀` and `r₂ ∘ s₂ ∘ t₀` of maps of `F`-structures agree near
`X₀`. -/
def FStructure.Restriction.AgreeOnComp {X₄ X₅ : SmoothManifoldCat} {h₄ : X₄.CoorientedHalation d}
    {h₅ : X₅.CoorientedHalation d} {φ₀ : X₀.M → X₄.M} {φ₁ : X₄.M → X₁.M} {θ₀ : X₀.M → X₅.M}
    {φ₂ : X₅.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {ρ : h₀.FStructure F}
    {σ₀ : h₄.FStructure F} {τ₀ : h₅.FStructure F} {σ₁ : h₁.FStructure F} {σ₂ : h₂.FStructure F}
    {τ : h₃.FStructure F} {g₀ : h₀.Germ h₄.Y (h₄.emb.toFun ∘ φ₀)}
    {g₁ : h₄.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)} {k₀ : h₀.Germ h₅.Y (h₅.emb.toFun ∘ θ₀)}
    {g₂ : h₅.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} (s₀ : ρ.Restriction σ₀ g₀)
    (s₁ : σ₀.Restriction σ₁ g₁) (r₁ : σ₁.Restriction τ χ₁) (t₀ : ρ.Restriction τ₀ k₀)
    (s₂ : τ₀.Restriction σ₂ g₂) (r₂ : σ₂.Restriction τ χ₂) : Prop :=
  ∃ (g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ (φ₁ ∘ φ₀))) (k : h₀.Germ h₂.Y (h₂.emb.toFun ∘ (φ₂ ∘ θ₀)))
    (s : ρ.Restriction σ₁ g) (t : ρ.Restriction σ₂ k),
    s₀.Factors s₁ s ∧ t₀.Factors s₂ t ∧ s.AgreeOn r₁ t r₂

/-- The identity composed with itself over a smaller manifold is the identity. -/
theorem FStructure.Restriction.pull_refl {h : X.CoorientedHalation d} (σ : h.FStructure F)
    {U' : ManifoldWithInclusions.{0} d} (k : U' ⟶ σ.M) : (refl σ).pull k = Iso.refl _ := by
  have key {C D : Type u} [Category.{v} C] [Category.{v} D] (G : C ⥤ D) {X : C} {Y : D}
      (e : Y ≅ G.obj X) : e ≪≫ G.mapIso (Iso.refl X) ≪≫ e.symm = Iso.refl Y := by
    rw [Functor.mapIso_refl, Iso.refl_trans, Iso.self_symm_id]
  exact key (F.map k.op.toLoc).toFunctor ((Cat.Hom.toNatIso (F.mapComp' (𝟙 σ.M).op.toLoc
    k.op.toLoc (k ≫ 𝟙 σ.M).op.toLoc rfl)).app σ.s)

/-- Identities before and after a map of `F`-structures do not change it. -/
theorem FStructure.Restriction.agreeOn_refl {φ : X₀.M → X₁.M} {σ : h₀.FStructure F}
    {τ : h₁.FStructure F} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} (r : σ.Restriction τ g) :
    r.AgreeOn (refl τ) (refl σ) r :=
  ⟨r.U, 𝟙 _, r.j, r.i, 𝟙 _, rfl, rfl, rfl, rfl, r.range_subset, by
    unfold compOver
    rw [pull_refl, pull_refl]
    change (r.pull (𝟙 _) ≪≫ Iso.refl _ ≪≫ Iso.refl _) ≪≫ Iso.refl _ =
      Iso.refl _ ≪≫ Iso.refl _ ≪≫ Iso.refl _ ≪≫ r.pull (𝟙 _)
    simp only [Iso.trans_refl, Iso.refl_trans]⟩

/-- The identity after a map of `F`-structures does not change it. -/
theorem FStructure.Restriction.factors_refl {φ : X₀.M → X₁.M} {σ : h₀.FStructure F}
    {τ : h₁.FStructure F} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} (r : σ.Restriction τ g) :
    r.Factors (refl τ) r :=
  ⟨r.U, 𝟙 _, r.j, 𝟙 _, rfl, rfl, rfl, r.range_subset, by
    unfold compOver
    rw [pull_refl]
    change (r.pull (𝟙 _) ≪≫ Iso.refl _ ≪≫ Iso.refl _) ≪≫ Iso.refl _ = Iso.refl _ ≪≫ r.pull (𝟙 _)
    simp only [Iso.trans_refl, Iso.refl_trans]⟩

/-- The identity of a halation preserves its coorientation. -/
theorem Germ.preservesCoorientation_refl (h : X.CoorientedHalation d) :
    (Germ.refl h).PreservesCoorientation (h' := h) (f := id) := by
  intro x
  obtain ⟨_, hU, _, -, -, hb⟩ := h.coorientation.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
  refine ⟨b, b, hbo, hbo, fun i j hij => ?_⟩
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
  obtain rfl : i = j := Fin.ext hij
  exact ⟨v, hv.symm, hv.symm.trans (congrArg Submodule.Quotient.mk
    (DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val _ _) v).symm)⟩

end SmoothManifoldCat.CoorientedHalation

/-- The identity of a pair of halations preserves the coorientations. -/
theorem SmoothManifoldCat.HaloPair.Hom.preservesCoorientation_refl {X : SmoothManifoldCat} {n : ℕ}
    (h : X.HaloPair n) : (refl h).PreservesCoorientation :=
  ⟨CoorientedHalation.Germ.preservesCoorientation_refl _,
    CoorientedHalation.Germ.preservesCoorientation_refl _⟩

/-- The identity after a map of haloed manifolds does not change it. -/
theorem SmoothManifoldCat.HaloPair.Hom.isComp_refl {X Y : SmoothManifoldCat} {n : ℕ}
    {h : X.HaloPair n} {h' : Y.HaloPair n} {φ : X.M → Y.M} (H : h.Hom h' φ) :
    H.IsComp (refl h') H :=
  ⟨rfl, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨univ, Filter.univ_mem, fun _ _ _ _ _ _ _ => rfl⟩⟩

open SmoothManifoldCat HaloedObject

/-- An `F`-haloed manifold: a haloed `n`-manifold with an `F`-structure on its `(n + 2)`-dimensional
halation. -/
structure FHaloedObject {n : ℕ}
    (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u})
    extends HaloedObject n where
  fStructure : halo.top.FStructure F

variable {n : ℕ}
  {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}}

/-- An isomorphism of `F`-haloed manifolds: a diffeomorphism with a map of halations, and an
isomorphism of the `F`-structures over it. -/
structure FHaloedObject.Iso (A B : FHaloedObject F) extends
    HaloDiffeo A.toHaloedObject B.toHaloedObject where
  restriction : A.fStructure.Restriction B.fStructure hom.top

/-- The identity of an `F`-haloed manifold. -/
def FHaloedObject.Iso.refl (A : FHaloedObject F) : A.Iso A where
  toHaloDiffeo := .refl _
  restriction := .refl _

/-- The isomorphism `r` of `F`-haloed manifolds is `p` followed by `q`, structures included. -/
def FHaloedObject.Iso.IsComp {A B D : FHaloedObject F} (p : A.Iso B) (q : B.Iso D) (r : A.Iso D) :
    Prop :=
  p.toHaloDiffeo.IsComp q.toHaloDiffeo r.toHaloDiffeo ∧
    p.restriction.Factors q.restriction r.restriction

/-- A 1-bordism with `F`-structure: a haloed 1-bordism with an `F`-structure on its halation that
is identified with the structures of the two ends near them. -/
structure FHaloedBordism (A B : FHaloedObject F) extends
    HaloedBordism A.toHaloedObject B.toHaloedObject where
  fStructure : halo.top.FStructure F
  restrictsIn : A.fStructure.Restriction fStructure idIn.top
  restrictsOut : B.fStructure.Restriction fStructure idOut.top

/-- An isomorphism of 1-bordisms with `F`-structure between the same ends: a diffeomorphism with a
map of halations and an isomorphism of the structures over it, all of which are the identity near
the two ends. -/
structure FHaloedBordism.Iso {A B : FHaloedObject F} (V V' : FHaloedBordism A B) where
  toDiffeo : Diffeomorph V.W.I V'.W.I V.W.M V'.W.M ∞
  hom : V.halo.Hom V'.halo toDiffeo
  preservesCoorientation : hom.PreservesCoorientation
  idIn_comm : V.idIn.IsComp hom V'.idIn
  idOut_comm : V.idOut.IsComp hom V'.idOut
  restriction : V.fStructure.Restriction V'.fStructure hom.top
  restrictsIn_comm : V.restrictsIn.Factors restriction V'.restrictsIn
  restrictsOut_comm : V.restrictsOut.Factors restriction V'.restrictsOut

/-- The identity of a 1-bordism with `F`-structure. -/
def FHaloedBordism.Iso.refl {A B : FHaloedObject F} (V : FHaloedBordism A B) : V.Iso V where
  toDiffeo := .refl _ _ _
  hom := .refl _
  preservesCoorientation := HaloPair.Hom.preservesCoorientation_refl _
  idIn_comm := HaloPair.Hom.isComp_refl _
  idOut_comm := HaloPair.Hom.isComp_refl _
  restriction := .refl _
  restrictsIn_comm := V.restrictsIn.factors_refl
  restrictsOut_comm := V.restrictsOut.factors_refl

/-- The isomorphism `r` of 1-bordisms is `p` followed by `q`: as diffeomorphisms, as maps of
halations and as isomorphisms of the `F`-structures. -/
def FHaloedBordism.Iso.IsComp {A B : FHaloedObject F} {V V' V'' : FHaloedBordism A B}
    (p : V.Iso V') (q : V'.Iso V'') (r : V.Iso V'') : Prop :=
  p.hom.IsComp q.hom r.hom ∧ p.restriction.Factors q.restriction r.restriction

/-- The 1-bordism `V''` is glued from `V` and `V'` along `B`, structures included: `fst` and `snd`
are the inclusions, with maps of halations and of `F`-structures over them which agree along `B`
and restrict to the given identifications at the two outer ends. -/
structure FHaloedBordism.Gluing {A B D : FHaloedObject F} (V : FHaloedBordism A B)
    (V' : FHaloedBordism B D) (V'' : FHaloedBordism A D) where
  fst : V.W.M → V''.W.M
  snd : V'.W.M → V''.W.M
  fstHom : V.halo.Hom V''.halo fst
  sndHom : V'.halo.Hom V''.halo snd
  isHaloGluing : V.IsHaloGluing V'.toHaloedBordism V''.toHaloedBordism fstHom sndHom
  fstRestriction : V.fStructure.Restriction V''.fStructure fstHom.top
  sndRestriction : V'.fStructure.Restriction V''.fStructure sndHom.top
  agreeOn : V.restrictsOut.AgreeOn fstRestriction V'.restrictsIn sndRestriction
  restrictsIn_comm : V.restrictsIn.Factors fstRestriction V''.restrictsIn
  restrictsOut_comm : V'.restrictsOut.Factors sndRestriction V''.restrictsOut

/-- A gluing of the cylinder `c : A × [0, 1] → V` with itself to itself which preserves the
levels. -/
def FHaloedBordism.Gluing.IsStack {A : FHaloedObject F} {V : FHaloedBordism A A}
    (G : V.Gluing V V) (c : A.X.M × unitInterval → V.W.M) : Prop :=
  ∃ σ₁ σ₂ : unitInterval → unitInterval,
    (∀ a t, G.fst (c (a, t)) = c (a, σ₁ t)) ∧ ∀ a t, G.snd (c (a, t)) = c (a, σ₂ t)

/-- A cylinder `A × [0, 1]` with `F`-structure over an `F`-haloed manifold `A`: a 1-bordism from `A`
to itself whose structure restricts to that of `A` on every slice.

A stack `F` does not say which structures are constant along `[0, 1]`. So `A` may have several
cylinders, among them twisted ones, or none. Nothing is asked of two cylinders stacked on one
another; that demand is a separate notion, `FHaloedBordism.Gluing.IsStack`. No cylinder over a
framed point is constructed in this library. -/
structure FHaloedObject.CylinderOn (A : FHaloedObject F) where
  bord : FHaloedBordism A A
  cyl : Diffeomorph (A.X.I.prod (𝓡∂ 1)) bord.W.I (A.X.M × unitInterval) bord.W.M ∞
  isCylinderAlong : bord.IsCylinderAlong (.refl A.toHaloedObject) cyl
  restricts_slice : ∀ t : unitInterval, ∃ H : A.halo.Hom bord.halo (fun a => cyl (a, t)),
    A.fStructure.Restricts bord.fStructure H.top

/-- A map of cylinders over an isomorphism `f : A → B`: the diffeomorphism `f × [0, 1]` with a map
of halations and an isomorphism of the `F`-structures over it. At an end where the map of halations
is that of `f`, so is the isomorphism of structures. -/
structure FHaloedObject.CylinderOn.Map {A B : FHaloedObject F} (c : A.CylinderOn)
    (c' : B.CylinderOn) (f : A.Iso B) where
  toDiffeo : Diffeomorph c.bord.W.I c'.bord.W.I c.bord.W.M c'.bord.W.M ∞
  toDiffeo_cyl : ∀ a t, toDiffeo (c.cyl (a, t)) = c'.cyl (f.toDiffeo a, t)
  hom : c.bord.halo.Hom c'.bord.halo toDiffeo
  preservesCoorientation : hom.PreservesCoorientation
  restriction : c.bord.fStructure.Restriction c'.bord.fStructure hom.top
  restrictsIn_comm : c.bord.idIn.Commutes hom f.hom c'.bord.idIn →
    c.bord.restrictsIn.AgreeOn restriction f.restriction c'.bord.restrictsIn
  restrictsOut_comm : c.bord.idOut.Commutes hom f.hom c'.bord.idOut →
    c.bord.restrictsOut.AgreeOn restriction f.restriction c'.bord.restrictsOut

/-- The functor `A ↦ A × [0, 1]` from `F`-haloed manifolds and their isomorphisms to 1-bordisms
with `F`-structure. -/
structure FHaloedObject.Cylinder
    (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} (n + 2))ᵒᵖ) Cat.{v, u}) where
  obj (A : FHaloedObject F) : A.CylinderOn
  map {A B : FHaloedObject F} (f : A.Iso B) : (obj A).Map (obj B) f
  map_comp : ∀ {A B D : FHaloedObject F} (p : A.Iso B) (q : B.Iso D) (r : A.Iso D),
    p.IsComp q r → (map p).hom.IsComp (map q).hom (map r).hom ∧
      (map p).restriction.Factors (map q).restriction (map r).restriction

/-- Another halo of the manifold `A`, with an identification `turn` of its outer halation,
`F`-structure included, with that of `A`. At the corners of 2-bordisms this is a turn by a right
angle: the two normal directions of `A` change places, so the inner halations are not compared. -/
structure FHaloedObject.Turn (A : FHaloedObject F) where
  halo : A.X.HaloPair n
  fStructure : halo.top.FStructure F
  turn : A.halo.top.Germ halo.top.Y (halo.top.emb.toFun ∘ id)
  turnRestriction : A.fStructure.Restriction fStructure turn

/-- The turned manifold as an `F`-haloed manifold. -/
abbrev FHaloedObject.Turn.obj {A : FHaloedObject F} (τ : A.Turn) : FHaloedObject F where
  X := A.X
  finrank_eq := A.finrank_eq
  compactSpace := A.compactSpace
  boundaryless := A.boundaryless
  halo := τ.halo
  fStructure := τ.fStructure

/-- A side of 2-bordisms over an `F`-haloed manifold `A`: a cylinder over `A` with a turned halo,
the same turn being used at both ends. For the side of a square meets its bottom and its top at
right angles. -/
structure FHaloedObject.Side (A : FHaloedObject F) extends A.Turn where
  cylinder : toTurn.obj.CylinderOn

/-- A 2-bordism with `F`-structure from the 1-bordism `V` to `W`, which have the same ends: a haloed
2-bordism with an `F`-structure, whose restrictions to `V`, to `W` and to the two sides are
identified with the structures of `V`, of `W` and of the cylinders of `cA`, `cB`. The four
identifications agree at the four corners, where the ends of a side are turned.

So the corners may be right angles, for every kind of structure. For framings, which have no maps
but identities, the intended example is the unit square with a constant framing of the plane, as a
2-bordism from the framed interval to itself whose sides are framed intervals put upright; it is
not constructed in this library, and neither is a cylinder over a framed point. -/
structure FHaloedBordism.TwoBordism {A B : FHaloedObject F} (V W : FHaloedBordism A B)
    (cA : A.Side) (cB : B.Side) extends
    HaloedBordism.TwoBordism V.toHaloedBordism W.toHaloedBordism (.refl _) (.refl _) where
  fStructure : halo.FStructure F
  restrictsV : V.fStructure.Restriction fStructure germV
  restrictsW : W.fStructure.Restriction fStructure germW
  cylGermA : cA.cylinder.bord.halo.top.Germ halo.Y (halo.emb.toFun ∘ fA ∘ cA.cylinder.cyl.symm)
  restrictsA : cA.cylinder.bord.fStructure.Restriction fStructure cylGermA
  cylGermB : cB.cylinder.bord.halo.top.Germ halo.Y (halo.emb.toFun ∘ fB ∘ cB.cylinder.cyl.symm)
  restrictsB : cB.cylinder.bord.fStructure.Restriction fStructure cylGermB
  agreeOn_zero_A : CoorientedHalation.FStructure.Restriction.AgreeOnComp (.refl _) V.restrictsIn
    restrictsV cA.turnRestriction cA.cylinder.bord.restrictsIn restrictsA
  agreeOn_one_A : CoorientedHalation.FStructure.Restriction.AgreeOnComp (.refl _) W.restrictsIn
    restrictsW cA.turnRestriction cA.cylinder.bord.restrictsOut restrictsA
  agreeOn_zero_B : CoorientedHalation.FStructure.Restriction.AgreeOnComp (.refl _) V.restrictsOut
    restrictsV cB.turnRestriction cB.cylinder.bord.restrictsIn restrictsB
  agreeOn_one_B : CoorientedHalation.FStructure.Restriction.AgreeOnComp (.refl _) W.restrictsOut
    restrictsW cB.turnRestriction cB.cylinder.bord.restrictsOut restrictsB

section TwoBordism

variable {A B D : FHaloedObject F} {V W U V₁ W₁ : FHaloedBordism A B} {cA : A.Side} {cB : B.Side}
  {cD : D.Side}

/-- An isomorphism of 2-bordisms with `F`-structure over isomorphisms `p`, `q` of their 1-bordisms:
a diffeomorphism with a map of halations and an isomorphism of the structures over it, which are `p`
at the bottom, `q` at the top and the identity on the sides. -/
structure FHaloedBordism.TwoBordism.Iso (α : V.TwoBordism W cA cB) (β : V₁.TwoBordism W₁ cA cB)
    (p : V.Iso V₁) (q : W.Iso W₁) where
  toDiffeo : Diffeomorph α.S.I β.S.I α.S.M β.S.M ∞
  germ : α.halo.Germ β.halo.Y (β.halo.emb.toFun ∘ toDiffeo)
  preservesCoorientation : germ.PreservesCoorientation
  restriction : α.fStructure.Restriction β.fStructure germ
  restrictsV_comm : α.restrictsV.AgreeOn restriction p.restriction β.restrictsV
  restrictsW_comm : α.restrictsW.AgreeOn restriction q.restriction β.restrictsW
  restrictsA_comm : α.restrictsA.Factors restriction β.restrictsA
  restrictsB_comm : α.restrictsB.Factors restriction β.restrictsB

/-- Two 2-bordisms with `F`-structure are isomorphic relative to the boundary. -/
def FHaloedBordism.TwoBordism.Isomorphic (α β : V.TwoBordism W cA cB) : Prop :=
  Nonempty (α.Iso β (.refl V) (.refl W))

/-- The 2-bordism `T` is glued from `α` and `β` along the cylinder over `B`, over gluings `G` and
`G'` of their 1-bordisms, structures included: `j₁` and `j₂` are the inclusions, and the maps of
`F`-structures over them agree along the common side and restrict to the given identifications on
the rest of the boundary. -/
def FHaloedBordism.TwoBordism.IsHorizontalGluing {V' W' : FHaloedBordism B D}
    {V'' W'' : FHaloedBordism A D} (α : V.TwoBordism W cA cB) (β : V'.TwoBordism W' cB cD)
    (T : V''.TwoBordism W'' cA cD) (G : V.Gluing V' V'') (G' : W.Gluing W' W'') : Prop :=
  ∃ (j₁ : α.S.M → T.S.M) (j₂ : β.S.M → T.S.M)
    (χ₁ : α.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₁))
    (χ₂ : β.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₂))
    (r₁ : α.fStructure.Restriction T.fStructure χ₁)
    (r₂ : β.fStructure.Restriction T.fStructure χ₂),
    Bordism.IsSmoothClosedEmbedding α.S.I T.S.I j₁ ∧
    Bordism.IsSmoothClosedEmbedding β.S.I T.S.I j₂ ∧
    range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = range (j₁ ∘ α.fB) ∧
    χ₁.PreservesCoorientation ∧ χ₂.PreservesCoorientation ∧
    range χ₁.toEmb.toFun ∪ range χ₂.toEmb.toFun ∈ 𝓝ˢ (range T.halo.emb.toFun) ∧
    α.restrictsB.AgreeOn r₁ β.restrictsA r₂ ∧
    α.restrictsA.Factors r₁ T.restrictsA ∧ β.restrictsB.Factors r₂ T.restrictsB ∧
    α.restrictsV.AgreeOn r₁ G.fstRestriction T.restrictsV ∧
    β.restrictsV.AgreeOn r₂ G.sndRestriction T.restrictsV ∧
    α.restrictsW.AgreeOn r₁ G'.fstRestriction T.restrictsW ∧
    β.restrictsW.AgreeOn r₂ G'.sndRestriction T.restrictsW

/-- The 2-bordism `T` is glued from `α` and `β` along the 1-bordism `W`, structures included: `j₁`
and `j₂` are the inclusions, and the maps of `F`-structures over them agree along `W` and restrict
to the given identifications on the first and the last 1-bordism. On each side two cylinders lie
one on top of the other and are identified with one cylinder level by level. Any such
identification is allowed. There may be none: framed sides one on top of the other are too long. -/
def FHaloedBordism.TwoBordism.IsVerticalGluing (α : V.TwoBordism W cA cB)
    (β : W.TwoBordism U cA cB) (T : V.TwoBordism U cA cB) : Prop :=
  ∃ (j₁ : α.S.M → T.S.M) (j₂ : β.S.M → T.S.M)
    (χ₁ : α.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₁))
    (χ₂ : β.halo.Germ T.halo.Y (T.halo.emb.toFun ∘ j₂))
    (r₁ : α.fStructure.Restriction T.fStructure χ₁)
    (r₂ : β.fStructure.Restriction T.fStructure χ₂)
    (GA : cA.cylinder.bord.Gluing cA.cylinder.bord cA.cylinder.bord)
    (GB : cB.cylinder.bord.Gluing cB.cylinder.bord cB.cylinder.bord),
    Bordism.IsSmoothClosedEmbedding α.S.I T.S.I j₁ ∧
    Bordism.IsSmoothClosedEmbedding β.S.I T.S.I j₂ ∧
    range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = range (j₁ ∘ α.gW) ∧
    χ₁.PreservesCoorientation ∧ χ₂.PreservesCoorientation ∧
    range χ₁.toEmb.toFun ∪ range χ₂.toEmb.toFun ∈ 𝓝ˢ (range T.halo.emb.toFun) ∧
    α.restrictsW.AgreeOn r₁ β.restrictsV r₂ ∧
    α.restrictsV.Factors r₁ T.restrictsV ∧ β.restrictsW.Factors r₂ T.restrictsW ∧
    GA.IsStack cA.cylinder.cyl ∧ GB.IsStack cB.cylinder.cyl ∧
    α.restrictsA.AgreeOn r₁ GA.fstRestriction T.restrictsA ∧
    β.restrictsA.AgreeOn r₂ GA.sndRestriction T.restrictsA ∧
    α.restrictsB.AgreeOn r₁ GB.fstRestriction T.restrictsB ∧
    β.restrictsB.AgreeOn r₂ GB.sndRestriction T.restrictsB

end TwoBordism

/-- A cylinder `V × [0, 1]` with `F`-structure over a 1-bordism `V`, with sides `cA`, `cB` over the
ends of `V`: a 2-bordism from `V` to itself whose structure restricts to that of `V` on every slice.
As for `FHaloedObject.CylinderOn`, nothing is asked of two cylinders one on top of the other.

For every kind of structure the sides are transverse to `V` at the corners, never tangent:
`FHaloedBordism.CylinderOn.isCompl_range_mfderiv_inclIn` in `Canon/Lemmas/Bordism`. They may stand
on `V` at right angles, also for framings: nothing here excludes it. No such cylinder over the
framed unit interval, and no cylinder over a framed point for its sides, is constructed in this
library. -/
structure FHaloedBordism.CylinderOn {A B : FHaloedObject F} (V : FHaloedBordism A B)
    (cA : A.Side) (cB : B.Side) where
  bord : V.TwoBordism V cA cB
  cyl : Diffeomorph (V.W.I.prod (𝓡∂ 1)) bord.S.I (V.W.M × unitInterval) bord.S.M ∞
  cyl_zero : ∀ x, cyl (x, 0) = bord.gV x
  cyl_one : ∀ x, cyl (x, 1) = bord.gW x
  cyl_inclIn : ∀ a t, cyl (V.inclIn a, t) = bord.fA (a, t)
  cyl_inclOut : ∀ b t, cyl (V.inclOut b, t) = bord.fB (b, t)
  restricts_slice : ∀ t : unitInterval,
    ∃ H : V.halo.top.Germ bord.halo.Y (bord.halo.emb.toFun ∘ fun x => cyl (x, t)),
      V.fStructure.Restricts bord.fStructure H

/-- A map of cylinders over an isomorphism `p : V → V'` of 1-bordisms: the diffeomorphism
`p × [0, 1]` with a map of halations and an isomorphism of the `F`-structures over it, which are the
identity on the sides. At the bottom and at the top, where the map of halations is that of `p`, so
is the isomorphism of structures. -/
structure FHaloedBordism.CylinderOn.Map {A B : FHaloedObject F} {V V' : FHaloedBordism A B}
    {cA : A.Side} {cB : B.Side} (c : V.CylinderOn cA cB) (c' : V'.CylinderOn cA cB)
    (p : V.Iso V') where
  toDiffeo : Diffeomorph c.bord.S.I c'.bord.S.I c.bord.S.M c'.bord.S.M ∞
  toDiffeo_cyl : ∀ x t, toDiffeo (c.cyl (x, t)) = c'.cyl (p.toDiffeo x, t)
  germ : c.bord.halo.Germ c'.bord.halo.Y (c'.bord.halo.emb.toFun ∘ toDiffeo)
  preservesCoorientation : germ.PreservesCoorientation
  restriction : c.bord.fStructure.Restriction c'.bord.fStructure germ
  restrictsA_comm : c.bord.restrictsA.Factors restriction c'.bord.restrictsA
  restrictsB_comm : c.bord.restrictsB.Factors restriction c'.bord.restrictsB
  restrictsV_comm : GermChainEq (range V.halo.top.emb.toFun) c.bord.germV.toEmb.toFun
      germ.toEmb.toFun p.hom.top.toEmb.toFun
      (Subtype.val : (⊤ : Opens V'.halo.top.Y.M) → V'.halo.top.Y.M) c'.bord.germV.toEmb.toFun →
    c.bord.restrictsV.AgreeOn restriction p.restriction c'.bord.restrictsV
  restrictsW_comm : GermChainEq (range V.halo.top.emb.toFun) c.bord.germW.toEmb.toFun
      germ.toEmb.toFun p.hom.top.toEmb.toFun
      (Subtype.val : (⊤ : Opens V'.halo.top.Y.M) → V'.halo.top.Y.M) c'.bord.germW.toEmb.toFun →
    c.bord.restrictsW.AgreeOn restriction p.restriction c'.bord.restrictsW

/-- The 2-bordism `S` is the mapping cylinder of the isomorphism `p : V → W` of 1-bordisms: it is
isomorphic to the cylinder `c` over `V`, structures included, by the identity at the bottom and on
the sides and by `p` at the top. -/
def FHaloedBordism.TwoBordism.IsMappingCylinder {A B : FHaloedObject F} {V W : FHaloedBordism A B}
    {cA : A.Side} {cB : B.Side} (S : V.TwoBordism W cA cB) (c : V.CylinderOn cA cB)
    (p : V.Iso W) : Prop :=
  Nonempty (c.bord.Iso S (.refl V) p)

/-- The 1-bordism `V` is the cylinder of the isomorphism `f : A → B`: it is `A × [0, 1]`, structures
included, with its out-end read through `f`. -/
def FHaloedBordism.IsCylinderOf {A B : FHaloedObject F} (V : FHaloedBordism A B) (c : A.CylinderOn)
    (f : A.Iso B) : Prop :=
  ∃ (Φ : Diffeomorph c.bord.W.I V.W.I c.bord.W.M V.W.M ∞) (H : c.bord.halo.Hom V.halo Φ)
    (r : c.bord.fStructure.Restriction V.fStructure H.top), H.PreservesCoorientation ∧
    c.bord.idIn.IsComp H V.idIn ∧ c.bord.idOut.Commutes H f.hom V.idOut ∧
    c.bord.restrictsIn.Factors r V.restrictsIn ∧
    c.bord.restrictsOut.AgreeOn r f.restriction V.restrictsOut

/-- The classes of 2-bordisms with `F`-structure from `V` to `W`, relative to the boundary. -/
def FHaloedBordism.TwoBordismClass {A B : FHaloedObject F} (V W : FHaloedBordism A B)
    (cA : A.Side) (cB : B.Side) :=
  Quot (FHaloedBordism.TwoBordism.Isomorphic (V := V) (W := W) (cA := cA) (cB := cB))

/-- The class of a 2-bordism with `F`-structure. -/
def FHaloedBordism.TwoBordism.toClass {A B : FHaloedObject F} {V W : FHaloedBordism A B}
    {cA : A.Side} {cB : B.Side} (α : V.TwoBordism W cA cB) : V.TwoBordismClass W cA cB :=
  Quot.mk _ α

/-- The class `x` is that of a mapping cylinder of `p`. -/
def FHaloedBordism.TwoBordismClass.IsMappingCylinder {A B : FHaloedObject F}
    {V W : FHaloedBordism A B} {cA : A.Side} {cB : B.Side} (x : V.TwoBordismClass W cA cB)
    (c : V.CylinderOn cA cB) (p : V.Iso W) : Prop :=
  ∃ S : V.TwoBordism W cA cB, S.toClass = x ∧ S.IsMappingCylinder c p

/-- An inclusion of an `F`-haloed manifold `A` in another of the same dimension, structures
included. -/
structure FHaloedObject.Inclusion (A B : FHaloedObject F) where
  toFun : A.X.M → B.X.M
  isSmoothEmbedding : IsSmoothEmbedding A.X.I B.X.I ∞ toFun
  hom : A.halo.Hom B.halo toFun
  preservesCoorientation : hom.PreservesCoorientation
  restriction : A.fStructure.Restriction B.fStructure hom.top

/-- An inclusion `i × [0, 1]` of sides of 2-bordisms, structures included. Only the outer halation
of a side counts. -/
structure FHaloedBordism.Inclusion {A B A' B' : FHaloedObject F} (V : FHaloedBordism A B)
    (V' : FHaloedBordism A' B') (a : A.Inclusion A') (b : B.Inclusion B') where
  toFun : V.W.M → V'.W.M
  isSmoothClosedEmbedding : Bordism.IsSmoothClosedEmbedding V.W.I V'.W.I toFun
  hom : V.halo.Hom V'.halo toFun
  preservesCoorientation : hom.PreservesCoorientation
  idIn_comm : V.idIn.Commutes hom a.hom V'.idIn
  idOut_comm : V.idOut.Commutes hom b.hom V'.idOut
  restriction : V.fStructure.Restriction V'.fStructure hom.top
  restrictsIn_comm : V.restrictsIn.AgreeOn restriction a.restriction V'.restrictsIn
  restrictsOut_comm : V.restrictsOut.AgreeOn restriction b.restriction V'.restrictsOut

namespace Bordism

open CategoryTheory.Bicategory

/-- The generating 1-bordisms of the bicategory of unoriented surfaces: the arc from two points to
the empty manifold, and the arc back. Every 1-dimensional bordism between unions of points is
isomorphic to a composite of them, by theorem `Bordism.exists_model_surjective_paragraph`. -/
inductive BordTwoGen₁ :
    FreeMonoidalCategory PUnit.{2} → FreeMonoidalCategory PUnit.{2} → Type 1
  | right : BordTwoGen₁ ((FreeMonoidalCategory.of ⟨⟩).tensor (.of ⟨⟩)) .unit
  | left : BordTwoGen₁ .unit ((FreeMonoidalCategory.of ⟨⟩).tensor (.of ⟨⟩))

local notation "pt" => FreeMonoidalCategory.of PUnit.unit
local notation "𝔦[" a "]" => BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.id a))
local notation "𝑅" => (BinarySentence.word (BinaryWord₁.gen BordTwoGen₁.right) :
  BinarySentence BordTwoGen₁ _ _)
local notation "𝐿" => (BinarySentence.word (BinaryWord₁.gen BordTwoGen₁.left) :
  BinarySentence BordTwoGen₁ _ _)
local notation "𝔰[" x "]" => BinarySentence.word (BinaryWord₁.sym x)
local notation "𝔰*[" x "]" => BinarySentence.word (BinaryWord₁.symInv x)

/-- The generating 2-bordisms: birth and death of a circle, the two saddles, the two cusps, the
exchange of the two ends of an arc, and the inverses of the last three. -/
inductive BordTwoGen₂ : {a b : FreeMonoidalCategory PUnit.{2}} →
    BinarySentence BordTwoGen₁ a b → BinarySentence BordTwoGen₁ a b → Type 1
  | birth : BordTwoGen₂ 𝔦[.unit] (.comp 𝑅 𝐿)
  | death : BordTwoGen₂ (.comp 𝑅 𝐿) 𝔦[.unit]
  | saddle : BordTwoGen₂ (.comp 𝐿 𝑅) 𝔦[.tensor pt pt]
  | cosaddle : BordTwoGen₂ 𝔦[.tensor pt pt] (.comp 𝐿 𝑅)
  | cusp₁ : BordTwoGen₂ (.comp 𝔰[.leftUnitor pt] (.comp (.tensor 𝑅 𝔦[pt]) (.comp
      𝔰*[.assoc pt pt pt] (.comp (.tensor 𝔦[pt] 𝐿) 𝔰[.rightUnitor pt])))) 𝔦[pt]
  | cusp₁Inv : BordTwoGen₂ 𝔦[pt] (.comp 𝔰[.leftUnitor pt] (.comp (.tensor 𝑅 𝔦[pt])
      (.comp 𝔰*[.assoc pt pt pt] (.comp (.tensor 𝔦[pt] 𝐿) 𝔰[.rightUnitor pt]))))
  | cusp₂ : BordTwoGen₂ (.comp 𝔰*[.rightUnitor pt] (.comp (.tensor 𝔦[pt] 𝑅) (.comp
      𝔰[.assoc pt pt pt] (.comp (.tensor 𝐿 𝔦[pt]) 𝔰*[.leftUnitor pt])))) 𝔦[pt]
  | cusp₂Inv : BordTwoGen₂ 𝔦[pt] (.comp 𝔰*[.rightUnitor pt] (.comp (.tensor 𝔦[pt] 𝑅)
      (.comp 𝔰[.assoc pt pt pt] (.comp (.tensor 𝐿 𝔦[pt]) 𝔰*[.leftUnitor pt]))))
  | symmetry : BordTwoGen₂ (.comp 𝑅 𝔰[.braid pt pt]) 𝑅
  | symmetryInv : BordTwoGen₂ 𝑅 (.comp 𝑅 𝔰[.braid pt pt])

/-- The generators of the bicategory of unoriented surfaces: a point, two 1-bordisms and ten
2-bordisms. -/
abbrev bordTwoComputad : SymmetricMonoidalComputad.{1} :=
  ⟨PUnit.{2}, BordTwoGen₁, @BordTwoGen₂⟩

/-- The symmetric monoidal bicategory that the data `D` consist of. -/
def _root_.HaloedBordism.BicategoryData.toSymmetricMonoidalBicat
    (D : HaloedBordism.BicategoryData n) : SymmetricMonoidalBicat.{1, 1, 1} :=
  @SymmetricMonoidalBicat.mk (HaloedObject n) D.bicategory D.tensor D.pentagonator
    D.associahedron D.unit D.unitors D.symmetric

end Bordism
