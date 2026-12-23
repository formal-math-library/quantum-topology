import Canon.Lemmas.Bordism.Higher.GammaEntry
import Canon.Lemmas.Bordism.Higher.StructuredHomotopyColimit

/-!
# The spaces of tuples of disjoint bordisms as homotopy colimits

The values at `⟨m⟩` of the `Γ`-objects of bordisms and of structured bordisms are the spaces of
`m`-tuples of disjoint bordisms in `ℝ^∞ × ℝ^d`.  The tuples in `V × ℝ^d`, for a finite-dimensional
subspace `V` of `ℝ^∞`, form a part of this space, and the space is the colimit and the homotopy
colimit of these parts.

## Main definitions

* `HigherBord.PBordGamma.withinCocone n d m`: the diagram of the spaces of `m`-tuples of disjoint
  bordisms in `V × ℝ^d` and their inclusions.
* `HigherBord.PBordStrGamma.withinCocone F E n d m`: the same for structured bordisms.

## Main results

* `HigherBord.PBordGamma.isWeakEquivalence_homotopyColimit_withinCocone`: the space of `m`-tuples of
  disjoint bordisms is the homotopy colimit of the spaces of those in `V × ℝ^d`.
* `HigherBord.PBordStrGamma.isWeakEquivalence_homotopyColimit_withinCocone`: so is the space of
  `m`-tuples of disjoint structured bordisms.
-/

open CategoryTheory Opposite Limits HigherCat Bundle

noncomputable section

namespace HigherBord

variable {r n d l l' m : ℕ} {k k' : Fin d → ℕ} {V W : Submodule ℝ (ℕ →₀ ℝ)}

namespace PBord

theorem IsWithin.spatial {p : StablePBordSimplex n d k l} (h : IsWithin V p)
    (f : Fin (l' + 1) → Fin (l + 1)) : IsWithin V (p.spatial f) := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact ⟨r, e, σ.spatial f, σ.along_spatial (ofBasis_injective e) f⟩

theorem IsWithin.reindex {p : StablePBordSimplex n d k l} (h : IsWithin V p)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) : IsWithin V (p.reindex g) := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact ⟨r, e, σ.reindex g, σ.along_reindex (ofBasis_injective e) g⟩

theorem IsWithin.mono {p : StablePBordSimplex n d k l} (h : IsWithin V p) (hW : W.FG)
    (hVW : V ≤ W) : IsWithin W p := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact isWithin_along hW (ofBasis_injective e) (fun x => hVW (e x).2) σ

/-- The subspace `ℝ^r` of `ℝ^∞` is finite-dimensional. -/
theorem fg_range_extendZeroLinear (r : ℕ) : (LinearMap.range (extendZeroLinear r)).FG :=
  Module.Finite.iff_fg.1 inferInstance

theorem isWithin_range {p : StablePBordSimplex n d k l} (σ : PBordSimplex r n d k l)
    (hI : σ.I = p.1.1) (hM : Total.toInf '' σ.M = p.1.2) :
    IsWithin (LinearMap.range (extendZeroLinear r)) p := by
  have h := isWithin_along (fg_range_extendZeroLinear r) (extendZeroLinear_injective r)
    (LinearMap.mem_range_self _) σ
  rwa [show σ.along (extendZeroLinear_injective r) = p from
    Subtype.ext (Prod.ext hI ((congrArg (· '' σ.M) Total.along_extendZeroLinear).trans hM))] at h

end PBord

namespace PBordGamma

/-- The space of `m`-tuples of disjoint bordisms embedded in `V × ℝ^d`, as a part of the space of
all `m`-tuples of disjoint bordisms. -/
def within (n d m : ℕ) (V : Submodule ℝ (ℕ →₀ ℝ)) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    ({ obj := fun L => {p | ∀ β, PBord.IsWithin V ((entry β K).app L p)}
       map := fun f _ h β => (h β).spatial f.unop.toOrderHom } :
      (((PBordGamma n d).obj m).obj K).Subcomplex)
  map g :=
    { app := fun L => ↾fun p => ⟨(((PBordGamma n d).obj m).map g).app L p.1,
        fun β => (p.2 β).reindex fun i => (g.unop i).toOrderHom⟩ }
  map_id K := by
    ext L p
    exact Subtype.ext p.1.reindex_id
  map_comp g h := by
    ext L p
    exact Subtype.ext (p.1.reindex_comp (fun i => (g.unop i).toOrderHom)
      fun i => (h.unop i).toOrderHom).symm

/-- The spaces of `m`-tuples of disjoint bordisms embedded in `V × ℝ^d` and their inclusions in the
space of all `m`-tuples of disjoint bordisms, for the finite-dimensional subspaces `V` of `ℝ^∞`. -/
def withinCocone (n d m : ℕ) : Cocone
    ({ obj := fun V => within n d m V.1
       map := fun {V W} f => { app := fun K => { app := fun L => ↾fun p =>
         ⟨p.1, fun β => (p.2 β).mono W.2 (leOfHom f)⟩ } } } :
      {V : Submodule ℝ (ℕ →₀ ℝ) // V.FG} ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) where
  pt := (PBordGamma n d).obj m
  ι := { app := fun V => { app := fun K => { app := fun L => ↾Subtype.val } } }

/-- The space of `m`-tuples of disjoint bordisms is the colimit of the spaces of those embedded in
`V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
def isColimitWithinCocone (n d m : ℕ) : IsColimit (withinCocone n d m) :=
  evaluationJointlyReflectsColimits _ fun K => evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf _ _
      (fun p => by
        obtain ⟨r, h⟩ := p.2.1
        exact ⟨⟨_, PBord.fg_range_extendZeroLinear r⟩, ⟨p, fun β => (h β).elim fun σ h =>
          PBord.isWithin_range σ h.1 h.2⟩, rfl⟩)
      fun V W x y h => ⟨⟨V.1 ⊔ W.1, V.2.sup W.2⟩, homOfLE le_sup_left, homOfLE le_sup_right,
        Subtype.ext h⟩

/-- **The space of `m`-tuples of disjoint bordisms is the homotopy colimit** of the spaces of those
embedded in `V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem isWeakEquivalence_homotopyColimit_withinCocone (n d m : ℕ)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (withinCocone n d m)).ι ≫
        homotopyColimit.toConst (((PBordGamma n d).obj m).obj K)) :=
  homotopyColimit.isWeakEquivalence_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj K) (isColimitWithinCocone n d m))

end PBordGamma

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

namespace PBordStr

theorem IsWithin.spatial {p : StableStrSimplex F E n d k l} (h : IsWithin V p)
    (f : Fin (l' + 1) → Fin (l + 1)) : IsWithin V (p.spatial f) := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact ⟨r, e, σ.spatial f, σ.along_spatial (PBord.ofBasis_injective e) f⟩

theorem IsWithin.reindex {p : StableStrSimplex F E n d k l} (h : IsWithin V p)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) : IsWithin V (p.reindex g) := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact ⟨r, e, σ.reindex g, σ.along_reindex (PBord.ofBasis_injective e) g⟩

theorem IsWithin.mono {p : StableStrSimplex F E n d k l} (h : IsWithin V p) (hW : W.FG)
    (hVW : V ≤ W) : IsWithin W p := by
  obtain ⟨r, e, σ, rfl⟩ := h
  exact isWithin_along hW (PBord.ofBasis_injective e) (fun x => hVW (e x).2) σ

theorem isWithin_range {p : StableStrSimplex F E n d k l} (σ : StrSimplex F E r n d k l)
    (hI : σ.I = p.1.1) (hG : σ.graphInf = p.1.2) :
    IsWithin (LinearMap.range (extendZeroLinear r)) p := by
  have h := isWithin_along (PBord.fg_range_extendZeroLinear r) (extendZeroLinear_injective r)
    (LinearMap.mem_range_self _) σ
  rwa [show σ.along (extendZeroLinear_injective r) = p from Subtype.ext (Prod.ext hI
    ((Set.image_congr fun z => σ.along_of_mem_graphInf).trans ((Set.image_id' _).trans hG)))] at h

end PBordStr

/-- The entry `β` of a tuple of disjoint structured bordisms, with the intervals of the tuple. -/
def StableStrTuple.entryAt (p : StableStrTuple F E n d m k l) (β : Fin m) :
    StableStrSimplex F E n d k l :=
  ⟨(p.1.1, p.1.2 β), p.2.1.imp fun _ h => h β⟩

namespace PBordStrGamma

variable (F E)

/-- The space of `m`-tuples of disjoint structured bordisms embedded in `V × ℝ^d`, as a part of the
space of all `m`-tuples of disjoint structured bordisms. -/
def within (n d m : ℕ) (V : Submodule ℝ (ℕ →₀ ℝ)) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    ({ obj := fun L => {p | ∀ β, PBordStr.IsWithin V (StableStrTuple.entryAt p β)}
       map := fun f _ h β => (h β).spatial f.unop.toOrderHom } :
      (((PBordStrGamma F E n d).obj m).obj K).Subcomplex)
  map g :=
    { app := fun L => ↾fun p => ⟨(((PBordStrGamma F E n d).obj m).map g).app L p.1,
        fun β => (p.2 β).reindex fun i => (g.unop i).toOrderHom⟩ }
  map_id K := by
    ext L p
    exact Subtype.ext p.1.reindex_id
  map_comp g h := by
    ext L p
    exact Subtype.ext (p.1.reindex_comp (fun i => (g.unop i).toOrderHom)
      fun i => (h.unop i).toOrderHom).symm

/-- The spaces of `m`-tuples of disjoint structured bordisms embedded in `V × ℝ^d` and their
inclusions in the space of all `m`-tuples of disjoint structured bordisms, for the
finite-dimensional subspaces `V` of `ℝ^∞`. -/
def withinCocone (n d m : ℕ) : Cocone
    ({ obj := fun V => within F E n d m V.1
       map := fun {V W} f => { app := fun K => { app := fun L => ↾fun p =>
         ⟨p.1, fun β => (p.2 β).mono W.2 (leOfHom f)⟩ } } } :
      {V : Submodule ℝ (ℕ →₀ ℝ) // V.FG} ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) where
  pt := (PBordStrGamma F E n d).obj m
  ι := { app := fun V => { app := fun K => { app := fun L => ↾Subtype.val } } }

/-- The space of `m`-tuples of disjoint structured bordisms is the colimit of the spaces of those
embedded in `V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
def isColimitWithinCocone (n d m : ℕ) : IsColimit (withinCocone F E n d m) :=
  evaluationJointlyReflectsColimits _ fun K => evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf _ _
      (fun p => by
        obtain ⟨r, h⟩ := p.2.1
        exact ⟨⟨_, PBord.fg_range_extendZeroLinear r⟩, ⟨p, fun β => (h β).elim fun σ h =>
          PBordStr.isWithin_range σ h.1 h.2⟩, rfl⟩)
      fun V W x y h => ⟨⟨V.1 ⊔ W.1, V.2.sup W.2⟩, homOfLE le_sup_left, homOfLE le_sup_right,
        Subtype.ext h⟩

/-- **The space of `m`-tuples of disjoint structured bordisms is the homotopy colimit** of the
spaces of those embedded in `V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem isWeakEquivalence_homotopyColimit_withinCocone (n d m : ℕ)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (withinCocone F E n d m)).ι ≫
        homotopyColimit.toConst (((PBordStrGamma F E n d).obj m).obj K)) :=
  homotopyColimit.isWeakEquivalence_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj K) (isColimitWithinCocone F E n d m))

end PBordStrGamma

end HigherBord
