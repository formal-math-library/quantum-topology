import Canon.CobordismLurie.FunctorCategory
import Canon.CobordismLurie.FunctorCategory.Proofs.GlobularSource

/-!
# Restriction along representables

A coherent transformation out of the product of `A` with a multi-simplicial space `E` is the
same as a strictly natural map from `E` to the transformations out of the products with the
representables, by restriction along the maps out of the representables. So that space of
transformations is injectively fibrant, and the forward map of the universal property is a weak
equivalence.

## Main results

* `CobordismLurie.FunctorCategory.isIso_restrictMaps`
* `CobordismLurie.FunctorCategory.isInjectivelyFibrant_uncollapsedFun`
* `CobordismLurie.FunctorCategory.isWeakEquivalence_restrictAlongSimplices_of_kan`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace CobordismLurie.FunctorCategory

open Canon CobordismLow.Powers HigherCat.Bridge

variable {n : ℕ} (A C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} n)

/-- Restriction along the representables at one level, with the two factors named. -/
def restrictAt (E : MultiSimplicialSpace.{u} n) (k : (MultiSimplex n)ᵒᵖ) :
    E.obj k ⊗ HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C) ⟶
      (uncollapsedFun A C).obj k :=
  (restrictLevel A C E).app k

/-- Restriction along the representables commutes with the maps of multi-indices. -/
theorem whiskerRight_restrictAt (E : MultiSimplicialSpace.{u} n) {k k' : (MultiSimplex n)ᵒᵖ}
    (h : k ⟶ k') :
    E.map h ▷ HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C) ≫
        restrictAt A C E k' = restrictAt A C E k ≫ (uncollapsedFun A C).map h :=
  (restrictLevel A C E).naturality h

/-- A simplex of coherent transformations as the map of multi-simplicial spaces that restricts it
along the representables. -/
noncomputable def restrictMaps (E : MultiSimplicialSpace.{u} n) :
    HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C) ⟶
      mapSpace E (uncollapsedFun A C) where
  app l := ↾fun φ =>
    { app := fun k => (E.obj k ◁ SSet.yonedaEquiv.symm φ) ≫ restrictAt A C E k
      naturality := fun k k' h => by
        change (E.map h ▷ SSet.stdSimplex.obj l.unop) ≫ _ = _
        rw [← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc,
          whiskerRight_restrictAt] }
  naturality l l' g := by
    ext φ
    refine NatTrans.ext (funext fun k => SSet.hom_ext fun r => ?_)
    ext ⟨y, s⟩
    exact congrArg (fun z => (restrictAt A C E k).app r (y, z))
      (congrArg (fun ψ => ψ.app r s) (SSet.yonedaEquiv_symm_naturality_left g.unop φ).symm)

variable {A C} {E : MultiSimplicialSpace.{u} n}

/-- A simplex of the product with a representable, a simplex and a parameter. -/
abbrev tripleAt {k : MultiSimplex n} {d : Index n} {m : ℕ} {K : SSet.{u}}
    {r' : SimplexCategoryᵒᵖ} (a : ((Functor.uncurry.obj A).obj d).obj r')
    (f : d.2.unop ⟶ k) (t : (Δ[m] : SSet.{u}).obj r') (x : K.obj r') :
    ((prodDiagram A ((representableFunctor.{u} n).obj k)).obj d ⊗ Δ[m] ⊗ K).obj r' :=
  ((a, ULift.up f), t, x)

/-- The value of a simplex of the transformations out of the products with the representables. -/
abbrev valueAt {r : SimplexCategoryᵒᵖ} {k : (MultiSimplex n)ᵒᵖ}
    (v : ((uncollapsedFun A C).obj k).obj r) {m : ℕ} (σ : ComposableArrows (Index n) m)
    {r' : SimplexCategoryᵒᵖ} (a : ((Functor.uncurry.obj A).obj σ.left).obj r')
    (f : σ.left.2.unop ⟶ k.unop) (t : (Δ[m] : SSet.{u}).obj r')
    (x : (SSet.stdSimplex.obj r.unop).obj r') : ((Functor.uncurry.obj C).obj σ.right).obj r' :=
  ((v.1 m σ).app r') (tripleAt a f t x)

/-- The value of the restriction of a simplex of coherent transformations. -/
theorem valueAt_restrictMaps {l : SimplexCategoryᵒᵖ}
    (φ : (HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C)).obj l)
    {r : SimplexCategoryᵒᵖ} {k : (MultiSimplex n)ᵒᵖ} (y : (E.obj k).obj r)
    (s : (SSet.stdSimplex.obj l.unop).obj r) {m : ℕ} (σ : ComposableArrows (Index n) m)
    {r' : SimplexCategoryᵒᵖ} (a : ((Functor.uncurry.obj A).obj σ.left).obj r')
    (f : σ.left.2.unop ⟶ k.unop) (t : (Δ[m] : SSet.{u}).obj r')
    (x : (SSet.stdSimplex.obj r.unop).obj r') :
    valueAt (((((restrictMaps A C E).app l φ).app k).app r) (y, s)) σ a f t x =
      (φ.1 m σ).app r' ((a, (E.map f.op).app r' ((SSet.yonedaEquiv.symm y).app r' x)), t,
        SSet.stdSimplex.objEquiv.symm
          (SSet.stdSimplex.objEquiv x ≫ SSet.stdSimplex.objEquiv s)) := by
  rfl

/-- The family of values at the identities of a map into the transformations out of the products
with the representables. -/
def unrestrict {l : SimplexCategoryᵒᵖ}
    (ψ : E ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ uncollapsedFun A C) :
    HigherCat.CoherentFamily (prodDiagram A E) (Functor.uncurry.obj C)
      (SSet.stdSimplex.obj l.unop) := fun m σ =>
  { app := fun r => ↾fun z =>
      valueAt ((ψ.app σ.left.2).app r (z.1.2, z.2.2)) σ z.1.1 (𝟙 _) z.2.1 (mapSpace.idSimplex r)
    naturality := fun r r' g => by
      ext ⟨⟨a, y⟩, t, s⟩
      change valueAt ((ψ.app σ.left.2).app r' ((E.obj σ.left.2).map g y,
        (SSet.stdSimplex.obj l.unop).map g s)) σ _ _ _ _ = _
      have e := NatTrans.naturality_apply (ψ.app σ.left.2) g
        ((y, s) : (E.obj σ.left.2).obj r × (SSet.stdSimplex.obj l.unop).obj r)
      let v := (ψ.app σ.left.2).app r (y, s)
      refine (congrArg (fun v => valueAt v σ _ _ _ _) e).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (v.1 m σ) g
        (tripleAt a (𝟙 _) t (mapSpace.idSimplex r)))
      refine congrArg (fun x => valueAt v σ _ _ _ x) ?_
      exact SSet.stdSimplex.objEquiv.injective
        ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm) }

/-- The values at the identities form a coherent family. -/
theorem unrestrict_isCoherent {l : SimplexCategoryᵒᵖ}
    (ψ : E ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ uncollapsedFun A C) :
    (unrestrict ψ).IsCoherent := by
  intro j m θ σ
  ext r ⟨⟨a, y⟩, t, s⟩
  let u := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  let v := (ψ.app σ.left.2).app r (y, s)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (v.2 j m θ σ) r)
    (tripleAt a (𝟙 _) t (mapSpace.idSimplex r))
  refine Eq.trans ?_ h
  refine congrArg ((((Functor.uncurry.obj C).map _)).app r) ?_
  refine (congrArg (fun w => valueAt w ((nerve (Index n)).map θ.op σ) _ _ _ _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality u.2) r)
      ((y, s) : (E.obj σ.left.2).obj r × (SSet.stdSimplex.obj l.unop).obj r))).trans ?_
  refine congrArg (fun f => valueAt v ((nerve (Index n)).map θ.op σ) _ f _ _) ?_
  exact (Category.id_comp u.2.unop).trans (Category.comp_id u.2.unop).symm

variable (A C E) in
/-- **Transformations out of a product are maps.** Restriction along the representables is a
bijection in every degree. -/
theorem isIso_restrictMaps : IsIso (restrictMaps A C E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  refine ⟨fun φ φ' h => Subtype.ext (funext fun m => funext fun σ => ?_),
    fun ψ => ⟨⟨unrestrict ψ, unrestrict_isCoherent ψ⟩, ?_⟩⟩
  · ext r ⟨⟨a, y⟩, t, s⟩
    have key : ∀ φ : (HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C)).obj l,
        valueAt (((((restrictMaps A C E).app l φ).app σ.left.2).app r) (y, s)) σ a (𝟙 _) t
          (mapSpace.idSimplex r) = (φ.1 m σ).app r ((a, y), t, s) := fun φ => by
      rw [valueAt_restrictMaps]
      refine congrArg ((φ.1 m σ).app r) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_id σ.left.2) r) _).trans ?_
        exact (E.obj σ.left.2).map_id_apply _ y
      · exact SSet.stdSimplex.objEquiv.injective
          ((Equiv.apply_symm_apply _ _).trans (Category.id_comp _))
    refine (key φ).symm.trans (Eq.trans ?_ (key φ'))
    exact congrArg (fun w => valueAt ((w.app σ.left.2).app r (y, s)) σ a (𝟙 _) t _) h
  · refine NatTrans.ext (funext fun k => SSet.hom_ext fun r => ?_)
    ext ⟨y, s⟩
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext r' ⟨⟨a, ⟨f⟩⟩, t, x⟩
    let ψ' : E ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ uncollapsedFun A C := ψ
    let g : r ⟶ r' := (SSet.stdSimplex.objEquiv x).op
    change valueAt (((((restrictMaps A C E).app l _).app k).app r) (y, s)) σ a f t x =
      valueAt ((ψ'.app k).app r (y, s)) σ a f t x
    refine (valueAt_restrictMaps _ _ _ _ _ _ _ _).trans ?_
    let v := (ψ'.app k).app r (y, s)
    refine (congrArg (fun w => valueAt w σ a (𝟙 _) t (mapSpace.idSimplex r'))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (ψ'.naturality
          (Quiver.Hom.op (X := σ.left.2.unop) (Y := k.unop) f)) r')
          (((E.obj k).map g y, (SSet.stdSimplex.obj l.unop).map g s) :
            (E.obj k).obj r' × (SSet.stdSimplex.obj l.unop).obj r')).trans
        (congrArg (((uncollapsedFun A C).map (Quiver.Hom.op f)).app r')
          (NatTrans.naturality_apply (ψ'.app k) g
            ((y, s) : (E.obj k).obj r × (SSet.stdSimplex.obj l.unop).obj r))))).trans ?_
    refine congrArg ((v.1 m σ).app r')
      (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
    · exact congrArg ULift.up (Category.id_comp f)
    · exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv x))

variable {E' : MultiSimplicialSpace.{u} n}

/-- Restriction along the representables is natural in the multi-simplicial space. -/
theorem restrictMaps_naturality (i : E ⟶ E') :
    restrictMaps A C E' ≫ mapSpace.precomp i (uncollapsedFun A C) =
      HigherCat.coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ) i)
        (Functor.uncurry.obj C) ≫ restrictMaps A C E := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ =>
    NatTrans.ext (funext fun k => SSet.hom_ext fun r => ?_)
  ext ⟨y, s⟩
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext r' ⟨⟨a, ⟨f⟩⟩, t, x⟩
  refine congrArg ((φ.1 m σ).app r') (Prod.ext (Prod.ext rfl ?_) rfl)
  refine (congrArg ((E'.map (Quiver.Hom.op (X := σ.left.2.unop) (Y := k.unop) f)).app r')
    (NatTrans.naturality_apply (i.app k) (SSet.stdSimplex.objEquiv x).op y).symm).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality
    (Quiver.Hom.op (X := σ.left.2.unop) (Y := k.unop) f)) r') _).symm

/-- The transformations out of the products with the representables form an injectively fibrant
diagram. -/
theorem isInjectivelyFibrant_uncollapsedFun
    (hC : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d)) :
    IsInjectivelyFibrant (uncollapsedFun A C) := by
  intro X Y i hi hw u
  let P := CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ
  let i' := Functor.uncurry.obj A ◁ Functor.whiskerLeft P i
  have : ∀ d, Mono (i'.app d) := fun d => by
    have : Mono (i.app d.2) := (NatTrans.mono_iff_mono_app i).1 hi _
    refine (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (i.app d.2)).1 this q)
    exact Prod.ext (Prod.ext_iff.1 h).1 (hinj (Prod.ext_iff.1 h).2)
  have : Mono i' := NatTrans.mono_of_mono_app _
  have := fibration_precomp i' hC
  have hwe : Canon.IsWeakEquivalence
      (HigherCat.coherentNat.precomp i' (Functor.uncurry.obj C)) :=
    (isWeakEquivalence_iff _).2 (isWeakEquivalence_precomp (fun d => (isWeakEquivalence_iff _).1
      (IsWeakEquivalence.whiskerLeft _ (hw d.2))) hC)
  have := isIso_restrictMaps A C X
  obtain ⟨φ, hφ⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((restrictMaps A C X).app (op ⦋0⦌)))).2 (mapSpace.ofHom u)
  have := kanComplex_coherentNat (prodDiagram A X) hC
  obtain ⟨φ', hφ'⟩ := surjective_app_zero_of_rlp hwe.rlp_of_fibration φ
  obtain ⟨v, hv⟩ := mapSpace.ofHom_surjective ((restrictMaps A C Y).app _ φ')
  refine ⟨v, mapSpace.ofHom_injective ?_⟩
  rw [← mapSpace.precomp_ofHom, hv]
  refine Eq.trans ?_ ((congrArg ((restrictMaps A C X).app (op ⦋0⦌)) hφ').trans hφ)
  have key := ConcreteCategory.congr_hom
    (NatTrans.congr_app (restrictMaps_naturality (A := A) (C := C) i) (op ⦋0⦌)) φ'
  exact key

/-- The value of the coherent transformation of a map of diagrams. -/
theorem mapsToCoherent_app_apply {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{u})
    {l : SimplexCategoryᵒᵖ} (ψ : F ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ G) {m : ℕ}
    (σ : ComposableArrows D m) {r : SimplexCategoryᵒᵖ} (y : (F.obj σ.left).obj r)
    (t : (Δ[m] : SSet.{u}).obj r) (s : (SSet.stdSimplex.obj l.unop).obj r) :
    (((mapsToCoherent F G).app l ψ).1 m σ).app r (y, t, s) =
      (G.map σ.hom).app r ((ψ.app σ.left).app r
        ((y, s) : (F.obj σ.left).obj r × (SSet.stdSimplex.obj l.unop).obj r)) := by
  have key : ∀ (z : (G.obj σ.left).obj r) (h : σ.left ⟶ σ.right), h = σ.hom →
      (G.map h).app r ((SSet.yonedaEquiv.symm z).app r (mapSpace.idSimplex r)) =
        (G.map σ.hom).app r z := by
    rintro z h rfl
    exact congrArg ((G.map σ.hom).app r) (SSet.yonedaEquiv.apply_symm_apply z)
  exact key _ _ (Category.id_comp σ.hom)

/-- The value of a transformation restricted to a constant factor. -/
theorem restrict_ofNatTrans_app_apply {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{u})
    (N : SSet.{u}) (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ N ≫ 𝟙 _ =
      𝟙 (F.obj d ⊗ N) ≫ (F ⊗ (Functor.const D).obj N).map f)
    (α : F ⊗ (Functor.const D).obj N ⟶ G) {l : SimplexCategoryᵒᵖ} (φ : N.obj l) {m : ℕ}
    (σ : ComposableArrows D m) {r : SimplexCategoryᵒᵖ} (y : (F.obj σ.left).obj r)
    (t : (Δ[m] : SSet.{u}).obj r) (s : (SSet.stdSimplex.obj l.unop).obj r) :
    (((HigherCat.coherentNat.restrict (F := F) (fun _ => 𝟙 _) hι
        (HigherCat.coherentNat.ofNatTrans α)).app l φ).1 m σ).app r (y, t, s) =
      (α.app σ.right).app r (((F.map σ.hom).app r y, (SSet.yonedaEquiv.symm φ).app r s) :
        (F.obj σ.right).obj r × N.obj r) :=
  rfl

variable (A C E) in
/-- The forward map reads the map that restricts along the representables as a coherent
transformation. -/
theorem restrictAlongSimplices_eq :
    restrictAlongSimplices A C E = restrictMaps A C E ≫ mapsToCoherent E (uncollapsedFun A C) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  refine (restrict_ofNatTrans_app_apply E (uncollapsedFun A C)
    (HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C))
    (constPairing_natural E _) (restrictLevel A C E) φ σ y t s).trans ?_
  refine Eq.trans ?_
    (mapsToCoherent_app_apply E (uncollapsedFun A C) ((restrictMaps A C E).app l φ) σ y t s).symm
  let z := (SSet.yonedaEquiv.symm φ).app r s
  have e : (((restrictMaps A C E).app l φ).app σ.left).app r
      ((y, s) : (E.obj σ.left).obj r × (SSet.stdSimplex.obj l.unop).obj r) =
        (restrictAt A C E σ.left).app r ((y, z) : (E.obj σ.left).obj r ×
          (HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C)).obj r) := rfl
  rw [e]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerRight_restrictAt A C E σ.hom) r)
    ((y, z) : (E.obj σ.left).obj r ×
      (HigherCat.coherentNat (prodDiagram A E) (Functor.uncurry.obj C)).obj r)
  simp only [NatTrans.comp_app] at h
  refine Eq.trans ?_ h
  have key : ∀ {X Y N W : SSet.{u}} (f : X ⟶ Y) (g : Y ⊗ N ⟶ W) (a : X.obj r) (b : N.obj r),
      g.app r ((f.app r a, b) : Y.obj r × N.obj r) =
        ((f ▷ N).app r ≫ g.app r) ((a, b) : X.obj r × N.obj r) := fun _ _ _ _ => rfl
  exact key (E.map σ.hom) (restrictAt A C E σ.right) y z

/-- **The forward map.** Restriction along the representables is a weak equivalence, for every
multi-simplicial space. -/
theorem isWeakEquivalence_restrictAlongSimplices_of_kan
    (hC : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d)) :
    HigherCat.IsWeakEquivalence (restrictAlongSimplices A C E) := by
  have := isIso_restrictMaps A C E
  rw [restrictAlongSimplices_eq]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent E (isInjectivelyFibrant_uncollapsedFun hC)))

end CobordismLurie.FunctorCategory
