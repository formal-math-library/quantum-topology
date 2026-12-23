import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.Lemmas.HigherCat.CoherentReindex
import Mathlib.CategoryTheory.Products.Basic

/-!
# Coherent families over a product of index categories

Let `P` and `E` be small categories and let `F` and `G` be diagrams on `E`. A coherent family over
`P × E` from `F` to `G`, both pulled back along the projection, is the same as a coherent family
over `E` with the nerve of `P` as an additional parameter: at a chain of `E` and a simplex of the
nerve one takes the value on the pair of chains of one length. So the coherent transformations
over `P × E` of pulled-back diagrams are the maps of the nerve of `P` into those over `E`.

## Main definitions

* `CobordismGeneral.Localisation.sliceFamily`, `CobordismGeneral.Localisation.pairFamily`: the two
  passages.
* `CobordismGeneral.Localisation.productNatIso`: the isomorphism with the complex of maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat

namespace CobordismGeneral.Localisation

variable {P E : Type} [SmallCategory P] [SmallCategory E] {F G : E ⥤ SSet.{0}}
  {K K' : SSet.{0}}

/-- Coherence of a family at a simplex. -/
theorem coherent_apply {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌)
    (σ : ComposableArrows D n) (Δ : SimplexCategoryᵒᵖ) (a : (F.obj σ.left ⊗ Δ[k] ⊗ K).obj Δ) :
    (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ
        ((φ k ((nerve D).map θ.op σ)).app Δ
          ⟨(F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ a.1, a.2⟩) =
      (φ n σ).app Δ ⟨a.1, (SSet.stdSimplex.map θ).app Δ a.2.1, a.2.2⟩ :=
  congrArg (fun g => g a) (congrArg ConcreteCategory.hom
    (congrArg (fun g => g.app Δ) (h k n θ σ)))

/-- The chain of the product with the given components. -/
abbrev pairChain {q : ℕ} (ρ : ComposableArrows P q) (σ : ComposableArrows E q) :
    ComposableArrows (P × E) q :=
  Functor.prod' ρ σ

/-- The value over `E` of a family over the product, at a simplex of the product of a value of
the source, a standard simplex, the nerve of `P` and the parameter. -/
def sliceValue
    (φ : CoherentFamily (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) K)
    {n : ℕ} (σ : ComposableArrows E n) (l : SimplexCategory)
    (a : (F.obj σ.left ⊗ Δ[n] ⊗ (nerve P ⊗ K)).obj (op l)) : (G.obj σ.right).obj (op l) :=
  (G.map (σ.map (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv a.2.1).toOrderHom
      (Fin.last l.len)))))).app _
    ((φ l.len (pairChain a.2.2.1 ((nerve E).map (SSet.stdSimplex.objEquiv a.2.1).op σ))).app (op l)
      ⟨(F.map (σ.map (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv a.2.1).toOrderHom 0))))).app
          _ a.1, SSet.stdSimplex.objEquiv.symm (𝟙 l), a.2.2.2⟩)

variable {φ : CoherentFamily (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) K}

/-- The value over `E` commutes with simplicial operators. -/
theorem sliceValue_map (h : φ.IsCoherent) {n : ℕ} (σ : ComposableArrows E n)
    {l l' : SimplexCategory} (θ : l' ⟶ l)
    (a : (F.obj σ.left ⊗ Δ[n] ⊗ (nerve P ⊗ K)).obj (op l)) :
    sliceValue φ σ l' ((F.obj σ.left ⊗ Δ[n] ⊗ (nerve P ⊗ K)).map θ.op a) =
      (G.obj σ.right).map θ.op (sliceValue φ σ l a) := by
  obtain ⟨x, t₀, ρ, κ⟩ := a
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  let τ := pairChain ρ ((nerve E).map t.op σ)
  have key := coherent_apply h θ τ (op l')
    ⟨(F.map (σ.map (homOfLE (Fin.zero_le (t.toOrderHom 0))))).app _
        ((F.obj σ.left).map θ.op x), SSet.stdSimplex.objEquiv.symm (𝟙 l'), K.map θ.op κ⟩
  have nat := NatTrans.naturality_apply (φ l.len τ) θ.op
    ⟨(F.map (σ.map (homOfLE (Fin.zero_le (t.toOrderHom 0))))).app _ x,
      SSet.stdSimplex.objEquiv.symm (𝟙 l), κ⟩
  have hlast : σ.map (homOfLE (Fin.le_last ((θ ≫ t).toOrderHom (Fin.last l'.len)))) =
      ((nerve E).map t.op σ).map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l'.len)))) ≫
        σ.map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last l.len)))) :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
  have hfirst : σ.map (homOfLE (Fin.zero_le ((θ ≫ t).toOrderHom 0))) =
      σ.map (homOfLE (Fin.zero_le (t.toOrderHom 0))) ≫
        ((nerve E).map t.op σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
  change (G.map (σ.map (homOfLE (Fin.le_last ((θ ≫ t).toOrderHom (Fin.last l'.len)))))).app _
    ((φ l'.len (pairChain ((nerve P).map θ.op ρ) ((nerve E).map (θ ≫ t).op σ))).app _
      ⟨(F.map (σ.map (homOfLE (Fin.zero_le ((θ ≫ t).toOrderHom 0))))).app _
        ((F.obj σ.left).map θ.op x), SSet.stdSimplex.objEquiv.symm (𝟙 l'), K.map θ.op κ⟩) = _
  rw [hlast, hfirst]
  erw [F.map_comp, G.map_comp]
  change (G.map (σ.map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last l.len)))))).app _ _ = _
  refine Eq.trans (congrArg ((G.map (σ.map (homOfLE (Fin.le_last
    (t.toOrderHom (Fin.last l.len)))))).app (op l')) key) ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply
    (G.map (σ.map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last l.len)))))) θ.op _)
  refine congrArg _ (Eq.trans ?_ nat)
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact NatTrans.naturality_apply (F.map (σ.map (homOfLE (Fin.zero_le (t.toOrderHom 0))))) θ.op x
  · exact SSet.stdSimplex.objEquiv.injective ((Category.id_comp θ).trans (Category.comp_id θ).symm)

/-- The family over `E` with the nerve of `P` as a parameter, of a family over the product. -/
def sliceFamily (h : φ.IsCoherent) : CoherentFamily F G (nerve P ⊗ K) :=
  fun _ σ =>
    { app := fun l => ↾fun a => sliceValue φ σ l.unop a
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun a =>
        sliceValue_map h σ f.unop a }

/-- The family over `E` is coherent. -/
theorem sliceFamily_isCoherent (h : φ.IsCoherent) : (sliceFamily h).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, ρ, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  change (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app l
      (sliceValue φ ((nerve E).map θ.op σ) l.unop
        ⟨(F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app l x,
          SSet.stdSimplex.objEquiv.symm t, ρ, κ⟩) =
    sliceValue φ σ l.unop ⟨x, SSet.stdSimplex.objEquiv.symm (t ≫ θ), ρ, κ⟩
  have hlast : σ.map (homOfLE (Fin.le_last ((t ≫ θ).toOrderHom (Fin.last l.unop.len)))) =
      ((nerve E).map θ.op σ).map (homOfLE (Fin.le_last (t.toOrderHom (Fin.last l.unop.len)))) ≫
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
  have hfirst : σ.map (homOfLE (Fin.zero_le ((t ≫ θ).toOrderHom 0))) =
      σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        ((nerve E).map θ.op σ).map (homOfLE (Fin.zero_le (t.toOrderHom 0))) :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
  change _ = (G.map (σ.map (homOfLE (Fin.le_last
      ((t ≫ θ).toOrderHom (Fin.last l.unop.len)))))).app l
    ((φ l.unop.len (pairChain ρ ((nerve E).map (t ≫ θ).op σ))).app l
      ⟨(F.map (σ.map (homOfLE (Fin.zero_le ((t ≫ θ).toOrderHom 0))))).app l x,
        SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), κ⟩)
  rw [hlast, hfirst]
  erw [F.map_comp, G.map_comp]
  rfl

/-- The family over the product of a family over `E` with the nerve of `P` as a parameter: on a
chain it is the value on the chain of `E`, the parameter from `P` being the chain of `P`. -/
def pairFamily (ψ : CoherentFamily F G (nerve P ⊗ K)) :
    CoherentFamily (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) K :=
  fun n τ => F.obj τ.left.2 ◁ lift (fst Δ[n] K)
      (SSet.yonedaEquiv.symm (τ ⋙ CategoryTheory.Prod.fst P E : (nerve P) _⦋n⦌) ▷ K) ≫
    ψ n (τ ⋙ CategoryTheory.Prod.snd P E)

/-- The family over the product is coherent. -/
theorem pairFamily_isCoherent {ψ : CoherentFamily F G (nerve P ⊗ K)} (h : ψ.IsCoherent) :
    (pairFamily ψ).IsCoherent := by
  intro k n θ τ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => ?_
  refine Eq.trans ?_ (coherent_apply h θ (τ ⋙ CategoryTheory.Prod.snd P E) l
    ⟨x, t, (SSet.yonedaEquiv.symm (τ ⋙ CategoryTheory.Prod.fst P E : (nerve P) _⦋n⦌)).app l
      ((SSet.stdSimplex.map θ).app l t), κ⟩)
  exact congrArg (fun f : Δ[k] ⟶ nerve P =>
    (G.map ((τ ⋙ CategoryTheory.Prod.snd P E).map
        (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app l
      ((ψ k ((nerve E).map θ.op (τ ⋙ CategoryTheory.Prod.snd P E))).app l
        ⟨(F.map ((τ ⋙ CategoryTheory.Prod.snd P E).map
          (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app l x, t, f.app l t, κ⟩))
    (SSet.yonedaEquiv_symm_naturality_left θ
      (τ ⋙ CategoryTheory.Prod.fst P E : (nerve P) _⦋n⦌)).symm

/-- A family over the product is recovered from its family over `E`. -/
theorem pairFamily_sliceFamily (h : φ.IsCoherent) : pairFamily (sliceFamily h) = φ := by
  funext n τ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  refine Eq.trans ?_ ((coherent_apply h t τ l
    ⟨x, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), κ⟩).trans
      (congrArg (fun t' => (φ n τ).app l ⟨x, t', κ⟩)
        (SSet.stdSimplex.objEquiv.injective (Category.id_comp t))))
  rfl

/-- A family over `E` with the nerve of `P` as a parameter is recovered from its family over the
product. -/
theorem sliceFamily_pairFamily {ψ : CoherentFamily F G (nerve P ⊗ K)} (h : ψ.IsCoherent) :
    sliceFamily (pairFamily_isCoherent h) = ψ := by
  funext n σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, t₀, ρ, κ⟩ => ?_
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t₀
  refine Eq.trans ?_ ((coherent_apply h t σ l
    ⟨x, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), ρ, κ⟩).trans
      (congrArg (fun t' => (ψ n σ).app l ⟨x, t', ρ, κ⟩)
        (SSet.stdSimplex.objEquiv.injective (Category.id_comp t))))
  refine congrArg (fun w => (G.map _).app l ((ψ l.unop.len ((nerve E).map t.op σ)).app l
    ⟨_, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), w, κ⟩)) ?_
  exact (nerve P).map_id_apply _ ρ

/-- The passage to families over `E` commutes with reparametrisation. -/
theorem sliceFamily_comap (κ : K' ⟶ K) (h : φ.IsCoherent) :
    sliceFamily (h.comap κ) = (sliceFamily h).comap (nerve P ◁ κ) := by
  funext n σ
  rfl

/-- The passage to families over the product commutes with reparametrisation. -/
theorem pairFamily_comap (κ : K' ⟶ K) (ψ : CoherentFamily F G (nerve P ⊗ K)) :
    pairFamily (ψ.comap (nerve P ◁ κ)) = (pairFamily ψ).comap κ := by
  funext n τ
  rfl

/-- The map that a coherent family classifies gives back the family. -/
theorem universal_comap_ofFamily {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) :
    (coherentNat.universal F G).comap (coherentNat.ofFamily φ h) = φ := by
  funext n σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨a, t, x⟩ => ?_
  exact congrArg (fun w => (φ n σ).app l ⟨a, t, w⟩) (K.map_id_apply _ x)

/-- A map into the coherent transformations classifies the universal family pulled back. -/
theorem ofFamily_universal_comap {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (f : K ⟶ coherentNat F G) :
    coherentNat.ofFamily ((coherentNat.universal F G).comap f)
      ((coherentNat.universal_isCoherent F G).comap f) = f := by
  rw [← coherentNat.comp_ofFamily f _ (coherentNat.universal_isCoherent F G),
    coherentNat.ofFamily_universal, Category.comp_id]

/-- Maps into the coherent transformations agree when their universal families agree. -/
theorem hom_ext_universal {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    {f g : K ⟶ coherentNat F G}
    (h : (coherentNat.universal F G).comap f = (coherentNat.universal F G).comap g) : f = g := by
  rw [← ofFamily_universal_comap f, ← ofFamily_universal_comap g]
  congr 1

variable (P) (F G)

/-- The coherent transformations over the product map to the complex of maps of the nerve into
those over `E`. -/
def toMapComplex : coherentNat (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) ⟶
    (ihom (nerve P)).obj (coherentNat F G) :=
  curry (coherentNat.ofFamily _
    (sliceFamily_isCoherent (coherentNat.universal_isCoherent (CategoryTheory.Prod.snd P E ⋙ F) _)))

/-- The map back from the complex of maps. -/
def ofMapComplex : (ihom (nerve P)).obj (coherentNat F G) ⟶
    coherentNat (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) :=
  coherentNat.ofFamily _ (pairFamily_isCoherent
    ((coherentNat.universal_isCoherent F G).comap ((ihom.ev (nerve P)).app (coherentNat F G))))

/-- Coherent transformations over the product of diagrams pulled back from `E` are the maps of
the nerve of `P` into the coherent transformations over `E`. -/
def productNatIso :
    coherentNat (CategoryTheory.Prod.snd P E ⋙ F) (CategoryTheory.Prod.snd P E ⋙ G) ≅
    (ihom (nerve P)).obj (coherentNat F G) where
  hom := toMapComplex P F G
  inv := ofMapComplex P F G
  hom_inv_id := hom_ext_universal (by
    rw [CoherentFamily.comap_comp, ofMapComplex, universal_comap_ofFamily, ← pairFamily_comap,
      ← CoherentFamily.comap_comp, ← uncurry_id_eq_ev, ← uncurry_natural_left, toMapComplex,
      Category.comp_id, uncurry_curry, CoherentFamily.comap_id]
    exact (congrArg pairFamily (universal_comap_ofFamily _)).trans (pairFamily_sliceFamily _))
  inv_hom_id := uncurry_injective (hom_ext_universal (by
    rw [uncurry_natural_left, toMapComplex, uncurry_curry, coherentNat.comp_ofFamily,
      universal_comap_ofFamily, ← sliceFamily_comap, uncurry_id_eq_ev]
    refine Eq.trans ?_ (sliceFamily_pairFamily
      ((coherentNat.universal_isCoherent F G).comap ((ihom.ev (nerve P)).app (coherentNat F G))))
    congr 1))

end CobordismGeneral.Localisation
