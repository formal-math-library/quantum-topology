import Canon.AlgebraicTopology.HomotopyColimit.SimplicialReplacement

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace TopCat

/-- The homotopy colimit of a diagram `D : J ⥤ Top` in its printed simplicial form: the geometric
realization `|srep D| = ∫^n srep(D)_n × Δⁿ` of the simplicial replacement, whose level `n` is
`⊔_{i₀ ← ⋯ ← iₙ} D(iₙ)` over strings of `J` (taken in the small category `AsSmall J`), with
`d_n` applying `D(iₙ → iₙ₋₁)` and the other operators the identity on summands. It differs
from the print of Nikolaus–Scholze C.4, which draws `i₀ → ⋯ → iₙ` with `X(iₙ)`: for covariant
`X` the last face would need a map `X(iₙ) → X(iₙ₋₁)`; no source error is asserted. It is a
different space from the bar-formula model `TopCat.hocolim` (a coend against the weight
`|N((j↓J)ᵒᵖ)|`); the comparison map between them is `TopCat.hocolimRealizationToHocolim`.
See more: Dugger, A primer on homotopy colimits, Definition 4.5.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition C.4. -/
noncomputable def hocolimRealization {J : Type v} [Category.{v} J] (D : J ⥤ TopCat.{max v u}) :
    TopCat.{max v u} :=
  SimplicialObject.geometricRealization.obj
    ((AsSmall.down : AsSmall.{u} J ⥤ J) ⋙ D).topSimplicialReplacement

end TopCat

namespace HocolimComparison

section Distrib

variable {ι : Type u} (α : ι → TopCat.{u}) (B Z : TopCat.{u})

/-- A map out of `(∐ α) × B` given summand by summand, through `(∐ α) × B ≅ ∐ (α i × B)`. -/
noncomputable def sigmaTensorDesc (g : ∀ i, α i ⊗ B ⟶ Z) : (∐ α) ⊗ B ⟶ Z :=
  ((TopCat.sigmaIsoSigma.{u, u} α).hom ▷ B) ≫ TopCat.ofHom
    ⟨fun p ↦ g p.1.1 (p.1.2, p.2), by
      have h : Continuous (fun q : Σ i, α i × B ↦ (g q.1).hom q.2) :=
        continuous_sigma fun i ↦ (g i).hom.continuous
      exact h.comp (Homeomorph.sigmaProdDistrib (X := fun i ↦ α i) (Y := B)).continuous⟩

/-- `sigmaTensorDesc` restricted to the summand `i` is the given map `g i`. -/
theorem sigmaTensorDesc_ι (g : ∀ i, α i ⊗ B ⟶ Z) (i : ι) :
    (Sigma.ι α i ▷ B) ≫ sigmaTensorDesc α B Z g = g i := by
  ext ⟨x, b⟩
  exact congrArg (fun q : Σ i, α i ↦ (g q.1).hom (q.2, b))
    (TopCat.sigmaIsoSigma_hom_ι_apply.{u, u} α i x)

/-- Two maps out of `(∐ α) × B` that agree on every summand `α i × B` are equal. -/
theorem sigmaTensor_hom_ext {f g : (∐ α) ⊗ B ⟶ Z}
    (h : ∀ i, (Sigma.ι α i ▷ B) ≫ f = (Sigma.ι α i ▷ B) ≫ g) : f = g := by
  ext ⟨y, b⟩
  obtain ⟨⟨i, x⟩, rfl⟩ : ∃ q, (TopCat.sigmaIsoSigma.{u, u} α).inv q = y :=
    ⟨(TopCat.sigmaIsoSigma.{u, u} α).hom y, by simp⟩
  rw [TopCat.sigmaIsoSigma_inv_apply]
  exact ConcreteCategory.congr_hom (h i) (x, b)

end Distrib

variable {J : Type v} [Category.{v} J]

/-- The maps `iₙ → i_k` from the last object of a chain `d : i₀ ← ⋯ ← iₙ` to its vertices, a
cone under the string. -/
def underCone {n : ℕ} (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n) :
    (Functor.const (Fin (n + 1))ᵒᵖ).obj (AsSmall.down.obj (d.obj (Fin.last n)).unop) ⟶
      d.leftOp ⋙ AsSmall.down where
  app k := AsSmall.down.map (d.map (homOfLE (Fin.le_last k.unop))).unop
  naturality k k' f := by
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun g ↦ AsSmall.down.map g.unop)
      ((congrArg d.map (Subsingleton.elim _ _)).trans
        (d.map_comp f.unop (homOfLE (Fin.le_last k.unop))))

/-- The string of a chain `d : i₀ ← ⋯ ← iₙ` as a diagram under its last object `iₙ`: the vertex
`k` goes to the composite `iₙ → i_k`. -/
def underString {n : ℕ} (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n) :
    (Fin (n + 1))ᵒᵖ ⥤ Under (AsSmall.down.obj (d.obj (Fin.last n)).unop) :=
  Under.lift (d.leftOp ⋙ AsSmall.down) (underCone d)

/-- The `n`-simplex `(iₙ → i₀) ← ⋯ ← (iₙ → iₙ)` of the nerve of `(iₙ↓J)ᵒᵖ` given by a chain
`d : i₀ ← ⋯ ← iₙ`. -/
def underSimplex {n : ℕ} (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n) :
    ComposableArrows (Under (AsSmall.down.obj (d.obj (Fin.last n)).unop))ᵒᵖ n :=
  (underString d).rightOp

/-- The weight `j ↦ |N((j↓J)ᵒᵖ)|` of the bar-formula model `TopCat.hocolim`. -/
noncomputable abbrev weight (J : Type v) [Category.{v} J] : Jᵒᵖ ⥤ TopCat.{max v u} :=
  (Under.mapFunctor J ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙ (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)

/-- The map `Δⁿ → |N((iₙ↓J)ᵒᵖ)|` of the summand of a chain `d : i₀ ← ⋯ ← iₙ`: the inverse of
the comparison `|Δ[n]| ≅ Δⁿ` followed by the realization of the simplex `underSimplex d`. -/
noncomputable def summandPoint (n : SimplexCategory)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n.len) :
    SimplexCategory.toTop.{max v u}.obj n ⟶
      (weight.{v, u} J).obj (op (AsSmall.down.obj (d.obj (Fin.last n.len)).unop)) :=
  SSet.toTopSimplex.{max v u}.inv.app n ≫
    SSet.toTop.map (SSet.yonedaEquiv.symm (ULift.up (underSimplex d)))

/-- The coend diagram `(j', j) ↦ D(j) × |N((j'↓J)ᵒᵖ)|` whose coend is `TopCat.hocolim D`. -/
noncomputable abbrev barDiagram (D : J ⥤ TopCat.{max v u}) : Jᵒᵖ ⥤ J ⥤ TopCat.{max v u} :=
  weight.{v, u} J ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft J _ _).obj D

/-- The summand `D(iₙ)` of the simplicial replacement at a chain `d : i₀ ← ⋯ ← iₙ`. -/
abbrev summand (D : J ⥤ TopCat.{max v u}) (n : SimplexCategory) :
    ComposableArrows (AsSmall.{u} J)ᵒᵖ n.len → TopCat.{max v u} :=
  fun d ↦ D.obj (AsSmall.down.obj (d.obj (Fin.last n.len)).unop)

/-- The comparison map on the summand `D(iₙ) × Δⁿ` of a chain `d`: `(x, t) ↦ [x, [s, t]]` at
`j = iₙ`. -/
noncomputable def summandMap (D : J ⥤ TopCat.{max v u}) (n : SimplexCategory)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n.len) :
    summand D n d ⊗ SimplexCategory.toTop.{max v u}.obj n ⟶ coend (barDiagram D) :=
  (summand D n d ◁ summandPoint n d) ≫
    coend.ι (barDiagram D) (AsSmall.down.obj (d.obj (Fin.last n.len)).unop)

/-- The face of a chain `d : i₀ ← ⋯ ← i_b` along `g : [a] → [b]`: the chain `k ↦ i_{g k}`. -/
abbrev pull {a b : SimplexCategory} (g : a ⟶ b) (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    ComposableArrows (AsSmall.{u} J)ᵒᵖ a.len :=
  g.toOrderHom.monotone.functor ⋙ d

/-- The map `i_b → i_{g a}` from the last object of a chain to the last object of its face. -/
abbrev lastMap {a b : SimplexCategory} (g : a ⟶ b)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    AsSmall.down.obj (d.obj (Fin.last b.len)).unop ⟶
      AsSmall.down.obj ((pull g d).obj (Fin.last a.len)).unop :=
  AsSmall.down.map (d.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last a.len))))).unop

/-- The face of the simplex of a chain is the simplex of its face, pushed along the last map. -/
theorem underSimplex_pull {a b : SimplexCategory} (g : a ⟶ b)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    ((Under.map (lastMap g d)).op.mapComposableArrows a.len).obj (underSimplex (pull g d)) =
      (SimplexCategory.toCat.map g).toFunctor ⋙ underSimplex d := by
  have hs : (Functor.const _).map (lastMap g d) ≫ underCone (pull g d) =
      Functor.whiskerLeft (SimplexCategory.toCat.map g).toFunctor.op (underCone d) := by
    ext k
    have e : AsSmall.down.map
          (d.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last a.len))))).unop ≫
        AsSmall.down.map (d.map (homOfLE (g.toOrderHom.monotone (Fin.le_last k.unop)))).unop =
          AsSmall.down.map (d.map (homOfLE (Fin.le_last (g.toOrderHom k.unop)))).unop := by
      rw [← Functor.map_comp, ← unop_comp, ← Functor.map_comp]
      rfl
    exact e
  exact congrArg (fun s ↦ (Under.lift ((pull g d).leftOp ⋙ AsSmall.down) s).rightOp) hs

/-- The square `Δᵃ → Δᵇ → |N((i_b↓J)ᵒᵖ)|` against the face: the summand maps of a chain and of
its face agree after the weight's map along the last map. -/
theorem summandPoint_pull {a b : SimplexCategory} (g : a ⟶ b)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    summandPoint a (pull g d) ≫ (weight.{v, u} J).map (lastMap g d).op =
      SimplexCategory.toTop.map g ≫ summandPoint b d := by
  rw [summandPoint, summandPoint, Category.assoc, NatTrans.naturality_assoc]
  congr 1
  change SSet.toTop.map _ ≫ SSet.toTop.map _ = SSet.toTop.map _ ≫ SSet.toTop.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg SSet.toTop.map (SSet.yonedaEquiv.injective ?_)
  refine Eq.trans ?_ (SSet.yonedaEquiv_naturality g _)
  simp only [SSet.yonedaEquiv_comp]
  exact congrArg ULift.up (underSimplex_pull g d)

/-- The summand maps of a chain and of its face glue in the coend: moving `x ∈ D(i_b)` along the
last map to `D(i_{g a})` on the face's side is moving the point of `Δᵃ` into `Δᵇ`. -/
theorem summandMap_pull (D : J ⥤ TopCat.{max v u}) {a b : SimplexCategory} (g : a ⟶ b)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    (D.map (lastMap g d) ▷ SimplexCategory.toTop.{max v u}.obj a) ≫ summandMap D a (pull g d) =
      (summand D b d ◁ SimplexCategory.toTop.map g) ≫ summandMap D b d := by
  have hc : (D.map (lastMap g d) ▷ (weight.{v, u} J).obj
        (op (AsSmall.down.obj ((pull g d).obj (Fin.last a.len)).unop))) ≫
      coend.ι (barDiagram D) (AsSmall.down.obj ((pull g d).obj (Fin.last a.len)).unop) =
        (D.obj (AsSmall.down.obj (d.obj (Fin.last b.len)).unop) ◁
          (weight.{v, u} J).map (lastMap g d).op) ≫
        coend.ι (barDiagram D) (AsSmall.down.obj (d.obj (Fin.last b.len)).unop) :=
    (coend.condition (barDiagram D) (lastMap g d)).symm
  rw [summandMap, summandMap, ← whisker_exchange_assoc, hc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, summandPoint_pull,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The simplicial replacement over `AsSmall J` whose realization is `hocolimRealization D`. -/
noncomputable abbrev srep (D : J ⥤ TopCat.{max v u}) : SimplicialObject TopCat.{max v u} :=
  ((AsSmall.down : AsSmall.{u} J ⥤ J) ⋙ D).topSimplicialReplacement

/-- A face of the simplicial replacement on the summand of a chain `d`: `D(i_b → i_{g a})` into
the summand of the face `pull g d`. -/
theorem ι_srep_map (D : J ⥤ TopCat.{max v u}) {a b : SimplexCategory} (g : a ⟶ b)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ b.len) :
    Sigma.ι (summand D b) d ≫ (srep D).map g.op =
      D.map (lastMap g d) ≫ Sigma.ι (summand D a) (pull g d) := by
  erw [Limits.Sigma.ι_desc]
  exact congrArg (· ≫ Sigma.ι (summand D a) (pull g d)) (Category.comp_id (D.map (lastMap g d)))

end HocolimComparison

namespace TopCat

open HocolimComparison in
/-- The comparison map `|srep D| → hocolim D` from the realization form of the homotopy colimit to
its bar-formula model: the point `(x, t)` of the summand `D(iₙ) × Δⁿ` of a string
`i₀ ← ⋯ ← iₙ` goes to the class of `(x, [s, t])` at `j = iₙ`, where `s` is the `n`-simplex
`(iₙ → i₀) ← ⋯ ← (iₙ → iₙ)` of `N((iₙ↓J)ᵒᵖ)` and `[s, t]` its point of `|N((iₙ↓J)ᵒᵖ)|`. -/
noncomputable def hocolimRealizationToHocolim {J : Type v} [Category.{v} J]
    (D : J ⥤ TopCat.{max v u}) : hocolimRealization D ⟶ hocolim.{v, u} D :=
  coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (srep D))
    (fun n ↦ sigmaTensorDesc (summand.{v, u} D n) _ (coend (barDiagram.{v, u} D))
      (summandMap.{v, u} D n))
    (fun a b g ↦ sigmaTensor_hom_ext (summand.{v, u} D b) _ _ fun d ↦
      (comp_whiskerRight_assoc (Sigma.ι (summand.{v, u} D b) d) ((srep.{v, u} D).map g.op)
          (SimplexCategory.toTop.{max v u}.obj a)
          (sigmaTensorDesc (summand.{v, u} D a) _ _ (summandMap.{v, u} D a))).symm.trans
        ((congrArg (fun x ↦ (x ▷ SimplexCategory.toTop.{max v u}.obj a) ≫
            sigmaTensorDesc (summand.{v, u} D a) _ _ (summandMap.{v, u} D a))
            (ι_srep_map.{v, u} D g d)).trans
        ((comp_whiskerRight_assoc _ _ _ _).trans
        ((congrArg (fun x ↦ (D.map (lastMap g d) ▷ SimplexCategory.toTop.{max v u}.obj a) ≫ x)
            (sigmaTensorDesc_ι (summand.{v, u} D a) _ _ (summandMap.{v, u} D a) (pull g d))).trans
        ((summandMap_pull.{v, u} D g d).trans
        ((congrArg (fun x ↦ (summand.{v, u} D b d ◁ SimplexCategory.toTop.map g) ≫ x)
            (sigmaTensorDesc_ι (summand.{v, u} D b) _ _ (summandMap.{v, u} D b) d).symm).trans
        (whisker_exchange_assoc _ _ _)))))))

open HocolimComparison in
/-- The summand formula of the comparison map: on the summand `D(iₙ) × Δⁿ` of a string
`d : i₀ ← ⋯ ← iₙ` of the realization `|srep D|` it is `(x, t) ↦ (x, [s, t])` followed by the
inclusion of the summand at `j = iₙ` of the coend `hocolim D`, where `[s, t]` is the point of
`|N((iₙ↓J)ᵒᵖ)|` given by the simplex `s = (iₙ → i₀) ← ⋯ ← (iₙ → iₙ)` and `t ∈ Δⁿ`. -/
theorem hocolimRealizationToHocolim_summand {J : Type v} [Category.{v} J]
    (D : J ⥤ TopCat.{max v u}) (n : SimplexCategory)
    (d : ComposableArrows (AsSmall.{u} J)ᵒᵖ n.len) :
    (Sigma.ι (summand.{v, u} D n) d ▷ SimplexCategory.toTop.{max v u}.obj n) ≫
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (srep.{v, u} D))
        n ≫ hocolimRealizationToHocolim.{v, u} D =
      (D.obj (AsSmall.down.obj (d.obj (Fin.last n.len)).unop) ◁ summandPoint n d) ≫
        coend.ι (barDiagram.{v, u} D) (AsSmall.down.obj (d.obj (Fin.last n.len)).unop) :=
  (congrArg (fun x ↦ (Sigma.ι (summand.{v, u} D n) d ▷ SimplexCategory.toTop.{max v u}.obj n) ≫ x)
    (coend.ι_desc _ _ n)).trans (sigmaTensorDesc_ι _ _ _ _ d)

end TopCat
