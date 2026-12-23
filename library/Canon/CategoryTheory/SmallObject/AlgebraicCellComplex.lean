import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Sphere

universe u

open CategoryTheory Limits

namespace TopCat

/-- A stratum: a space `X` with sets of `n`-cells, each with an attaching map `∂𝔻 n ⟶ X`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
structure Stratum where
  /-- The boundary `X` of the stratum. -/
  boundary : TopCat.{u}
  /-- The set of `n`-cells. -/
  cells : ℕ → Type u
  /-- The attaching map `S^(n-1) ⟶ X` of an `n`-cell. -/
  attach : ∀ n, cells n → (∂𝔻 n ⟶ boundary)

namespace Stratum

variable (s : Stratum.{u})

/-- The coproduct `∐ S^(n-1) ⟶ ∐ D^n` of the boundary inclusions, over all cells of `s`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def boundaryInclusion :
    (∐ fun c : Σ n, s.cells n => ∂𝔻 c.1) ⟶ ∐ fun c : Σ n, s.cells n => 𝔻 c.1 :=
  Limits.Sigma.map fun c => diskBoundaryInclusion c.1

/-- The coproduct `∐ S^(n-1) ⟶ X` of the attaching maps of all cells of `s`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def attachingMap : (∐ fun c : Σ n, s.cells n => ∂𝔻 c.1) ⟶ s.boundary :=
  Sigma.desc fun c => s.attach c.1 c.2

/-- The body `X̄`: the pushout of `∐ S^(n-1) ⟶ ∐ D^n` along the attaching maps `∐ S^(n-1) ⟶ X`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable abbrev body : TopCat.{u} :=
  pushout s.boundaryInclusion s.attachingMap

/-- The map `X ⟶ X̄` from the boundary to the body (⸢the stratum⸣ as an object of `Top^2`).
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def toBody : s.boundary ⟶ s.body :=
  pushout.inr _ _

/-- The characteristic map `D^n ⟶ X̄` of an `n`-cell of `s`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def characteristicMap (n : ℕ) (c : s.cells n) : 𝔻 n ⟶ s.body :=
  Sigma.ι (fun c : Σ n, s.cells n => 𝔻 c.1) ⟨n, c⟩ ≫ pushout.inl _ _

/-- A morphism of strata: `f : X ⟶ X'` and `g : S ⟶ S'` with `attach (g e) = attach e ≫ f`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
@[ext]
structure Hom (s t : Stratum.{u}) where
  /-- The map of boundaries. -/
  f : s.boundary ⟶ t.boundary
  /-- The map of cells. -/
  g : ∀ n, s.cells n → t.cells n
  /-- Attaching maps are carried to attaching maps. -/
  w : ∀ n (c : s.cells n), t.attach n (g n c) = s.attach n c ≫ f

/-- The category `Strata` of strata and their morphisms.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
instance : Category Stratum.{u} where
  Hom := Hom
  id s := ⟨𝟙 _, fun _ => id, fun _ _ => (Category.comp_id _).symm⟩
  comp {_ _ _} (φ : Hom _ _) (ψ : Hom _ _) :=
    ⟨φ.f ≫ ψ.f, fun n => ψ.g n ∘ φ.g n, fun n c => by
      simp only [Function.comp_apply, ψ.w, φ.w, Category.assoc]⟩
  id_comp {_ _} (φ : Hom _ _) := Hom.ext (Category.id_comp φ.f) rfl
  comp_id {_ _} (φ : Hom _ _) := Hom.ext (Category.comp_id φ.f) rfl
  assoc {_ _ _ _} (φ : Hom _ _) (ψ : Hom _ _) (χ : Hom _ _) :=
    Hom.ext (Category.assoc φ.f ψ.f χ.f) rfl

/-- The boundary map of the identity morphism of strata.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
@[simp] lemma id_f : Hom.f (𝟙 s) = 𝟙 s.boundary := rfl

/-- The boundary map of a composite of morphisms of strata.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
@[simp] lemma comp_f {s t r : Stratum.{u}} (φ : s ⟶ t) (ψ : t ⟶ r) :
    Hom.f (φ ≫ ψ) = Hom.f φ ≫ Hom.f ψ := rfl

/-- The map of bodies `X̄ ⟶ X̄'` induced by a morphism of strata, by functoriality of pushouts.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def Hom.bodyMap {s t : Stratum.{u}} (φ : Hom s t) : s.body ⟶ t.body :=
  pushout.map _ _ _ _ (Sigma.map' (fun c => ⟨c.1, φ.g c.1 c.2⟩) fun c => 𝟙 _) φ.f
    (Sigma.map' (fun c => ⟨c.1, φ.g c.1 c.2⟩) fun c => 𝟙 _)
    (Sigma.hom_ext _ _ fun c => by
      simp only [boundaryInclusion, Sigma.ι_map_assoc, Sigma.ι_comp_map', Category.id_comp,
        Sigma.ι_comp_map'_assoc, Sigma.ι_map])
    (Sigma.hom_ext _ _ fun c => by
      simp only [attachingMap, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
        Cofan.mk_ι_app, Sigma.ι_comp_map'_assoc, colimit.ι_desc, φ.w, Category.id_comp])

/-- Agreement with Mathlib: `X ⟶ X̄` attaches the cells of `s` along `S^(n-1) ⟶ D^n`
(`HomotopicalAlgebra.AttachCells`); the pushout square is the one defining the body.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definition 3.1.
Catalogue: ht-def-stratum-its-body-and-morphisms-of-strata. -/
noncomputable def attachCells :
    HomotopicalAlgebra.AttachCells.{u} (fun n : ℕ => diskBoundaryInclusion.{u} n) s.toBody where
  ι := Σ n, s.cells n
  π := Sigma.fst
  cofan₁ := Cofan.mk (∐ fun c : Σ n, s.cells n => ∂𝔻 c.1) (Sigma.ι _)
  cofan₂ := Cofan.mk _ (Sigma.ι fun c : Σ n, s.cells n => 𝔻 c.1)
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := s.boundaryInclusion
  hm i := Sigma.ι_map (fun c : Σ n, s.cells n => diskBoundaryInclusion.{u} c.1) i
  g₁ := s.attachingMap
  g₂ := pushout.inl _ _
  isPushout := (IsPushout.of_hasPushout s.boundaryInclusion s.attachingMap).flip

end Stratum

/-- A connected sequence of strata `(X_k, S_k)`: the body of each is the boundary of the next.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
structure StratumSequence where
  /-- The `k`-th stratum `(X_k, S_k)`. -/
  stratum : ℕ → Stratum.{u}
  /-- The identification `X̄_k ≅ X_(k+1)`. -/
  connect : ∀ k, (stratum k).body ≅ (stratum (k + 1)).boundary

namespace StratumSequence

variable (K : StratumSequence.{u})

/-- The sequence `X_0 ⟶ X_1 ⟶ X_2 ⟶ ⋯` of boundaries.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def diagram : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence fun k => (K.stratum k).toBody ≫ (K.connect k).hom

/-- The body `colim_k X_k` of a sequence of strata.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable abbrev body : TopCat.{u} :=
  colimit K.diagram

/-- The inclusion `X_k ⟶ colim_k X_k`; for `k = 0` it is the underlying map in `Top^2`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def ι (k : ℕ) : (K.stratum k).boundary ⟶ K.body :=
  colimit.ι K.diagram k

/-- Agreement with Mathlib: `X_0 ⟶ colim_k X_k` is a relative cell complex
(`HomotopicalAlgebra.RelativeCellComplex`) attaching at step `k` the cells of `S_k` along
`S^(n-1) ⟶ D^n`, transported along `connect k`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8; Riehl and Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-algebraic-cell-complex. -/
noncomputable def relativeCellComplex :
    HomotopicalAlgebra.RelativeCellComplex.{u}
      (fun (_ : ℕ) (n : ℕ) => diskBoundaryInclusion.{u} n) (K.ι 0) where
  F := K.diagram
  isoBot := Iso.refl _
  incl := (colimit.cocone K.diagram).ι
  isColimit := colimit.isColimit K.diagram
  fac := Category.id_comp _
  attachCells j _ := (K.stratum j).attachCells.ofArrowIso
    (Arrow.isoMk (Iso.refl _) (K.connect j) (by
      erw [Functor.ofSequence_map_homOfLE_succ]
      exact Category.id_comp _))

/-- Properness: no attaching map of a cell of `S_k` factors through an earlier boundary `X_j`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
def IsProper : Prop :=
  ∀ (k n : ℕ) (c : (K.stratum k).cells n) (j : ℕ) (hj : j < k)
    (b : ∂𝔻 n ⟶ (K.stratum j).boundary),
    b ≫ K.diagram.map (homOfLE hj.le) ≠ (K.stratum k).attach n c

end StratumSequence

/-- An algebraic cell complex: a connected, proper sequence of strata.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8.
Catalogue: ht-def-algebraic-cell-complex. -/
structure AlgebraicCellComplex extends StratumSequence.{u} where
  /-- No attaching map factors through an earlier boundary. -/
  proper : toStratumSequence.IsProper

namespace AlgebraicCellComplex

/-- A morphism of algebraic cell complexes: morphisms of strata `(f_k, g_k)`, `f_(k+1)` induced.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8; Riehl and Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-algebraic-cell-complex. -/
@[ext]
structure Hom (K L : AlgebraicCellComplex.{u}) where
  /-- The morphism of `k`-th strata. -/
  stratum : ∀ k, K.stratum k ⟶ L.stratum k
  /-- `f_(k+1)` is the map of bodies induced by `(f_k, g_k)`. -/
  comm : ∀ k, (K.connect k).inv ≫ Stratum.Hom.bodyMap (stratum k) ≫ (L.connect k).hom =
    Stratum.Hom.f (stratum (k + 1))

/-- The category `AlgCellCx` of algebraic cell complexes.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.8.2.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, Definitions 3.6 and
3.8; Riehl and Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4.
Catalogue: ht-def-algebraic-cell-complex. -/
instance : Category AlgebraicCellComplex.{u} where
  Hom := Hom
  id K := ⟨fun k => 𝟙 _, fun k => by
    have : Stratum.Hom.bodyMap (𝟙 (K.stratum k)) = 𝟙 _ := by
      refine pushout.hom_ext (Sigma.hom_ext _ _ fun c => ?_) ?_
      · erw [pushout.inl_desc]
        simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id]
        rfl
      · erw [pushout.inr_desc]
        simp only [Stratum.id_f, Category.id_comp, Category.comp_id]
    simp only [this, Category.id_comp, Iso.inv_hom_id, Stratum.id_f]⟩
  comp {K L M} (φ : Hom _ _) (ψ : Hom _ _) := ⟨fun k => φ.stratum k ≫ ψ.stratum k, fun k => by
    have : Stratum.Hom.bodyMap (φ.stratum k ≫ ψ.stratum k) =
        Stratum.Hom.bodyMap (φ.stratum k) ≫ Stratum.Hom.bodyMap (ψ.stratum k) := by
      unfold Stratum.Hom.bodyMap
      rw [pushout.map_comp]
      congr 1 <;> exact Sigma.hom_ext _ _ fun c => by
        simp only [Sigma.ι_comp_map', Category.id_comp, Sigma.ι_comp_map'_assoc]; rfl
    simp only [this, Category.assoc, Stratum.comp_f, ← φ.comm, ← ψ.comm, Iso.hom_inv_id_assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

variable (K : AlgebraicCellComplex.{u}) {T : Stratum.{u}} (e : T.boundary ≅ K.body)

/-- The cells `T_k` of `(Y, T)`, `Y ≅ colim X_k`, whose attaching maps factor through `X_k` and
through no earlier `X_j` (cells factoring through no `X_k`, which do not exist, are dropped).
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, §3, construction
before Definition 3.12.
Catalogue: ht-con-vertical-composite-of-a-stratum-onto-an-algebraic-cell-compl. -/
def stageCells (k n : ℕ) : Type u :=
  {t : T.cells n // (∃ b, b ≫ K.ι k = T.attach n t ≫ e.hom) ∧
    ∀ j < k, ¬∃ b, b ≫ K.ι j = T.attach n t ≫ e.hom}

/-- Given `X_k ⟶ Z_k`, the stratum on `Z_k` with cells `S_k ⊔ T_k` attached through `X_k`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, §3, construction
before Definition 3.12.
Catalogue: ht-con-vertical-composite-of-a-stratum-onto-an-algebraic-cell-compl. -/
noncomputable def compositeStratum (k : ℕ) (Z : Σ Z : TopCat.{u}, (K.stratum k).boundary ⟶ Z) :
    Stratum.{u} where
  boundary := Z.1
  cells n := (K.stratum k).cells n ⊕ K.stageCells e k n
  attach n := Sum.elim (fun a => (K.stratum k).attach n a ≫ Z.2) fun t => t.2.1.choose ≫ Z.2

/-- The morphism of strata `(X_k, S_k) ⟶ (Z_k, S_k ⊔ T_k)`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, §3, construction
before Definition 3.12.
Catalogue: ht-con-vertical-composite-of-a-stratum-onto-an-algebraic-cell-compl. -/
def compositeStratumIncl (k : ℕ) (Z : Σ Z : TopCat.{u}, (K.stratum k).boundary ⟶ Z) :
    K.stratum k ⟶ K.compositeStratum e k Z :=
  ⟨Z.2, fun _ => Sum.inl, fun _ _ => rfl⟩

/-- The boundaries `Z_k` with `X_k ⟶ Z_k`: `Z_0 = X_0`, `Z_(k+1)` is `Z_k` with `S_k ⊔ T_k`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, §3, construction
before Definition 3.12.
Catalogue: ht-con-vertical-composite-of-a-stratum-onto-an-algebraic-cell-compl. -/
noncomputable def compositeBoundary : (k : ℕ) → Σ Z : TopCat.{u}, (K.stratum k).boundary ⟶ Z
  | 0 => ⟨(K.stratum 0).boundary, 𝟙 _⟩
  | k + 1 => ⟨(K.compositeStratum e k (compositeBoundary k)).body,
      (K.connect k).inv ≫ Stratum.Hom.bodyMap (K.compositeStratumIncl e k (compositeBoundary k))⟩

/-- The vertical composite of `(X_k, S_k)` with a stratum `(Y, T)` on its body: `(Z_k, S_k ⊔ T_k)`.
Original citation: Riehl, Categorical Homotopy Theory, §12.8.
See more: Athorne, The coalgebraic structure of cell complexes, arXiv:1202.6034, §3, construction
before Definition 3.12.
Catalogue: ht-con-vertical-composite-of-a-stratum-onto-an-algebraic-cell-compl. -/
noncomputable def verticalComposite : StratumSequence.{u} where
  stratum k := K.compositeStratum e k (K.compositeBoundary e k)
  connect _ := Iso.refl _

end AlgebraicCellComplex

end TopCat
