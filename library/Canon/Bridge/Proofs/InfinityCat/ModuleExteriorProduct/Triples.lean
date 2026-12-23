import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Colours
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Families
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.SelfAction
import Canon.Lemmas.InfinityCat.Operators.TripleCounit

/-!
# Tensor triples of exterior products

Let `P` be an exterior product of `hA : A ⟶ T` and `hB : B ⟶ T` and let an edge of pairs go from
`(fA v, b)` to `(a, b)`, constant in `b`.  The images of the merge that lets `v` act on `b` and of
the edges that define `P (a, b)` are tensor triples, compared by the image of the first component.
So if that is a universal counit for `hB` and the projection formula holds, the map from the image
of the action to `P (a, b)` is one.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.6 (proof).

## Main results

* `InfinityCat.selfModule.isTensorTriple_of_edges`
* `InfinityCat.functorModule.isTensorTriple_action`,
  `InfinityCat.exteriorFamilies.isTensorTriple_ends`
* `InfinityCat.IsExternalTensorProduct.isIso_homEquiv_of_pairEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open Operators

/-- Two composable relations of classes of edges transfer to edges with the same simplices. -/
theorem homMk_comp_comp_of_edge_eq {X : SSet.{u}}
    {p q r p₂ r₂ s t p' q' r' s' t' : X _⦋0⦌} {a : Edge p q} {b : Edge q r} {c : Edge p r}
    {c₂ : Edge p₂ r₂} {d : Edge r₂ s} {e : Edge p₂ t} {f : Edge t s} {a' : Edge p' q'}
    {b' : Edge q' r'} {d' : Edge r' s'} {e' : Edge p' t'} {f' : Edge t' s'}
    (h₁ : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated)
    (h₂ : HomotopyCategory.homMk c₂.toTruncated ≫ HomotopyCategory.homMk d.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk f.toTruncated)
    (hc : c₂.edge = c.edge) (ha : a'.edge = a.edge) (hb : b'.edge = b.edge)
    (hd : d'.edge = d.edge) (he : e'.edge = e.edge) (hf : f'.edge = f.edge) :
    HomotopyCategory.homMk e'.toTruncated ≫ HomotopyCategory.homMk f'.toTruncated =
      HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated ≫
        HomotopyCategory.homMk d'.toTruncated := by
  obtain rfl : p' = p := a'.src_eq.symm.trans ((congrArg _ ha).trans a.src_eq)
  obtain rfl : q' = q := a'.tgt_eq.symm.trans ((congrArg _ ha).trans a.tgt_eq)
  obtain rfl : r' = r := b'.tgt_eq.symm.trans ((congrArg _ hb).trans b.tgt_eq)
  obtain rfl : p₂ = p' := c₂.src_eq.symm.trans ((congrArg _ hc).trans c.src_eq)
  obtain rfl : r₂ = r' := c₂.tgt_eq.symm.trans ((congrArg _ hc).trans c.tgt_eq)
  obtain rfl : s' = s := d'.tgt_eq.symm.trans ((congrArg _ hd).trans d.tgt_eq)
  obtain rfl : t' = t := e'.tgt_eq.symm.trans ((congrArg _ he).trans e.tgt_eq)
  obtain rfl := Edge.ext hc
  rw [Edge.ext ha, Edge.ext hb, Edge.ext hd, Edge.ext he, Edge.ext hf, ← Category.assoc, h₁, h₂]

/-- Merging is the tensor product, for any edges with the simplices of the merge. -/
theorem selfModule.isTensorTriple_of_edges {C : SymmetricMonoidalInfinityCategory.{u}}
    {w b c : (selfModule C.proj) _⦋0⦌} {g : Edge w b} {m : Edge w c}
    (hg : (toBase C.proj).app _ g.edge =
      ihomEdge (NMarked.forgetPromotedArrow.app _ (NMarked.pt.{u} (ι := Fin 2) 0)))
    (hm : (toBase C.proj).app _ m.edge =
      ihomEdge (NMarked.mergePromotedArrow.app _ (NMarked.pt.{u} (ι := Fin 2) 0)))
    (hgc : IsCoCartesianEdge (toBase C.proj) g.edge)
    (hmc : IsCoCartesianEdge (toBase C.proj) m.edge) {x a b' c' : C.total _⦋0⦌}
    {r₀ : Edge x a} {r₁ : Edge x b'} {t : Edge x c'}
    (h₀ : r₀.edge = ihomEdge ((arrow C.proj).app _ w))
    (h₁ : r₁.edge = (source C.proj).app _ g.edge) (ht : t.edge = (source C.proj).app _ m.edge) :
    C.IsTensorTriple r₀ r₁ t :=
  let ⟨_, hf, hfc⟩ := exists_arrowEdge w
  (isTensorTriple_of_merge hg hm hgc hmc hf hfc).of_edge_eq (h₀.trans hf.symm) h₁ ht

variable {C A B T : SymmetricMonoidalInfinityCategory.{u}} {fA : C.total ⟶ A.total}
  {fB : C.total ⟶ B.total} {fT : C.total ⟶ T.total} {hA : A.total ⟶ T.total}
  {hB : B.total ⟶ T.total}

namespace functorModule

/-- **The action is the tensor product**: over the empty set, the source edges of the edge that
forgets the promoted point and of the merge form a tensor triple with the edge of their start. -/
theorem isTensorTriple_action (hfB : IsSymMonFunctor C.proj B.proj fB)
    {σ : selfDomain C.proj (toBase B.proj fB) (toAlgebra B.proj fB) ⟶
      promotedLifts (toBase B.proj fB)}
    (hm : IsCommutativeModule C.proj (toBase B.proj fB) (toAlgebra B.proj fB))
    (hσ : σ ≫ promotedLifts.toDomain hm = 𝟙 _)
    {ζ : selfDomain C.proj (toBase B.proj fB) (toAlgebra B.proj fB) ⊗ Δ[1] ⟶
      functorModule B.proj fB}
    (hζs : ζ ≫ toBase B.proj fB =
      selfDomain.toBase C.proj (toBase B.proj fB) (toAlgebra B.proj fB) ▷ Δ[1] ≫
        nerveHomotopy MarkedFin.mergePromoted)
    (hζ₀ : ι₀ ≫ ζ = σ ≫ ι₀ ≫ promotedLifts.homotopy (toBase B.proj fB))
    (hζc : ∀ k, IsCoCartesianEdge (toBase B.proj fB)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ)))
    {x : (selfDomain C.proj (toBase B.proj fB) (toAlgebra B.proj fB)) _⦋0⦌}
    (hx : (selfDomain.toBase C.proj (toBase B.proj fB) (toAlgebra B.proj fB)).app _ x =
      NMarked.pt 0)
    {w a b c : B.total _⦋0⦌} {r₀ : Edge w a} {r₁ : Edge w b} {t : Edge w c}
    (h₀ : r₀.edge = ihomEdge ((((σ ≫ TransformationArrows.arrow (toBase B.proj fB)
      MarkedFin.forgetPromoted) ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)) ≫
        arrowEnd _ 0 ≫ selfModule.arrow B.proj).app _ x))
    (h₁ : r₁.edge = ihomEdge (((σ ≫ TransformationArrows.arrow (toBase B.proj fB)
      MarkedFin.forgetPromoted) ≫ (ihom (Δ[1] : SSet.{u})).map
        (pullback.fst _ _ ≫ selfModule.source B.proj)).app _ x))
    (ht : t.edge = (pullback.fst _ _ ≫ selfModule.source B.proj).app _
      (MapEdge.component ζ rfl rfl x).edge) :
    B.IsTensorTriple r₀ r₁ t := by
  have hBm := selfModule.isCommutativeModule B.isSymmetricMonoidal
  let sB := toBase B.proj fB
  let D := selfDomain C.proj sB (toAlgebra B.proj fB)
  let e₀ : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (functorModule B.proj fB) :=
    σ ≫ TransformationArrows.arrow sB MarkedFin.forgetPromoted
  let Y : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule B.proj) :=
    e₀ ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)
  have he₀s : e₀ ≫ (ihom (Δ[1] : SSet.{u})).map sB =
      selfDomain.toBase C.proj sB (toAlgebra B.proj fB) ≫ NMarked.forgetPromotedArrow := by
    refine ((Category.assoc _ _ _).trans
      (congrArg (σ ≫ ·) (TransformationArrows.arrow_comp sB MarkedFin.forgetPromoted))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (IsSelfAction.section_toBase hσ))
  have hζ₀' : ι₀ ≫ ζ ≫ pullback.fst _ _ = Y ≫ arrowEnd _ 0 := by
    rw [reassoc_of% hζ₀]
    simp only [Y, e₀, Category.assoc, map_arrowEnd]
    exact congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
      (TransformationArrows.ι₀_homotopy sB MarkedFin.forgetPromoted)).trans
        (Category.assoc _ _ _)))
  let g : Edge ((Y ≫ arrowEnd _ 0).app _ x) ((Y ≫ arrowEnd _ 1).app _ x) :=
    Edge.mk (ihomEdge (Y.app _ x)) (ihomEdge_δ Y x).1 (ihomEdge_δ Y x).2
  let m : Edge ((Y ≫ arrowEnd _ 0).app _ x) ((ι₁ ≫ ζ ≫ pullback.fst _ _).app _ x) :=
    MapEdge.component (ζ ≫ pullback.fst _ _) hζ₀' rfl x
  have hm' : m.edge = (pullback.fst (selfModule.toAlgebra B.proj) fB).app _
      (MapEdge.component ζ rfl rfl x).edge :=
    (congrArg SSet.yonedaEquiv (Category.assoc _ ζ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  refine selfModule.isTensorTriple_of_edges (g := g) (m := m) ?_ ?_ ?_ ?_ h₀ ?_ ?_
  · refine (ihomEdge_ihomMap _ _).symm.trans (congrArg ihomEdge ?_)
    rw [← NatTrans.comp_app_apply, Category.assoc, ← Functor.map_comp]
    exact (congrArg (fun φ : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) => φ.app _ x)
      he₀s).trans (congrArg (NMarked.forgetPromotedArrow.app _) hx)
  · rw [hm']
    refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ ζ) sB).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·)
        (hζs.trans (by rw [← arrowHomotopy_transformationArrow]; exact
          whiskerRight_arrowHomotopy _ _))))).trans ?_
    refine (yonedaEquiv_arrowHomotopy _ x).trans ?_
    exact congrArg (fun z => ihomEdge ((transformationArrow MarkedFin.mergePromoted).app _ z)) hx
  · refine (congrArg (IsCoCartesianEdge _) (ihomEdge_ihomMap _ _)).mpr ?_
    exact (hBm.isCoCartesianEdge_components C.isSymmetricMonoidal hfB
      ((vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst ((coCartesianArrows sB).ι ≫
        (ihom (Δ[1] : SSet.{u})).map sB) (transformationArrow MarkedFin.forgetPromoted)).app _
          (σ.app _ x)).2)).1
  · rw [hm']
    exact (hBm.isCoCartesianEdge_components C.isSymmetricMonoidal hfB (hζc x)).1
  · refine h₁.trans ?_
    rw [Functor.map_comp, ← Category.assoc, NatTrans.comp_app_apply, ihomEdge_ihomMap]
    rfl
  · rw [hm', ht]
    rfl

end functorModule

namespace exteriorFamilies

/-- **The values of an exterior product are tensor products**: at a family over the empty set, the
source edges of its edge and of the edge of the exterior product form a tensor triple with the
edge of their start. -/
theorem isTensorTriple_ends {ε : exteriorFamilies A.proj B.proj T.proj fA fB hA hB ⟶
      (coCartesianArrows (selfModule.toBase T.proj) : SSet.{u})}
    (hε₀ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0 =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0)
    (hεs : ε ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase T.proj) =
      pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
    {k : (exteriorFamilies A.proj B.proj T.proj fA fB hA hB) _⦋0⦌}
    (hk : (pullback.snd (selfModule.edgeData T.proj)
      (functorPairs.sides A.proj B.proj fA fB hA hB) ≫
        functorPairs.set A.proj B.proj fA fB).app _ k = NMarked.pt 0)
    {w a b c : T.total _⦋0⦌} {r₀ : Edge w a} {r₁ : Edge w b} {t : Edge w c}
    (h₀ : r₀.edge = ihomEdge ((((pullback.fst _ _ ≫ (coCartesianArrows _).ι) ≫
      arrowEnd (selfModule T.proj) 0) ≫ selfModule.arrow T.proj :
        exteriorFamilies A.proj B.proj T.proj fA fB hA hB ⟶ _).app _ k))
    (h₁ : r₁.edge = ihomEdge (((pullback.fst _ _ ≫ (coCartesianArrows _).ι) ≫
      (ihom (Δ[1] : SSet.{u})).map (selfModule.source T.proj) :
        exteriorFamilies A.proj B.proj T.proj fA fB hA hB ⟶ _).app _ k))
    (ht : t.edge = ihomEdge (((ε ≫ (coCartesianArrows _).ι) ≫
      (ihom (Δ[1] : SSet.{u})).map (selfModule.source T.proj)).app _ k)) :
    T.IsTensorTriple r₀ r₁ t := by
  let K := exteriorFamilies A.proj B.proj T.proj fA fB hA hB
  let E : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule T.proj) :=
    pullback.fst _ _ ≫ (coCartesianArrows _).ι
  let g : Edge ((E ≫ arrowEnd _ 0).app _ k) ((E ≫ arrowEnd _ 1).app _ k) :=
    Edge.mk (ihomEdge (E.app _ k)) (ihomEdge_δ E k).1 (ihomEdge_δ E k).2
  let m : Edge ((E ≫ arrowEnd _ 0).app _ k)
      ((ε ≫ (coCartesianArrows _).ι ≫ arrowEnd _ 1).app _ k) :=
    Edge.mk (ihomEdge ((ε ≫ (coCartesianArrows _).ι).app _ k))
      ((ihomEdge_δ (ε ≫ (coCartesianArrows _).ι) k).1.trans
        (congrArg (fun φ : K ⟶ selfModule T.proj => φ.app _ k)
          (hε₀.trans (Category.assoc _ _ _).symm)))
      (ihomEdge_δ (ε ≫ (coCartesianArrows _).ι) k).2
  have hc₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) (pullback.condition (f := selfModule.edgeData T.proj)
    (g := functorPairs.sides A.proj B.proj fA fB hA hB))
  simp only [selfModule.edgeData, functorPairs.sides, Category.assoc, lift_fst,
    lift_snd_assoc] at hc₂
  refine selfModule.isTensorTriple_of_edges (g := g) (m := m) ?_ ?_ ?_ ?_ h₀
    (h₁.trans (ihomEdge_ihomMap _ _)) (ht.trans (ihomEdge_ihomMap _ _))
  · refine (ihomEdge_ihomMap _ _).symm.trans (congrArg ihomEdge ?_)
    rw [← NatTrans.comp_app_apply]
    exact (congrArg (fun φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) => φ.app _ k)
      ((Category.assoc _ _ _).trans hc₂)).trans (congrArg (NMarked.forgetPromotedArrow.app _) hk)
  · refine (ihomEdge_ihomMap _ _).symm.trans (congrArg ihomEdge ?_)
    rw [← NatTrans.comp_app_apply]
    exact (congrArg (fun φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) => φ.app _ k)
      ((Category.assoc _ _ _).trans hεs)).trans (congrArg (NMarked.mergePromotedArrow.app _) hk)
  · exact (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst (selfModule.edgeData T.proj)
      (functorPairs.sides A.proj B.proj fA fB hA hB)).app _ k).2
  · exact (vertex_mem_fullSubcomplex_iff _).1 (ε.app _ k).2

end exteriorFamilies

namespace IsExternalTensorProduct

/-- **The exterior product of a universal counit.**  If the first component of an edge of pairs
from `(fA v, b)` to `(a, b)` gives a universal counit for `hB`, then by the projection formula so
does the composite of the image of the action with the image of the edge under the exterior
product. -/
theorem isIso_homEquiv_of_pairEdge [Quasicategory (T.total : SSet.{u})]
    (hfB : IsSymMonFunctor C.proj B.proj fB) (hhA : IsSymMonFunctor A.proj T.proj hA)
    (hhB : IsSymMonFunctor B.proj T.proj hB) (eA : fA ≫ hA = fT) (eB : fB ≫ hB = fT)
    {P : functorPairs A.proj B.proj fA fB ⟶ functorModule T.proj fT}
    {ε : exteriorFamilies A.proj B.proj T.proj fA fB hA hB ⟶
      (coCartesianArrows (selfModule.toBase T.proj) : SSet.{u})}
    (hε₀ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0 =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0)
    (hε₁ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 1 =
      pullback.snd _ _ ≫ P ≫ pullback.fst _ _)
    (hεs : ε ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase T.proj) =
      pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
    (hfA : IsSymMonFunctor C.proj A.proj fA)
    {σ : selfDomain C.proj (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB) ⟶
      promotedLifts (functorModule.toBase B.proj fB)}
    (hm : IsCommutativeModule C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB))
    (hσ : σ ≫ promotedLifts.toDomain hm = 𝟙 _)
    {ζ : selfDomain C.proj (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB) ⊗
      Δ[1] ⟶ functorModule B.proj fB}
    (hζs : ζ ≫ functorModule.toBase B.proj fB =
      selfDomain.toBase C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted)
    (hζ₀ : ι₀ ≫ ζ = σ ≫ ι₀ ≫ promotedLifts.homotopy (functorModule.toBase B.proj fB))
    (hζc : ∀ k, IsCoCartesianEdge (functorModule.toBase B.proj fB)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ)))
    {fam : selfDomain C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ⟶
      exteriorFamilies A.proj B.proj T.proj fA fB hA hB}
    {ψ : selfDomain C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ⊗ Δ[1] ⟶ functorModule T.proj fT}
    (hψ₀ : ι₀ ≫ ψ = (ι₁ ≫ ζ) ≫ functorModule.map hhB eB)
    (hψ₁ : ι₁ ≫ ψ = bilinearDomain.mapFst (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) (functorModule.ofSelf hfA)
      (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA) ≫ P)
    (hz₀ : ι₀ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
      (ι₀ ≫ ζ) ≫ functorModule.map hhB eB ≫ pullback.fst _ _)
    (hz₁ : ι₁ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
      (bilinearDomain.mapFst (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB)
        (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
        (functorModule.ofSelf_toAlgebra hfA) ≫ P) ≫ pullback.fst _ _)
    (hfm : fam ≫ pullback.snd _ _ = bilinearDomain.mapFst (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) (functorModule.ofSelf hfA)
      (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA))
    (hfy : fam ≫ pullback.fst _ _ ≫ (coCartesianArrows _).ι =
      (σ ≫ TransformationArrows.arrow (functorModule.toBase B.proj fB) MarkedFin.forgetPromoted) ≫
        (ihom (Δ[1] : SSet.{u})).map (functorModule.map hhB eB ≫ pullback.fst _ _))
    (hcomp : ∀ k, HomotopyCategory.homMk ((MapEdge.component ζ rfl rfl k).map
          (functorModule.map hhB eB ≫ pullback.fst _ _)).toTruncated ≫
        HomotopyCategory.homMk
            ((MapEdge.component ψ hψ₀ hψ₁ k).map (pullback.fst _ _)).toTruncated =
      HomotopyCategory.homMk (MapEdge.component _ hz₀ hz₁ k).toTruncated)
    {x : (selfDomain C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB)) _⦋0⦌}
    (hx : (selfDomain.toBase C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB)).app _ x = NMarked.pt 0)
    {l : (functorPairs A.proj B.proj fA fB) _⦋0⦌}
    (hl : (functorPairs.set A.proj B.proj fA fB).app _ l = NMarked.pt 0)
    (d : Edge ((bilinearDomain.mapFst (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) (functorModule.ofSelf hfA)
      (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA)).app _ x) l)
    (hd : (bilinearDomain.sndVar _ _ _ _).app _ d.edge =
      (functorModule B.proj fB).σ 0 ((selfDomain.sndVar C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB)).app _ x))
    {aB bB wB : (underlying B.proj : SSet.{u}) _⦋0⦌}
    (haB : aB.1 = (selfDomain.fstVar C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) ≫ selfModule.source C.proj ≫ fB).app _ x)
    (hbB : bB.1 = (selfDomain.sndVar C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) ≫ pullback.fst _ _ ≫
        selfModule.source B.proj).app _ x)
    (hwB : wB.1 = ((ι₁ ≫ ζ) ≫ pullback.fst _ _ ≫ selfModule.source B.proj).app _ x)
    {aT wT : (underlying T.proj : SSet.{u}) _⦋0⦌}
    (haT : aT.1 = (bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ ≫
      selfModule.source A.proj ≫ hA).app _ l)
    (hwT : wT.1 = (P ≫ pullback.fst _ _ ≫ selfModule.source T.proj).app _ l)
    {Γ : Colours (isOperatorCategory_homotopyIndex T) ⥤
      Colours (isOperatorCategory_homotopyIndex B)}
    (adj : colourMap hhB ⊣ Γ)
    {α : (colourMap hhB).obj (colourAt B aB) ⟶ colourAt T aT}
    (N₀ : Edge (hB.app _ aB.1) aT.1) (hα : α.1 = HomotopyCategory.homMk N₀.toTruncated)
    (hN₀ : N₀.edge = (bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ ≫
      selfModule.source A.proj ≫ hA).app _ d.edge)
    {γ : (colourMap hhB).obj (colourAt B wB) ⟶ colourAt T wT} {mid : T.total _⦋0⦌}
    (N₁ : Edge (hB.app _ wB.1) mid) (N₂ : Edge mid wT.1)
    (hγ : γ.1 = HomotopyCategory.homMk N₁.toTruncated ≫ HomotopyCategory.homMk N₂.toTruncated)
    (hN₁ : N₁.edge = (pullback.fst _ _ ≫ selfModule.source T.proj).app _
      (MapEdge.component ψ hψ₀ hψ₁ x).edge)
    (hN₂ : N₂.edge = (P ≫ pullback.fst _ _ ≫ selfModule.source T.proj).app _ d.edge)
    (hiso : IsIso (adj.homEquiv _ _ α))
    (hpf : IsIso (adj.projectionMapRight (colourAt T aT) (colourAt B bB))) :
    IsIso (adj.homEquiv _ _ γ) := by
  let sB := functorModule.toBase B.proj fB
  let rB := functorModule.toAlgebra B.proj fB
  let D := selfDomain C.proj sB rB
  let K := exteriorFamilies A.proj B.proj T.proj fA fB hA hB
  have hma : ∀ {X X' Z : SSet.{u}} (G : X ⟶ X') (j : Fin 2) (φ : X' ⟶ Z),
      (ihom (Δ[1] : SSet.{u})).map G ≫ arrowEnd X' j ≫ φ = arrowEnd X j ≫ G ≫ φ := fun G j φ => by
    rw [← Category.assoc, map_arrowEnd, Category.assoc]
  -- the merge of the action
  let e₀ : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (functorModule B.proj fB) :=
    σ ≫ TransformationArrows.arrow sB MarkedFin.forgetPromoted
  let Y : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule B.proj) :=
    e₀ ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)
  have he₀r : e₀ ≫ (ihom (Δ[1] : SSet.{u})).map rB =
      selfDomain.fstVar C.proj sB rB ≫ selfModule.arrow C.proj :=
    IsSelfAction.section_arrow hm hσ
  have he₀₁ : e₀ ≫ arrowEnd _ 1 = selfDomain.sndVar C.proj sB rB :=
    ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·)
      (TransformationArrows.ι₁_homotopy sB MarkedFin.forgetPromoted).symm)).trans
      (IsSelfAction.section_sndVar hσ)
  have hYr : (Y ≫ arrowEnd _ 0) ≫ selfModule.toAlgebra B.proj =
      selfDomain.fstVar C.proj sB rB ≫ selfModule.source C.proj ≫ fB := by
    have e := congrArg (fun φ => φ ≫ arrowEnd C.total 0 ≫ fB) he₀r
    simp only [Category.assoc, hma] at e
    simp only [Y, Category.assoc, hma, selfModule.source]
    rw [pullback.condition]
    exact e
  have hζ₀' : ι₀ ≫ ζ ≫ pullback.fst _ _ = Y ≫ arrowEnd _ 0 := by
    rw [reassoc_of% hζ₀]
    simp only [Y, e₀, Category.assoc, map_arrowEnd]
    exact congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
      (TransformationArrows.ι₀_homotopy sB MarkedFin.forgetPromoted)).trans
        (Category.assoc _ _ _)))
  let r₀ : Edge ((Y ≫ arrowEnd _ 0 ≫ selfModule.source B.proj).app _ x) aB.1 :=
    Edge.mk (ihomEdge ((Y ≫ arrowEnd _ 0 ≫ selfModule.arrow B.proj).app _ x))
      (ihomEdge_δ (Y ≫ arrowEnd _ 0 ≫ selfModule.arrow B.proj) x).1
      ((ihomEdge_δ (Y ≫ arrowEnd _ 0 ≫ selfModule.arrow B.proj) x).2.trans
        ((congrArg (fun φ : D ⟶ B.total => φ.app _ x) hYr).trans haB.symm))
  let r₁ : Edge ((Y ≫ arrowEnd _ 0 ≫ selfModule.source B.proj).app _ x) bB.1 :=
    Edge.mk (ihomEdge ((e₀ ≫ (ihom (Δ[1] : SSet.{u})).map
        (pullback.fst _ _ ≫ selfModule.source B.proj)).app _ x))
      ((ihomEdge_δ _ x).1.trans (congrArg (fun φ : D ⟶ B.total => φ.app _ x)
        (by simp only [Y, Category.assoc, map_arrowEnd, hma])))
      ((ihomEdge_δ _ x).2.trans ((congrArg (fun φ : D ⟶ B.total => φ.app _ x)
        (by
          simp only [Category.assoc, map_arrowEnd, reassoc_of% he₀₁]
          rfl)).trans hbB.symm))
  let t : Edge ((Y ≫ arrowEnd _ 0 ≫ selfModule.source B.proj).app _ x) wB.1 :=
    Edge.mk ((MapEdge.component ζ rfl rfl x).map (pullback.fst _ _ ≫ selfModule.source B.proj)).edge
      (((MapEdge.component ζ rfl rfl x).map
        (pullback.fst _ _ ≫ selfModule.source B.proj)).src_eq.trans
        (congrArg (fun φ : D ⟶ selfModule B.proj => (selfModule.source B.proj).app _ (φ.app _ x))
          ((Category.assoc _ _ _).trans hζ₀')))
      (((MapEdge.component ζ rfl rfl x).map
        (pullback.fst _ _ ≫ selfModule.source B.proj)).tgt_eq.trans
        hwB.symm)
  have hτ : B.IsTensorTriple r₀ r₁ t :=
    functorModule.isTensorTriple_action hfB hm hσ hζs hζ₀ hζc hx rfl rfl rfl
  -- the edge of families over the edge of pairs
  have hrlp := exteriorFamilies.rlp_snd T.isSymmetricMonoidal hhA hhB eA eB
  have hleft : SSet.leftFibrations (pullback.snd (selfModule.edgeData T.proj)
      (functorPairs.sides A.proj B.proj fA fB hA hB)) := fun _ _ i hi => hrlp i (by
    cases hi
    exact MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨e, he, hed⟩ := hleft.exists_lift_edge (fam.app _ x) d.edge (d.src_eq.trans
    (congrArg (fun φ : D ⟶ functorPairs A.proj B.proj fA fB => φ.app _ x) hfm).symm)
  let k : K _⦋0⦌ := K.δ 0 e
  let ê : Edge (fam.app _ x) k := Edge.mk e he rfl
  have hk : (pullback.snd (selfModule.edgeData T.proj)
      (functorPairs.sides A.proj B.proj fA fB hA hB)).app _ k = l :=
    (δ_naturality_apply _ 0 e).trans ((congrArg _ hed).trans d.tgt_eq)
  let E : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule T.proj) :=
    pullback.fst _ _ ≫ (coCartesianArrows _).ι
  let S : K ⟶ selfModule T.proj := E ≫ arrowEnd _ 0
  have hc := pullback.condition (f := selfModule.edgeData T.proj)
    (g := functorPairs.sides A.proj B.proj fA fB hA hB)
  have hc₁ := congrArg (· ≫ fst _ _) hc
  have hc₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) hc
  have hc₃ := congrArg (· ≫ snd _ _ ≫ snd _ _) hc
  simp only [selfModule.edgeData, functorPairs.sides, functorModule.arrow, Category.assoc,
    lift_fst, lift_snd, lift_snd_assoc] at hc₁ hc₂ hc₃
  -- the three families of edges out of the starts
  let Y₀ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T.total := S ≫ selfModule.arrow T.proj
  let Y₁ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T.total :=
    E ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.source T.proj)
  let Y₂ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T.total :=
    (ε ≫ (coCartesianArrows _).ι) ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.source T.proj)
  have hY₀₁ : Y₀ ≫ arrowEnd _ 1 = pullback.snd _ _ ≫ bilinearDomain.fstVar _ _ _ _ ≫
      pullback.fst _ _ ≫ selfModule.source A.proj ≫ hA := by
    have h := congrArg (· ≫ arrowEnd T.total 0) hc₁
    simp only [Category.assoc, map_arrowEnd] at h
    simp only [Y₀, S, E, Category.assoc, selfModule.source]
    exact h
  have hY₁₁ : Y₁ ≫ arrowEnd _ 1 = pullback.snd _ _ ≫ bilinearDomain.sndVar _ _ _ _ ≫
      pullback.fst _ _ ≫ selfModule.source B.proj ≫ hB := by
    have h := congrArg (· ≫ arrowEnd T.total 0) hc₃
    simp only [Category.assoc, map_arrowEnd] at h
    simp only [Y₁, E, Category.assoc, map_arrowEnd, selfModule.source]
    exact h
  have hY₂₁ : Y₂ ≫ arrowEnd _ 1 =
      pullback.snd _ _ ≫ P ≫ pullback.fst _ _ ≫ selfModule.source T.proj := by
    simp only [Y₂, Category.assoc, map_arrowEnd]
    rw [reassoc_of% hε₁]
  have hY₂₀ : Y₂ ≫ arrowEnd _ 0 = S ≫ selfModule.source T.proj := by
    simp only [Y₂, S, E, Category.assoc, map_arrowEnd]
    rw [reassoc_of% hε₀]
  have hS : fam ≫ S ≫ selfModule.source T.proj =
      (Y ≫ arrowEnd _ 0 ≫ selfModule.source B.proj) ≫ hB := by
    simp only [S, E, Category.assoc]
    rw [reassoc_of% hfy]
    simp only [Y, e₀, Category.assoc, hma]
    exact congrArg (fun φ => σ ≫ _ ≫ _ ≫ φ) (functorModule.map_source hhB eB)
  have hY₀ : fam ≫ Y₀ =
      (Y ≫ arrowEnd _ 0 ≫ selfModule.arrow B.proj) ≫ (ihom (Δ[1] : SSet.{u})).map hB := by
    simp only [Y₀, S, E, Category.assoc]
    rw [reassoc_of% hfy]
    simp only [Y, e₀, Category.assoc, hma]
    refine congrArg (fun φ => σ ≫ _ ≫ _ ≫ φ) ?_
    simp only [functorModule.map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow]
  have hY₁₀ : fam ≫ Y₁ = Y ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.source B.proj ≫ hB) := by
    simp only [Y₁, E, Category.assoc]
    rw [reassoc_of% hfy]
    simp only [Y, e₀, Category.assoc, ← Functor.map_comp, functorModule.map_source hhB eB]
    rfl
  -- the second tensor triple
  have hk₀ : (Y₀ ≫ arrowEnd _ 0).app _ k = (S ≫ selfModule.source T.proj).app _ k := rfl
  let r₀' : Edge ((S ≫ selfModule.source T.proj).app _ k) aT.1 :=
    Edge.mk (ihomEdge (Y₀.app _ k)) ((ihomEdge_δ Y₀ k).1.trans hk₀)
      ((ihomEdge_δ Y₀ k).2.trans ((congrArg (fun φ : K ⟶ T.total => φ.app _ k) hY₀₁).trans
        ((congrArg (fun z : (functorPairs A.proj B.proj fA fB) _⦋0⦌ =>
          (bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ ≫
            selfModule.source A.proj ≫ hA).app _ z) hk).trans haT.symm)))
  have hlx : (bilinearDomain.sndVar _ _ _ _).app _ l =
      (selfDomain.sndVar C.proj sB rB).app _ x := by
    rw [← d.tgt_eq]
    refine (δ_naturality_apply _ 0 d.edge).trans ((congrArg _ hd).trans ?_)
    exact (functorModule B.proj fB).δ_comp_σ_self_apply 0 _
  let r₁' : Edge ((S ≫ selfModule.source T.proj).app _ k)
      ((underlyingMap hB hhB.1).app _ bB).1 :=
    Edge.mk (ihomEdge (Y₁.app _ k))
      ((ihomEdge_δ Y₁ k).1.trans (congrArg (fun φ : K ⟶ T.total => φ.app _ k)
        (by simp only [Y₁, S, Category.assoc, map_arrowEnd])))
      ((ihomEdge_δ Y₁ k).2.trans ((congrArg (fun φ : K ⟶ T.total => φ.app _ k) hY₁₁).trans
        ((congrArg (fun z : (functorPairs A.proj B.proj fA fB) _⦋0⦌ =>
          (bilinearDomain.sndVar _ _ _ _ ≫ pullback.fst _ _ ≫
            selfModule.source B.proj ≫ hB).app _ z) hk).trans
          ((congrArg (fun z : (functorModule B.proj fB) _⦋0⦌ =>
            (pullback.fst _ _ ≫ selfModule.source B.proj ≫ hB).app _ z) hlx).trans
            (congrArg (fun z => hB.app _ z) hbB.symm)))))
  let t' : Edge ((S ≫ selfModule.source T.proj).app _ k) wT.1 :=
    Edge.mk (ihomEdge (Y₂.app _ k))
      ((ihomEdge_δ Y₂ k).1.trans (congrArg (fun φ : K ⟶ T.total => φ.app _ k) hY₂₀))
      ((ihomEdge_δ Y₂ k).2.trans ((congrArg (fun φ : K ⟶ T.total => φ.app _ k) hY₂₁).trans
        ((congrArg (fun z : (functorPairs A.proj B.proj fA fB) _⦋0⦌ =>
          (P ≫ pullback.fst _ _ ≫ selfModule.source T.proj).app _ z) hk).trans hwT.symm)))
  have hkl : (pullback.snd (selfModule.edgeData T.proj)
      (functorPairs.sides A.proj B.proj fA fB hA hB) ≫
        functorPairs.set A.proj B.proj fA fB).app _ k = NMarked.pt 0 := by
    rw [NatTrans.comp_app_apply, hk, hl]
  have hτ' : T.IsTensorTriple r₀' r₁' t' :=
    exteriorFamilies.isTensorTriple_ends hε₀ hεs hkl rfl rfl rfl
  -- the map of the starts
  let û : Edge (hB.app _ ((Y ≫ arrowEnd _ 0 ≫ selfModule.source B.proj).app _ x))
      ((S ≫ selfModule.source T.proj).app _ k) :=
    Edge.mk (ê.map (S ≫ selfModule.source T.proj)).edge
      ((ê.map (S ≫ selfModule.source T.proj)).src_eq.trans
        (congrArg (fun φ : D ⟶ T.total => φ.app _ x) hS))
      (ê.map (S ≫ selfModule.source T.proj)).tgt_eq
  have hed' : ∀ {Z : SSet.{u}} (φ : functorPairs A.proj B.proj fA fB ⟶ Z),
      (pullback.snd (selfModule.edgeData T.proj)
        (functorPairs.sides A.proj B.proj fA fB hA hB) ≫ φ).app _ e = φ.app _ d.edge := fun φ =>
    congrArg (φ.app _) hed
  have hcmp : ∀ (W : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T.total) (j : K _⦋0⦌),
      (MapEdge.component (arrowHomotopy W) (ι₀_arrowHomotopy W) (ι₁_arrowHomotopy W) j).edge =
        ihomEdge (W.app _ j) := fun W j => yonedaEquiv_arrowHomotopy W j
  have sq := fun W : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T.total => (homMk_component_square
    (arrowHomotopy W) (ι₀_arrowHomotopy W) (ι₁_arrowHomotopy W) ê).symm
  refine isIso_homEquiv_of_tensorTriples hhB adj hτ hτ' (HomotopyCategory.homMk û.toTruncated)
    (α := α) ?_ ?_ ?_ hiso hpf
  · rw [hα]
    refine HoCat.square_congr (sq Y₀) rfl ?_ ?_ ?_
    · exact hcmp Y₀ k
    · refine (hcmp Y₀ _).trans ?_
      rw [← NatTrans.comp_app_apply, hY₀, NatTrans.comp_app_apply, ihomEdge_ihomMap]
      rfl
    · refine Eq.trans ?_ hN₀.symm
      rw [Edge.map_edge, hY₀₁]
      exact hed' _
  · have h := HoCat.square_congr (a' := û) (b' := r₁') (c' := r₁.map hB)
      (d' := Edge.id _) (sq Y₁) ?_ ?_ ?_ ?_
    · exact h.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
    · exact congrArg (fun φ : K ⟶ T.total => φ.app _ e)
        (show Y₁ ≫ arrowEnd _ 0 = S ≫ selfModule.source T.proj by
          simp only [Y₁, S, Category.assoc, map_arrowEnd])
    · exact hcmp Y₁ k
    · refine (hcmp Y₁ _).trans ?_
      rw [← NatTrans.comp_app_apply, hY₁₀, NatTrans.comp_app_apply, ihomEdge_ihomMap]
      rfl
    · rw [Edge.map_edge, hY₁₁]
      refine (hed' _).trans ?_
      rw [NatTrans.comp_app_apply, hd]
      refine (σ_naturality_apply _ 0 _).trans ?_
      exact congrArg (fun z => T.total.σ 0 (hB.app _ z)) hbB.symm
  · rw [hγ]
    have hz := congrArg ((Truncated.mapHomotopyCategory ((truncation 2).map
      (selfModule.source T.proj))).map) (hcomp x)
    rw [Functor.map_comp] at hz
    refine homMk_comp_comp_of_edge_eq
      (a := ((MapEdge.component ζ rfl rfl x).map
        (functorModule.map hhB eB ≫ pullback.fst _ _)).map (selfModule.source T.proj))
      (b := ((MapEdge.component ψ hψ₀ hψ₁ x).map (pullback.fst _ _)).map (selfModule.source T.proj))
      (c := (MapEdge.component _ hz₀ hz₁ x).map (selfModule.source T.proj))
      hz (sq Y₂).symm ?_ ?_ ?_ ?_ ?_ ?_
    · refine (hcmp Y₂ _).trans ?_
      simp only [Y₂, NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact congrArg ((selfModule.source T.proj).app _)
        (yonedaEquiv_arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) x).symm
    · exact (congrArg (fun φ : functorModule B.proj fB ⟶ T.total =>
        φ.app (op ⦋1⦌) (MapEdge.component ζ rfl rfl x).edge) (functorModule.map_source hhB eB)).symm
    · exact hN₁
    · rw [Edge.map_edge, hY₂₁]
      exact hN₂.trans (hed' _).symm
    · rw [Edge.map_edge, hY₂₀]
      rfl
    · exact (hcmp Y₂ k).symm

end IsExternalTensorProduct

end InfinityCat
