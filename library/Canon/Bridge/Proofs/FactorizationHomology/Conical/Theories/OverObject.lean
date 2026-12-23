/-
The embedding that an object over a manifold is.
-/
import Canon.Lemmas.StratifiedFactorization.ManifoldDiagram
import Canon.Lemmas.Topology.Conical.Exhaustive

/-!
# Objects over a manifold as embeddings

The source of an object over a `B`-manifold is a manifold with an embedding in it whose image is
that of the object.

## Main results

* `BManifold.δ_one_overEdge`, `BManifold.exists_hom_of_overObject`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat
open Topology.SnglrFam (SendsPoint HomSimplex IsOverPt)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- The edge of an object over `M` starts at the source of the object. -/
theorem δ_one_overEdge (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (underlying (mfldTensor.proj B P) : SSet.{1}).δ 1 (overEdge M s) =
      (altSliceOver.forget (SSet.yonedaEquiv.symm M)).app _ s := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌))
    (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u))).trans ?_)
  · refine (SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
      (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  · rfl

/-- Composing with an equality of families at the start does not change the points reached. -/
theorem exists_sendsPoint_eqToHom_comp_iff {F F' F'' : SnglrFam} (h : F' = F) (g : F ⟶ F'')
    (p : F''.Pt) :
    (∃ r, SendsPoint (eqToHom h ≫ g) r p) ↔ ∃ r, SendsPoint g r p := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The morphism of families of an edge over `⟨1⟩` sends the member somewhere. -/
theorem exists_index_edge {b : snglrTensorNerve _⦋1⦌} (hb : IsOverPt 1 b) {F F' : SnglrFam}
    (h₀ : F = b.obj ⟨⟨0⟩⟩) (h₁ : b.obj ⟨⟨1⟩⟩ = F') (i : Fin F.card) :
    ∃ l, HomSimplex.index (eqToHom h₀ ≫ (CoherentNerve.underlying b).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
        eqToHom h₁) i = some l := by
  subst h₀ h₁
  have h := hb.index ⟨(0 : Fin 2)⟩ ⟨1⟩ (op ⦋0⦌)
    (CoherentNerve.Chains.edge (ULift.up (0 : Fin 2)) (ULift.up 1)
      (ULift.up_le.2 (Fin.zero_le _)) (op ⦋0⦌)) i
  exact ⟨_, (congrArg (fun t => HomSimplex.index t i)
    ((Category.id_comp _).trans (Category.comp_id _))).trans h⟩

/-- The source of an object over a manifold embeds in it with the image of the object. -/
theorem exists_hom_of_overObject (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    ∃ (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (a : memberSpace N ⟶ memberSpace M),
      N.1 = (altSliceOver.forget (SSet.yonedaEquiv.symm M) ≫
          (underlying (mfldTensor.proj B P)).ι).app _ s ∧
        overRange M s = Sigma.mk (onlyMember M) '' Set.range fun y => a.1 (0, y) := by
  let N := (altSliceOver.forget (SSet.yonedaEquiv.symm M)).app _ s
  let b := (overEdge M s).1.base
  have hsrc : familyOf N.1 = b.obj ⟨⟨0⟩⟩ :=
    (congrArg (fun x : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ => familyOf x.1)
      (δ_one_overEdge M s)).symm
  let g : b.obj ⟨⟨0⟩⟩ ⟶ familyOf M.1 := (CoherentNerve.underlying b).map
    (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
      eqToHom (familyOf_target M s)
  have htot : ∀ i, ∃ l, HomSimplex.index (eqToHom hsrc ≫ g) i = some l :=
    exists_index_edge (SnglrFam.isOverPt_of_mem (overEdge M s).2) hsrc (familyOf_target M s)
  refine ⟨N, legIncl M (eqToHom hsrc ≫ g) htot (onlyMember N), rfl, Set.ext fun p => ?_⟩
  refine Iff.trans (Iff.trans (SnglrFam.exists_sendsPoint_iff g p).symm
    (exists_sendsPoint_eqToHom_comp_iff hsrc g p).symm) ?_
  obtain ⟨l, x⟩ := p
  obtain rfl := eq_onlyMember M l
  constructor
  · rintro ⟨⟨i, y⟩, hi, hy⟩
    obtain rfl := eq_onlyMember N i
    exact ⟨x, ⟨y, hy⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, e⟩
    exact ⟨⟨onlyMember N, y⟩, index_eq_onlyMember (htot _),
      eq_of_heq (Sigma.mk.inj e).2⟩

end BManifold

end
