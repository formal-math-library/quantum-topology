/-
Values of a simplex of an operadic nerve on the chains of paths between two vertices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Values on chains are connected to the value on the direct path

Every path between two vertices of a simplex contains the direct one, so the values of a simplex
of an operadic nerve on the chains between them lie in every open and closed set of morphisms
that contains the value on the direct path.

## Main results

* `FieldTheoryResults.DefectTriple.simplexMap_mem_of_mem`
* `FieldTheoryResults.DefectTriple.simplexMap_value_mem`
* `FieldTheoryResults.DefectTriple.simplexMap_castHom_comp`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain)
open SSet.coneSlice (value castHom)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

open OperadicNerve Fam

/-- A continuous family of morphisms over a simplex that meets an open and closed set lies in
it. -/
theorem simplexMap_mem_of_mem {X Y : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (w : (sHom X Y).obj d) {W : Set (X ⟶ Y)} (hW : IsClopen W)
    {t₀ : stdSimplex ℝ (Fin (d.unop.len + 1))} (h₀ : simplexMap w t₀ ∈ W)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : simplexMap w t ∈ W := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  have h := (hW.preimage (simplexMap w).continuous).eq_univ ⟨t₀, h₀⟩
  exact (h.symm ▸ Set.mem_univ t :)

variable {m : SimplexCategoryᵒᵖ} (σ : (OperadicNerve U hC).obj m) {a b : Fin (m.unop.len + 1)}

/-- An open and closed set that contains the value on the direct path contains all values. -/
theorem simplexMap_value_mem {W : Set (σ.obj (pt a) ⟶ σ.obj (pt b))} (hW : IsClopen W)
    (h : ∀ q : SimplicialNerve.HornFilling.Chain.{u} a b (op ⦋0⦌),
      (∀ k, (q.obj k).I = ({⟨a⟩, ⟨b⟩} : Set (ULift.{u} (Fin (m.unop.len + 1))))) →
        simplexMap (value σ q) default ∈ W)
    {L : SimplexCategoryᵒᵖ} (p : SimplicialNerve.HornFilling.Chain.{u} a b L)
    (t : stdSimplex ℝ (Fin (L.unop.len + 1))) : simplexMap (value σ p) t ∈ W := by
  have hab : (⟨a⟩ : ULift.{u} (Fin (m.unop.len + 1))) ≤ ⟨b⟩ :=
    (p.obj 0).left_le _ (p.obj 0).right
  let r : Fin 2 → (pt.{u} a ⟶ pt.{u} b) :=
    ![CoherentNerve.edgePath (ULift.up a) (ULift.up b) hab, p.obj 0]
  let e : SimplicialNerve.HornFilling.Chain.{u} a b (op ⦋1⦌) := mkChain r fun k l hkl => by
    fin_cases k <;> fin_cases l
    · exact subset_rfl
    · rintro x (rfl | rfl)
      exacts [(p.obj 0).left, (p.obj 0).right]
    · exact absurd hkl (by decide)
    · exact subset_rfl
  have hv : ∀ (L' : SimplexCategoryᵒᵖ) (q : SimplicialNerve.HornFilling.Chain.{u} a b L')
      (k : Fin (L'.unop.len + 1)),
      simplexMap (value σ ((nerve _).map (SimplexCategory.const ⦋0⦌ L'.unop k).op q)) default =
        simplexMap (value σ q) (stdSimplex.map (SimplexCategory.const ⦋0⦌ L'.unop k) default) :=
    fun L' q k => by
      refine Eq.trans (congrArg (fun w : (sHom (σ.obj (pt a)) (σ.obj (pt b))).obj (op ⦋0⦌) =>
        simplexMap w default) (NatTrans.naturality_apply (σ.map (pt a) (pt b))
          (SimplexCategory.const ⦋0⦌ L'.unop k).op q)) ?_
      rfl
  refine simplexMap_mem_of_mem _ hW (t₀ := stdSimplex.map (SimplexCategory.const ⦋0⦌ L.unop 0)
    default) ?_ t
  rw [← hv]
  have he : simplexMap (value σ e) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) default) ∈ W :=
    (hv _ e 0) ▸ h _ fun _ => rfl
  have he₁ := simplexMap_mem_of_mem _ hW he
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) default)
  rw [← hv _ e 1] at he₁
  refine (congrArg (fun q => simplexMap (value σ q) default ∈ W) ?_).mp he₁
  exact SimplicialNerve.HornFilling.chain_ext fun _ => rfl

omit σ in
/-- Composition of continuous families commutes with the identification of objects. -/
theorem simplexMap_castHom_comp {X X' Y Y' Z Z' : Fam U hC} (eX : X = X') (eY : Y = Y')
    (eZ : Z = Z') {L : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj L) (g : (sHom Y Z).obj L)
    (t : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    simplexMap (castHom eX eY f) t ≫ simplexMap (castHom eY eZ g) t =
      simplexMap (castHom eX eZ (CoherentNerve.sComp f g)) t := by
  subst eX eY eZ
  exact (simplexMap_sComp f g t).symm

end FieldTheoryResults.DefectTriple

end
