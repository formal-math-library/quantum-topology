import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.LeftProduct
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Dictionary
import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra
import Canon.Other.Proofs.Lemmas.Category.Pattern.AlgebraExistence

/-!
# The algebra of a gluing pattern in two parts of the library

For every coend algebra `F_A` and gluing pattern `P` the algebra `a_P` is isomorphic to every
algebra that is, for some coend algebra, the algebra of the translated pattern in the sense of
`Canon.IsPatternAlgebra`.

## Main results

* `Canon.IsPatternAlgebra.transfer`: change of the coend algebra.
* `FactorizationHomology.Bridge.nonempty_algebra_iso`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Canon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The increasing product of maps precomposed with one map. -/
theorem orderedProd_precomp {X Y : C} {a : Mon C} (g : Y ⟶ X) :
    ∀ {n : ℕ}, ∃ T : tensorPow Y n ⟶ tensorPow X n, (IsIso g → IsIso T) ∧
      ∀ e : Fin n → (X ⟶ a.X), orderedProd a (fun i => g ≫ e i) = T ≫ orderedProd a e
  | 0 => ⟨𝟙 (𝟙_ C), fun _ => IsIso.id (𝟙_ C), fun _ => (Category.id_comp _).symm⟩
  | n + 1 => by
    obtain ⟨T, hiso, hT⟩ := orderedProd_precomp g (a := a) (n := n)
    refine ⟨g ⊗ₘ T, fun h => have := hiso h; tensor_isIso g T, fun e => ?_⟩
    show (g ≫ e 0 ⊗ₘ orderedProd a fun i => g ≫ e i.succ) ≫ μ[a.X] =
      (g ⊗ₘ T) ≫ (e 0 ⊗ₘ orderedProd a fun i => e i.succ) ≫ μ[a.X]
    rw [hT, tensorHom_comp_tensorHom_assoc]

variable [BraidedCategory C] {n : ℕ} {P : GluingPattern n} {F G : CoendAlgebra C}

/-- A linked crossing conjugated by the comparison of coend algebras is a linked crossing. -/
theorem IsLinkedCrossing.conj {L : G.pt ⊗ G.pt ≅ G.pt ⊗ G.pt} (hL : IsLinkedCrossing G L) :
    IsLinkedCrossing F
      (((Mon.forget C).mapIso (CoendAlgebra.monIso F G) ⊗ᵢ
          (Mon.forget C).mapIso (CoendAlgebra.monIso F G)) ≪≫ L ≪≫
        ((Mon.forget C).mapIso (CoendAlgebra.monIso F G) ⊗ᵢ
          (Mon.forget C).mapIso (CoendAlgebra.monIso F G)).symm) := fun V W _ _ => by
  show (F.ι W ⊗ₘ F.ι V) ≫ (CoendAlgebra.comparison F G ⊗ₘ CoendAlgebra.comparison F G) ≫ L.hom ≫
    (CoendAlgebra.comparison G F ⊗ₘ CoendAlgebra.comparison G F) = _
  rw [tensorHom_comp_tensorHom_assoc, CoendAlgebra.ι_comparison, CoendAlgebra.ι_comparison,
    reassoc_of% (hL V W), tensorHom_comp_tensorHom, CoendAlgebra.ι_comparison,
    CoendAlgebra.ι_comparison]

/-- A nested crossing conjugated by the comparison of coend algebras is a nested crossing. -/
theorem IsNestedCrossing.conj {N : G.pt ⊗ G.pt ≅ G.pt ⊗ G.pt} (hN : IsNestedCrossing G N) :
    IsNestedCrossing F
      (((Mon.forget C).mapIso (CoendAlgebra.monIso F G) ⊗ᵢ
          (Mon.forget C).mapIso (CoendAlgebra.monIso F G)) ≪≫ N ≪≫
        ((Mon.forget C).mapIso (CoendAlgebra.monIso F G) ⊗ᵢ
          (Mon.forget C).mapIso (CoendAlgebra.monIso F G)).symm) := fun V W _ _ => by
  show (F.ι W ⊗ₘ F.ι V) ≫ (CoendAlgebra.comparison F G ⊗ₘ CoendAlgebra.comparison F G) ≫ N.hom ≫
    (CoendAlgebra.comparison G F ⊗ₘ CoendAlgebra.comparison G F) = _
  rw [tensorHom_comp_tensorHom_assoc, CoendAlgebra.ι_comparison, CoendAlgebra.ι_comparison,
    reassoc_of% (hN V W), tensorHom_comp_tensorHom, CoendAlgebra.ι_comparison,
    CoendAlgebra.ι_comparison]

/-- A crossing of a pattern for one coend algebra is, conjugated by the comparison, its crossing
for another. -/
theorem GluingPattern.IsCrossing.conj {i j : Fin n} {X : G.pt ⊗ G.pt ⟶ G.pt ⊗ G.pt}
    (hX : P.IsCrossing G i j X) :
    P.IsCrossing F i j
      ((CoendAlgebra.comparison F G ⊗ₘ CoendAlgebra.comparison F G) ≫ X ≫
        (CoendAlgebra.comparison G F ⊗ₘ CoendAlgebra.comparison G F)) := by
  rcases hX with ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ |
    ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl ⟨h, _, hL.conj, rfl⟩
  · exact .inr (.inl ⟨h, _, hL.conj, (Category.assoc _ _ _).symm⟩)
  · exact .inr (.inr (.inl ⟨h, _, hL.conj, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, _, hL.conj, (Category.assoc _ _ _).symm⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h, by
      rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom,
        CoendAlgebra.comparison_comp, id_tensorHom_id, Category.comp_id]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨h, by
      rw [BraidedCategory.braiding_inv_naturality_assoc, tensorHom_comp_tensorHom,
        CoendAlgebra.comparison_comp, id_tensorHom_id, Category.comp_id]⟩))))

/-- The algebra of a pattern for one coend algebra is its algebra for any other. -/
theorem IsPatternAlgebra.transfer {a : Mon C} {e : Fin n → (G.toMon ⟶ a)}
    (h : IsPatternAlgebra P G a e) :
    IsPatternAlgebra P F a fun i => (CoendAlgebra.monIso F G).hom ≫ e i where
  isIso_orderedProd := by
    obtain ⟨T, hiso, hT⟩ := orderedProd_precomp (a := a) (CoendAlgebra.comparison F G) (n := n)
    show IsIso (orderedProd a fun i => CoendAlgebra.comparison F G ≫ (e i).hom)
    rw [hT]
    have := hiso (inferInstanceAs
      (IsIso ((Mon.forget C).mapIso (CoendAlgebra.monIso F G)).hom))
    have := h.isIso_orderedProd
    infer_instance
  exchange i j hij := by
    obtain ⟨X, hX, hXe⟩ := h.exchange i j hij
    refine ⟨_, hX.conj, ?_⟩
    show (CoendAlgebra.comparison F G ≫ (e j).hom ⊗ₘ CoendAlgebra.comparison F G ≫ (e i).hom) ≫
        μ[a.X] = ((CoendAlgebra.comparison F G ⊗ₘ CoendAlgebra.comparison F G) ≫ X ≫
          (CoendAlgebra.comparison G F ⊗ₘ CoendAlgebra.comparison G F)) ≫
        (CoendAlgebra.comparison F G ≫ (e i).hom ⊗ₘ CoendAlgebra.comparison F G ≫ (e j).hom) ≫
          μ[a.X]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, ← Category.assoc (CoendAlgebra.comparison G F),
      ← Category.assoc (CoendAlgebra.comparison G F), CoendAlgebra.comparison_comp,
      Category.id_comp, Category.id_comp, ← hXe, tensorHom_comp_tensorHom_assoc]

end Canon

namespace FactorizationHomology.Bridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {n : ℕ}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- An algebra of the translated pattern for any coend algebra is, for every coend algebra `A`,
isomorphic to the algebra `a_P`. -/
theorem nonempty_algebra_iso (P : Surface.GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    {F : Canon.CoendAlgebra C} {b : Mon C} {e : Fin n → (F.toMon ⟶ b)}
    (h : Canon.IsPatternAlgebra (ofPattern P) F b e) :
    Nonempty (GluingPattern.algebra P A ≅ b) := by
  have h' := h.transfer (F := coendToOther A)
  let e' : Fin n → (A.X ⟶ b.X) := fun i =>
    ((Canon.CoendAlgebra.monIso (coendToOther A) F).hom ≫ e i).hom
  have := isIso_leftProd (e := e') h'.isIso_orderedProd
  obtain ⟨M, hM, hiso⟩ := exists_monObj_of_leftProd e' A.mul A.one
    (GluingPattern.crossing P A.linkedCrossing A.nestedCrossing)
    (fun i => by
      exact (((Canon.CoendAlgebra.monIso (coendToOther A) F).hom ≫ e i).isMonHom_hom.mul_hom).symm)
    (fun i => by
      exact ((Canon.CoendAlgebra.monIso (coendToOther A) F).hom ≫ e i).isMonHom_hom.one_hom)
    fun i j hij => by
      obtain ⟨X, hX, hXe⟩ := h'.exchange i j hij
      obtain rfl := (isCrossing_crossing A P hij.ne).unique hX
      exact hXe
  obtain rfl : M = (GluingPattern.algebra P A).mon := MonObj.ext _ _ hM
  exact hiso

end FactorizationHomology.Bridge
