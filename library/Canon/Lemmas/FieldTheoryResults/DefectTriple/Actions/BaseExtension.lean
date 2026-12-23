/-
Sections on the non-absorbing morphisms as Kan extensions from algebra colours and the module
colour.
-/
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.BaseCones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.CoCartesianLegs

/-!
# Extension from the algebra colours and the module colour

Over a symmetric monoidal infinity-category a section on the morphisms that absorb no algebra
colour and keep coCartesian ones is right Kan extended from the families of algebra colours and
the module colour, and every section there that keeps coCartesian morphisms of algebra colours
extends to one, in families (Lurie, *Higher algebra*, Lemma 3.1.3.4 and Remark 2.1.2.19).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.baseChains`, `NonAbsorbing.algebraChains`.
* `NonAbsorbing.exists_extension_base`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

open SplitFamily

/-- The chains of families of algebra colours and the module colour. -/
abbrev baseChains : (nerve NonAbsorbing.{u}).Subcomplex :=
  chainsIn IsBaseOp

/-- Chains of algebra colours are such chains. -/
theorem range_algebraInclusion_le :
    Subcomplex.range (nerveMap algebraInclusion.{u}) ≤ baseChains := by
  rintro d _ ⟨x, rfl⟩ i
  exact Or.inl ((x : ComposableArrows Algebras.{u} d.unop.len).obj i).property

/-- The chains of algebra colours among them. -/
def algebraChains : nerve Algebras.{u} ⟶ (baseChains : SSet.{u}) :=
  Subcomplex.lift (nerveMap algebraInclusion) range_algebraInclusion_le

/-- They are the chains of algebra colours. -/
theorem algebraChains_ι : algebraChains.{u} ≫ baseChains.ι = nerveMap algebraInclusion :=
  rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The leg of a map at an object under `X`, read backwards. -/
theorem outsideCone_leg (G : nerve NonAbsorbing.{u} ⟶ V) {X : NonAbsorbing.{u}}
    (e : Below IsBaseOp (op X)) :
    opObjEquiv ((nerveMap (outsideCone IsBaseOp (op X)) ≫ dual (𝟭 _) G).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
      G.app (op ⦋1⦌) (ComposableArrows.mk₁ e.hom.unop) :=
  (LabelledSemiInert.dual_edge_comp _ _ e).trans (congrArg (G.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((congrArg Quiver.Hom.unop (Category.comp_id e.hom)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- A map that keeps coCartesian morphisms has coCartesian legs at the cells. -/
theorem hasCoCartesianLegs_of_hasLegs {G : nerve NonAbsorbing.{u} ⟶ V} (hG : HasLegs q G)
    (X : NonAbsorbing.{u}) :
    HasCoCartesianLegs q (nerveMap (outsideCone IsBaseOp (op X)) ≫ dual (𝟭 _) G) := fun c => by
  rw [outsideCone_leg]
  rcases c with ⟨_ | i, hc⟩
  · exact (hG X).1
  · exact (hG X).2 i

/-- The value of a map at the target of an arrow lies over the index of that target. -/
theorem comp_index_δ {G : nerve NonAbsorbing.{u} ⟶ V} (hG : G ≫ q = nerveMap index)
    {X Z : NonAbsorbing.{u}} (f : X ⟶ Z) :
    q.app _ (V.δ 0 (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      NFin.pt Z.obj.obj.card := by
  refine (congrArg (q.app _) (δ_naturality_apply G 0 _).symm).trans ?_
  refine (congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ NFin.{u} =>
    φ.app (op ⦋0⦌) ((nerve NonAbsorbing.{u}).δ 0 (ComposableArrows.mk₁ f))) hG).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The legs of an extension are coCartesian. -/
theorem hasLegs_of_cones (hq : IsSymmetricMonoidal q) {G : nerve NonAbsorbing.{u} ⟶ V}
    (hG : G ≫ q = nerveMap index)
    (hA : KeepsCoCartesian q algebraInclusion (nerveMap algebraInclusion ≫ G))
    (hF : ∀ X, ¬ IsBaseOp (op X) →
      HasCoCartesianLegs q (nerveMap (outsideCone IsBaseOp (op X)) ≫ dual (𝟭 _) G)) :
    HasLegs q G := by
  intro X
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  by_cases hX : IsBaseOp (op X)
  · rcases hX with hX | hX
    · refine ⟨?_, fun i => absurd i.2 (hX i.1)⟩
      let k : (⟨X, hX⟩ : Algebras.{u}) ⟶ ⟨dropObj X, isAlgebra_dropObj X⟩ :=
        ObjectProperty.homMk (toDrop X)
      exact (congrArg (fun x => IsCoCartesianEdge q (G.app _ x))
        (nerveMap_app_mk₁ algebraInclusion k)).mp (hA _ _ k (isInertArrow_toDrop X))
    · obtain rfl : X = module := hX
      refine ⟨isCoCartesianEdge_into_zero hq _ ((comp_index_δ hG _).trans ?_), fun i => ?_⟩
      · have : IsEmpty (AlgebraPoint module.{u}.obj) := ⟨fun i => i.2 (Set.mem_univ _)⟩
        exact congrArg NFin.pt Fintype.card_eq_zero
      · have e : toModule module i = 𝟙 module.{u} := by
          obtain ⟨j, hj⟩ := exists_eq_toModule (𝟙 module.{u})
          exact (congrArg _ (Subtype.ext (Subsingleton.elim (α := Fin 1) i.1 j.1))).trans hj.symm
        rw [e]
        have hσ : (ComposableArrows.mk₁ (𝟙 module.{u}) : (nerve NonAbsorbing.{u}) _⦋1⦌) =
            (nerve NonAbsorbing.{u}).σ 0 (nerveEquiv.symm module) :=
          (nerve.σ₀_mk₀_eq (C := NonAbsorbing.{u}) module).symm
        refine (congrArg (IsCoCartesianEdge q)
          ((congrArg (G.app _) hσ).trans (σ_naturality_apply G 0 _))).mpr ?_
        exact isCoCartesianEdge_σ_zero hq.isCoCartesianFibration.1 _
  · refine ⟨?_, fun i => ?_⟩
    · by_cases hne : Nonempty (AlgebraPoint X.obj)
      · have h := hF X hX ⟨none, fun _ => hne⟩
        rwa [outsideCone_leg] at h
      · refine isCoCartesianEdge_into_zero hq _ ((comp_index_δ hG _).trans ?_)
        have : IsEmpty (AlgebraPoint X.obj) := not_nonempty_iff.1 hne
        exact congrArg NFin.pt Fintype.card_eq_zero
    · have h := hF X hX ⟨some i, nofun⟩
      rwa [outsideCone_leg] at h

/-- **Sections that keep coCartesian morphisms extend, in families, from the algebra colours and
the module colour.** -/
theorem exists_extension_base (hq : IsSymmetricMonoidal q) {K₀ K : SSet.{u}} (i₀ : K₀ ⟶ K)
    [Mono i₀] (g : (baseChains : SSet.{u}) ⊗ K ⟶ V)
    (hg : g ≫ q = fst _ _ ≫ baseChains.ι ≫ nerveMap index)
    (hgA : ∀ t : K _⦋0⦌, KeepsCoCartesian q algebraInclusion
      (algebraChains ≫ lift (𝟙 _) (SSet.const t) ≫ g))
    (G₀ : nerve NonAbsorbing.{u} ⊗ K₀ ⟶ V)
    (hG₀ : baseChains.ι ▷ K₀ ≫ G₀ = (baseChains : SSet.{u}) ◁ i₀ ≫ g)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap index)
    (hG₀g : ∀ t : K₀ _⦋0⦌, KeepsCoCartesian q (𝟭 _) (lift (𝟙 _) (SSet.const t) ≫ G₀)) :
    ∃ G : nerve NonAbsorbing.{u} ⊗ K ⟶ V, baseChains.ι ▷ K ≫ G = g ∧
      G ≫ q = fst _ _ ≫ nerveMap index ∧
      (∀ t : K _⦋0⦌, KeepsCoCartesian q (𝟭 _) (lift (𝟙 _) (SSet.const t) ≫ G)) ∧
      nerve NonAbsorbing.{u} ◁ i₀ ≫ G = G₀ := by
  have := hq.isCoCartesianFibration.1
  refine exists_family_extension_of_mono
    (Good := {G | KeepsCoCartesian q (𝟭 _) G})
    {g | KeepsCoCartesian q algebraInclusion (algebraChains ≫ g)}
    (fun G hG hGq b _ => ?_) (fun g hg hgA => ?_) i₀ g hg hgA G₀ hG₀ hG₀q hG₀g
  · obtain ⟨X, rfl⟩ : ∃ X, op X = b := ⟨b.unop, rfl⟩
    refine isColimitOver_base hq _ ?_
      (hasCoCartesianLegs_of_hasLegs ((keepsCoCartesian_iff hq G hGq).1 hG).2 X)
    rw [Category.assoc, dual_comp_opFunctor_map, hGq]
  · have hcone : ∀ b, ¬ IsBaseOp b → ∃ F : nerve (Join (Below IsBaseOp b) (Fin 1)) ⟶ V.op,
        nerveMap (Join.inclLeft (Below IsBaseOp b) (Fin 1)) ≫ F = belowGiven b g ∧
        F ≫ opFunctor.map q =
          nerveMap (outsideCone IsBaseOp b) ≫ dual (𝟭 _) (nerveMap index) ∧
        NerveCone.IsColimitOver (opFunctor.map q) F ∧ HasCoCartesianLegs (X := b.unop) q F :=
      fun b _ => exists_baseCone hq (belowGiven b g) (belowGiven_comp b hg)
    choose F hFD hFp hF hleg using hcone
    obtain ⟨G, hGg, hGq, hGF⟩ := exists_chainsIn_extension (q := q) (S := NFin.{u}) g
      (nerveMap index) hg F hFp hF hFD
    have hGA : KeepsCoCartesian q algebraInclusion (nerveMap algebraInclusion ≫ G) := by
      rw [← algebraChains_ι, Category.assoc, hGg]
      exact hgA
    refine ⟨G, hGg, hGq, (keepsCoCartesian_iff hq G hGq).2 ⟨hGA, ?_⟩⟩
    exact hasLegs_of_cones hq hGq hGA fun X hX => (hGF (op X) hX).symm ▸ hleg (op X) hX

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
