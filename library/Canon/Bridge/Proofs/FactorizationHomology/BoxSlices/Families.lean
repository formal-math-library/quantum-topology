import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.FactorizationAlgebras

/-!
# Families of factorization algebras from families of algebras on boxes

Let `L` be a basis of boxes in `ℝⁿ` each of which meets at most one flat. A family of algebras over
the families of boxes of `L` that invert the renumberings which keep flats extends to a family of
factorization algebras, and such families of factorization algebras are determined on the boxes of
`L`. The values need sifted colimits only.

See more: Lurie, *Higher algebra*, Theorem 5.5.2.5; *Higher topos theory*, Proposition 4.3.2.15.

## Main results

* `FactorizationHomology.exists_factorizationAlgebras_of_boxBasis`
* `FactorizationHomology.areNaturallyEquivalentOver_of_boxPart`
* `FactorizationHomology.exists_factorizationAlgebra_of_boxBasis`: a single algebra.
* `FactorizationHomology.areNaturallyEquivalentOver_of_boxPartι`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open TopologicalSpace InfinityCat InfinityCat.Rectification
open HomologyTheories (atVertex prodVertices fullSubcomplexProdIso prodVertices_atVertex)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}
  {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- The part of the families of opens on the families of boxes of `L`. -/
abbrev boxPart (L : Set (RnBox n)) : SSet.{u} :=
  ((nerve (OpenFam (ULift.{u} (Fin n → ℝ)))).fullSubcomplex_o (IsBoxVertex L) : SSet.{u})

/-- The inclusion of that part. -/
abbrev boxPartι (L : Set (RnBox n)) :
    boxPart.{u} L ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ))) :=
  Subcomplex.ι _

variable {W K : SSet.{u + 1}} (i : W ≅ boxPart.{u + 1} L)

/-- A map of two variables on boxes, as one on the box vertices, at a parameter. -/
theorem partMap_comp_prodIso (E : W ⊗ K ⟶ C.total) (c : K _⦋0⦌) :
    partMap (atVertex c) (prodVertices_atVertex (P := IsBoxVertex L) c) ≫
        (fullSubcomplexProdIso (IsBoxVertex L)).hom ≫ i.inv ▷ K ≫ E = i.inv ≫ atVertex c ≫ E := by
  have h : partMap (atVertex c) (prodVertices_atVertex (P := IsBoxVertex L) c) ≫
      (fullSubcomplexProdIso (IsBoxVertex L)).hom ≫ i.inv ▷ K = i.inv ≫ atVertex c := by
    rw [← cancel_mono (i.hom ▷ K), Category.assoc, Category.assoc, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Iso.inv_hom_id, SSet.comp_const]
    rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (i.inv ▷ K), h, Category.assoc]

variable [Quasicategory K] (hC : IsGood C.proj) (hL : IsBoxBasis L)
  (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)

include hC hL honce

/-- **Families of algebras on the boxes of a basis extend to families of factorization algebras**,
which invert the inclusions of opens that are weak equivalences of levels. -/
theorem exists_factorizationAlgebras_of_boxBasis (E : W ⊗ K ⟶ C.total)
    (hE : E ≫ C.proj = fst _ _ ≫ i.hom ≫ boxPartι L ≫ OpenFam.proj _)
    (hsel : ∀ (c : K _⦋0⦌) ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V),
      BoxTuple.IsSelection f.hom →
        IsCoCartesianEdge C.proj ((atVertex c ≫ E).app _ (i.inv.app _ (selectionEdge f))))
    (hre : ∀ (c : K _⦋0⦌) ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V),
      BoxTuple.keepsFlats S 𝒯 f.hom →
        IsCoCartesianEdge C.proj ((atVertex c ≫ E).app _ (i.inv.app _ (selectionEdge f)))) :
    ∃ G : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⊗ K ⟶ C.total,
      G ≫ C.proj = fst _ _ ≫ OpenFam.proj _ ∧
        (∀ c, IsFactorizationAlgebra C (atVertex c ≫ G) ∧
          ∀ {U V : Opens (Fin n → ℝ)} (h : U ≤ V),
            (∀ k, Canon.IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k)) →
              IsInvertibleEdge (Edge.mk' ((atVertex c ≫ G).app _
                (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE
                  ((BoxesIn.liftOpens.{u + 1} n).monotone h))))))) ∧
        AreNaturallyEquivalentOver C.proj ((i.hom ≫ boxPartι L) ▷ K ≫ G) E := by
  have hin : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  let g₀ := (fullSubcomplexProdIso (IsBoxVertex L)).hom ≫ i.inv ▷ K ≫ E
  have hg₀ : g₀ ≫ C.proj = Subcomplex.ι _ ≫ fst _ _ ≫ OpenFam.proj _ := by
    simp only [g₀, Category.assoc, hE, whiskerRight_fst_assoc, Iso.inv_hom_id_assoc]
    rfl
  have key : ∀ (c : K _⦋0⦌) {U V : (BoxTuple.allIn L).FullSubcategory} (f : U ⟶ V),
      IsCoCartesianEdge C.proj ((atVertex c ≫ E).app _ (i.inv.app _ (selectionEdge f))) →
        IsCoCartesianEdge C.proj ((partMap (atVertex c)
          (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f)) :=
    fun c _ _ f h => by rwa [partMap_comp_prodIso]
  obtain ⟨l, hl, Φ, g, hg, -, hΦc, hgΦ, hgq, -, hgA, -⟩ :=
    exists_boxExtension hC hL honce g₀ hg₀ (fun c _ _ f hf => key c f (hsel c f hf))
      fun c _ _ f hf => key c f (hre c f hf)
  refine ⟨g ≫ elementsToTotal C.proj, hgq, fun c => ?_, ?_⟩
  · exact isFactorizationAlgebra_boxExtension g₀ Φ hΦc g hg hgΦ hgq hgA c
      (fun _ _ f hf => key c f (hsel c f hf)) hL honce fun _ _ f hf => key c f (hre c f hf)
  · have h := hgA.precomp_of_quasicategory (i.hom ▷ _ ≫ (fullSubcomplexProdIso (IsBoxVertex L)).inv)
    simp only [g₀, Category.assoc, Iso.inv_hom_id_assoc] at h
    simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp] at h
    exact h

/-- **Families of factorization algebras are determined on the boxes of a basis**, if one of them
sends the renumberings of boxes that keep flats to coCartesian edges. -/
theorem areNaturallyEquivalentOver_of_boxPart
    {G₁ G₂ : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⊗ K ⟶ C.total}
    (h₁ : G₁ ≫ C.proj = fst _ K ≫ OpenFam.proj _) (h₂ : G₂ ≫ C.proj = fst _ K ≫ OpenFam.proj _)
    (hG₁ : ∀ c, IsFactorizationAlgebra C (atVertex c ≫ G₁))
    (hG₂ : ∀ c, IsFactorizationAlgebra C (atVertex c ≫ G₂))
    (hre : ∀ (c : K _⦋0⦌) ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V),
      BoxTuple.keepsFlats S 𝒯 f.hom →
        IsCoCartesianEdge C.proj ((atVertex c ≫ G₁).app _ (selectionEdge f).1))
    (e : AreNaturallyEquivalentOver C.proj ((i.hom ≫ boxPartι L) ▷ K ≫ G₁)
      ((i.hom ≫ boxPartι L) ▷ K ≫ G₂)) : AreNaturallyEquivalentOver C.proj G₁ G₂ := by
  have hin : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  refine areNaturallyEquivalentOver_of_boxBasis hC hL honce h₁ h₂ hG₁ hG₂ hre ?_
  have h := e.precomp_of_quasicategory ((fullSubcomplexProdIso (IsBoxVertex L)).hom ≫ i.inv ▷ K)
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← HomologyTheories.fullSubcomplexProdIso_inv_ι, Iso.hom_inv_id_assoc] at h
  exact h

/-- **Algebras on the boxes of a basis extend to factorization algebras**, which invert the
inclusions of opens that are weak equivalences of levels. -/
theorem exists_factorizationAlgebra_of_boxBasis (E : W ⟶ C.total)
    (hE : E ≫ C.proj = i.hom ≫ boxPartι L ≫ OpenFam.proj _)
    (hsel : ∀ ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V), BoxTuple.IsSelection f.hom →
      IsCoCartesianEdge C.proj (E.app _ (i.inv.app _ (selectionEdge f))))
    (hre : ∀ ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V), BoxTuple.keepsFlats S 𝒯 f.hom →
      IsCoCartesianEdge C.proj (E.app _ (i.inv.app _ (selectionEdge f)))) :
    ∃ F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total, IsFactorizationAlgebra C F ∧
      (∀ {U V : Opens (Fin n → ℝ)} (h : U ≤ V),
        (∀ k, Canon.IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k)) →
          IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE
            ((BoxesIn.liftOpens.{u + 1} n).monotone h))))))) ∧
        AreNaturallyEquivalentOver C.proj ((i.hom ≫ boxPartι L) ≫ F) E := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  let K : SSet.{u + 1} := nerve (Discrete PUnit.{u + 2})
  have hv : ∀ c : K _⦋0⦌, atVertex c ≫ fst _ _ ≫ E = E := fun c => by
    rw [atVertex, lift_fst_assoc, Category.id_comp]
  obtain ⟨G, -, hG, e⟩ := exists_factorizationAlgebras_of_boxBasis (K := K) i hC hL honce
    (fst _ _ ≫ E) (by rw [Category.assoc, hE]) (fun c => by rwa [hv]) fun c => by rwa [hv]
  let c : K _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨⟩⟩
  refine ⟨atVertex c ≫ G, (hG c).1, (hG c).2, ?_⟩
  have h := e.precomp_of_quasicategory (atVertex c)
  rwa [hv] at h

/-- **Factorization algebras are determined on the boxes of a basis**, if one of them sends the
renumberings of boxes that keep flats to coCartesian edges. -/
theorem areNaturallyEquivalentOver_of_boxPartι
    {F F' : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total} (hF : IsFactorizationAlgebra C F)
    (hF' : IsFactorizationAlgebra C F')
    (hre : ∀ ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V), BoxTuple.keepsFlats S 𝒯 f.hom →
      IsCoCartesianEdge C.proj (F.app _ (selectionEdge f).1))
    (h : AreNaturallyEquivalentOver C.proj ((i.hom ≫ boxPartι L) ≫ F) ((i.hom ≫ boxPartι L) ≫ F')) :
    AreNaturallyEquivalentOver C.proj F F' := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  let K : SSet.{u + 1} := nerve (Discrete PUnit.{u + 2})
  let c₀ : K _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨⟩⟩
  have hv : ∀ (F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total) (c : K _⦋0⦌),
      atVertex c ≫ fst _ _ ≫ F = F := fun F c => by rw [atVertex, lift_fst_assoc, Category.id_comp]
  have e := h.precomp_of_quasicategory (fst W K)
  rw [← whiskerRight_fst_assoc, ← whiskerRight_fst_assoc] at e
  have h' := (areNaturallyEquivalentOver_of_boxPart (K := K) i hC hL honce
    (by rw [Category.assoc, hF.1.1]) (by rw [Category.assoc, hF'.1.1])
    (fun c => (hv F c).symm ▸ hF) (fun c => (hv F' c).symm ▸ hF')
    (fun c => (hv F c).symm ▸ hre) e).precomp_of_quasicategory
      (atVertex c₀)
  rwa [hv, hv] at h'

end FactorizationHomology

end
