import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.FunctorClasses
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.PowersSegal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# A map of two variables that classifies bifunctors

Let `π : C × D ⟶ M` over the smash product send pairs of coCartesian edges to coCartesian edges.
If for every symmetric monoidal target every bifunctor is, up to equivalence, the restriction
along `π` of a symmetric monoidal functor, and two such functors with equivalent restrictions are
equivalent, then restriction along `π` is an equivalence from symmetric monoidal functors to
bifunctors: apply the hypotheses to the powers of the target by the two sides (Lurie, *Higher
algebra*, 2.2.5.3).

## Main results

* `FieldTheoryResults.DefectTriple.exists_funTensor_restrict`
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C D M V K : SSet.{u}} {r : C ⟶ NFin.{u}} {p : D ⟶ NFin.{u}} {m : M ⟶ NFin.{u}}
  {q : V ⟶ NFin.{u}}

/-- The restriction at a vertex of the parameters is evaluation at the degenerate edge there. -/
theorem slice_app_one {X : SSet.{u}} (G : X ⊗ K ⟶ V) (k : K _⦋0⦌) (e : X _⦋1⦌) :
    (lift (𝟙 X) (SSet.const k) ≫ G).app _ e = G.app _ (e, K.σ 0 k) :=
  congrArg (fun z => G.app (op ⦋1⦌) (e, z))
    (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _))

/-- The evaluation on all maps over `c` satisfying `P` lies over `c`. -/
theorem uncurry_ι_functorsOver_comp {X : SSet.{u}} (c : X ⟶ NFin.{u}) (P : (X ⟶ V) → Prop) :
    MonoidalClosed.uncurry (functorsOver c q P).ι ≫ q = fst _ _ ≫ c := by
  simpa using uncurry_functorsOver_comp (𝟙 (functorsOver c q P : SSet.{u}))

/-- The restrictions of the evaluation on all maps over `c` satisfying `P` satisfy it. -/
theorem functorsOver_ι_slice {X : SSet.{u}} (c : X ⟶ NFin.{u}) (P : (X ⟶ V) → Prop)
    (l : (functorsOver c q P : SSet.{u}) _⦋0⦌) :
    P (lift (𝟙 X) (SSet.const l) ≫ MonoidalClosed.uncurry (functorsOver c q P).ι) := by
  simpa using functorsOver_slice (𝟙 (functorsOver c q P : SSet.{u})) l

/-- A map of two variables over `c` is a map to the power by the parameters, whose value at an
edge is coCartesian where all the values of the map are. -/
theorem exists_powers_family (hq : IsCoCartesianFibration q) {X : SSet.{u}} (c : X ⟶ NFin.{u})
    (G : X ⊗ K ⟶ V) (hG : G ≫ q = fst _ _ ≫ c) :
    ∃ F : X ⟶ powers q (snd K NFin.{u}), F ≫ powers.proj q (snd K NFin.{u}) = c ∧
      K ◁ F ≫ powers.eval q (snd K NFin.{u}) = (β_ K X).hom ≫ G ∧
      ∀ e, (∀ k : K _⦋0⦌, IsCoCartesianEdge q (G.app _ (e, K.σ 0 k))) →
        IsCoCartesianEdge (powers.proj q (snd K NFin.{u})) (F.app _ e) := by
  obtain ⟨F, hc, he⟩ := exists_powers_hom q (snd K NFin.{u}) c ((β_ K X).hom ≫ G)
    (by rw [Category.assoc, hG, braiding_hom_fst_assoc, whiskerLeft_snd])
  exact ⟨F, hc, he, fun e h => isCoCartesianEdge_powers hq fun k =>
    (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌))
      ((K.σ 0 k, e) : (K ⊗ X : SSet.{u}) _⦋1⦌))).mpr (h k)⟩

/-- Bifunctors with parameters extend when bifunctors extend. -/
theorem exists_extension [Quasicategory K] [IsSymmetricMonoidal q] (π : C ⊗ D ⟶ M)
    (hsurj : ∀ {W : SSet.{u}} (q' : W ⟶ NFin.{u}) [IsSymmetricMonoidal q'] (b : C ⊗ D ⟶ W),
      b ≫ q' = smashProj r p →
      (∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q' (b.app (op ⦋1⦌) (e, e'))) →
      ∃ F : M ⟶ W, IsSymMonFunctor m q' F ∧ AreNaturallyEquivalentOver q' (π ≫ F) b)
    (b : (C ⊗ D) ⊗ K ⟶ V) (hb : b ≫ q = fst _ _ ≫ smashProj r p)
    (hbc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      ∀ k : K _⦋0⦌, IsCoCartesianEdge q (b.app (op ⦋1⦌) ((e, e'), K.σ 0 k))) :
    ∃ G : M ⊗ K ⟶ V, G ≫ q = fst _ _ ≫ m ∧
      (∀ k e, IsCoCartesianEdge m e → IsCoCartesianEdge q (G.app _ (e, K.σ 0 k))) ∧
      AreNaturallyEquivalentOver q (π ▷ K ≫ G) b := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have := isSymmetricMonoidal_powers (q := q) (β := snd K NFin.{u}) inferInstance
    isPartitionFamily_snd
  obtain ⟨b', hb₁, hb₂, hb₃⟩ := exists_powers_family hq (smashProj r p) b hb
  obtain ⟨F, hF, hFb⟩ := hsurj _ b' hb₁ fun e e' he he' => hb₃ _ (hbc e e' he he')
  refine ⟨(β_ M K).hom ≫ K ◁ F ≫ powers.eval q (snd K NFin.{u}), ?_,
    fun k e he => (isCoCartesianEdge_powers_iff hq _).1 (hF.2 e he) k, ?_⟩
  · rw [Category.assoc, Category.assoc, powers.eval_comp, ← whiskerLeft_comp_assoc, hF.1,
      whiskerLeft_snd, braiding_hom_snd_assoc]
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (β_ (C ⊗ D) K).hom
      (areNaturallyEquivalentOver_eval hFb)
    rwa [hb₂, SymmetricCategory.symmetry_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc] at h

/-- Extensions with parameters are unique when extensions are. -/
theorem areNaturallyEquivalentOver_extension [Quasicategory K] [IsSymmetricMonoidal q]
    (π : C ⊗ D ⟶ M)
    (hinj : ∀ {W : SSet.{u}} (q' : W ⟶ NFin.{u}) [IsSymmetricMonoidal q'] (F F' : M ⟶ W),
      IsSymMonFunctor m q' F → IsSymMonFunctor m q' F' →
      AreNaturallyEquivalentOver q' (π ≫ F) (π ≫ F') → AreNaturallyEquivalentOver q' F F')
    (G G' : M ⊗ K ⟶ V) (hG : G ≫ q = fst _ _ ≫ m) (hG' : G' ≫ q = fst _ _ ≫ m)
    (hGc : ∀ k e, IsCoCartesianEdge m e → IsCoCartesianEdge q (G.app _ (e, K.σ 0 k)))
    (hGc' : ∀ k e, IsCoCartesianEdge m e → IsCoCartesianEdge q (G'.app _ (e, K.σ 0 k)))
    (h : AreNaturallyEquivalentOver q (π ▷ K ≫ G) (π ▷ K ≫ G')) :
    AreNaturallyEquivalentOver q G G' := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have := isSymmetricMonoidal_powers (q := q) (β := snd K NFin.{u}) inferInstance
    isPartitionFamily_snd
  obtain ⟨F, hF, he, hFc⟩ := exists_powers_family hq m G hG
  obtain ⟨F', hF', he', hFc'⟩ := exists_powers_family hq m G' hG'
  have hb := areNaturallyEquivalentOver_of_eval (h := π ≫ F) (h' := π ≫ F') hq
    (by rw [Category.assoc, Category.assoc, hF, hF'])
    (by
      rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, he, he',
        BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h)
  have hFF' := hinj _ F F' ⟨hF, fun e hec => hFc e fun k => hGc k e hec⟩
    ⟨hF', fun e hec => hFc' e fun k => hGc' k e hec⟩ hb
  have hfin := CatTransfer.areNaturallyEquivalentOver_comp_left (β_ M K).hom
    (areNaturallyEquivalentOver_eval hFF')
  rwa [he, he', SymmetricCategory.symmetry_assoc, SymmetricCategory.symmetry_assoc] at hfin

/-- The evaluation on all functors sends a coCartesian edge at a functor to a coCartesian edge. -/
theorem isCoCartesianEdge_uncurry_funTensor {L : SSet.{u}} (φ : L ⟶ (FunTensor m q : SSet.{u}))
    (l : L _⦋0⦌) (e : M _⦋1⦌) (he : IsCoCartesianEdge m e) :
    IsCoCartesianEdge q
      ((MonoidalClosed.uncurry (φ ≫ (FunTensor m q).ι)).app _ (e, L.σ 0 l)) := by
  have h : IsSymMonFunctor m q (lift (𝟙 M) (SSet.const l) ≫
      MonoidalClosed.uncurry (φ ≫ (FunTensor m q).ι)) :=
    functorsOver_slice (P := IsSymMonFunctor m q) φ l
  exact (congrArg (IsCoCartesianEdge q) (slice_app_one _ l e)).mp (h.2 e he)

/-- Restriction along a map over the smash product which sends pairs of coCartesian edges to
coCartesian edges. -/
theorem exists_funTensor_restrict (π : C ⊗ D ⟶ M) (hπ : π ≫ m = smashProj r p)
    (hπc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      IsCoCartesianEdge m (π.app (op ⦋1⦌) (e, e'))) :
    ∃ E : (FunTensor m q : SSet.{u}) ⟶ FunBitensor r p q,
      E ≫ (FunBitensor r p q).ι = (FunTensor m q).ι ≫ (MonoidalClosed.pre π).app V := by
  obtain ⟨E, hE⟩ := exists_functorsOver_hom (c := smashProj r p) (q := q)
    (P := fun b => ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (π ▷ _ ≫ MonoidalClosed.uncurry (FunTensor m q).ι)
    (by
      have h : MonoidalClosed.uncurry (FunTensor m q).ι ≫ q = fst _ _ ≫ m :=
        uncurry_ι_functorsOver_comp m (IsSymMonFunctor m q)
      rw [Category.assoc, h, whiskerRight_fst_assoc, hπ])
    fun F e e' he he' => by
      have h := isCoCartesianEdge_uncurry_funTensor (q := q) (𝟙 (FunTensor m q : SSet.{u})) F _
        (hπc e e' he he')
      rw [Category.id_comp] at h
      exact (congrArg (IsCoCartesianEdge q) (slice_app_one
        (π ▷ (FunTensor m q : SSet.{u}) ≫ MonoidalClosed.uncurry (FunTensor m q).ι) F
        ((e, e') : (C ⊗ D : SSet.{u}) _⦋1⦌))).mpr h
  exact ⟨E, MonoidalClosed.uncurry_injective
    (hE.trans (MonoidalClosed.uncurry_pre_app V (FunTensor m q).ι π).symm)⟩

/-- The evaluation on all bifunctors lies over the smash product. -/
theorem uncurry_ι_funBitensor_comp :
    MonoidalClosed.uncurry (FunBitensor r p q).ι ≫ q = fst _ _ ≫ smashProj r p :=
  uncurry_ι_functorsOver_comp (smashProj r p) fun b : C ⊗ D ⟶ V => ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌),
    IsCoCartesianEdge r e → IsCoCartesianEdge p e' → IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e'))

/-- The evaluation on all bifunctors sends a pair of coCartesian edges at a bifunctor to a
coCartesian edge. -/
theorem isCoCartesianEdge_uncurry_funBitensor (e : C _⦋1⦌) (e' : D _⦋1⦌)
    (he : IsCoCartesianEdge r e) (he' : IsCoCartesianEdge p e')
    (o : (FunBitensor r p q : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((MonoidalClosed.uncurry (FunBitensor r p q).ι).app _
      ((e, e'), (FunBitensor r p q : SSet.{u}).σ 0 o)) :=
  (congrArg (IsCoCartesianEdge q) (slice_app_one (MonoidalClosed.uncurry (FunBitensor r p q).ι) o
    ((e, e') : (C ⊗ D : SSet.{u}) _⦋1⦌))).mp
    (functorsOver_ι_slice (smashProj r p) (fun b : C ⊗ D ⟶ V => ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌),
      IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e'))) o e e' he he')

/-- Families of bifunctors with naturally equivalent values are naturally equivalent. -/
theorem areNaturallyEquivalent_funBitensor [InnerFibration q] [Quasicategory V] {L : SSet.{u}}
    {φ ψ : L ⟶ (FunBitensor r p q : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (MonoidalClosed.uncurry (φ ≫ (FunBitensor r p q).ι))
      (MonoidalClosed.uncurry (ψ ≫ (FunBitensor r p q).ι))) : AreNaturallyEquivalent φ ψ :=
  areNaturallyEquivalent_of_uncurry (c := smashProj r p) (P := fun b : C ⊗ D ⟶ V =>
    ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌), IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e'))) h

/-- **Restriction along a map that classifies bifunctors is an equivalence.** -/
theorem exists_isEquivalence_restrict [IsSymmetricMonoidal q] (π : C ⊗ D ⟶ M)
    (hπ : π ≫ m = smashProj r p)
    (hπc : ∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      IsCoCartesianEdge m (π.app (op ⦋1⦌) (e, e')))
    (hsurj : ∀ {W : SSet.{u}} (q' : W ⟶ NFin.{u}) [IsSymmetricMonoidal q'] (b : C ⊗ D ⟶ W),
      b ≫ q' = smashProj r p →
      (∀ e e', IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q' (b.app (op ⦋1⦌) (e, e'))) →
      ∃ F : M ⟶ W, IsSymMonFunctor m q' F ∧ AreNaturallyEquivalentOver q' (π ≫ F) b)
    (hinj : ∀ {W : SSet.{u}} (q' : W ⟶ NFin.{u}) [IsSymmetricMonoidal q'] (F F' : M ⟶ W),
      IsSymMonFunctor m q' F → IsSymMonFunctor m q' F' →
      AreNaturallyEquivalentOver q' (π ≫ F) (π ≫ F') → AreNaturallyEquivalentOver q' F F') :
    ∃ E : (FunTensor m q : SSet.{u}) ⟶ FunBitensor r p q, IsEquivalence E ∧
      E ≫ (FunBitensor r p q).ι = (FunTensor m q).ι ≫ (MonoidalClosed.pre π).app V := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (FunTensor m q : SSet.{u}) := quasicategory_funTensor m q
  have : Quasicategory (FunBitensor r p q : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  obtain ⟨E, hE⟩ := exists_funTensor_restrict (q := q) π hπ hπc
  obtain ⟨G, hG, hGc, hGb⟩ := exists_extension (K := (FunBitensor r p q : SSet.{u})) π hsurj
    (MonoidalClosed.uncurry (FunBitensor r p q).ι) uncurry_ι_funBitensor_comp
    isCoCartesianEdge_uncurry_funBitensor
  obtain ⟨S, hS⟩ : ∃ S : (FunBitensor r p q : SSet.{u}) ⟶ (FunTensor m q : SSet.{u}),
      MonoidalClosed.uncurry (S ≫ (FunTensor m q).ι) = G :=
    exists_functorsOver_hom (c := m) (q := q) (P := IsSymMonFunctor m q) G hG
    fun o => ⟨by rw [Category.assoc, hG, lift_fst_assoc, Category.id_comp],
      fun e he => (congrArg (IsCoCartesianEdge q) (slice_app_one G o e)).mpr (hGc o e he)⟩
  have hval : ∀ {L : SSet.{u}} (φ : L ⟶ (FunTensor m q : SSet.{u})),
      MonoidalClosed.uncurry ((φ ≫ E) ≫ (FunBitensor r p q).ι) =
        π ▷ L ≫ MonoidalClosed.uncurry (φ ≫ (FunTensor m q).ι) := fun φ => by
    rw [Category.assoc, hE, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  have hSE : AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry ((S ≫ E) ≫ (FunBitensor r p q).ι))
      (MonoidalClosed.uncurry (FunBitensor r p q).ι) := by
    rw [hval]
    exact hS.symm ▸ hGb
  have hES := areNaturallyEquivalentOver_extension π hinj
    (MonoidalClosed.uncurry ((E ≫ S) ≫ (FunTensor m q).ι))
    (MonoidalClosed.uncurry (𝟙 _ ≫ (FunTensor m q).ι))
    (uncurry_functorsOver_comp _) (uncurry_functorsOver_comp _)
    (fun k e he => isCoCartesianEdge_uncurry_funTensor _ k e he)
    (fun k e he => isCoCartesianEdge_uncurry_funTensor _ k e he)
    (by
      rw [← hval, ← hval, Category.assoc E S, Category.assoc E (S ≫ E),
        MonoidalClosed.uncurry_natural_left, Category.id_comp, MonoidalClosed.uncurry_natural_left]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _ hSE)
  refine ⟨E, ⟨inferInstance, inferInstance, S,
    areNaturallyEquivalent_of_uncurry (c := m) (P := IsSymMonFunctor m q)
      (CatTransfer.areNaturallyEquivalentOver_symm hq hES),
    areNaturallyEquivalent_funBitensor ?_⟩, hE⟩
  rw [Category.id_comp]
  exact hSE

end FieldTheoryResults.DefectTriple

end
