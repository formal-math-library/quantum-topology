import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.FurtherTheory.BalancedTensorProduct.MonoidalFunctor
import Canon.Lemmas.FurtherTheory.ExternalProduct.BarMap
import Canon.Lemmas.FurtherTheory.ExternalProduct.FreeSheaves
import Canon.Lemmas.FurtherTheory.ExternalProduct.MonoidPairs
import Canon.Lemmas.FurtherTheory.ExternalProduct.Multiplication
import Canon.Lemmas.FurtherTheory.ExternalProduct.SheafPullback
import Canon.Lemmas.FurtherTheory.ExternalProduct.Uniqueness
import Canon.Lemmas.FurtherTheory.QCModule.Sides
import Canon.Lemmas.FurtherTheory.IntegralKernel.PointKernels
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.TensorExchange

/-!
# Tests of the external product
-/

noncomputable section

namespace FurtherTheory

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

/-- The multiplications of a monoidal infinity-category that the external product may use. -/
abbrev IsExternalProduct.Multiplication {E : SSet.{u}} (q : E ⟶ NDelta.{u} 1) : Type u :=
  {m : selfBar q ⟶ (deltaUnderlying 1 q : SSet.{u}) // IsBarMultiplication q m}

namespace ExternalProductTests

section Multiplication

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- **Every monoidal infinity-category has a multiplication.** -/
theorem nonempty_multiplication (hq : IsDeltaMonoidal 1 q) :
    Nonempty (IsExternalProduct.Multiplication q) :=
  (exists_isBarMultiplication hq).elim fun m hm => ⟨m, hm⟩

/-- **The multiplication is unique.** -/
theorem areNaturallyEquivalent_multiplication (m m' : IsExternalProduct.Multiplication q) :
    AreNaturallyEquivalent m.1 m'.1 := by
  obtain ⟨m, hm, T, e, hT, he, hme⟩ := m
  obtain ⟨m', hm', T', e', hT', he', hme'⟩ := m'
  have hq := hT.1
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_nDelta_one.{u}
  refine areNaturallyEquivalent_of_pairs (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor
    hq.reversedMonoidal hq.reversedMonoidal ⟨Category.id_comp _, fun _ he => he⟩) hm hm' ?_
  have := mono_ι_tensorHom_ι (deltaUnderlying 1 q) (deltaUnderlying 1 q)
  obtain rfl : e = e' :=
    (cancel_mono ((deltaUnderlying 1 q).ι ⊗ₘ (deltaUnderlying 1 q).ι)).1 (he.trans he'.symm)
  exact hme.trans (((FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct
    hT hT').comp_left e).trans hme'.symm)

/-- The objects of the bar construction `E ×_E E` over `[0]`. -/
abbrev selfPairs (q : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  fibre (barToBase q (pullback.fst (𝟙 E) (selfTensored.toOperad (reversedMonoidal q)))
    (pullback.fst (𝟙 E) (selfTensored.toOperad q))) (NDelta.pt fun _ => ⦋0⦌)

/-- The objects of `E` on which the two actions act. -/
abbrev selfEntries (q : E ⟶ NDelta.{u} 1) : selfPairs q ⟶ E ⊗ E :=
  (fibre _ _).ι ≫ CartesianMonoidalCategory.lift
    (pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _)
    (pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _)

open MonoidNerve in
/-- For a monoid, as a monoidal infinity-category with only identity morphisms, the multiplication
takes every pair of elements to their product, in this order. -/
theorem element_multiplication (M : Type u) [Monoid M]
    (m : IsExternalProduct.Multiplication (proj M)) (a b : M) :
    ∃ z, (selfEntries (proj M)).app (op ⦋0⦌) z = ((object M a).1, (object M b).1) ∧
      element M (m.1.app _ z.1) = a * b := by
  obtain ⟨m, -, T, e, hT, he, hm⟩ := m
  obtain ⟨e', he', hz⟩ := MonoidPairs.exists_pair M
  have := mono_ι_tensorHom_ι (deltaUnderlying 1 (proj M)) (deltaUnderlying 1 (proj M))
  obtain rfl : e = e' := (cancel_mono ((deltaUnderlying 1 (proj M)).ι ⊗ₘ
    (deltaUnderlying 1 (proj M)).ι)).1 (he.trans he'.symm)
  obtain ⟨z, hz⟩ := hz a b
  refine ⟨z, ((congrArg (((deltaUnderlying 1 (proj M)).ι ⊗ₘ (deltaUnderlying 1 (proj M)).ι).app _)
    hz).symm.trans (congrArg (fun s => s.app (op ⦋0⦌) z) he)).symm, ?_⟩
  refine (congrArg (element M) (Subtype.ext (app_eq_of_areNaturallyEquivalent M
    (hm.comp_right (deltaUnderlying 1 (proj M)).ι) z))).trans ?_
  exact (congrArg (fun v => element M (T.app (op ⦋0⦌) v)) hz).trans
    (MonoidPairs.element_tensor M hT a b)

end Multiplication

section Sheaves

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- The infinity-category of sheaves on a prestack. -/
abbrev sheaves (X : Prestack k) : SSet.{u + 1} := deltaUnderlying 1 (associativeMonoidal (qcProj X))

variable (f : X ⟶ Y) (g : Z ⟶ Y)

/-- The objects of the bar construction over `[0]`. -/
abbrev pairs : SSet.{u + 1} :=
  fibre (barToBase (associativeMonoidal (qcProj Y)) (qcRightModule f).hom (qcModule g).hom)
    (NDelta.pt fun _ => ⦋0⦌)

/-- They are pairs of a sheaf on `X` and a sheaf on `Z`. -/
theorem exists_entries : ∃ e : pairs f g ⟶ sheaves X ⊗ sheaves Z,
    e ≫ ((deltaUnderlying 1 _).ι ⊗ₘ (deltaUnderlying 1 _).ι) =
      (fibre _ _).ι ≫ CartesianMonoidalCategory.lift
        (pullback.fst _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _)
        (pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source _) ∧
    InfinityCat.IsEquivalence e := by
  have hX := isMonoidalFunctor_associativeFunctor_qcPullback f
  have hZ := isMonoidalFunctor_associativeFunctor_qcPullback g
  exact exists_isEquivalence_entries hX.1 hX.2.1 hZ.2.1 hX.2.2 hZ.2.2

/-- The two entries of a pair. -/
def entries : pairs f g ⟶ sheaves X ⊗ sheaves Z :=
  (exists_entries f g).choose

/-- **Any two maps of prestacks over a base have an external product.** -/
theorem exists_isExternalProduct : ∃ P, IsExternalProduct f g P := by
  obtain ⟨m, hm⟩ := nonempty_multiplication (isDeltaMonoidal_qc (fibreProduct f g))
  obtain ⟨-, -, K, hK, -⟩ := isEquivalence_constantPathsPullback f g
  have := quasicategory_qc (fibreProduct f g)
  refine ⟨K ≫ fibreProductPullback f g ≫ m, m, hm, ?_⟩
  simpa using (hK.comp_right (fibreProductPullback f g ≫ m)).symm

variable {f g} {P P' : pullback (qcRightModule f).hom (qcModule g).hom ⟶ sheaves (fibreProduct f g)}

/-- **The external product is unique.** -/
theorem areNaturallyEquivalent_of_isExternalProduct (h : IsExternalProduct f g P)
    (h' : IsExternalProduct f g P') : AreNaturallyEquivalent P P' := by
  obtain ⟨m, hm, e⟩ := h
  obtain ⟨m', hm', e'⟩ := h'
  have := quasicategory_qc (fibreProduct f g)
  exact areNaturallyEquivalent_of_comp_left (isEquivalence_constantPathsPullback f g) ((e.trans
    ((areNaturallyEquivalent_multiplication ⟨m, hm⟩ ⟨m', hm'⟩).comp_left _)).trans e'.symm)

/-- A functor that is naturally equivalent to an external product is one. -/
theorem isExternalProduct_of_areNaturallyEquivalent (h : IsExternalProduct f g P)
    (h' : AreNaturallyEquivalent P P') : IsExternalProduct f g P' := by
  obtain ⟨m, hm, e⟩ := h
  have := quasicategory_qc (fibreProduct f g)
  exact ⟨m, hm, (h'.symm.comp_left _).trans e⟩

/-- **The value on pairs.**  The external product of a sheaf on `X` and a sheaf on `Z` is the tensor
product of their pullbacks along the two projections. -/
theorem pairs_of_isExternalProduct (h : IsExternalProduct f g P) {T}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj (fibreProduct f g))) T) :
    AreNaturallyEquivalent ((fibre _ _).ι ≫ P) (entries f g ≫
      (sheafPullback (fibreProduct.fst f g) ⊗ₘ sheafPullback (fibreProduct.snd f g)) ≫ T) := by
  have hX := isMonoidalFunctor_associativeFunctor_qcPullback f
  obtain ⟨he, hee⟩ := (exists_entries f g).choose_spec
  have hp := isMonoidalFunctor_associativeFunctor_qcPullback (pathReplacement.proj g)
  obtain ⟨e', he', hee'⟩ := exists_isEquivalence_entries hX.1 hX.2.1 hp.2.1 hX.2.2 hp.2.2
  obtain ⟨m, ⟨-, T', e₁, hT', he₁, hm⟩, hP⟩ := h
  have hW := isMonoidalFunctor_associativeFunctor_qcPullback (fibreProduct.fst f g ≫ f)
  let J₀ := fibreMap (constantPathsPullback f g)
    (barMap_barToBase _ _ _ _ (Category.id_comp (associativeMonoidal (qcProj Y))))
    (NDelta.pt fun _ => ⦋0⦌)
  let L₀ := fibreMap (fibreProductPullback f g) (barMap_barToBase _ _ _ _ hW.2.2.1)
    (NDelta.pt fun _ => ⦋0⦌)
  have hid : fibreMap (𝟙 _) (Category.id_comp (associativeMonoidal (qcProj X)))
      (NDelta.corolla 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre _ _).ι, fibreMap, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]
  have hJ₀ : J₀ ≫ entries f g = e' ≫ (𝟙 _ ⊗ₘ sheafPullback (pathReplacement.incl g)) :=
    (fibreMap_barMap _ _ _ _ (Category.id_comp _) he' he).trans (by rw [hid]; rfl)
  have hL₀ : L₀ ≫ e₁ = e' ≫ (sheafPullback (fibreProduct.fst f g) ⊗ₘ
      sheafPullback (fibreProduct.toPathReplacement f g)) :=
    fibreMap_barMap _ _ _ _ hW.2.2.1 he' he₁
  have hJι : J₀ ≫ (fibre _ _).ι = (fibre _ _).ι ≫ constantPathsPullback f g := Subcomplex.lift_ι _ _
  have hLι : L₀ ≫ (fibre _ _).ι = (fibre _ _).ι ≫ fibreProductPullback f g := Subcomplex.lift_ι _ _
  have := quasicategory_qc (fibreProduct f g)
  have := quasicategory_qc X
  refine areNaturallyEquivalent_of_comp_left (J := J₀) (hee.of_comp_right (hJ₀ ▸ hee'.comp
    (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_identity _)
      (isEquivalence_sheafPullback_incl g)))) ?_
  have c₁ : AreNaturallyEquivalent (J₀ ≫ (fibre _ _).ι ≫ P) (L₀ ≫ (fibre _ _).ι ≫ m) :=
    (congrArg₂ AreNaturallyEquivalent
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) hJι).trans (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) hLι).trans (Category.assoc _ _ _)))).mpr
        (hP.comp_left _)
  refine c₁.trans ((hm.comp_left L₀).trans ?_)
  have c₂ := (((areNaturallyEquivalent_refl (sheafPullback (fibreProduct.fst f g))).tensorHom
    (sheafPullback_toPathReplacement f g)).comp_right T').comp_left e'
  have c₃ := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT'
    hT).comp_left (e' ≫ (sheafPullback (fibreProduct.fst f g) ⊗ₘ
      sheafPullback (pathReplacement.incl g) ≫ sheafPullback (fibreProduct.snd f g)))
  rw [Category.assoc, Category.assoc] at c₃
  have key : ∀ {K A B A' B' C : SSet.{u + 1}} (s : K ⟶ A ⊗ B) (i : B ⟶ B') (a : A ⟶ A')
      (b : B' ⟶ A') (t : A' ⊗ A' ⟶ C), (s ≫ (𝟙 A ⊗ₘ i)) ≫ (a ⊗ₘ b) ≫ t = s ≫ (a ⊗ₘ i ≫ b) ≫ t :=
    fun s i a b t => by
      rw [Category.assoc, ← Category.assoc (𝟙 _ ⊗ₘ i), tensorHom_comp_tensorHom, Category.id_comp]
  refine (congrArg₂ AreNaturallyEquivalent
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T') hL₀).trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ T) hJ₀).trans ?_))).mpr (c₂.trans c₃)
  exact key e' _ _ _ T

/-- **The external product is balanced** over the sheaves on `Y`: it inverts the coCartesian edges
of the bar construction. -/
theorem isInvertibleEdge_of_isExternalProduct (h : IsExternalProduct f g P) {e}
    (he : IsCoCartesianEdge (barToBase (associativeMonoidal (qcProj Y)) (qcRightModule f).hom
      (qcModule g).hom) e) : IsInvertibleEdge (Edge.mk' (P.app _ e)) := by
  obtain ⟨m, hm, hP⟩ := h
  have hX := isMonoidalFunctor_associativeFunctor_qcPullback f
  have hp := isMonoidalFunctor_associativeFunctor_qcPullback (pathReplacement.proj g)
  have hZ := isMonoidalFunctor_associativeFunctor_qcPullback g
  have hW := isMonoidalFunctor_associativeFunctor_qcPullback (fibreProduct.fst f g ≫ f)
  have hid : IsMonoidalFunctor (associativeMonoidal (qcProj (fibreProduct f g))) _ (𝟙 _) :=
    ⟨Category.id_comp _, fun _ he => he⟩
  have hc := isCoCartesianFibration_bar hX.1 hX.2.1 hp.2.1 hX.2.2 hp.2.2
  have hc' := isCoCartesianFibration_bar hX.1 hX.2.1 hZ.2.1 hX.2.2 hZ.2.2
  have := quasicategory_nDelta_one.{u + 1}
  have hJ := isEquivalence_constantPathsPullback f g
  obtain ⟨-, K, hK, h₁, h₂⟩ := hJ.isEquivalenceOver hc hc'
    (barMap_barToBase _ _ _ _ (Category.id_comp (associativeMonoidal (qcProj Y))))
  have := quasicategory_qc (fibreProduct f g)
  obtain ⟨_, _, -⟩ := id hJ
  have hKe : InfinityCat.IsEquivalence K := ⟨inferInstance, inferInstance, _,
    h₂.areNaturallyEquivalent.symm, h₁.areNaturallyEquivalent.symm⟩
  have e₁ : AreNaturallyEquivalent P (K ≫ fibreProductPullback f g ≫ m) := by
    have := h₂.areNaturallyEquivalent.comp_right P
    rw [Category.assoc, Category.id_comp] at this
    exact this.symm.trans (hP.comp_left K)
  refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map P) rfl
    ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent e₁ _).2 ?_)
  refine isInvertibleEdge_of_edge_eq ?_ (hm.1 _ (isCoCartesianEdge_barMap
    (isMonoidalFunctor_associativeFunctor_qcPullback (fibreProduct.fst f g)).2.2
    (isMonoidalFunctor_associativeFunctor_qcPullback (fibreProduct.toPathReplacement f g)).2.2
    ((associativeFunctor_qcPullback_comp rfl).trans (Category.comp_id _).symm)
    ((associativeFunctor_qcPullback_comp (fibreProduct.toPathReplacement_proj f g)).trans
      (Category.comp_id _).symm) hX.1 hW.2.1 hX.2.1 hW.2.1 hp.2.1 hW.2.1 hX.2.2 hid hp.2.2 hid
    hW.2.2 (isCoCartesianEdge_app_of_isEquivalence hKe hK he)))
  rfl

/-- **The value at a family of points.**  For maps `a : W ⟶ X` and `b : W ⟶ Z` over `Y`, the
external product pulled back to `W` is the tensor product of the pullbacks along `a` and `b`. -/
theorem pairs_comp_sheafPullback (h : IsExternalProduct f g P) {W : Prestack k} (a : W ⟶ X)
    (b : W ⟶ Z) (hab : a ≫ f = b ≫ g) {T}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj W)) T) :
    AreNaturallyEquivalent ((fibre _ _).ι ≫ P ≫ sheafPullback (fibreProduct.lift a b hab))
      (entries f g ≫ (sheafPullback a ⊗ₘ sheafPullback b) ≫ T) := by
  obtain ⟨T', hT'⟩ := (isDeltaMonoidal_qc (fibreProduct f g)).exists_isMonoidalProduct
  have := quasicategory_qc W
  have h₁ := (pairs_of_isExternalProduct h hT').comp_right
    (sheafPullback (fibreProduct.lift a b hab))
  have h₂ := (areNaturallyEquivalent_tensor_map
    (isMonoidalFunctor_associativeFunctor_qcPullback (fibreProduct.lift a b hab)).2.2 hT' hT
    (sheafPullback_ι _)).comp_left (entries f g ≫
      (sheafPullback (fibreProduct.fst f g) ⊗ₘ sheafPullback (fibreProduct.snd f g)))
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, ← sheafPullback_comp,
    fibreProduct.lift_fst, fibreProduct.lift_snd] at h₁ h₂
  exact h₁.trans h₂

/-- **Restriction to the diagonal.**  For two sheaves on `X`, the external product over `Y`, pulled
back along the diagonal, is their tensor product. -/
theorem pairs_comp_diagonal {P} (h : IsExternalProduct f f P) {T}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj X)) T) :
    AreNaturallyEquivalent ((fibre _ _).ι ≫ P ≫
      sheafPullback (fibreProduct.lift (𝟙 X) (𝟙 X) rfl)) (entries f f ≫ T) := by
  simpa [sheafPullback_id] using pairs_comp_sheafPullback h (𝟙 X) (𝟙 X) rfl hT

/-- Every pair of sheaves is one of the bar construction. -/
theorem exists_pair (a : (sheaves X) _⦋0⦌) (b : (sheaves Z) _⦋0⦌) :
    ∃ z, (sheaves X ⊗ sheaves Z).VertexIso ((entries f g).app _ z) (a, b) := by
  obtain ⟨-, -, -, K, -, hK⟩ := (exists_entries f g).choose_spec
  have := quasicategory_qc X
  have := quasicategory_qc Z
  have := quasicategory_tensorObj (sheaves X) (sheaves Z)
  exact ⟨K.app _ (a, b), ModuleObjects.vertexIso_app hK (a, b)⟩

/-- The free sheaf on a set. -/
def free (σ : Type u) (X : Prestack k) : (sheaves X) _⦋0⦌ :=
  (IntegralKernel.exists_freeKernel σ X).choose

/-- Pullback keeps free sheaves. -/
theorem sheafPullback_free (σ : Type u) (a : X ⟶ Y) :
    (sheafPullback a).app _ (free σ Y) = free σ X := by
  refine Subtype.ext (QCModule.eq_of_fst_eq (ρ := 𝟙 _) (Category.comp_id _) ?_ ?_)
  · exact (congrArg _ (congrArg (fun m => m.app (op ⦋0⦌) (free σ Y)) (sheafPullback_ι a))).trans
      ((QCModule.fst_pullbackFunctor a (IntegralKernel.exists_freeKernel σ Y).choose_spec).trans
        (IntegralKernel.exists_freeKernel σ X).choose_spec.symm)
  · exact ((vertex_mem_fibre_iff _ _ _).1 ((sheafPullback a).app _ (free σ Y)).2).trans
      ((vertex_mem_fibre_iff _ _ _).1 (free σ X).2).symm

/-- **The external product of free sheaves** on two sets is the free sheaf on the product. -/
theorem free_of_isExternalProduct (h : IsExternalProduct f g P) (σ τ : Type u) {z}
    (hz : (sheaves X ⊗ sheaves Z).VertexIso ((entries f g).app _ z) (free σ X, free τ Z)) :
    (sheaves (fibreProduct f g)).VertexIso (P.app _ z.1) (free (σ × τ) (fibreProduct f g)) := by
  obtain ⟨T, hT⟩ := (isDeltaMonoidal_qc (fibreProduct f g)).exists_isMonoidalProduct
  obtain ⟨-, _, _, -⟩ := (exists_entries f g).choose_spec
  have := quasicategory_qc (fibreProduct f g)
  obtain ⟨i₁⟩ := ModuleObjects.vertexIso_app (pairs_of_isExternalProduct h hT) z
  obtain ⟨i₂⟩ := nonempty_hoIso_map
    ((sheafPullback (fibreProduct.fst f g) ⊗ₘ sheafPullback (fibreProduct.snd f g)) ≫ T) hz
  obtain ⟨i₃⟩ := QCModule.vertexIso_tensor_freeSheaf hT
    (IntegralKernel.exists_freeKernel σ (fibreProduct f g)).choose_spec
    (IntegralKernel.exists_freeKernel τ (fibreProduct f g)).choose_spec
    (IntegralKernel.exists_freeKernel (σ × τ) (fibreProduct f g)).choose_spec
  refine ⟨i₁ ≪≫ i₂ ≪≫ eqToIso (congrArg hoObj (congrArg (T.app (op ⦋0⦌)) ?_)) ≪≫ i₃⟩
  exact Prod.ext (sheafPullback_free σ _) (sheafPullback_free τ _)

/-- **A constant functor is no external product**, as soon as there is a point over nonzero algebras
with values in `X` and `Z` that agree in `Y`. -/
theorem not_isExternalProduct_const [Nontrivial k] (a : point k ⟶ X) (b : point k ⟶ Z)
    (hab : a ≫ f = b ≫ g) (c) : ¬ IsExternalProduct f g (SSet.const c) := fun h => by
  have key : ∀ σ : Type u, (QC (point k) : SSet.{u + 1}).VertexIso (freeSheaf (σ × σ) (point k))
      ((associativeUnderlying (qcProj (point k))).app _
        ((sheafPullback (fibreProduct.lift a b hab)).app _ c)) := fun σ => by
    obtain ⟨z, hz⟩ := exists_pair (f := f) (g := g) (free σ X) (free σ Z)
    obtain ⟨i⟩ := nonempty_hoIso_map (sheafPullback (fibreProduct.lift a b hab) ≫
      associativeUnderlying (qcProj (point k))) (free_of_isExternalProduct h σ σ hz)
    refine ⟨eqToIso (congrArg hoObj ?_) ≪≫ i.symm ≪≫ eqToIso (congrArg hoObj ?_)⟩
    · refine Eq.trans ?_ (congrArg ((associativeUnderlying (qcProj (point k))).app _)
        (sheafPullback_free (σ × σ) (fibreProduct.lift a b hab)).symm)
      exact Subtype.ext (IntegralKernel.exists_freeKernel (σ × σ) (point k)).choose_spec.symm
    · exact congrArg ((sheafPullback (fibreProduct.lift a b hab) ≫
        associativeUnderlying (qcProj (point k))).app _) (SSet.const_app_vertex c z.1)
  obtain ⟨i₁⟩ := key PUnit
  obtain ⟨i₂⟩ := key PEmpty
  obtain ⟨j₁⟩ := QCModule.vertexIso_freeSheaf (Equiv.prodPUnit PUnit.{u + 1}) (point k)
  obtain ⟨j₂⟩ := QCModule.vertexIso_freeSheaf (Equiv.prodPEmpty PEmpty.{u + 1}) (point k)
  exact QCModule.not_vertexIso_freeSheaf ⟨j₁.symm ≪≫ i₁ ≪≫ i₂.symm ≪≫ j₂⟩

end Sheaves

end ExternalProductTests

end FurtherTheory

end
