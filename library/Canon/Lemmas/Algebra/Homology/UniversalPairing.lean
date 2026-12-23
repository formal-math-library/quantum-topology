import Canon.Lemmas.Homology.DerivedTensor
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Internal Homs of complexes

Let `K` be a complex in a monoidal category. For every complex `L`, let `G L` be a complex whose
term of degree `n` is the product of the internal Homs from `K.X p` to `L.X q` for `n + p = q`. If
the evaluation maps commute with the differentials, then `G` is right adjoint to the tensor product
with `K`. In the derived category, `G` computes the internal Hom to a K-injective complex of
injective objects.

## Main definitions and results

* `DerivedTensor.tensorRightAdjunction`: the adjunction.
* `DerivedTensor.nonempty_ihom_iso`: the internal Hom in the derived category.
-/

universe t w v u

open CategoryTheory HomologicalComplex Limits MonoidalCategory CochainComplex.HomComplex

noncomputable section

namespace DerivedTensor

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {H K L M : CochainComplex C ℤ} [HasTensor H K] [HasTensor M K]
  (e : ∀ n p q : ℤ, n + p = q → (H.X n ⊗ K.X p ⟶ L.X q))
  (he : ∀ (n p q : ℤ) (h : n + p = q), e n p q h ≫ L.d q (q + 1) =
    H.d n (n + 1) ▷ K.X p ≫ e (n + 1) p (q + 1) (by lia) +
      n.negOnePow • H.X n ◁ K.d p (p + 1) ≫ e n (p + 1) (q + 1) (by lia))

/-- The map from a tensor product of complexes with the components `e`. -/
def tensorDesc : HomologicalComplex.tensorObj H K ⟶ L where
  f q := mapBifunctorDesc fun n p h ↦ e n p q h
  comm' q _ h := by
    subst h
    refine mapBifunctor.hom_ext fun n p h ↦ ?_
    rw [ι_mapBifunctorDesc_assoc, ComplementaryLemmas.TensorComplexes.ι_tensorObj_d_assoc _ _ _ _ _ h,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
      ι_mapBifunctorDesc, ι_mapBifunctorDesc]
    exact he n p q h

/-- The components of a composition with a map from a tensor product. -/
theorem ι_tensorHom_tensorDesc (g : M ⟶ H) {n p q : ℤ} (h : n + p = q) :
    ιTensorObj M K n p q h ≫ (HomologicalComplex.tensorHom g (𝟙 K) ≫ tensorDesc e he).f q =
      g.f n ▷ K.X p ≫ e n p q h := by
  refine (ι_mapBifunctorMap_assoc g (𝟙 K) (curriedTensor C) _ n p q h _).trans ?_
  refine congrArg (g.f n ▷ K.X p ≫ ·) ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
    ((Category.id_comp _).trans ?_))
  exact ι_mapBifunctorDesc (F := curriedTensor C) (fun n p h ↦ e n p q h) n p h

/-- A map from a tensor product of complexes is universal if its components are so. -/
theorem bijective_tensorHom_tensorDesc
    (hu : ∀ (F : C) (n : ℤ), Function.Bijective fun (g : F ⟶ H.X n) (T : Triplet n) ↦
      g ▷ K.X T.p ≫ e n T.p T.q ((add_comm _ _).trans T.hpq)) :
    Function.Bijective fun g : M ⟶ H ↦
      HomologicalComplex.tensorHom g (𝟙 K) ≫ tensorDesc e he := by
  refine ⟨fun g g' hg ↦ ?_, fun f ↦ ?_⟩
  · ext n
    refine (hu _ n).1 (funext fun T ↦ ?_)
    exact (ι_tensorHom_tensorDesc e he g _).symm.trans ((congrArg (fun f ↦
      ιTensorObj M K n T.p T.q _ ≫ f.f T.q) hg).trans (ι_tensorHom_tensorDesc e he g' _))
  · choose g hg using fun n ↦ (hu (M.X n) n).2 fun T ↦
      ιTensorObj M K n T.p T.q ((add_comm _ _).trans T.hpq) ≫ f.f T.q
    have hg {n p q : ℤ} (h : n + p = q) :
        g n ▷ K.X p ≫ e n p q h = ιTensorObj M K n p q h ≫ f.f q :=
      congrFun (hg n) ⟨p, q, (add_comm _ _).trans h⟩
    refine ⟨⟨g, ?_⟩, HomologicalComplex.Hom.ext (funext fun q ↦ mapBifunctor.hom_ext fun n p h ↦
      (ι_tensorHom_tensorDesc e he _ _).trans (hg _))⟩
    rintro n _ rfl
    refine (hu _ (n + 1)).1 (funext fun ⟨p, q, h⟩ ↦ ?_)
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by lia⟩
    have h : n + p = q := by lia
    have h₁ := he n p q h
    have h₂ := f.comm q (q + 1)
    dsimp only
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hg,
      ← sub_eq_iff_eq_add.2 h₁, Preadditive.comp_sub, reassoc_of% hg h, Linear.comp_units_smul,
      ← whisker_exchange_assoc, hg, h₂,
      ComplementaryLemmas.TensorComplexes.ι_tensorObj_d_assoc _ _ _ _ _ h, Preadditive.add_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, add_sub_cancel_right]

end

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [HasColimitsOfSize.{0, 0} C] {K : CochainComplex C ℤ}

attribute [local instance] complexMonoidal complexSymmetric

/-- A functor `G` of complexes is right adjoint to the tensor product with `K`, if its terms are the
products of the internal Homs. -/
def tensorRightAdjunction (G : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (e : ∀ (L : CochainComplex C ℤ) (n p q : ℤ), n + p = q → ((G.obj L).X n ⊗ K.X p ⟶ L.X q))
    (he : ∀ (L : CochainComplex C ℤ) (n p q : ℤ) (h : n + p = q), e L n p q h ≫ L.d q (q + 1) =
      (G.obj L).d n (n + 1) ▷ K.X p ≫ e L (n + 1) p (q + 1) (by lia) +
        n.negOnePow • (G.obj L).X n ◁ K.d p (p + 1) ≫ e L n (p + 1) (q + 1) (by lia))
    (he' : ∀ {L L' : CochainComplex C ℤ} (g : L ⟶ L') {n p q : ℤ} (h : n + p = q),
      (G.map g).f n ▷ K.X p ≫ e L' n p q h = e L n p q h ≫ g.f q)
    (hu : ∀ (L : CochainComplex C ℤ) (F : C) (n : ℤ), Function.Bijective
      fun (g : F ⟶ (G.obj L).X n) (T : Triplet n) ↦
        g ▷ K.X T.p ≫ e L n T.p T.q ((add_comm _ _).trans T.hpq)) :
    tensorRight K ⊣ G :=
  .mkOfHomEquiv
    { homEquiv M L := (Equiv.ofBijective (fun g : M ⟶ G.obj L ↦ g ▷ K ≫ tensorDesc (e L) (he L))
        (bijective_tensorHom_tensorDesc (e L) (he L) (hu L))).symm
      homEquiv_naturality_left_symm f g := by
        exact (congrArg (· ≫ _) (comp_whiskerRight f g K)).trans (Category.assoc _ _ _)
      homEquiv_naturality_right {M L L'} f g := by
        let E := Equiv.ofBijective (fun g : M ⟶ G.obj L ↦ g ▷ K ≫ tensorDesc (e L) (he L))
          (bijective_tensorHom_tensorDesc (e L) (he L) (hu L))
        have h₁ : G.map g ▷ K ≫ tensorDesc (e L') (he L') = tensorDesc (e L) (he L) ≫ g :=
          HomologicalComplex.Hom.ext (funext fun q ↦ mapBifunctor.hom_ext fun n p h ↦
            (ι_tensorHom_tensorDesc (e L') (he L') _ h).trans ((he' g h).trans
              (ι_mapBifunctorDesc_assoc (F := curriedTensor C) (fun n p h ↦ e L n p q h) n p h
                (g.f q)).symm))
        refine (Equiv.symm_apply_eq _).2 (Eq.symm ?_)
        refine (congrArg (· ≫ _) (comp_whiskerRight (E.symm f) (G.map g) K)).trans
          ((Category.assoc _ _ _).trans ((congrArg (E.symm f ▷ K ≫ ·) h₁).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (E.apply_symm_apply f))))) }

variable [IsGrothendieckAbelian.{t} C] [∀ X : C, PreservesColimitsOfSize.{t, t} (tensorRight X)]
  [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]
  [∀ X : C, (tensorRight X).PreservesMonomorphisms]

attribute [local instance] monoidalCategory symmetricCategory braidedQ

open DerivedCategory

/-- A right adjoint of the tensor product with a complex computes the internal Hom of the derived
category to a K-injective complex of injective objects. -/
theorem nonempty_ihom_iso [MonoidalClosed (DerivedCategory C)]
    {G : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (adj : tensorRight K ⊣ G)
    {I : CochainComplex C ℤ} [I.IsKInjective] (hI : ∀ n, Injective (I.X n)) :
    Nonempty (Q.obj (G.obj I) ≅ (ihom (Q.obj K)).obj (Q.obj I)) := by
  let := complexClosed.{t} C
  let e : G ≅ ihom K := (adj.ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight K).symm).rightAdjointUniq (ihom.adjunction K)
  let f : Q.obj ((ihom K).obj I) ⟶ (ihom (Q.obj K)).obj (Q.obj I) :=
    MonoidalClosed.curry (Functor.LaxMonoidal.μ Q K _ ≫ Q.map ((ihom.ev K).app I))
  have : IsIso f := isIso_of_yoneda_map_bijective _ fun N ↦
    (congrArg Function.Bijective (funext fun g ↦ MonoidalClosed.curry_natural_left g _)).mp
      (((ihom.adjunction _).homEquiv _ _).bijective.comp (bijective_comp_ev K hI N))
  exact ⟨Q.mapIso (e.app I) ≪≫ asIso f⟩

end DerivedTensor
