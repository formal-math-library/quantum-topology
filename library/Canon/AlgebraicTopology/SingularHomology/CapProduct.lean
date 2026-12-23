import Canon.AlgebraicTopology.SingularHomology.CrossProduct
import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative


universe u

noncomputable section

open CategoryTheory Limits Simplicial

namespace SSet


@[simp]
lemma isColimitChainComplexXCofan_desc_apply {R : Type u} [CommRing R] (Z : SSet.{u}) (n : ℕ)
    {T : ModuleCat.{u} R} (F : Z _⦋n⦌ → (ModuleCat.of R R ⟶ T)) (τ : Z _⦋n⦌) :
    (Cofan.IsColimit.desc (Z.isColimitChainComplexXCofan (ModuleCat.of R R) n) F).hom
      ((Z.ιChainComplex (R := ModuleCat.of R R) τ).hom 1) = (F τ).hom 1 :=
  congrArg (fun g => ModuleCat.Hom.hom g 1) (Cofan.IsColimit.fac _ F τ)

end SSet

namespace TopCat


variable (R : Type u) [CommRing R]

def capProductSimplex (X : TopCat.{u}) (ℓ m : ℕ) (σ : (toSSet.obj X) _⦋ℓ + m⦌) :
    (singularCochainComplex R (ModuleCat.of R R) X).X ℓ →ₗ[R]
      ((singularChainComplex R).obj X).X m where
  toFun φ := ModuleCat.Hom.hom φ (simplexChain R
      ((toSSet.obj X).map (SimplexCategory.subinterval (n := ℓ + m) 0 ℓ (by omega)).op σ)) •
    simplexChain R ((toSSet.obj X).map (SimplexCategory.subinterval (n := ℓ + m) ℓ m le_rfl).op σ)
  map_add' φ ψ := by rw [← add_smul]; rfl
  map_smul' r φ := by rw [RingHom.id_apply, smul_smul]; rfl

def capProduct (X : TopCat.{u}) (ℓ m : ℕ) :
    ((singularChainComplex R).obj X).X (ℓ + m) →ₗ[R]
      (singularCochainComplex R (ModuleCat.of R R) X).X ℓ →ₗ[R]
        ((singularChainComplex R).obj X).X m :=
  (Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) (ℓ + m))
    fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (capProductSimplex R X ℓ m σ))).hom

end TopCat

namespace ChainComplex

variable {R : Type u} [CommRing R]

def IsInducedCapPairing {C E : ChainComplex (ModuleCat.{u} R) ℕ}
    {D : CochainComplex (ModuleCat.{u} R) ℕ} {ℓ m : ℕ} (κ : C.X (ℓ + m) →ₗ[R] D.X ℓ →ₗ[R] E.X m)
    (c : C.homology (ℓ + m) →ₗ[R] D.homology ℓ →ₗ[R] E.homology m) : Prop :=
  ∀ (z : C.cycles (ℓ + m)) (φ : D.cycles ℓ) (w : E.cycles m),
    (E.iCycles m).hom w = κ ((C.iCycles (ℓ + m)).hom z) ((D.iCycles ℓ).hom φ) →
      c ((C.homologyπ (ℓ + m)).hom z) ((D.homologyπ ℓ).hom φ) = (E.homologyπ m).hom w

end ChainComplex

namespace TopPair


variable (R : Type u) [CommRing R] (P : TopPair.{u})

def capProduct (ℓ m : ℕ) :
    (singularChainComplex R P).X (ℓ + m) →ₗ[R]
      (TopCat.singularCochainComplex R (ModuleCat.of R R) P.fst).X ℓ →ₗ[R]
        (singularChainComplex R P).X m :=
  (Cofork.IsColimit.desc (isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval _ _ (ℓ + m)) ((TopCat.singularChainComplex R).map P.map))
    (ModuleCat.ofHom ((TopCat.capProduct R P.fst ℓ m).compr₂
      ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f m).hom)) (by
    have hC : ∀ {n} (τ : (TopCat.toSSet.obj P.snd) _⦋n⦌),
        (((TopCat.singularChainComplex R).map P.map).f n).hom (TopCat.simplexChain R τ) =
          TopCat.simplexChain R ((TopCat.toSSet.map P.map).app _ τ) := fun τ =>
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := τ) ..)
    have hZ : ∀ {n} x, ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n).hom
        ((((TopCat.singularChainComplex R).map P.map).f n).hom x) = 0 := fun x =>
      congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g _) x)
        (cokernel.condition ((TopCat.singularChainComplex R).map P.map))
    refine Eq.trans ?_ zero_comp.symm
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj P.snd) (R := ModuleCat.of R R)
      fun σ => ?_
    refine Eq.trans ?_ comp_zero.symm
    refine ModuleCat.hom_ext (LinearMap.ext_ring (LinearMap.ext fun φ => ?_))
    change ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f m).hom
      (TopCat.capProduct R P.fst ℓ m ((((TopCat.singularChainComplex R).map P.map).f
        (ℓ + m)).hom (TopCat.simplexChain R σ)) φ) = 0
    rw [hC, TopCat.capProduct]
    erw [SSet.isColimitChainComplexXCofan_desc_apply]
    have key : ∀ (a : R) (θ : ⦋m⦌ ⟶ ⦋ℓ + m⦌),
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f m).hom (a • TopCat.simplexChain
          R ((TopCat.toSSet.obj P.fst).map θ.op ((TopCat.toSSet.map P.map).app _ σ))) = 0 := by
      intro a θ
      rw [LinearMap.map_smul]
      change a • ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f m).hom
        (TopCat.simplexChain R ((TopCat.toSSet.map P.map).app _
          ((TopCat.toSSet.obj P.snd).map θ.op σ))) = 0
      rw [← hC, hZ, smul_zero]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
    exact key _ _)).hom

def relCapProduct (ℓ m : ℕ) :
    (singularChainComplex R P).X (ℓ + m) →ₗ[R]
      (singularCochainComplex R (ModuleCat.of R R) P).X ℓ →ₗ[R]
        ((TopCat.singularChainComplex R).obj P.fst).X m :=
  (Cofork.IsColimit.desc (isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval _ _ (ℓ + m)) ((TopCat.singularChainComplex R).map P.map))
    (ModuleCat.ofHom ((TopCat.capProduct R P.fst ℓ m).compl₂ (Linear.leftComp R
      (ModuleCat.of R R) ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ)))) (by
    have hC : ∀ {n} (τ : (TopCat.toSSet.obj P.snd) _⦋n⦌),
        (((TopCat.singularChainComplex R).map P.map).f n).hom (TopCat.simplexChain R τ) =
          TopCat.simplexChain R ((TopCat.toSSet.map P.map).app _ τ) := fun τ =>
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := τ) ..)
    have hZ : ∀ {n} x, ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n).hom
        ((((TopCat.singularChainComplex R).map P.map).f n).hom x) = 0 := fun x =>
      congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g _) x)
        (cokernel.condition ((TopCat.singularChainComplex R).map P.map))
    refine Eq.trans ?_ zero_comp.symm
    refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj P.snd) (R := ModuleCat.of R R)
      fun σ => ?_
    refine Eq.trans ?_ comp_zero.symm
    refine ModuleCat.hom_ext (LinearMap.ext_ring (LinearMap.ext fun φ => ?_))
    change TopCat.capProduct R P.fst ℓ m ((((TopCat.singularChainComplex R).map P.map).f
      (ℓ + m)).hom (TopCat.simplexChain R σ))
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ ≫ φ) = 0
    rw [hC, TopCat.capProduct]
    erw [SSet.isColimitChainComplexXCofan_desc_apply]
    have hv : ∀ θ : ⦋ℓ⦌ ⟶ ⦋ℓ + m⦌, ModuleCat.Hom.hom
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ ≫ φ) (TopCat.simplexChain R
          ((TopCat.toSSet.obj P.fst).map θ.op ((TopCat.toSSet.map P.map).app _ σ))) = 0 := by
      intro θ
      change ModuleCat.Hom.hom φ (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ).hom
        (TopCat.simplexChain R ((TopCat.toSSet.map P.map).app _
          ((TopCat.toSSet.obj P.snd).map θ.op σ)))) = 0
      rw [← hC, hZ, map_zero]
    have key : ∀ (θ : ⦋ℓ⦌ ⟶ ⦋ℓ + m⦌) (y : ((TopCat.singularChainComplex R).obj P.fst).X m),
        ModuleCat.Hom.hom ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f ℓ ≫ φ)
          (TopCat.simplexChain R ((TopCat.toSSet.obj P.fst).map θ.op
            ((TopCat.toSSet.map P.map).app _ σ))) • y = 0 := fun θ y => by rw [hv θ, zero_smul]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
    exact key _ _)).hom

end TopPair

namespace TopCat

variable (R : Type u) [CommRing R]

def triadCapProduct (X : TopCat.{u}) (A B : Set X) (ℓ m : ℕ) :
    (cokernel (smallChainComplexι R X ![A, B])).X (ℓ + m) →ₗ[R]
      (TopPair.singularCochainComplex R (ModuleCat.of R R) (TopPair.ofSubset A)).X ℓ →ₗ[R]
        (TopPair.singularChainComplex R (TopPair.ofSubset B)).X m :=
  (Cofork.IsColimit.desc (isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval _ _ (ℓ + m)) (smallChainComplexι R X ![A, B]))
    (ModuleCat.ofHom (((capProduct R (TopPair.ofSubset B).fst ℓ m).compl₂ (Linear.leftComp R
        (ModuleCat.of R R)
        ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset A).map)).f ℓ))).compr₂
      ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset B).map)).f m).hom)) (by
    have hlift : ∀ (S : Set X) {n} (τ : (toSSet.obj X) _⦋n⦌), Set.range (X.toSSetObjEquiv _ τ) ⊆ S →
        ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset S).map)).f n).hom
          (simplexChain R τ) = 0 := fun S n τ h => by
      obtain ⟨τ', rfl⟩ : ∃ τ', (toSSet.map (TopPair.ofSubset S).map).app _ τ' = τ :=
        ⟨((TopCat.of S).toSSetObjEquiv _).symm ⟨fun t => ⟨X.toSSetObjEquiv _ τ t, h ⟨t, rfl⟩⟩,
          (X.toSSetObjEquiv _ τ).continuous.subtype_mk _⟩,
          (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun t => rfl)⟩
      have e : simplexChain R ((toSSet.map (TopPair.ofSubset S).map).app _ τ') =
          (((singularChainComplex R).map (TopPair.ofSubset S).map).f n).hom (simplexChain R τ') :=
        (congrArg (fun g => ModuleCat.Hom.hom g 1)
          (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := τ') ..)).symm
      rw [e]
      exact congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g n) (simplexChain R τ'))
        (cokernel.condition ((singularChainComplex R).map (TopPair.ofSubset S).map))
    refine Eq.trans ?_ zero_comp.symm
    refine SSet.chainComplex_hom_ext (X := (smallSimplices X ![A, B] : SSet.{u}))
      (R := ModuleCat.of R R) fun σ => ?_
    refine Eq.trans ?_ comp_zero.symm
    refine ModuleCat.hom_ext (LinearMap.ext_ring (LinearMap.ext fun φ => ?_))
    have hσ : ((smallChainComplexι R X ![A, B]).f (ℓ + m)).hom
        (((smallSimplices X ![A, B] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) σ).hom 1) =
          simplexChain R σ.1 :=
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := σ) ..)
    change ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset B).map)).f m).hom
      (capProduct R (TopPair.ofSubset B).fst ℓ m ((smallChainComplexι R X ![A, B]).f (ℓ + m) |>.hom
        (((smallSimplices X ![A, B] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) σ).hom 1))
        ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset A).map)).f ℓ ≫ φ)) = 0
    rw [hσ, capProduct]
    erw [SSet.isColimitChainComplexXCofan_desc_apply]
    have hS : Set.range (X.toSSetObjEquiv _ σ.1) ⊆ A ∨ Set.range (X.toSSetObjEquiv _ σ.1) ⊆ B := by
      obtain ⟨j, hj⟩ := σ.2
      fin_cases j
      exacts [Or.inl hj, Or.inr hj]
    rcases hS with hS | hS
    · have hv : ∀ θ : ⦋ℓ⦌ ⟶ ⦋ℓ + m⦌, ModuleCat.Hom.hom ((cokernel.π ((singularChainComplex R).map
          (TopPair.ofSubset A).map)).f ℓ ≫ φ) (simplexChain R
            ((toSSet.obj (TopPair.ofSubset B).fst).map θ.op σ.1)) = 0 := fun θ =>
        (congrArg (ModuleCat.Hom.hom φ) (hlift A ((toSSet.obj X).map θ.op σ.1)
          (Set.range_subset_iff.2 fun t => hS ⟨_, rfl⟩))).trans (map_zero _)
      have key : ∀ (θ : ⦋ℓ⦌ ⟶ ⦋ℓ + m⦌) (y : ((singularChainComplex R).obj
          (TopPair.ofSubset B).fst).X m), ((cokernel.π ((singularChainComplex R).map
            (TopPair.ofSubset B).map)).f m).hom (ModuleCat.Hom.hom ((cokernel.π
              ((singularChainComplex R).map (TopPair.ofSubset A).map)).f ℓ ≫ φ) (simplexChain R
                ((toSSet.obj (TopPair.ofSubset B).fst).map θ.op σ.1)) • y) = 0 := fun θ y => by
        rw [hv θ, zero_smul, map_zero]
      simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
      exact key _ _
    · have hv : ∀ θ : ⦋m⦌ ⟶ ⦋ℓ + m⦌, ((cokernel.π ((singularChainComplex R).map
          (TopPair.ofSubset B).map)).f m).hom (simplexChain R
            ((toSSet.obj (TopPair.ofSubset B).fst).map θ.op σ.1)) = 0 := fun θ =>
        hlift B ((toSSet.obj X).map θ.op σ.1) (Set.range_subset_iff.2 fun t => hS ⟨_, rfl⟩)
      have key : ∀ (a : R) (θ : ⦋m⦌ ⟶ ⦋ℓ + m⦌), ((cokernel.π ((singularChainComplex R).map
          (TopPair.ofSubset B).map)).f m).hom (a • simplexChain R
            ((toSSet.obj (TopPair.ofSubset B).fst).map θ.op σ.1)) = 0 := fun a θ => by
        rw [LinearMap.map_smul, hv θ, smul_zero]
      simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
      exact key _ _)).hom

def triadChainComparison (X : TopCat.{u}) (A B : Set X) :
    cokernel (smallChainComplexι R X ![A, B]) ⟶
      TopPair.singularChainComplex R (TopPair.ofSubset (A ∪ B)) :=
  cokernel.desc _ (cokernel.π ((singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map)) (by
    have hlift : ∀ {n} (τ : (toSSet.obj X) _⦋n⦌), Set.range (X.toSSetObjEquiv _ τ) ⊆ A ∪ B →
        ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map)).f n).hom
          (simplexChain R τ) = 0 := fun {n} τ h => by
      obtain ⟨τ', rfl⟩ : ∃ τ', (toSSet.map (TopPair.ofSubset (A ∪ B)).map).app _ τ' = τ :=
        ⟨((TopCat.of ↑(A ∪ B)).toSSetObjEquiv _).symm
          ⟨fun t => ⟨X.toSSetObjEquiv _ τ t, h ⟨t, rfl⟩⟩,
            (X.toSSetObjEquiv _ τ).continuous.subtype_mk _⟩,
          (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun t => rfl)⟩
      have e : simplexChain R ((toSSet.map (TopPair.ofSubset (A ∪ B)).map).app _ τ') =
          (((singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map).f n).hom
            (simplexChain R τ') :=
        (congrArg (fun g => ModuleCat.Hom.hom g 1)
          (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := τ') ..)).symm
      rw [e]
      exact congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g n) (simplexChain R τ'))
        (cokernel.condition ((singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map))
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine SSet.chainComplex_hom_ext (X := (smallSimplices X ![A, B] : SSet.{u}))
      (R := ModuleCat.of R R) fun σ => ?_
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have hσ : ((smallChainComplexι R X ![A, B]).f n).hom
        (((smallSimplices X ![A, B] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) σ).hom 1) =
          simplexChain R σ.1 :=
      congrArg (fun g => ModuleCat.Hom.hom g 1)
        (SSet.ι_chainComplexMap_f (R := ModuleCat.of R R) (x := σ) ..)
    change ((cokernel.π ((singularChainComplex R).map (TopPair.ofSubset (A ∪ B)).map)).f n).hom
      (((smallChainComplexι R X ![A, B]).f n).hom
        (((smallSimplices X ![A, B] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) σ).hom 1))
      = 0
    rw [hσ]
    obtain ⟨j, hj⟩ := σ.2
    refine hlift σ.1 (hj.trans ?_)
    fin_cases j
    exacts [Set.subset_union_left, Set.subset_union_right])

end TopCat
