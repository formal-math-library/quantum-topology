import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.TensorCat.DeligneProduct
import Canon.Lemmas.CategoryTheory.SingleObjMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Basic

universe u

open CategoryTheory MonoidalCategory Limits Opposite Bicategory

section MonoidalProduct

universe w u₁ u₂ u₃ u₄

open CategoryTheory Opposite TensorCat TensorProduct

namespace CategoryTheory.LinearProfunctor

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D]
  {C' : Type u₃} [Category.{w} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₄} [Category.{w} D'] [Preadditive D'] [Linear k D']

/-- The covariant action of a bimodule, as a linear function of the morphism. -/
def covariantMap (P : LinearProfunctor k C D) (d : Dᵒᵖ) (c₁ c₂ : C) :
    (c₁ ⟶ c₂) →ₗ[k] (P.functor.obj d).obj c₁ →ₗ[k] (P.functor.obj d).obj c₂ where
  toFun f := ((P.functor.obj d).map f).hom
  map_add' _ _ := congrArg ModuleCat.Hom.hom (P.additive d).map_add
  map_smul' r f := congrArg ModuleCat.Hom.hom ((P.linear d).map_smul f r)

/-- The contravariant action of a bimodule, as a linear function of the morphism. -/
def contravariantMap (P : LinearProfunctor k C D) (c : C) (d₂ d₁ : D) :
    (d₂ ⟶ d₁) →ₗ[k] (P.functor.obj (op d₁)).obj c →ₗ[k] (P.functor.obj (op d₂)).obj c where
  toFun f := ((P.functor.map f.op).app c).hom
  map_add' f g := congrArg (fun φ => (φ.app c).hom) (P.map_add f g)
  map_smul' r f := congrArg (fun φ => (φ.app c).hom) (P.map_smul r f)

/-- The value `P(d, c) ⊗ P'(d', c')` of the product of two bimodules. -/
abbrev boxTimesObj (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D')
    (e : LinearProduct k D D') (c : LinearProduct k C C') : ModuleCat.{w} k :=
  ModuleCat.of k ((P.functor.obj (op e.1)).obj c.1 ⊗[k] (P'.functor.obj (op e.2)).obj c.2)

/-- The covariant action on the values of the product: `f ⊗ f'` acts factorwise. -/
def boxTimesCovariant (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D')
    (e : LinearProduct k D D') (c₁ c₂ : LinearProduct k C C') :
    (c₁ ⟶ c₂) →ₗ[k] (P.boxTimesObj P' e c₁ ⟶ P.boxTimesObj P' e c₂) :=
  (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap ∘ₗ homTensorHomMap (RingHom.id k) _ _ _ _ ∘ₗ
    TensorProduct.map (P.covariantMap (op e.1) c₁.1 c₂.1) (P'.covariantMap (op e.2) c₁.2 c₂.2)

/-- The contravariant action on the values of the product: `f ⊗ f'` acts factorwise. -/
def boxTimesContravariant (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D')
    (c : LinearProduct k C C') (e₂ e₁ : LinearProduct k D D') :
    (e₂ ⟶ e₁) →ₗ[k] (P.boxTimesObj P' e₁ c ⟶ P.boxTimesObj P' e₂ c) :=
  (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap ∘ₗ homTensorHomMap (RingHom.id k) _ _ _ _ ∘ₗ
    TensorProduct.map (P.contravariantMap c.1 e₂.1 e₁.1) (P'.contravariantMap c.2 e₂.2 e₁.2)

/-- The monoidal product of bimodules `P : C ⇸ D` and `P' : C' ⇸ D'`: the bimodule
`C ⊠ C' ⇸ D ⊠ D'` whose value at `((d, d'), (c, c'))` is `P(d, c) ⊗ P'(d', c')`, a tensor
`f ⊗ f'` of morphisms acting by `f` on the first factor and by `f'` on the second. -/
def boxTimes (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D') :
    LinearProfunctor k (LinearProduct k C C') (LinearProduct k D D') where
  functor :=
    { obj e :=
        { obj c := P.boxTimesObj P' e.unop c
          map {c₁ c₂} s := P.boxTimesCovariant P' e.unop c₁ c₂ s
          map_id c := ModuleCat.hom_ext (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[k] ·)
            (congrArg (fun φ => φ.hom x) ((P.functor.obj (op e.unop.1)).map_id c.1))
            (congrArg (fun φ => φ.hom y) ((P'.functor.obj (op e.unop.2)).map_id c.2)))
          map_comp {c₁ c₂ c₃} s t := by
            induction s using LinearProduct.hom_induction with
            | homMk f f' =>
              induction t using LinearProduct.hom_induction with
              | homMk g g' =>
                exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[k] ·)
                  (congrArg (fun φ => φ.hom x) ((P.functor.obj (op e.unop.1)).map_comp f g))
                  (congrArg (fun φ => φ.hom y) ((P'.functor.obj (op e.unop.2)).map_comp f' g')))
              | add t t' ht ht' =>
                exact ((congrArg _ (Preadditive.comp_add _ _ _ _ _ _)).trans
                  ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) ht ht'))).trans
                  ((congrArg _ (LinearMap.map_add _ t t')).trans
                    (Preadditive.comp_add _ _ _ _ _ _)).symm
            | add s s' hs hs' =>
              exact ((congrArg _ (Preadditive.add_comp _ _ _ _ _ _)).trans
                ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) hs hs'))).trans
                ((congrArg (· ≫ _) (LinearMap.map_add _ s s')).trans
                  (Preadditive.add_comp _ _ _ _ _ _)).symm }
      map {e₁ e₂} s :=
        { app c := P.boxTimesContravariant P' c e₂.unop e₁.unop s.unop
          naturality c₁ c₂ t := by
            dsimp only
            induction t using LinearProduct.hom_induction with
            | homMk g g' =>
              generalize s.unop = u
              induction u using LinearProduct.hom_induction with
              | homMk f f' =>
                exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[k] ·)
                  (congrArg (fun φ => φ.hom x) ((P.functor.map f.op).naturality g))
                  (congrArg (fun φ => φ.hom y) ((P'.functor.map f'.op).naturality g')))
              | add u u' hu hu' =>
                exact (((congrArg (_ ≫ ·) (LinearMap.map_add _ u u')).trans
                  (Preadditive.comp_add _ _ _ _ _ _)).trans (congrArg₂ (· + ·) hu hu')).trans
                  ((congrArg (· ≫ _) (LinearMap.map_add _ u u')).trans
                    (Preadditive.add_comp _ _ _ _ _ _)).symm
            | add t t' ht ht' =>
              exact (((congrArg (· ≫ _) (LinearMap.map_add _ t t')).trans
                (Preadditive.add_comp _ _ _ _ _ _)).trans (congrArg₂ (· + ·) ht ht')).trans
                ((congrArg (_ ≫ ·) (LinearMap.map_add _ t t')).trans
                  (Preadditive.comp_add _ _ _ _ _ _)).symm }
      map_id e := NatTrans.ext (funext fun c => ModuleCat.hom_ext (TensorProduct.ext' fun x y =>
        congrArg₂ (· ⊗ₜ[k] ·)
          (congrArg (fun φ => (φ.app c.1).hom x) (P.functor.map_id (op e.unop.1)))
          (congrArg (fun φ => (φ.app c.2).hom y) (P'.functor.map_id (op e.unop.2)))))
      map_comp {e₁ e₂ e₃} s t := NatTrans.ext (funext fun c => by
        dsimp only [NatTrans.comp_app, unop_comp]
        generalize s.unop = u
        generalize t.unop = v
        induction v using LinearProduct.hom_induction with
        | homMk g g' =>
          induction u using LinearProduct.hom_induction with
          | homMk f f' =>
            exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[k] ·)
              (congrArg (fun φ => (φ.app c.1).hom x) (P.functor.map_comp f.op g.op))
              (congrArg (fun φ => (φ.app c.2).hom y) (P'.functor.map_comp f'.op g'.op)))
          | add u u' hu hu' =>
            exact ((congrArg _ (Preadditive.comp_add _ _ _ _ _ _)).trans
              ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) hu hu'))).trans
              ((congrArg (· ≫ _) (LinearMap.map_add _ u u')).trans
                (Preadditive.add_comp _ _ _ _ _ _)).symm
        | add v v' hv hv' =>
          exact ((congrArg _ (Preadditive.add_comp _ _ _ _ _ _)).trans
            ((LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) hv hv'))).trans
            ((congrArg (_ ≫ ·) (LinearMap.map_add _ v v')).trans
              (Preadditive.comp_add _ _ _ _ _ _)).symm) }
  additive e := ⟨LinearMap.map_add (P.boxTimesCovariant P' e.unop _ _) _ _⟩
  linear e := ⟨fun f r => LinearMap.map_smul (P.boxTimesCovariant P' e.unop _ _) r f⟩
  map_add f g := NatTrans.ext (funext fun c =>
    LinearMap.map_add (P.boxTimesContravariant P' c _ _) f g)
  map_smul r f := NatTrans.ext (funext fun c =>
    LinearMap.map_smul (P.boxTimesContravariant P' c _ _) r f)

end CategoryTheory.LinearProfunctor

end MonoidalProduct

namespace CategoryTheory.MoritaAlgSanity

attribute [local instance] Bimod.monBicategory

section Alg

variable (K : Type u) [Field K]

/-- A 1-cell `A ⟶ B` of `ALG_K` is an `(A, B)`-bimodule: `A` acts on the left, `B` on the
right (not the opposite orientation). -/
theorem moritaAlg_hom_is_bimod (A B : MoritaAlg K) (f : A ⟶ B) :
    ∃ M : Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B), f = InducedBicategory.mkHom M :=
  ⟨f.hom, rfl⟩

/-- Composition in `ALG_K` is the relative tensor product `M ⊗_B N` of the two bimodules. -/
theorem moritaAlg_comp_is_tensor (A B C : MoritaAlg K) (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.X = Bimod.TensorBimod.X f.hom g.hom :=
  rfl

/-- `K` as an object of `ALG_K`. -/
abbrev unitAlg : MoritaAlg K := AlgCat.of K K

/-- The identity 1-cell of `K` in `ALG_K` is the line `K`. -/
theorem moritaAlg_id_carrier :
    ((𝟙 (unitAlg K) : unitAlg K ⟶ unitAlg K).hom.X : Type u) = K :=
  rfl

/-- The `K`-`K` bimodule on a vector space `V`, both actions by scalars. -/
def scalarBimod (V : ModuleCat.{u} K) :
    Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of K K))
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of K K)) where
  X := V
  actLeft := (λ_ V).hom
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
  left_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : K) v => ?_
    change (a * b) • v = a • b • v
    exact mul_smul a b v
  actRight := (ρ_ V).hom
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
  right_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃ fun v (a b : K) => ?_
    change (a * b) • v = b • a • v
    rw [mul_comm, mul_smul]
  middle_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : K) v (b : K) => ?_
    change b • a • v = a • b • v
    exact smul_comm b a v

/-- Every vector space `V` is the carrier of a 1-cell `K ⟶ K` of `ALG_K`. -/
theorem moritaAlg_hom_K_K_essSurj (V : ModuleCat.{u} K) :
    ∃ f : unitAlg K ⟶ unitAlg K, f.hom.X = V :=
  ⟨InducedBicategory.mkHom (scalarBimod K V), rfl⟩

/-- In a 1-cell `K ⟶ K` of `ALG_K`, `K` acts on the left by scalars. -/
theorem moritaAlg_K_actLeft {f : unitAlg K ⟶ unitAlg K} (a : K) (x : f.hom.X) :
    f.hom.actLeft.hom (a ⊗ₜ x) = a • x := by
  have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ x)) f.hom.one_actLeft
  change f.hom.actLeft.hom ((1 : K) ⊗ₜ x) = (1 : K) • x at h
  rw [one_smul] at h
  have key : ∀ L : TensorProduct K K f.hom.X →ₗ[K] f.hom.X, L ((1 : K) ⊗ₜ x) = x →
      L (a ⊗ₜ x) = a • x := fun L hL => by
    rw [← hL, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hL]
  exact key f.hom.actLeft.hom h

/-- In a 1-cell `K ⟶ K` of `ALG_K`, `K` acts on the right by scalars. -/
theorem moritaAlg_K_actRight {f : unitAlg K ⟶ unitAlg K} (a : K) (x : f.hom.X) :
    f.hom.actRight.hom (x ⊗ₜ a) = a • x := by
  have h := congrArg (fun φ => φ.hom (x ⊗ₜ (1 : K))) f.hom.actRight_one
  change f.hom.actRight.hom (x ⊗ₜ (1 : K)) = (1 : K) • x at h
  rw [one_smul] at h
  have key : ∀ L : TensorProduct K f.hom.X K →ₗ[K] f.hom.X, L (x ⊗ₜ (1 : K)) = x →
      L (x ⊗ₜ a) = a • x := fun L hL => by
    have e : (x ⊗ₜ a : TensorProduct K f.hom.X K) = a • (x ⊗ₜ (1 : K)) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rw [e, map_smul, hL]
  exact key f.hom.actRight.hom h

/-- The carrier functor `Hom_{ALG_K}(K, K) ⥤ ModuleCat K`, `f ↦ f.X`. -/
def carrierFunctor : (unitAlg K ⟶ unitAlg K) ⥤ ModuleCat.{u} K where
  obj f := f.hom.X
  map α := α.hom.hom

/-- `Hom_{ALG_K}(K, K)` is equivalent to `Vect_K` (the carrier functor is fully
faithful and essentially surjective). -/
theorem moritaAlg_hom_K_K_equiv : Nonempty ((unitAlg K ⟶ unitAlg K) ≌ ModuleCat.{u} K) := by
  have : (carrierFunctor K).Faithful :=
    ⟨fun {_ _} _ _ h => InducedBicategory.hom₂_ext (Bimod.Hom.ext h)⟩
  have : (carrierFunctor K).Full := ⟨fun {f g} φ => ⟨⟨{
      hom := φ
      left_act_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun (a : K) x => ?_
        change φ.hom (f.hom.actLeft.hom (a ⊗ₜ x)) = g.hom.actLeft.hom (a ⊗ₜ φ.hom x)
        exact (congrArg φ.hom (moritaAlg_K_actLeft K (f := f) a x)).trans
          ((map_smul _ _ _).trans (moritaAlg_K_actLeft K (f := g) a (φ.hom x)).symm)
      right_act_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun x (a : K) => ?_
        change φ.hom (f.hom.actRight.hom (x ⊗ₜ a)) = g.hom.actRight.hom (φ.hom x ⊗ₜ a)
        exact (congrArg φ.hom (moritaAlg_K_actRight K (f := f) a x)).trans
          ((map_smul _ _ _).trans (moritaAlg_K_actRight K (f := g) a (φ.hom x)).symm) }⟩,
      rfl⟩⟩
  have : (carrierFunctor K).EssSurj :=
    ⟨fun V => ⟨InducedBicategory.mkHom (scalarBimod K V), ⟨Iso.refl _⟩⟩⟩
  have : (carrierFunctor K).IsEquivalence := {}
  exact ⟨(carrierFunctor K).asEquivalence⟩

/-- A finite-dimensional `K`-algebra as an object of `Alg_K`. -/
abbrev finDimObj (A : AlgCat.{u} K) [FiniteDimensional K A] : MoritaAlg.FinDim K :=
  ⟨(⟨A, inferInstance⟩ : {A : AlgCat.{u} K // FiniteDimensional K A})⟩

/-- The regular bimodule of a finite-dimensional algebra `A` is a 1-cell `A ⟶ A` of `Alg_K` with
carrier `A`. -/
theorem finDim_regular (A : AlgCat.{u} K) [FiniteDimensional K A] :
    (MoritaAlg.finiteClass K).mem (a := (finDimObj K A).as) (b := (finDimObj K A).as)
      (InducedBicategory.mkHom (Bimod.regular _)) ∧
    ((Bimod.regular (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A)).X : Type u) = A :=
  ⟨(inferInstance : FiniteDimensional K A), rfl⟩

/-- The `K`-`K` bimodule `K[X]`, a 1-cell of `ALG_K` between finite-dimensional algebras, is
not a 1-cell of `Alg_K`. -/
theorem polynomial_not_mem_finDim :
    ¬ (MoritaAlg.finiteClass K).mem (a := (finDimObj K (AlgCat.of K K)).as)
      (b := (finDimObj K (AlgCat.of K K)).as)
      (InducedBicategory.mkHom (scalarBimod K (ModuleCat.of K (Polynomial K)))) :=
  Polynomial.not_finite

/-- The regular bimodule (identity 1-cell) of any algebra is a 1-cell of `ALGL_K`. -/
theorem regular_mem_algL (A : MoritaAlg K) : (MoritaAlg.leftAdjointClass K).mem (𝟙 A) :=
  .mk (Bicategory.Adjunction.id A)

/-- Every 1-cell of `Alg_K` is a finite-dimensional bimodule. -/
theorem fin_hom_finite {A B : MoritaAlg.FinDim K} (f : A ⟶ B) : Module.Finite K f.1.hom.X :=
  f.2

/-- A composite of two 1-cells of `Alg_K` is finite-dimensional (closure under `⊗_B`). -/
theorem fin_comp_finite {A B C : MoritaAlg.FinDim K} (f : A ⟶ B) (g : B ⟶ C) :
    Module.Finite K (f ≫ g).1.hom.X :=
  (f ≫ g).2

/-- A bimodule with a right adjoint in `ALG_K` is a 1-cell of `ALGL_K`. -/
theorem leftAdjoint_mem {A B : MoritaAlg K} {f : A ⟶ B} {g : B ⟶ A} (adj : f ⊣ g) :
    (MoritaAlg.leftAdjointClass K).mem f :=
  .mk adj

/-- Every 1-cell of `ALGL_K` has a right adjoint in `ALG_K`. -/
theorem algL_hom_has_right_adjoint {A B : MoritaAlg.LeftAdj K} (f : A ⟶ B) :
    ∃ g : B.as ⟶ A.as, Nonempty (f.1 ⊣ g) :=
  have : IsLeftAdjoint f.1 := f.2
  ⟨Bicategory.rightAdjoint f.1, ⟨Bicategory.Adjunction.ofIsLeftAdjoint f.1⟩⟩

end Alg

section Profunctor

variable (k : Type u) [CommRing k] {C D E : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D] [Category.{u} E] [Preadditive E] [Linear k E]

/-- The identity bimodule on `C` is the Hom-functor: its value at `(c', c)` is `C(c', c)`. -/
theorem id_obj (X Y : C) :
    ((LinearProfunctor.id k C).functor.obj (op X)).obj Y = ModuleCat.of k (X ⟶ Y) :=
  rfl

/-- The composite `Q ∘ P` is the coend: the maps `ι_d : P(d, c) ⊗ Q(e, d) ⟶ (Q ∘ P)(e, c)`
(`coend.ι`) are jointly epimorphic. -/
theorem comp_coend (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E) (c : C) :
    ∃ ι : ∀ d : D, (P.functor.obj (op d)).obj c ⊗ (Q.functor.obj (op e)).obj d ⟶
        ((P.comp Q).functor.obj (op e)).obj c,
      ∀ {Z : ModuleCat.{u} k} (g h : ((P.comp Q).functor.obj (op e)).obj c ⟶ Z),
        (∀ d, ι d ≫ g = ι d ≫ h) → g = h :=
  ⟨fun d => coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d,
    fun _ _ hgh => coend.hom_ext hgh⟩

/-- The cowedge condition `p·f ⊗ q ∼ p ⊗ f·q`: for `f : d ⟶ d'`, `p ∈ P(d', c)` and
`q ∈ Q(e, d)`, the classes of `(p·f) ⊗ q` and `p ⊗ (f·q)` in `(Q ∘ P)(e, c)` agree. -/
theorem comp_cowedge (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E) (c : C)
    {d d' : D} (f : d ⟶ d') :
    (P.functor.map f.op).app c ▷ (Q.functor.obj (op e)).obj d ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d =
      (P.functor.obj (op d')).obj c ◁ (Q.functor.obj (op e)).map f ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d' :=
  coend.condition (((P.compIntegrand Q).obj (op e)).obj c) f

/-- Universality of `(Q ∘ P)(e, c)`: every family `g_d : P(d, c) ⊗ Q(e, d) ⟶ Z` satisfying the
cowedge condition factors uniquely through the maps `coend.ι`. -/
theorem comp_desc_unique (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E) (c : C)
    {Z : ModuleCat.{u} k}
    (g : ∀ d : D, (P.functor.obj (op d)).obj c ⊗ (Q.functor.obj (op e)).obj d ⟶ Z)
    (hg : ∀ ⦃d d' : D⦄ (f : d ⟶ d'),
      (P.functor.map f.op).app c ▷ (Q.functor.obj (op e)).obj d ≫ g d =
        (P.functor.obj (op d')).obj c ◁ (Q.functor.obj (op e)).map f ≫ g d') :
    ∃! h : ((P.comp Q).functor.obj (op e)).obj c ⟶ Z,
      ∀ d, coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d ≫ h = g d :=
  have hι : ∀ d, coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d ≫
      coend.desc (F := ((P.compIntegrand Q).obj (op e)).obj c) g hg = g d :=
    coend.ι_desc (F := ((P.compIntegrand Q).obj (op e)).obj c) g hg
  ⟨coend.desc g hg, hι, fun _ h => coend.hom_ext fun d => (h d).trans (hι d).symm⟩

/-- The empty linear category (preadditive and linear vacuously). -/
instance emptyPreadditive : Preadditive (Discrete PEmpty.{u + 1}) where
  homGroup X := X.as.elim
  add_comp X := X.as.elim
  comp_add X := X.as.elim

/-- The empty linear category is `k`-linear (vacuously). -/
instance emptyLinear : Linear k (Discrete PEmpty.{u + 1}) where
  homModule X := X.as.elim
  smul_comp X := X.as.elim
  comp_smul X := X.as.elim

/-- Degenerate case: a composite through the empty category is zero. -/
theorem comp_through_empty (P : LinearProfunctor k C (Discrete PEmpty.{u + 1}))
    (Q : LinearProfunctor k (Discrete PEmpty.{u + 1}) E) (e : E) (c : C)
    (x : ((P.comp Q).functor.obj (op e)).obj c) : x = 0 := by
  have h : 𝟙 (((P.comp Q).functor.obj (op e)).obj c) = 0 :=
    coend.hom_ext (F := ((P.compIntegrand Q).obj (op e)).obj c) fun d => d.as.elim
  exact (congrArg (fun φ => φ.hom x) h :)

/-- `F_*(d, c)` is `D(d, F c)` (the covariant variable is the source of `F`). -/
theorem toLinearProfunctor_obj (F : C ⥤ D) [F.Additive] [F.Linear k] (d : D) (c : C) :
    ((F.toLinearProfunctor k).functor.obj (op d)).obj c = ModuleCat.of k (d ⟶ F.obj c) :=
  rfl

/-- `F^*(c, d)` is `D(F c, d)`. -/
theorem toLinearProfunctorRev_obj (F : C ⥤ D) [F.Additive] [F.Linear k] (c : C) (d : D) :
    ((F.toLinearProfunctorRev k).functor.obj (op c)).obj d = ModuleCat.of k (F.obj c ⟶ d) :=
  rfl

/-- `F_*` is representable. -/
theorem toLinearProfunctor_isRepresentable (F : C ⥤ D) [F.Additive] [F.Linear k] :
    (F.toLinearProfunctor k).IsRepresentable :=
  ⟨F, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- `F^*` is corepresentable. -/
theorem toLinearProfunctorRev_isCorepresentable (F : C ⥤ D) [F.Additive] [F.Linear k] :
    (F.toLinearProfunctorRev k).IsCorepresentable :=
  ⟨F, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- `(−)_*` sends `α : F ⟶ G` to postcomposition with `α`: `x ↦ x ≫ α_c`. -/
theorem toLinearProfunctorMap_app (F G : C ⥤ D) [F.Additive] [F.Linear k] [G.Additive]
    [G.Linear k] (α : F ⟶ G) (d : D) (c : C) (x : d ⟶ F.obj c) :
    (((Functor.toLinearProfunctorMap k α).hom.app (op d)).app c).hom x = x ≫ α.app c :=
  rfl

end Profunctor

/-- The zero `K`-`K` bimodule `ofBimodule K K K PUnit` is not representable: every
`F_*(⋆, ⋆) = End(F ⋆) = K` is nonzero. -/
theorem zero_bimodule_not_representable (K : Type u) [Field K] :
    ¬ (LinearProfunctor.ofBimodule K K K PUnit.{u + 1}).IsRepresentable := by
  rintro ⟨F, _, _, ⟨e⟩⟩
  have h := fun x : K =>
    congrArg (fun φ => ((φ.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom x)
      e.inv_hom_id
  have h1 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K)) = (1 : K) :=
    h 1
  have h0 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K)) = (0 : K) :=
    h 0
  have hu : ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K) =
      ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K) :=
    rfl
  have h10 : (1 : K) = 0 := h1.symm.trans ((congrArg _ hu).trans h0)
  exact one_ne_zero h10

section OneObject

/-- In the bimodule `A ⇸ B` of an `(A, B)`-bimodule `M`, the covariant variable (a morphism
`a` of the one-object category of `A`) acts by the left action `m ↦ a • m`. -/
theorem ofBimodule_left (A B M : Type u) [Field A] [Ring B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower A Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (a : A)
    (m : M) :
    (((LinearProfunctor.ofBimodule A A B M).functor.obj (op (SingleObj.star B))).map
      (X := SingleObj.star A) (Y := SingleObj.star A) a).hom m = a • m :=
  rfl

/-- In the bimodule `A ⇸ B` of an `(A, B)`-bimodule `M`, the contravariant variable (a morphism
`b` of the one-object category of `B`) acts by the right action `m ↦ m • b = op b • m`. -/
theorem ofBimodule_right (A B M : Type u) [Field A] [Ring B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] [IsScalarTower A Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (b : B)
    (m : M) :
    (((LinearProfunctor.ofBimodule A A B M).functor.map
      (X := op (SingleObj.star B)) (Y := op (SingleObj.star B))
      (show SingleObj.star B ⟶ SingleObj.star B from b).op).app (SingleObj.star A)).hom m =
      MulOpposite.op b • m :=
  rfl

/-- In the one-object category of an algebra, `f ≫ g = g * f`. -/
theorem singleObj_comp (A : Type u) [Ring A] (f g : SingleObj.star A ⟶ SingleObj.star A) :
    f ≫ g = g * f :=
  rfl

/-- Under `SingleObj.linear`, a scalar `r` acts on morphisms as on `A`, and
`(r • f) ≫ g = r • (f ≫ g) = r • (g * f)`. -/
theorem singleObj_smul_comp (k A : Type u) [CommRing k] [Ring A] [Algebra k A] (r : k)
    (f g : SingleObj.star A ⟶ SingleObj.star A) :
    (r • f) ≫ g = r • (f ≫ g) ∧
      (r • f : SingleObj.star A ⟶ SingleObj.star A) = r • (f : A) ∧
      (r • (f ≫ g) : SingleObj.star A ⟶ SingleObj.star A) = r • ((g : A) * (f : A)) :=
  ⟨Linear.smul_comp _ _ _ r f g, rfl, rfl⟩

/-- A `2 × 2` rational matrix as an endomorphism in the one-object category of `M₂(ℚ)`. -/
abbrev matHom (x : Matrix (Fin 2) (Fin 2) ℚ) :
    SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ) ⟶ SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ) :=
  x

/-- In the one-object category of `M₂(ℚ)`, composition is matrix multiplication in the order
`g ∘ f = g * f` (not `f * g`: here `E₁₂ ∘ E₂₁ = E₁₂ E₂₁ = E₁₁`). -/
theorem singleObj_matrix_comp :
    matHom (Matrix.single 1 0 1) ≫ matHom (Matrix.single 0 1 1) =
      matHom (Matrix.single 0 0 1) := by
  change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single 1 0 1 = Matrix.single 0 0 1
  rw [Matrix.single_mul_single_same, mul_one]

/-- In the one-object category of `M₂(ℚ)`, the hom-space is 4-dimensional. -/
theorem singleObj_matrix :
    Module.finrank ℚ (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ) ⟶
      SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)) = 4 := by
  change Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4
  simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]

end OneObject

section MoritaComparison

variable {K : Type u} [Field K]

/-- The bimodule `A ⇸ A` of the identity 1-cell of `A` in `ALG_K` has value `A` at the single
object, and `a` acts by left multiplication `x ↦ a * x`, `b` by right multiplication
`x ↦ x * b`. -/
theorem toLinearProfunctor_id (A : AlgCat.{u} K) (a b x : A) :
    (((MoritaAlg.toLinearProfunctor (𝟙 (MoritaAlg.of A))).functor.obj
        (op (SingleObj.star A))).obj (SingleObj.star A) : Type u) = A ∧
    (((MoritaAlg.toLinearProfunctor (𝟙 (MoritaAlg.of A))).functor.obj
        (op (SingleObj.star A))).map (X := SingleObj.star A) (Y := SingleObj.star A) a).hom x =
      a * x ∧
    (((MoritaAlg.toLinearProfunctor (𝟙 (MoritaAlg.of A))).functor.map
        (X := op (SingleObj.star A)) (Y := op (SingleObj.star A))
        (show SingleObj.star A ⟶ SingleObj.star A from b).op).app (SingleObj.star A)).hom x =
      x * b :=
  ⟨rfl, rfl, rfl⟩

/-- `M₂(ℚ)` as a `ℚ`-algebra. -/
abbrev Mat2 : AlgCat ℚ := AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The single object of the one-object category of `M₂(ℚ)`. -/
abbrev starMat2 : SingleObj Mat2 := SingleObj.star Mat2

/-- Orientation of the comparison, on the noncommutative algebra `M₂(ℚ)` and its identity 1-cell:
`E₁₂` acting covariantly (as a morphism of the source) on `E₂₁` gives `E₁₂ E₂₁ = E₁₁`, and
acting contravariantly (as a morphism of the target) gives `E₂₁ E₁₂ = E₂₂`; with the orientation
reversed the two values are exchanged. -/
theorem toLinearProfunctor_matrix_orientation :
    (((MoritaAlg.toLinearProfunctor (𝟙 (MoritaAlg.of Mat2))).functor.obj (op starMat2)).map
        (X := starMat2) (Y := starMat2) (Matrix.single 0 1 1)).hom (Matrix.single 1 0 1) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    (((MoritaAlg.toLinearProfunctor (𝟙 (MoritaAlg.of Mat2))).functor.map
        (X := op starMat2) (Y := op starMat2)
        (show starMat2 ⟶ starMat2 from Matrix.single 0 1 1).op).app starMat2).hom
        (Matrix.single 1 0 1) =
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  constructor
  · change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]

/-- The 2-cell part sends a bimodule map `η : f ⟶ g` of `ALG_K` to `η` itself at the single
object. -/
theorem moritaToLinearProfunctorMap_app {A B : AlgCat.{u} K}
    {f g : MoritaAlg.of A ⟶ MoritaAlg.of B} (η : f ⟶ g) (x : f.hom.X) :
    (((MoritaAlg.toLinearProfunctorMap η).hom.app (op (SingleObj.star B))).app
      (SingleObj.star A)).hom x = η.hom.hom.hom x :=
  rfl

end MoritaComparison

section Twisted

open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

/-- The doubling tensor endofunctor of `Discrete (Multiplicative ℕ)`, `x ↦ x²`. -/
abbrev double : Discrete (Multiplicative ℕ) ⥤ Discrete (Multiplicative ℕ) :=
  Discrete.monoidalFunctor (powMonoidHom 2)

/-- The object `5` (additively written) of the twisted bimodule of `double`. -/
def five : double.TwistedBimodule := ⟨Multiplicative.ofAdd 5⟩

/-- The left action is twisted: `3 ⊙ₗ 5 = F(3) ⊗ 5 = 2·3 + 5 = 11` (additively written). -/
theorem twisted_left :
    (⟨Multiplicative.ofAdd 3⟩ : Discrete (Multiplicative ℕ)) ⊙ₗ five =
      (⟨Multiplicative.ofAdd 11⟩ : Discrete (Multiplicative ℕ)) :=
  rfl

/-- The right action is untwisted: `5 ⊙ᵣ 3 = 5 ⊗ 3 = 8`. -/
theorem twisted_right :
    five ⊙ᵣ (⟨Multiplicative.ofAdd 3⟩ : Discrete (Multiplicative ℕ)) =
      (⟨Multiplicative.ofAdd 8⟩ : Discrete (Multiplicative ℕ)) :=
  rfl

/-- Degenerate case: for `F = 𝟭 C` the left action is the untwisted one,
`c ⊙ₗ m = c ⊗ m`. -/
theorem twisted_id_left {C : Type u} [Category.{u} C] [MonoidalCategory C] (c : C)
    (m : (𝟭 C).TwistedBimodule) : (c ⊙ₗ m : C) = c ⊗ (show C from m) :=
  rfl

end Twisted

section Inhabitants

/-- Example: the identity 1-morphism of `Bimod_ℚ` at the one-object linear category of `M₂(ℚ)`,
the Hom-functor `(⋆, ⋆) ↦ M₂(ℚ)` (BDSV Definition 2.8, where the identity bimodule of a linear
category is given by its Hom-functor). Concretely this is the regular
`(M₂(ℚ), M₂(ℚ))`-bimodule: `M₂(ℚ)` acted on by matrix multiplication on both sides.
Its value at the single object is the 4-dimensional space `M₂(ℚ)` (`singleObj_matrix`).
Catalogue: qt-def-the-bicategory-bimod. -/
def regularMat2 : LinearProfunctor ℚ (SingleObj Mat2) (SingleObj Mat2) :=
  LinearProfunctor.id ℚ (SingleObj Mat2)

/-- The value of the regular bimodule of `M₂(ℚ)` at the single object is `M₂(ℚ)` itself. -/
theorem regularMat2_obj :
    (regularMat2.functor.obj (op starMat2)).obj starMat2 = ModuleCat.of ℚ Mat2 :=
  rfl

/-- In the regular bimodule of `M₂(ℚ)` the covariant variable acts by left multiplication:
`E₁₂` acting on `E₂₁` gives `E₁₂ E₂₁ = E₁₁` (not `E₂₂`). -/
theorem regularMat2_left_action :
    ((regularMat2.functor.obj (op starMat2)).map (X := starMat2) (Y := starMat2)
        (Matrix.single 0 1 1)).hom (Matrix.single 1 0 1) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  change matHom (Matrix.single 1 0 1) ≫ matHom (Matrix.single 0 1 1) = matHom (Matrix.single 0 0 1)
  exact singleObj_matrix_comp

/-- The scalar-matrix functor `ℚ ⥤ M₂(ℚ)` between one-object categories, `r ↦ r·1`,
induced by the algebra map `ℚ →+* M₂(ℚ)`. -/
abbrev scalarMat2 : SingleObj ℚ ⥤ SingleObj Mat2 :=
  (algebraMap ℚ Mat2 : ℚ →+* Mat2).toMonoidHom.toFunctor

/-- The scalar-matrix functor is additive (`algebraMap` is additive). -/
instance scalarMat2_additive : scalarMat2.Additive where
  map_add {_ _ f g} := _root_.map_add (algebraMap ℚ Mat2) f g

/-- The scalar-matrix functor is `ℚ`-linear (`algebraMap (r f) = r • algebraMap f`). -/
instance scalarMat2_linear : scalarMat2.Linear ℚ where
  map_smul f r := by
    change (algebraMap ℚ Mat2 (r * f) : Mat2) = r • (algebraMap ℚ Mat2 f : Mat2)
    rw [_root_.map_mul, Algebra.smul_def]

/-- Example: the representable bimodule `F_* : ℚ ⇸ M₂(ℚ)`, `F_*(⋆, ⋆) = Hom(⋆, F ⋆) = M₂(ℚ)`,
of the scalar-matrix functor `F : ℚ ⥤ M₂(ℚ)` between one-object linear categories
(BDSV Definition 2.9): `M₂(ℚ)` as a `(ℚ, M₂(ℚ))`-bimodule between two different algebras, `ℚ`
acting by scalars and `M₂(ℚ)` by multiplication. It is representable by construction
(`toLinearProfunctor_isRepresentable`).
Catalogue: qt-def-the-bicategory-bimod. -/
def scalarMat2Prof : LinearProfunctor ℚ (SingleObj ℚ) (SingleObj Mat2) :=
  scalarMat2.toLinearProfunctor ℚ

/-- The value of `F_*` at the single objects is `Hom(⋆, F ⋆) = M₂(ℚ)`. -/
theorem scalarMat2Prof_obj :
    (scalarMat2Prof.functor.obj (op starMat2)).obj (SingleObj.star ℚ) = ModuleCat.of ℚ Mat2 :=
  rfl

/-- In `F_*`, the covariant variable `r ∈ ℚ` acts on `x ∈ M₂(ℚ)` as `x ≫ F r = (r·1) x = r • x`. -/
theorem scalarMat2Prof_left_action (r : ℚ) (x : Mat2) :
    ((scalarMat2Prof.functor.obj (op starMat2)).map (X := SingleObj.star ℚ)
        (Y := SingleObj.star ℚ) r).hom x = r • x := by
  change algebraMap ℚ Mat2 r * x = r • x
  exact (Algebra.smul_def r x).symm

/-- `F_*` of the scalar-matrix functor is representable (the source's Definition 2.9). -/
theorem scalarMat2Prof_isRepresentable : scalarMat2Prof.IsRepresentable :=
  toLinearProfunctor_isRepresentable ℚ scalarMat2

end Inhabitants

section CommutativeRing

/-- Over the commutative ring `ℤ`, which is no field: the regular bimodule of `ℤ` is a 1-cell of
`ALG_ℤ` from `ℤ` to itself, with carrier `ℤ`. -/
theorem moritaAlg_int_regular : ∀ A : MoritaAlg ℤ, A = AlgCat.of ℤ ℤ → ∃ f : A ⟶ A,
    Nonempty (f.hom.X ≅ ModuleCat.of ℤ ℤ) := by
  rintro _ rfl
  exact ⟨𝟙 _, ⟨Iso.refl _⟩⟩

end CommutativeRing

section BimodAgreement

variable (K : Type u) [Field K]

/-- Agreement of the alias (Mathlib's `Bimod`) with the source's convention: the
1-morphisms `A ⟶ B` of `ALG_K` are exactly the `(A, B)`-bimodules `ₐMᵦ`, i.e.
`InducedBicategory.mkHom` is a bijection `Bimod A B → (A ⟶ B)` with inverse `f ↦ f.hom`, and in
a 1-morphism `A ⟶ B` the source `A` acts on the left (`actLeft : A ⊗ M ⟶ M`) and the target `B`
on the right (`actRight : M ⊗ B ⟶ M`).
Catalogue: qt-def-bimodule-as-a-1-morphism-in-alg. -/
theorem bimod_mathlib_agreement (A B : MoritaAlg K) :
    Function.Bijective (fun M : Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B) =>
        (InducedBicategory.mkHom M : A ⟶ B)) ∧
    (∀ M : Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B),
      (InducedBicategory.mkHom M : A ⟶ B).hom = M) ∧
    ∀ f : A ⟶ B,
      (∃ act : (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A).X ⊗ f.hom.X ⟶ f.hom.X,
        act = f.hom.actLeft) ∧
      ∃ act : f.hom.X ⊗ (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B).X ⟶ f.hom.X,
        act = f.hom.actRight :=
  ⟨⟨fun _ _ h => congrArg InducedBicategory.Hom.hom h, fun f => ⟨f.hom, rfl⟩⟩,
    fun _ => rfl, fun _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

end BimodAgreement

section CoendPresentation

universe w

variable {k : Type w} [CommRing k] {D : Type w} [Category.{w} D] [DecidableEq D]

/-- The sum `⨁_d F(d, d) ⟶ ∫^d F(d, d)` of the maps `coend.ι` is onto. -/
theorem coend_toModule_surjective (F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k) [HasCoend F] :
    Function.Surjective (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) := by
  let I := LinearMap.range (DirectSum.toModule k D _ fun d => (coend.ι F d).hom)
  let q : coend F ⟶ ModuleCat.of k (↑(coend F) ⧸ I) := ModuleCat.ofHom I.mkQ
  have hq : q = 0 := coend.hom_ext fun d => ModuleCat.hom_ext (LinearMap.ext fun y => by
    change I.mkQ ((coend.ι F d).hom y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨DirectSum.lof k D _ d y, by rw [DirectSum.toModule_lof]⟩)
  intro z
  have hz : I.mkQ z = 0 := congrArg (fun φ => φ.hom z) hq
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  exact LinearMap.mem_range.1 hz

/-- The kernel of `⨁_d F(d, d) ⟶ ∫^d F(d, d)` lies in every submodule that holds the
differences `ι_i (F(φ, i) y) - ι_j (F(j, φ) y)`. -/
theorem coend_toModule_ker_le (F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k) [HasCoend F]
    (N : Submodule k (DirectSum D fun d => ((F.obj (op d)).obj d : Type w)))
    (hN : ∀ ⦃i j : D⦄ (φ : i ⟶ j) (y : (F.obj (op j)).obj i),
      DirectSum.lof k D _ i ((F.map φ.op).app i y) -
        DirectSum.lof k D _ j ((F.obj (op j)).map φ y) ∈ N) :
    LinearMap.ker (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) ≤ N := by
  let g : ∀ d : D, (F.obj (op d)).obj d ⟶ ModuleCat.of k (_ ⧸ N) := fun d =>
    ModuleCat.ofHom (N.mkQ ∘ₗ DirectSum.lof k D (fun d => ((F.obj (op d)).obj d : Type w)) d)
  have hg : ∀ ⦃i j : D⦄ (φ : i ⟶ j),
      (F.map φ.op).app i ≫ g i = (F.obj (op j)).map φ ≫ g j := fun i j φ =>
    ModuleCat.hom_ext (LinearMap.ext fun y => by
      change N.mkQ (DirectSum.lof k D _ i ((F.map φ.op).app i y)) =
        N.mkQ (DirectSum.lof k D _ j ((F.obj (op j)).map φ y))
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact hN φ y)
  have hcomp : (coend.desc g hg).hom ∘ₗ
      (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) = N.mkQ :=
    DirectSum.linearMap_ext k fun d => LinearMap.ext fun y => by
      change (coend.desc g hg).hom
        ((DirectSum.toModule k D _ fun d => (coend.ι F d).hom) (DirectSum.lof k D _ d y)) =
          N.mkQ (DirectSum.lof k D _ d y)
      rw [DirectSum.toModule_lof]
      exact congrArg (fun φ => φ.hom y) (coend.ι_desc g hg d)
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hx' : N.mkQ x = 0 := by
    rw [← hcomp, LinearMap.comp_apply, hx, map_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
  exact hx'

/-- Each difference `ι_i (F(φ, i) y) - ι_j (F(j, φ) y)` lies in the kernel of
`⨁_d F(d, d) ⟶ ∫^d F(d, d)` (the cowedge condition). -/
theorem coend_toModule_relation_mem_ker (F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{w} k) [HasCoend F]
    ⦃i j : D⦄ (φ : i ⟶ j) (y : (F.obj (op j)).obj i) :
    DirectSum.lof k D _ i ((F.map φ.op).app i y) -
        DirectSum.lof k D _ j ((F.obj (op j)).map φ y) ∈
      LinearMap.ker (DirectSum.toModule k D _ fun d => (coend.ι F d).hom) := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, DirectSum.toModule_lof, DirectSum.toModule_lof]
  exact congrArg (fun ψ => ψ.hom y) (coend.condition F φ)

end CoendPresentation

section MoritaDirection

variable (K : Type u) [Field K]

/-- Freed's composite, in our direction: Freed (p. 24) prints a 1-morphism `A₀ → A₁` as an
`(A₁, A₀)`-bimodule, our `A₁ ⟶ A₀`, and `B' ∘ B = B' ⊗_{A₁} B`; here `B : A₁ ⟶ A₀`,
`B' : A₂ ⟶ A₁`, and the carrier of `B' ≫ B` is the relative tensor product of `B'` and `B`.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem moritaAlg_freed_comp (A₀ A₁ A₂ : MoritaAlg K) (B : A₁ ⟶ A₀) (B' : A₂ ⟶ A₁) :
    (B' ≫ B).hom.X = Bimod.TensorBimod.X B'.hom B.hom :=
  rfl

end MoritaDirection

section CompPresentation

universe w u₁ u₃

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]

/-- The composite in BDSV's order of factors (Definition 2.8, p. 10: `Q(e, d) ⊗ P(d, c)`, with
`(q·f, p) ∼ (q, f·p)`): through the braiding of `ModuleCat`, the maps `coend.ι` identify
`q ⊗ f·p` and `q·f ⊗ p` for `f : d ⟶ d'`, `q ∈ Q(e, d)`, `p ∈ P(d', c)`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem comp_swap_cowedge (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E) (c : C)
    {d d' : D} (f : d ⟶ d') :
    (Q.functor.obj (op e)).obj d ◁ (P.functor.map f.op).app c ≫ (β_ _ _).hom ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d =
      (Q.functor.obj (op e)).map f ▷ _ ≫ (β_ _ _).hom ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d' :=
  (BraidedCategory.braiding_naturality_right_assoc _ _ _).trans
    ((congrArg ((β_ _ _).hom ≫ ·)
      (coend.condition (((P.compIntegrand Q).obj (op e)).obj c) f)).trans
      (BraidedCategory.braiding_naturality_left_assoc _ _ _).symm)

/-- The composite `Q ∘ P` acts on morphisms of `C` through `P`: for `f : c ⟶ c'` the map
`(Q ∘ P)(e, f)` restricts along `coend.ι` to `P(d, f) ⊗ Q(e, d)`. -/
theorem comp_obj_map_ι (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E)
    {c c' : C} (f : c ⟶ c') (d : D) :
    coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d ≫ ((P.comp Q).functor.obj (op e)).map f =
      (P.functor.obj (op d)).map f ▷ (Q.functor.obj (op e)).obj d ≫
        coend.ι (((P.compIntegrand Q).obj (op e)).obj c') d :=
  coend.ι_map (((P.compIntegrand Q).obj (op e)).map f) d

/-- On elements: `(Q ∘ P)(e, f)` sends the class of `p ⊗ q` to the class of `P(d, f) p ⊗ q`. -/
theorem comp_obj_map_tmul (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) (e : E)
    {c c' : C} (f : c ⟶ c') (d : D) (p : (P.functor.obj (op d)).obj c)
    (q : (Q.functor.obj (op e)).obj d) :
    (((P.comp Q).functor.obj (op e)).map f).hom
        ((coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom (p ⊗ₜ q)) =
      (coend.ι (((P.compIntegrand Q).obj (op e)).obj c') d).hom
        (((P.functor.obj (op d)).map f).hom p ⊗ₜ q) :=
  congrArg (fun φ => φ.hom (p ⊗ₜ q)) (comp_obj_map_ι P Q e f d)

/-- The composite `Q ∘ P` acts on morphisms of `E` through `Q`: for `g : e' ⟶ e` the map
`(Q ∘ P)(g, c)` restricts along `coend.ι` to `P(d, c) ⊗ Q(g, d)`. -/
theorem comp_map_app_ι (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) {e e' : E}
    (g : e' ⟶ e) (c : C) (d : D) :
    coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d ≫ ((P.comp Q).functor.map g.op).app c =
      (P.functor.obj (op d)).obj c ◁ (Q.functor.map g.op).app d ≫
        coend.ι (((P.compIntegrand Q).obj (op e')).obj c) d :=
  coend.ι_map (((P.compIntegrand Q).map g.op).app c) d

/-- On elements: `(Q ∘ P)(g, c)` sends the class of `p ⊗ q` to the class of `p ⊗ Q(g, d) q`. -/
theorem comp_map_app_tmul (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E) {e e' : E}
    (g : e' ⟶ e) (c : C) (d : D) (p : (P.functor.obj (op d)).obj c)
    (q : (Q.functor.obj (op e)).obj d) :
    (((P.comp Q).functor.map g.op).app c).hom
        ((coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom (p ⊗ₜ q)) =
      (coend.ι (((P.compIntegrand Q).obj (op e')).obj c) d).hom
        (p ⊗ₜ ((Q.functor.map g.op).app d).hom q) :=
  congrArg (fun φ => φ.hom (p ⊗ₜ q)) (comp_map_app_ι P Q g c d)

end CompPresentation

section CompQuotient

universe w u₁ u₃

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C]
  {D : Type w} [Category.{w} D] [Preadditive D] [Linear k D] [DecidableEq D]
  {E : Type u₃} [Category.{w} E] [Preadditive E] [Linear k E]
  (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E)

/-- The composite `(Q ∘ P)(e, c)` is the quotient of `⨁_d P(d, c) ⊗ Q(e, d)` by the relations
`p·f ⊗ q ∼ p ⊗ f·q` (Gunningham–Jordan–Safronov, Definition 1.4, p. 6): the sum `π` of the maps
`coend.ι` is onto, and its kernel is spanned by the differences
`ι_d (p·f ⊗ q) - ι_{d'} (p ⊗ f·q)` for `f : d ⟶ d'`, `p ∈ P(d', c)`, `q ∈ Q(e, d)`.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem comp_quotient_presentation (e : E) (c : C) :
    let π := DirectSum.toModule k D _ fun d =>
      (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom
    Function.Surjective π ∧ LinearMap.ker π = Submodule.span k {x | ∃ (d d' : D) (f : d ⟶ d')
      (p : (P.functor.obj (op d')).obj c) (q : (Q.functor.obj (op e)).obj d),
      x = DirectSum.lof k D _ d (((P.functor.map f.op).app c).hom p ⊗ₜ q) -
        DirectSum.lof k D _ d' (p ⊗ₜ ((Q.functor.obj (op e)).map f).hom q)} :=
  ⟨coend_toModule_surjective (((P.compIntegrand Q).obj (op e)).obj c),
    le_antisymm
      (coend_toModule_ker_le (((P.compIntegrand Q).obj (op e)).obj c) _ fun i j φ y => by
        let F := ((P.compIntegrand Q).obj (op e)).obj c
        let L : ((F.obj (op j)).obj i : Type w) →ₗ[k]
            DirectSum D fun d => ((F.obj (op d)).obj d : Type w) :=
          DirectSum.lof k D _ i ∘ₗ ((F.map φ.op).app i).hom -
            DirectSum.lof k D _ j ∘ₗ ((F.obj (op j)).map φ).hom
        have key : ∀ N : Submodule k (DirectSum D fun d => ((F.obj (op d)).obj d : Type w)),
            (∀ (p : (P.functor.obj (op j)).obj c) (q : (Q.functor.obj (op e)).obj i),
              L (p ⊗ₜ q) ∈ N) → ∀ y, L y ∈ N := fun N h y => by
          refine TensorProduct.induction_on y ?_ h ?_
          · exact (congrArg (· ∈ N) (map_zero L)).mpr N.zero_mem
          · intro a b ha hb
            exact (congrArg (· ∈ N) (map_add L a b)).mpr (N.add_mem ha hb)
        refine key _ (fun p q => ?_) y
        exact Submodule.subset_span ⟨i, j, φ, p, q, rfl⟩)
      (Submodule.span_le.mpr fun _ ⟨_, _, φ, p, q, hx⟩ =>
        hx ▸ coend_toModule_relation_mem_ker (((P.compIntegrand Q).obj (op e)).obj c) φ
          (p ⊗ₜ q))⟩

end CompQuotient

section Variance

variable (k : Type u) [CommRing k] {C D : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D]

/-- In `F_*` a morphism `g` of `C` acts on `x : d ⟶ F c` by composition with `F g` in `D`. -/
theorem toLinearProfunctor_obj_map (F : C ⥤ D) [F.Additive] [F.Linear k] (d : D) {c c' : C}
    (g : c ⟶ c') (x : d ⟶ F.obj c) :
    (((F.toLinearProfunctor k).functor.obj (op d)).map g).hom x = x ≫ F.map g :=
  rfl

/-- In `F_*` a morphism `f : d' ⟶ d` of `D` acts on `x : d ⟶ F c` by precomposition. -/
theorem toLinearProfunctor_map_app (F : C ⥤ D) [F.Additive] [F.Linear k] {d d' : D}
    (f : d' ⟶ d) (c : C) (x : d ⟶ F.obj c) :
    (((F.toLinearProfunctor k).functor.map f.op).app c).hom x = f ≫ x :=
  rfl

/-- In `F^*` a morphism `h` of `D` acts on `x : F c ⟶ d` by composition in `D`. -/
theorem toLinearProfunctorRev_obj_map (F : C ⥤ D) [F.Additive] [F.Linear k] (c : C) {d d' : D}
    (h : d ⟶ d') (x : F.obj c ⟶ d) :
    (((F.toLinearProfunctorRev k).functor.obj (op c)).map h).hom x = x ≫ h :=
  rfl

/-- In `F^*` a morphism `g : c' ⟶ c` of `C` acts on `x : F c ⟶ d` by precomposition with
`F g`. -/
theorem toLinearProfunctorRev_map_app (F : C ⥤ D) [F.Additive] [F.Linear k] {c c' : C}
    (g : c' ⟶ c) (d : D) (x : F.obj c ⟶ d) :
    (((F.toLinearProfunctorRev k).functor.map g.op).app d).hom x = F.map g ≫ x :=
  rfl

/-- `(−)_*` preserves identities. -/
theorem toLinearProfunctorMap_id (F : C ⥤ D) [F.Additive] [F.Linear k] :
    Functor.toLinearProfunctorMap k (𝟙 F) = 𝟙 (F.toLinearProfunctor k) := by
  apply InducedCategory.hom_ext
  ext d c x
  exact Category.comp_id _

/-- `(−)_*` preserves vertical composition. -/
theorem toLinearProfunctorMap_comp {F G H : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive]
    [G.Linear k] [H.Additive] [H.Linear k] (α : F ⟶ G) (β : G ⟶ H) :
    Functor.toLinearProfunctorMap k (α ≫ β) =
      Functor.toLinearProfunctorMap k α ≫ Functor.toLinearProfunctorMap k β := by
  apply InducedCategory.hom_ext
  ext d c x
  exact (Category.assoc _ _ _).symm

/-- The identity bimodule `C ⇸ C` is representable: it is `(𝟭 C)_*`. -/
theorem id_isRepresentable : (LinearProfunctor.id k C).IsRepresentable :=
  ⟨𝟭 C, inferInstance, inferInstance,
    ⟨⟨⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩, ⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩,
      by apply InducedCategory.hom_ext; ext d c x; rfl,
      by apply InducedCategory.hom_ext; ext d c x; rfl⟩⟩⟩

/-- The identity bimodule `C ⇸ C` is corepresentable: it is `(𝟭 C)^*`. -/
theorem id_isCorepresentable : (LinearProfunctor.id k C).IsCorepresentable :=
  ⟨𝟭 C, inferInstance, inferInstance,
    ⟨⟨⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩, ⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩,
      by apply InducedCategory.hom_ext; ext d c x; rfl,
      by apply InducedCategory.hom_ext; ext d c x; rfl⟩⟩⟩

/-- The bimodule of the identity functor is the identity bimodule: `(𝟭 C)_* ≅ 1_C`, through
the identity maps of the spaces `C(c', c)`. -/
theorem toLinearProfunctor_functor_id :
    Nonempty ((𝟭 C).toLinearProfunctor k ≅ LinearProfunctor.id k C) :=
  ⟨⟨⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩, ⟨{ app := fun _ => { app := fun _ => 𝟙 _ } }⟩,
    by apply InducedCategory.hom_ext; ext d c x; rfl,
    by apply InducedCategory.hom_ext; ext d c x; rfl⟩⟩

end Variance

section Corepresentable

/-- The corepresentable bimodule `F^* : M₂(ℚ) ⇸ ℚ` of the scalar-matrix functor
`F : ℚ ⥤ M₂(ℚ)`, `F^*(⋆, ⋆) = Hom(F ⋆, ⋆) = M₂(ℚ)`. -/
def scalarMat2Rev : LinearProfunctor ℚ (SingleObj Mat2) (SingleObj ℚ) :=
  scalarMat2.toLinearProfunctorRev ℚ

/-- The value of `F^*` at the single objects is `Hom(F ⋆, ⋆) = M₂(ℚ)`. -/
theorem scalarMat2Rev_obj :
    (scalarMat2Rev.functor.obj (op (SingleObj.star ℚ))).obj starMat2 = ModuleCat.of ℚ Mat2 :=
  rfl

/-- In `F^*` the covariant variable, a matrix `h`, acts on `x` by composition in `M₂(ℚ)`,
`x ≫ h = h x`: `E₁₂` acting on `E₂₁` gives `E₁₂ E₂₁ = E₁₁` (not `E₂₂`). -/
theorem scalarMat2Rev_covariant_action :
    ((scalarMat2Rev.functor.obj (op (SingleObj.star ℚ))).map (X := starMat2) (Y := starMat2)
        (Matrix.single 0 1 1)).hom (Matrix.single 1 0 1) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  change matHom (Matrix.single 1 0 1) ≫ matHom (Matrix.single 0 1 1) = matHom (Matrix.single 0 0 1)
  exact singleObj_matrix_comp

/-- In `F^*` the contravariant variable `r ∈ ℚ` acts on `x ∈ M₂(ℚ)` as
`F r ≫ x = x (r·1) = r • x`. -/
theorem scalarMat2Rev_contravariant_action (r : ℚ) (x : Mat2) :
    ((scalarMat2Rev.functor.map (X := op (SingleObj.star ℚ)) (Y := op (SingleObj.star ℚ))
        (show SingleObj.star ℚ ⟶ SingleObj.star ℚ from r).op).app starMat2).hom x = r • x := by
  change x * algebraMap ℚ Mat2 r = r • x
  rw [← Algebra.commutes r x]
  exact (Algebra.smul_def r x).symm

/-- Variance of `F^*` on a noncommutative algebra, for `F` the identity functor of `M₂(ℚ)`: the
contravariant variable acts by precomposition, so `E₁₂` sends `E₂₁` to `E₁₂ ≫ E₂₁ = E₂₁ E₁₂ = E₂₂`;
the covariant variable acts by postcomposition, so `E₁₂` sends `E₂₁` to
`E₂₁ ≫ E₁₂ = E₁₂ E₂₁ = E₁₁`. -/
theorem toLinearProfunctorRev_matrix_orientation :
    ((((𝟭 (SingleObj Mat2)).toLinearProfunctorRev ℚ).functor.map
        (X := op starMat2) (Y := op starMat2)
        (show starMat2 ⟶ starMat2 from Matrix.single 0 1 1).op).app starMat2).hom
        (Matrix.single 1 0 1) =
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    ((((𝟭 (SingleObj Mat2)).toLinearProfunctorRev ℚ).functor.obj (op starMat2)).map
        (X := starMat2) (Y := starMat2) (Matrix.single 0 1 1)).hom (Matrix.single 1 0 1) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  constructor
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]

/-- `F^*` of the scalar-matrix functor is corepresentable (the source's Definition 2.9). -/
theorem scalarMat2Rev_isCorepresentable : scalarMat2Rev.IsCorepresentable :=
  toLinearProfunctorRev_isCorepresentable ℚ scalarMat2

/-- The zero `K`-`K` bimodule `ofBimodule K K K PUnit` is not corepresentable: every
`F^*(⋆, ⋆) = End(F ⋆) = K` is nonzero. -/
theorem zero_bimodule_not_corepresentable (K : Type u) [Field K] :
    ¬ (LinearProfunctor.ofBimodule K K K PUnit.{u + 1}).IsCorepresentable := by
  rintro ⟨F, _, _, ⟨e⟩⟩
  have h := fun x : K =>
    congrArg (fun φ => ((φ.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom x)
      e.inv_hom_id
  have h1 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K)) = (1 : K) :=
    h 1
  have h0 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K)) = (0 : K) :=
    h 0
  have hu : ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K) =
      ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K) :=
    rfl
  have h10 : (1 : K) = 0 := h1.symm.trans ((congrArg _ hu).trans h0)
  exact one_ne_zero h10

/-- Representable does not imply corepresentable: `F_* : ℚ ⇸ M₂(ℚ)` of the scalar-matrix functor
is representable (`scalarMat2Prof_isRepresentable`), but a corepresenting functor would be a
linear functor `M₂(ℚ) ⥤ ℚ`, and there is none. -/
theorem scalarMat2Prof_not_isCorepresentable : ¬ scalarMat2Prof.IsCorepresentable := by
  rintro ⟨G, _, _, _⟩
  exact SingleObj.not_additive_functor_matrix_two_rat G

/-- Corepresentable does not imply representable: `F^* : M₂(ℚ) ⇸ ℚ` of the scalar-matrix functor
is corepresentable (`scalarMat2Rev_isCorepresentable`), but a representing functor would be a
linear functor `M₂(ℚ) ⥤ ℚ`, and there is none. -/
theorem scalarMat2Rev_not_isRepresentable : ¬ scalarMat2Rev.IsRepresentable := by
  rintro ⟨G, _, _, _⟩
  exact SingleObj.not_additive_functor_matrix_two_rat G

end Corepresentable

section TwoCell

/-- The natural transformation of the scalar-matrix functor `F : ℚ ⥤ M₂(ℚ)` to itself
whose component is the matrix `m` (every matrix commutes with the scalar matrices). -/
def scalarMat2Trans (m : Mat2) : scalarMat2 ⟶ scalarMat2 where
  app _ := matHom m
  naturality _ _ r := (Algebra.commutes (R := ℚ) (A := Mat2) r m).symm

/-- A concrete 2-cell: for the transformation `α` of the scalar-matrix functor with component
`E₁₂`, the map `α_*` sends `E₂₁` to `E₂₁ ≫ E₁₂ = E₁₂ E₂₁ = E₁₁` (composition with `α` after, not
before: the other order would give `E₂₂`). -/
theorem toLinearProfunctorMap_scalarMat2Trans :
    (((Functor.toLinearProfunctorMap ℚ (scalarMat2Trans (Matrix.single 0 1 1))).hom.app
        (op starMat2)).app (SingleObj.star ℚ)).hom (Matrix.single 1 0 1) =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  change matHom (Matrix.single 1 0 1) ≫ matHom (Matrix.single 0 1 1) = matHom (Matrix.single 0 0 1)
  exact singleObj_matrix_comp

end TwoCell

section BimoduleMaps

variable (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {M N P : Type u} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
  [AddCommGroup P] [Module k P] [Module A P] [Module Bᵐᵒᵖ P]
  [IsScalarTower k A P] [IsScalarTower k Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]

/-- The 2-cell of a bimodule map `φ : M → N` is `φ` at the single objects. -/
theorem ofBimoduleMap_app (φ : M →ₗ[k] N) (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m)
    (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m) (m : M) :
    (((LinearProfunctor.ofBimoduleMap k A B φ hA hB).hom.app (op (SingleObj.star B))).app
      (SingleObj.star A)).hom m = φ m :=
  rfl

/-- The identity bimodule map goes to the identity 2-cell. -/
theorem ofBimoduleMap_id :
    LinearProfunctor.ofBimoduleMap k A B (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl)
      (fun _ _ => rfl) = 𝟙 (LinearProfunctor.ofBimodule k A B M) :=
  rfl

/-- A composite of bimodule maps goes to the composite of the 2-cells. -/
theorem ofBimoduleMap_comp (φ : M →ₗ[k] N) (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m)
    (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m) (ψ : N →ₗ[k] P)
    (hA' : ∀ (a : A) (n : N), ψ (a • n) = a • ψ n)
    (hB' : ∀ (b : Bᵐᵒᵖ) (n : N), ψ (b • n) = b • ψ n) :
    LinearProfunctor.ofBimoduleMap k A B (ψ ∘ₗ φ)
        (fun a m => (congrArg ψ (hA a m)).trans (hA' a (φ m)))
        (fun b m => (congrArg ψ (hB b m)).trans (hB' b (φ m))) =
      LinearProfunctor.ofBimoduleMap k A B φ hA hB ≫
        LinearProfunctor.ofBimoduleMap k A B ψ hA' hB' :=
  rfl

/-- Faithfulness: a bimodule map is determined by its 2-cell. -/
theorem ofBimoduleMap_injective (φ ψ : M →ₗ[k] N)
    (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m) (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m)
    (hA' : ∀ (a : A) (m : M), ψ (a • m) = a • ψ m)
    (hB' : ∀ (b : Bᵐᵒᵖ) (m : M), ψ (b • m) = b • ψ m)
    (h : LinearProfunctor.ofBimoduleMap k A B φ hA hB =
      LinearProfunctor.ofBimoduleMap k A B ψ hA' hB') : φ = ψ :=
  LinearMap.ext fun m => congrArg
    (fun α : LinearProfunctor.ofBimodule k A B M ⟶ LinearProfunctor.ofBimodule k A B N =>
      ((α.hom.app (op (SingleObj.star B))).app (SingleObj.star A)).hom m) h

/-- Fullness: every 2-cell between the bimodules of `M` and `N` is the 2-cell of a bimodule map,
its component at the single objects. -/
theorem ofBimoduleMap_surjective
    (α : LinearProfunctor.ofBimodule k A B M ⟶ LinearProfunctor.ofBimodule k A B N) :
    ∃ (φ : M →ₗ[k] N) (hA : ∀ (a : A) (m : M), φ (a • m) = a • φ m)
      (hB : ∀ (b : Bᵐᵒᵖ) (m : M), φ (b • m) = b • φ m),
      LinearProfunctor.ofBimoduleMap k A B φ hA hB = α :=
  ⟨((α.hom.app (op (SingleObj.star B))).app (SingleObj.star A)).hom,
    fun a m => congrArg (fun ψ => ψ.hom m)
      ((α.hom.app (op (SingleObj.star B))).naturality
        (X := SingleObj.star A) (Y := SingleObj.star A) a),
    fun b m => congrArg (fun ψ => (ψ.app (SingleObj.star A)).hom m)
      (α.hom.naturality (X := op (SingleObj.star B)) (Y := op (SingleObj.star B))
        (show SingleObj.star B ⟶ SingleObj.star B from b.unop).op),
    rfl⟩

end BimoduleMaps

section ConcreteBimoduleMaps

/-- `M₂(ℚ)` as an `(M₂(ℚ), ℚ)`-bimodule, a bimodule `M₂(ℚ) ⇸ ℚ` of one-object
categories. -/
abbrev mat2RatBimod : LinearProfunctor ℚ (SingleObj (Matrix (Fin 2) (Fin 2) ℚ)) (SingleObj ℚ) :=
  LinearProfunctor.ofBimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- Right multiplication by `E₁₂`, a map of `(M₂(ℚ), ℚ)`-bimodules, as a 2-cell. -/
def mulRightE12 : mat2RatBimod ⟶ mat2RatBimod :=
  LinearProfunctor.ofBimoduleMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
    (LinearMap.mulRight ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ))
    (fun a m => by
      rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun b m => by
      rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, ← MulOpposite.op_unop b,
        op_smul_eq_smul, op_smul_eq_smul, Matrix.smul_mul])

/-- A concrete bimodule map: the 2-cell of right multiplication by `E₁₂` sends `E₂₁` to
`E₂₁ E₁₂ = E₂₂`. -/
theorem mulRightE12_app :
    ((mulRightE12.hom.app (op (SingleObj.star ℚ))).app
      (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))).hom (Matrix.single 1 0 1) =
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 = Matrix.single 1 1 1
  rw [Matrix.single_mul_single_same, mul_one]

/-- A linear map that is not a bimodule map gives no 2-cell: left multiplication by `E₁₂` on
`M₂(ℚ)` is not the component of any 2-cell of the `(M₂(ℚ), ℚ)`-bimodule `M₂(ℚ)`, since it does not
commute with the left action of `E₂₁` (`E₁₂ E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ E₁₂`). -/
theorem mulLeftE12_not_two_cell :
    ¬ ∃ α : mat2RatBimod ⟶ mat2RatBimod, ∀ x : Matrix (Fin 2) (Fin 2) ℚ,
      ((α.hom.app (op (SingleObj.star ℚ))).app (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))).hom x =
        Matrix.single 0 1 1 * x := by
  rintro ⟨α, hα⟩
  let φ : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ := fun x =>
    ((α.hom.app (op (SingleObj.star ℚ))).app (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))).hom x
  have nat : φ (Matrix.single 1 0 1 * 1) = Matrix.single 1 0 1 * φ 1 :=
    congrArg (fun ψ => ψ.hom (1 : Matrix (Fin 2) (Fin 2) ℚ))
      ((α.hom.app (op (SingleObj.star ℚ))).naturality
        (X := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
        (Y := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)) (matHom (Matrix.single 1 0 1)))
  have h1 : φ (Matrix.single 1 0 1 * 1) = Matrix.single 0 1 1 * (Matrix.single 1 0 1 * 1) := hα _
  have h2 : φ 1 = Matrix.single 0 1 1 * 1 := hα _
  rw [h1, h2, mul_one, mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    mul_one] at nat
  have h := congrFun (congrFun nat 0) 0
  rw [Matrix.single_apply_same, Matrix.single_apply_of_ne _ _ _ _ _ (by decide)] at h
  exact one_ne_zero h

end ConcreteBimoduleMaps

section MoritaTwoCells

variable {K : Type u} [Field K]

/-- The inclusion `ALG_K → Bimod_K` sends the identity 2-cell to the identity 2-cell. -/
theorem moritaToLinearProfunctorMap_id {A B : AlgCat.{u} K} (f : MoritaAlg.of A ⟶ MoritaAlg.of B) :
    MoritaAlg.toLinearProfunctorMap (𝟙 f) = 𝟙 (MoritaAlg.toLinearProfunctor f) :=
  rfl

/-- The inclusion `ALG_K → Bimod_K` preserves vertical composition of 2-cells. -/
theorem moritaToLinearProfunctorMap_comp {A B : AlgCat.{u} K}
    {f g h : MoritaAlg.of A ⟶ MoritaAlg.of B} (η : f ⟶ g) (θ : g ⟶ h) :
    MoritaAlg.toLinearProfunctorMap (η ≫ θ) =
      MoritaAlg.toLinearProfunctorMap η ≫ MoritaAlg.toLinearProfunctorMap θ :=
  rfl

/-- The inclusion is faithful on 2-cells: a bimodule map is determined by its natural
transformation. -/
theorem moritaToLinearProfunctorMap_injective {A B : AlgCat.{u} K}
    {f g : MoritaAlg.of A ⟶ MoritaAlg.of B} :
    Function.Injective (MoritaAlg.toLinearProfunctorMap (f := f) (g := g)) := fun _ _ h =>
  InducedBicategory.hom₂_ext (Bimod.Hom.ext (congrArg
    (fun α : MoritaAlg.toLinearProfunctor f ⟶ MoritaAlg.toLinearProfunctor g =>
      (α.hom.app (op (SingleObj.star B))).app (SingleObj.star A)) h))

/-- The inclusion is full on 2-cells: every natural transformation between the bimodules of two
1-cells of `ALG_K` comes from a bimodule map, its component at the single objects. -/
theorem moritaToLinearProfunctorMap_surjective {A B : AlgCat.{u} K}
    {f g : MoritaAlg.of A ⟶ MoritaAlg.of B} :
    Function.Surjective (MoritaAlg.toLinearProfunctorMap (f := f) (g := g)) := fun α =>
  ⟨⟨{ hom := (α.hom.app (op (SingleObj.star B))).app (SingleObj.star A)
      left_act_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun (a : A) x => ?_
        exact congrArg (fun ψ => ψ.hom x)
          ((α.hom.app (op (SingleObj.star B))).naturality
            (X := SingleObj.star A) (Y := SingleObj.star A) a)
      right_act_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun x (b : B) => ?_
        exact congrArg (fun ψ => (ψ.app (SingleObj.star A)).hom x)
          (α.hom.naturality (X := op (SingleObj.star B)) (Y := op (SingleObj.star B))
            (show SingleObj.star B ⟶ SingleObj.star B from b).op) }⟩,
    rfl⟩

/-- A linear map `φ : V → W` as a 2-cell of `ALG_K` between the scalar `K`-`K` bimodules
on `V` and on `W`. -/
def scalarBimodMap {V W : ModuleCat.{u} K} (φ : V ⟶ W) :
    (InducedBicategory.mkHom (scalarBimod K V) : unitAlg K ⟶ unitAlg K) ⟶
      InducedBicategory.mkHom (scalarBimod K W) :=
  ⟨{ hom := φ
     left_act_hom := by
       refine ModuleCat.MonoidalCategory.tensor_ext fun (a : K) x => ?_
       exact map_smul φ.hom a x
     right_act_hom := by
       refine ModuleCat.MonoidalCategory.tensor_ext fun x (a : K) => ?_
       exact map_smul φ.hom a x }⟩

/-- A concrete 2-cell: for the swap of `ℚ × ℚ`, a map of `ℚ`-`ℚ` bimodules, the natural
transformation of the inclusion sends `(1, 2)` to `(2, 1)` at the single objects. -/
theorem moritaToLinearProfunctorMap_swap :
    (((MoritaAlg.toLinearProfunctorMap
        (scalarBimodMap (V := ModuleCat.of ℚ (ℚ × ℚ)) (W := ModuleCat.of ℚ (ℚ × ℚ))
          (ModuleCat.ofHom ((LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))))).hom.app
        (op (SingleObj.star ℚ))).app (SingleObj.star ℚ)).hom ((1, 2) : ℚ × ℚ) =
      ((2, 1) : ℚ × ℚ) :=
  rfl

end MoritaTwoCells

section Laws

variable (k : Type u) [CommRing k] {C D : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D]

/-- A bimodule is additive in its contravariant variable: `-f` acts by the negative of the
action of `f`. -/
theorem linearProfunctor_map_neg (P : LinearProfunctor k C D) {d d' : D} (f : d ⟶ d') :
    P.functor.map (-f).op = -P.functor.map f.op := by
  have h := P.map_smul (-1 : k) f
  rwa [neg_one_smul, neg_one_smul] at h

/-- A bimodule is additive in its covariant variable: `-g` acts by the negative of the action
of `g`. -/
theorem linearProfunctor_obj_map_neg (P : LinearProfunctor k C D) (d : D) {c c' : C}
    (g : c ⟶ c') : (P.functor.obj (op d)).map (-g) = -(P.functor.obj (op d)).map g :=
  have := P.additive (op d)
  (P.functor.obj (op d)).map_neg

/-- A bimodule is `k`-linear in its contravariant variable: a `k`-linear combination of
morphisms of `D` acts by the same combination of their actions. -/
theorem linearProfunctor_map_comb (P : LinearProfunctor k C D) {d d' : D} (r s : k)
    (f f' : d ⟶ d') :
    P.functor.map (r • f + s • f').op = r • P.functor.map f.op + s • P.functor.map f'.op := by
  rw [P.map_add, P.map_smul, P.map_smul]

/-- A bimodule is `k`-linear in its covariant variable: a `k`-linear combination of morphisms
of `C` acts by the same combination of their actions. -/
theorem linearProfunctor_obj_map_comb (P : LinearProfunctor k C D) (d : D) {c c' : C} (r s : k)
    (g g' : c ⟶ c') :
    (P.functor.obj (op d)).map (r • g + s • g') =
      r • (P.functor.obj (op d)).map g + s • (P.functor.obj (op d)).map g' := by
  have := P.additive (op d)
  have := P.linear (op d)
  rw [Functor.map_add, Functor.map_smul, Functor.map_smul]

/-- The scalars of `k` act centrally: `r` times an identity morphism of `D` acts as
multiplication by `r`. -/
theorem linearProfunctor_contravariant_scalar (P : LinearProfunctor k C D) (d : D) (c : C) (r : k)
    (x : (P.functor.obj (op d)).obj c) :
    ((P.functor.map (r • 𝟙 d).op).app c).hom x = r • x := by
  rw [P.map_smul, op_id, P.functor.map_id]
  rfl

/-- The scalars of `k` act centrally: `r` times an identity morphism of `C` acts as
multiplication by `r`. -/
theorem linearProfunctor_covariant_scalar (P : LinearProfunctor k C D) (d : D) (c : C) (r : k)
    (x : (P.functor.obj (op d)).obj c) :
    ((P.functor.obj (op d)).map (r • 𝟙 c)).hom x = r • x := by
  have := P.additive (op d)
  have := P.linear (op d)
  rw [Functor.map_smul, Functor.map_id]
  rfl

/-- An endomorphism `e` of `d` and its complement `𝟙 d - e` split every element: this is what
makes idempotents of `D` split the values of a bimodule into a sum. -/
theorem linearProfunctor_contravariant_split (P : LinearProfunctor k C D) (d : D) (c : C)
    (e : d ⟶ d) (x : (P.functor.obj (op d)).obj c) :
    ((P.functor.map e.op).app c).hom x + ((P.functor.map (𝟙 d - e).op).app c).hom x = x := by
  have h := P.map_add e (𝟙 d - e)
  rw [add_sub_cancel, op_id, P.functor.map_id] at h
  exact (congrArg (fun φ => (φ.app c).hom x) h).symm

/-- The 2-cells `P ⟶ P'` are exactly the natural transformations of the underlying functors. -/
theorem linearProfunctor_hom_bijective (P P' : LinearProfunctor k C D) :
    Function.Bijective (fun α : P ⟶ P' => α.hom) :=
  ⟨fun _ _ h => InducedCategory.hom_ext h, fun β => ⟨⟨β⟩, rfl⟩⟩

end Laws

section Unit

variable (k : Type u) [CommRing k] {C D : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D]

/-- The pairing `P(d, c) ⊗ D(e, d) → P(e, c)`, `p ⊗ f ↦ p·f`, of a bimodule with the
morphisms of `D`. -/
def actPairing (P : LinearProfunctor k C D) (e d : D) (c : C) :
    (P.functor.obj (op d)).obj c ⊗ ModuleCat.of k (e ⟶ d) ⟶ (P.functor.obj (op e)).obj c :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (p : (P.functor.obj (op d)).obj c) (f : e ⟶ d) => ((P.functor.map f.op).app c).hom p)
    (fun p p' _ => map_add _ p p')
    (fun r p _ => map_smul _ r p)
    (fun p f f' => congrArg (fun φ => (φ.app c).hom p) (P.map_add f f'))
    (fun r p f => congrArg (fun φ => (φ.app c).hom p) (P.map_smul r f))))

/-- The identity bimodule is a unit for the composition: `(Hom_D ∘ P)(e, c) ≅ P(e, c)`, the class
of `p ⊗ f` with `p ∈ P(d, c)`, `f : e ⟶ d` going to `p·f` (the action of `f` on `p`). -/
theorem comp_id_unit (P : LinearProfunctor k C D) (e : D) (c : C) :
    ∃ φ : ((P.comp (LinearProfunctor.id k D)).functor.obj (op e)).obj c ≅
        (P.functor.obj (op e)).obj c,
      ∀ (d : D) (p : (P.functor.obj (op d)).obj c) (f : e ⟶ d),
        φ.hom.hom ((coend.ι (((P.compIntegrand (LinearProfunctor.id k D)).obj (op e)).obj c)
          d).hom (p ⊗ₜ f)) = ((P.functor.map f.op).app c).hom p := by
  let F := ((P.compIntegrand (LinearProfunctor.id k D)).obj (op e)).obj c
  let g : ∀ d : D, (F.obj (op d)).obj d ⟶ (P.functor.obj (op e)).obj c := fun d =>
    actPairing k P e d c
  have hg : ∀ ⦃d d' : D⦄ (h : d ⟶ d'),
      (F.map h.op).app d ≫ g d = (F.obj (op d')).map h ≫ g d' :=
    fun d d' h => ModuleCat.MonoidalCategory.tensor_ext fun p (f : e ⟶ d) =>
      (congrArg (fun φ => (φ.app c).hom p) (P.functor.map_comp h.op f.op)).symm
  let inv : (P.functor.obj (op e)).obj c ⟶ coend F :=
    ModuleCat.ofHom ((coend.ι F e).hom ∘ₗ (TensorProduct.mk k _ (e ⟶ e)).flip (𝟙 e))
  refine ⟨⟨coend.desc g hg, inv, ?_, ?_⟩, fun d p f => ?_⟩
  · refine coend.hom_ext (F := F) fun d => ?_
    have h1 : coend.ι F d ≫ coend.desc g hg ≫ inv = g d ≫ inv := coend.ι_desc_assoc g hg d inv
    refine h1.trans ((?_ : g d ≫ inv = coend.ι F d).trans (Category.comp_id _).symm)
    refine ModuleCat.MonoidalCategory.tensor_ext fun p (f : e ⟶ d) => ?_
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[k] (𝟙 e : e ⟶ e)))
      (coend.condition F f)
    exact h.trans (congrArg (fun x => (coend.ι F d).hom (p ⊗ₜ[k] x)) (Category.id_comp f))
  · ext p
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[k] (𝟙 e : e ⟶ e)))
      (coend.ι_desc g hg e)
    exact h.trans (congrArg (fun φ => (φ.app c).hom p) (P.functor.map_id (op e)))
  · exact congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[k] f)) (coend.ι_desc g hg d)

/-- A computed composite: the regular bimodule of `M₂(ℚ)` composed with itself has a value of
dimension `4` at the single objects, that of `M₂(ℚ) ⊗_{M₂(ℚ)} M₂(ℚ) = M₂(ℚ)`; before the
quotient, `M₂(ℚ) ⊗_ℚ M₂(ℚ)` has dimension `16`. -/
theorem comp_regularMat2_finrank :
    Module.finrank ℚ (((regularMat2.comp regularMat2).functor.obj (op starMat2)).obj starMat2) =
      4 := by
  obtain ⟨φ, -⟩ := comp_id_unit ℚ regularMat2 starMat2 starMat2
  exact φ.toLinearEquiv.finrank_eq.trans singleObj_matrix

end Unit

section UnitLeft

variable (k : Type u) [CommRing k] {C D : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D]

/-- The pairing `C(c', c) ⊗ P(e, c') → P(e, c)`, `f ⊗ p ↦ f·p`, of the morphisms of `C`
with a bimodule. -/
def coactPairing (P : LinearProfunctor k C D) (e : D) (c' c : C) :
    ModuleCat.of k (c' ⟶ c) ⊗ (P.functor.obj (op e)).obj c' ⟶ (P.functor.obj (op e)).obj c :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (f : c' ⟶ c) (p : (P.functor.obj (op e)).obj c') => ((P.functor.obj (op e)).map f).hom p)
    (fun f f' p => congrArg (fun φ => φ.hom p) ((P.additive (op e)).map_add (f := f) (g := f')))
    (fun r f p => congrArg (fun φ => φ.hom p) ((P.linear (op e)).map_smul f r))
    (fun _ p p' => map_add _ p p')
    (fun r _ p => map_smul _ r p)))

/-- The identity bimodule is a unit for the composition on the other side as well:
`(P ∘ Hom_C)(e, c) ≅ P(e, c)`, the class of `f ⊗ p` with `f : c' ⟶ c`, `p ∈ P(e, c')` going to
`f·p` (the action of `f` on `p`). -/
theorem id_comp_unit (P : LinearProfunctor k C D) (e : D) (c : C) :
    ∃ φ : (((LinearProfunctor.id k C).comp P).functor.obj (op e)).obj c ≅
        (P.functor.obj (op e)).obj c,
      ∀ (c' : C) (f : c' ⟶ c) (p : (P.functor.obj (op e)).obj c'),
        φ.hom.hom ((coend.ι ((((LinearProfunctor.id k C).compIntegrand P).obj (op e)).obj c)
          c').hom (f ⊗ₜ p)) = ((P.functor.obj (op e)).map f).hom p := by
  let F := (((LinearProfunctor.id k C).compIntegrand P).obj (op e)).obj c
  let g : ∀ c' : C, (F.obj (op c')).obj c' ⟶ (P.functor.obj (op e)).obj c := fun c' =>
    coactPairing k P e c' c
  have hg : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      (F.map h.op).app c₁ ≫ g c₁ = (F.obj (op c₂)).map h ≫ g c₂ :=
    fun c₁ c₂ h => ModuleCat.MonoidalCategory.tensor_ext fun (f : c₂ ⟶ c) p =>
      congrArg (fun φ => φ.hom p) ((P.functor.obj (op e)).map_comp h f)
  let inv : (P.functor.obj (op e)).obj c ⟶ coend F :=
    ModuleCat.ofHom ((coend.ι F c).hom ∘ₗ TensorProduct.mk k (c ⟶ c) _ (𝟙 c))
  refine ⟨⟨coend.desc g hg, inv, ?_, ?_⟩, fun c' f p => ?_⟩
  · refine coend.hom_ext (F := F) fun c' => ?_
    have h1 : coend.ι F c' ≫ coend.desc g hg ≫ inv = g c' ≫ inv := coend.ι_desc_assoc g hg c' inv
    refine h1.trans ((?_ : g c' ≫ inv = coend.ι F c').trans (Category.comp_id _).symm)
    refine ModuleCat.MonoidalCategory.tensor_ext fun (f : c' ⟶ c) p => ?_
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ ((𝟙 c : c ⟶ c) ⊗ₜ[k] p))
      (coend.condition F f)
    exact h.symm.trans (congrArg (fun x => (coend.ι F c').hom (x ⊗ₜ[k] p)) (Category.comp_id f))
  · ext p
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ ((𝟙 c : c ⟶ c) ⊗ₜ[k] p))
      (coend.ι_desc g hg c)
    exact h.trans (congrArg (fun φ => φ.hom p) ((P.functor.obj (op e)).map_id c))
  · exact congrArg (fun φ => ModuleCat.Hom.hom φ (f ⊗ₜ[k] p)) (coend.ι_desc g hg c')

end UnitLeft

section StarComp

open scoped TensorProduct

variable (k : Type u) [CommRing k] {C D E : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [Category.{u} D] [Preadditive D] [Linear k D] [Category.{u} E] [Preadditive E] [Linear k E]

/-- `(−)_*` respects composition: the composite of `F_*` and `G_*` is `(F ⋙ G)_*`, the class of
`p ⊗ q` with `p : d ⟶ F c` and `q : e ⟶ G d` going to `q ≫ G p`. -/
theorem toLinearProfunctor_comp_iso (F : C ⥤ D) [F.Additive] [F.Linear k] (G : D ⥤ E)
    [G.Additive] [G.Linear k] :
    ∃ φ : (F.toLinearProfunctor k).comp (G.toLinearProfunctor k) ≅ (F ⋙ G).toLinearProfunctor k,
      ∀ (e : E) (c : C) (d : D) (p : d ⟶ F.obj c) (q : e ⟶ G.obj d),
        ((φ.hom.hom.app (op e)).app c).hom
            ((coend.ι ((((F.toLinearProfunctor k).compIntegrand (G.toLinearProfunctor k)).obj
              (op e)).obj c) d).hom (p ⊗ₜ q)) = q ≫ G.map p := by
  let P := F.toLinearProfunctor k
  let Q := G.toLinearProfunctor k
  let R := (F ⋙ G).toLinearProfunctor k
  let I : E → C → Dᵒᵖ ⥤ D ⥤ ModuleCat.{u} k := fun e c => ((P.compIntegrand Q).obj (op e)).obj c
  let g : ∀ (e : E) (c : C) (d : D), ((I e c).obj (op d)).obj d ⟶ (R.functor.obj (op e)).obj c :=
    fun e c d => coactPairing k Q e d (F.obj c)
  have hg : ∀ (e : E) (c : C) ⦃d d' : D⦄ (h : d ⟶ d'),
      ((I e c).map h.op).app d ≫ g e c d = ((I e c).obj (op d')).map h ≫ g e c d' :=
    fun e c d d' h => ModuleCat.MonoidalCategory.tensor_ext fun (p : d' ⟶ F.obj c) q =>
      congrArg (fun φ => φ.hom q) ((Q.functor.obj (op e)).map_comp h p)
  let inv : ∀ (e : E) (c : C), (R.functor.obj (op e)).obj c ⟶ coend (I e c) := fun e c =>
    ModuleCat.ofHom ((coend.ι (I e c) (F.obj c)).hom ∘ₗ
      TensorProduct.mk k (F.obj c ⟶ F.obj c) (e ⟶ G.obj (F.obj c)) (𝟙 (F.obj c)))
  let iso : ∀ (e : E) (c : C), coend (I e c) ≅ (R.functor.obj (op e)).obj c := fun e c =>
    { hom := coend.desc (g e c) (hg e c)
      inv := inv e c
      hom_inv_id := coend.hom_ext (F := I e c) fun d => by
        refine (coend.ι_desc_assoc (g e c) (hg e c) d (inv e c)).trans
          ((?_ : g e c d ≫ inv e c = coend.ι (I e c) d).trans (Category.comp_id _).symm)
        refine ModuleCat.MonoidalCategory.tensor_ext fun (p : d ⟶ F.obj c) q => ?_
        have h := congrArg (fun φ => ModuleCat.Hom.hom φ ((𝟙 (F.obj c)) ⊗ₜ[k] q))
          (coend.condition (I e c) p)
        exact h.symm.trans
          (congrArg (fun x => (coend.ι (I e c) d).hom (x ⊗ₜ[k] q)) (Category.comp_id p))
      inv_hom_id := by
        ext q
        have h := congrArg (fun φ => ModuleCat.Hom.hom φ ((𝟙 (F.obj c)) ⊗ₜ[k] q))
          (coend.ι_desc (g e c) (hg e c) (F.obj c))
        exact h.trans (congrArg (fun φ => φ.hom q) ((Q.functor.obj (op e)).map_id (F.obj c))) }
  have natC : ∀ (e : E) {c c' : C} (s : c ⟶ c'),
      ((P.comp Q).functor.obj (op e)).map s ≫ (iso e c').hom =
        (iso e c).hom ≫ (R.functor.obj (op e)).map s := fun e c c' s =>
    coend.hom_ext (F := I e c) fun d => by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (iso e c').hom) (comp_obj_map_ι P Q e s d))).trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (coend.ι_desc (g e c') (hg e c') d))).trans ?_
      refine Eq.trans ?_ (coend.ι_desc_assoc (g e c) (hg e c) d _).symm
      refine ModuleCat.MonoidalCategory.tensor_ext fun (p : d ⟶ F.obj c) q => ?_
      exact congrArg (fun φ => φ.hom q) ((Q.functor.obj (op e)).map_comp p (F.map s))
  have natE : ∀ {e e' : E} (t : e' ⟶ e) (c : C),
      ((P.comp Q).functor.map t.op).app c ≫ (iso e' c).hom =
        (iso e c).hom ≫ (R.functor.map t.op).app c := fun {e e'} t c =>
    coend.hom_ext (F := I e c) fun d => by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (iso e' c).hom) (comp_map_app_ι P Q t c d))).trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (coend.ι_desc (g e' c) (hg e' c) d))).trans ?_
      refine Eq.trans ?_ (coend.ι_desc_assoc (g e c) (hg e c) d _).symm
      refine ModuleCat.MonoidalCategory.tensor_ext fun (p : d ⟶ F.obj c) (q : e ⟶ G.obj d) => ?_
      exact Category.assoc t q (G.map p)
  refine ⟨InducedCategory.isoMk (NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun c => iso e.unop c) fun s => natC e.unop s)
    fun t => NatTrans.ext (funext fun c => natE t.unop c)), fun e c d p q => ?_⟩
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[k] q)) (coend.ι_desc (g e c) (hg e c) d)

end StarComp

section Twin

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- The left action of `A` on the carrier of a 1-cell `f : A ⟶ B` of `ALG_K`, as a ring
map into the `K`-linear endomorphisms: `a ↦ (x ↦ actLeft (a ⊗ x))`. -/
noncomputable def leftAction (f : MoritaAlg.of A ⟶ MoritaAlg.of B) :
    A →+* Module.End K f.hom.X where
  toFun a := f.hom.actLeft.hom ∘ₗ TensorProduct.mk K A f.hom.X a
  map_one' := by
    ext x
    have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
    change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
    rw [map_one, one_smul] at h
    exact h
  map_mul' a a' := by
    ext x
    have h := congrArg (fun φ => φ.hom ((a ⊗ₜ[K] a') ⊗ₜ[K] x)) f.hom.left_assoc
    change f.hom.actLeft.hom ((a * a') ⊗ₜ[K] x) =
      f.hom.actLeft.hom (a ⊗ₜ[K] f.hom.actLeft.hom (a' ⊗ₜ[K] x)) at h
    exact h
  map_zero' := by
    ext x
    exact (congrArg f.hom.actLeft.hom (TensorProduct.zero_tmul A x)).trans (map_zero _)
  map_add' a a' := by
    ext x
    exact (congrArg f.hom.actLeft.hom (TensorProduct.add_tmul a a' x)).trans (map_add _ _ _)

/-- The right action of `B` on the carrier of a 1-cell `f : A ⟶ B` of `ALG_K`, as a ring
map from `Bᵐᵒᵖ` into the `K`-linear endomorphisms: `op b ↦ (x ↦ actRight (x ⊗ b))`. -/
noncomputable def rightAction (f : MoritaAlg.of A ⟶ MoritaAlg.of B) :
    Bᵐᵒᵖ →+* Module.End K f.hom.X where
  toFun b := f.hom.actRight.hom ∘ₗ (TensorProduct.mk K f.hom.X B).flip b.unop
  map_one' := by
    ext x
    have h := congrArg (fun φ => φ.hom (x ⊗ₜ[K] (1 : K))) f.hom.actRight_one
    change f.hom.actRight.hom (x ⊗ₜ[K] algebraMap K B 1) = (1 : K) • x at h
    rw [map_one, one_smul] at h
    exact h
  map_mul' b b' := by
    ext x
    have h := congrArg (fun φ => φ.hom (x ⊗ₜ[K] (b'.unop ⊗ₜ[K] b.unop))) f.hom.right_assoc
    change f.hom.actRight.hom (x ⊗ₜ[K] (b'.unop * b.unop)) =
      f.hom.actRight.hom (f.hom.actRight.hom (x ⊗ₜ[K] b'.unop) ⊗ₜ[K] b.unop) at h
    exact h
  map_zero' := by
    ext x
    exact (congrArg f.hom.actRight.hom (TensorProduct.tmul_zero B x)).trans (map_zero _)
  map_add' b b' := by
    ext x
    exact (congrArg f.hom.actRight.hom (TensorProduct.tmul_add x b.unop b'.unop)).trans
      (map_add _ _ _)

/-- The carrier of a 1-cell `f : A ⟶ B` of `ALG_K` as a left `A`-module,
`a • x = actLeft (a ⊗ x)`. -/
noncomputable abbrev leftModule (f : MoritaAlg.of A ⟶ MoritaAlg.of B) : Module A f.hom.X :=
  Module.compHom f.hom.X (leftAction f)

/-- The carrier of a 1-cell `f : A ⟶ B` of `ALG_K` as a right `B`-module, that is, a
module over `Bᵐᵒᵖ` with `op b • x = actRight (x ⊗ b)`. -/
noncomputable abbrev rightModule (f : MoritaAlg.of A ⟶ MoritaAlg.of B) : Module Bᵐᵒᵖ f.hom.X :=
  Module.compHom f.hom.X (rightAction f)

attribute [local instance] leftModule rightModule

/-- The elementwise left action on the carrier of a 1-cell is the `actLeft` of Mathlib's
bimodule object. -/
theorem leftModule_smul (f : MoritaAlg.of A ⟶ MoritaAlg.of B) (a : A) (x : f.hom.X) :
    a • x = f.hom.actLeft.hom (a ⊗ₜ[K] x) :=
  rfl

/-- The elementwise right action on the carrier of a 1-cell is the `actRight` of Mathlib's
bimodule object. -/
theorem rightModule_smul (f : MoritaAlg.of A ⟶ MoritaAlg.of B) (b : B) (x : f.hom.X) :
    MulOpposite.op b • x = f.hom.actRight.hom (x ⊗ₜ[K] b) :=
  rfl

/-- The elementwise left action on the carrier of a 1-cell is compatible with the scalars. -/
theorem isScalarTower_left (f : MoritaAlg.of A ⟶ MoritaAlg.of B) : IsScalarTower K A f.hom.X :=
  ⟨fun r a x => (congrArg f.hom.actLeft.hom ((TensorProduct.mk K A f.hom.X).map_smul₂ r a x)).trans
    (map_smul _ _ _)⟩

/-- The elementwise right action on the carrier of a 1-cell is compatible with the scalars. -/
theorem isScalarTower_right (f : MoritaAlg.of A ⟶ MoritaAlg.of B) :
    IsScalarTower K Bᵐᵒᵖ f.hom.X :=
  ⟨fun r b x => (congrArg f.hom.actRight.hom ((TensorProduct.mk K f.hom.X B x).map_smul r b.unop)).trans
    (map_smul _ _ _)⟩

/-- The elementwise left and right actions on the carrier of a 1-cell commute: the carrier is an
`(A, B)`-bimodule in the elementwise sense. -/
theorem smulCommClass (f : MoritaAlg.of A ⟶ MoritaAlg.of B) : SMulCommClass A Bᵐᵒᵖ f.hom.X :=
  ⟨fun a b x => by
    have h := congrArg (fun φ => φ.hom ((a ⊗ₜ[K] x) ⊗ₜ[K] b.unop)) f.hom.middle_assoc
    change f.hom.actRight.hom (f.hom.actLeft.hom (a ⊗ₜ[K] x) ⊗ₜ[K] b.unop) =
      f.hom.actLeft.hom (a ⊗ₜ[K] f.hom.actRight.hom (x ⊗ₜ[K] b.unop)) at h
    exact h.symm⟩

attribute [local instance] isScalarTower_left isScalarTower_right smulCommClass

/-- The two encodings of the inclusion `ALG_K → Bimod_K` agree on 1-cells: the bimodule of
one-object categories of a 1-cell `f : A ⟶ B` of `ALG_K` is `ofBimodule` of its carrier, with
the elementwise actions `a • x = actLeft (a ⊗ x)` and `op b • x = actRight (x ⊗ b)`. -/
theorem moritaToLinearProfunctor_eq_ofBimodule (f : MoritaAlg.of A ⟶ MoritaAlg.of B) :
    MoritaAlg.toLinearProfunctor f = LinearProfunctor.ofBimodule K A B f.hom.X :=
  rfl

/-- A 2-cell `η : f ⟶ g` of `ALG_K` commutes with the left actions of the carriers. -/
theorem hom_smul_left {f g : MoritaAlg.of A ⟶ MoritaAlg.of B} (η : f ⟶ g) (a : A) (x : f.hom.X) :
    η.hom.hom.hom (a • x) = a • η.hom.hom.hom x :=
  congrArg (fun φ => φ.hom (a ⊗ₜ[K] x)) η.hom.left_act_hom

/-- A 2-cell `η : f ⟶ g` of `ALG_K` commutes with the right actions of the carriers. -/
theorem hom_smul_right {f g : MoritaAlg.of A ⟶ MoritaAlg.of B} (η : f ⟶ g) (b : Bᵐᵒᵖ)
    (x : f.hom.X) : η.hom.hom.hom (b • x) = b • η.hom.hom.hom x :=
  congrArg (fun φ => φ.hom (x ⊗ₜ[K] b.unop)) η.hom.right_act_hom

/-- The two encodings of the inclusion `ALG_K → Bimod_K` agree on 2-cells: the natural
transformation `MoritaAlg.toLinearProfunctorMap η` of a 2-cell `η : f ⟶ g` of `ALG_K` is
`ofBimoduleMap` of the underlying linear map of `η`, a map of the elementwise bimodules carried
by `f` and `g`. -/
theorem moritaToLinearProfunctorMap_eq_ofBimoduleMap {f g : MoritaAlg.of A ⟶ MoritaAlg.of B}
    (η : f ⟶ g) :
    MoritaAlg.toLinearProfunctorMap η =
      LinearProfunctor.ofBimoduleMap K A B η.hom.hom.hom (hom_smul_left η) (hom_smul_right η) :=
  rfl

end Twin

section Assoc

open scoped TensorProduct

variable {k : Type u} [CommRing k]

/-- A linear map out of a coend from a family of linear maps that satisfies the cowedge
condition elementwise. -/
theorem exists_coendDesc {D : Type u} [Category.{u} D] (F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{u} k) [HasCoend F]
    {M : Type u} [AddCommGroup M] [Module k M] (g : ∀ d : D, (F.obj (op d)).obj d →ₗ[k] M)
    (hg : ∀ ⦃d d' : D⦄ (h : d ⟶ d') (x : (F.obj (op d')).obj d),
      g d (((F.map h.op).app d).hom x) = g d' (((F.obj (op d')).map h).hom x)) :
    ∃ φ : (coend F : ModuleCat.{u} k) →ₗ[k] M, ∀ d x, φ ((coend.ι F d).hom x) = g d x := by
  let γ : ∀ d : D, (F.obj (op d)).obj d ⟶ ModuleCat.of k M := fun d => ModuleCat.ofHom (g d)
  have hγ : ∀ ⦃d d' : D⦄ (h : d ⟶ d'),
      (F.map h.op).app d ≫ γ d = (F.obj (op d')).map h ≫ γ d' :=
    fun _ _ h => ModuleCat.hom_ext (LinearMap.ext (hg h))
  exact ⟨(coend.desc γ hγ).hom, fun d x =>
    congrArg (fun φ => ModuleCat.Hom.hom φ x) (coend.ι_desc γ hγ d)⟩

/-- Two linear maps out of a coend that agree on the summands are equal. -/
theorem coend_linearMap_ext {D : Type u} [Category.{u} D] (F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{u} k)
    [HasCoend F] {M : Type u} [AddCommGroup M] [Module k M]
    {f g : (coend F : ModuleCat.{u} k) →ₗ[k] M}
    (h : ∀ d x, f ((coend.ι F d).hom x) = g ((coend.ι F d).hom x)) : f = g :=
  congrArg ModuleCat.Hom.hom (coend.hom_ext (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)
    fun d => ModuleCat.hom_ext (LinearMap.ext (h d)))

variable {C D E G : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [Category.{u} D]
  [Preadditive D] [Linear k D] [Category.{u} E] [Preadditive E] [Linear k E] [Category.{u} G]
  [Preadditive G] [Linear k G]

/-- Composition of bimodules is associative: `(R ∘ (Q ∘ P))(f, c) ≅ ((R ∘ Q) ∘ P)(f, c)`, the
class of `(p ⊗ q) ⊗ r` going to that of `p ⊗ (q ⊗ r)`. -/
theorem comp_assoc_iso (P : LinearProfunctor k C D) (Q : LinearProfunctor k D E)
    (R : LinearProfunctor k E G) (f : G) (c : C) :
    ∃ φ : (((P.comp Q).comp R).functor.obj (op f)).obj c ≅
        ((P.comp (Q.comp R)).functor.obj (op f)).obj c,
      ∀ (d : D) (e : E) (p : (P.functor.obj (op d)).obj c) (q : (Q.functor.obj (op e)).obj d)
        (r : (R.functor.obj (op f)).obj e),
        φ.hom.hom ((coend.ι ((((P.comp Q).compIntegrand R).obj (op f)).obj c) e).hom
            ((coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom (p ⊗ₜ q) ⊗ₜ r)) =
          (coend.ι (((P.compIntegrand (Q.comp R)).obj (op f)).obj c) d).hom
            (p ⊗ₜ (coend.ι (((Q.compIntegrand R).obj (op f)).obj d) e).hom (q ⊗ₜ r)) := by
  let ιPQ : ∀ (e : E) (d : D), (P.functor.obj (op d)).obj c ⊗[k] (Q.functor.obj (op e)).obj d →ₗ[k]
      ((P.comp Q).functor.obj (op e)).obj c :=
    fun e d => (coend.ι (((P.compIntegrand Q).obj (op e)).obj c) d).hom
  let ιQR : ∀ (d : D) (e : E), (Q.functor.obj (op e)).obj d ⊗[k] (R.functor.obj (op f)).obj e →ₗ[k]
      ((Q.comp R).functor.obj (op f)).obj d :=
    fun d e => (coend.ι (((Q.compIntegrand R).obj (op f)).obj d) e).hom
  let ιL : ∀ e : E, ((P.comp Q).functor.obj (op e)).obj c ⊗[k] (R.functor.obj (op f)).obj e →ₗ[k]
      (((P.comp Q).comp R).functor.obj (op f)).obj c :=
    fun e => (coend.ι ((((P.comp Q).compIntegrand R).obj (op f)).obj c) e).hom
  let ιR : ∀ d : D, (P.functor.obj (op d)).obj c ⊗[k] ((Q.comp R).functor.obj (op f)).obj d →ₗ[k]
      ((P.comp (Q.comp R)).functor.obj (op f)).obj c :=
    fun d => (coend.ι (((P.compIntegrand (Q.comp R)).obj (op f)).obj c) d).hom
  -- the forward map on the summand of `e` and `d`
  let A : ∀ (e : E) (d : D),
      (P.functor.obj (op d)).obj c ⊗[k] (Q.functor.obj (op e)).obj d →ₗ[k]
        ((R.functor.obj (op f)).obj e →ₗ[k] ((P.comp (Q.comp R)).functor.obj (op f)).obj c) :=
    fun e d => TensorProduct.lift (LinearMap.mk₂ k
      (fun p q => (ιR d ∘ₗ TensorProduct.mk k _ _ p) ∘ₗ (ιQR d e ∘ₗ TensorProduct.mk k _ _ q))
      (fun p p' q => by ext r; simp)
      (fun a p q => by ext r; simp)
      (fun p q q' => by ext r; simp [TensorProduct.tmul_add])
      (fun a p q => by ext r; simp))
  have hA : ∀ (e : E) ⦃d d' : D⦄ (h : d ⟶ d')
      (x : (((P.compIntegrand Q).obj (op e)).obj c |>.obj (op d')).obj d),
      A e d ((((((P.compIntegrand Q).obj (op e)).obj c).map h.op).app d).hom x) =
        A e d' (((((P.compIntegrand Q).obj (op e)).obj c).obj (op d')).map h |>.hom x) := by
    intro e d d' h x
    refine TensorProduct.induction_on (motive := fun x => A e d _ = A e d' _) x ?_ ?_ ?_
    · repeat erw [map_zero]
    · intro p q
      refine LinearMap.ext fun r => ?_
      refine (congrArg (fun φ => ModuleCat.Hom.hom φ (p ⊗ₜ[k] ιQR d e (q ⊗ₜ[k] r)))
        (coend.condition (((P.compIntegrand (Q.comp R)).obj (op f)).obj c) h)).trans ?_
      exact congrArg (fun y => ιR d' (p ⊗ₜ[k] y)) (comp_obj_map_tmul Q R f h e q r)
    · intro x y hx hy
      (repeat erw [map_add]); erw [hx, hy]
  choose A' hA' using fun e => exists_coendDesc (((P.compIntegrand Q).obj (op e)).obj c) (A e) (hA e)
  let g : ∀ e : E, ((P.comp Q).functor.obj (op e)).obj c ⊗[k] (R.functor.obj (op f)).obj e →ₗ[k]
      ((P.comp (Q.comp R)).functor.obj (op f)).obj c := fun e => TensorProduct.lift (A' e)
  have hg : ∀ ⦃e e' : E⦄ (h : e ⟶ e')
      (x : ((P.comp Q).functor.obj (op e')).obj c ⊗[k] (R.functor.obj (op f)).obj e),
      g e ((((((P.comp Q).compIntegrand R).obj (op f)).obj c).map h.op).app e |>.hom x) =
        g e' ((((((P.comp Q).compIntegrand R).obj (op f)).obj c).obj (op e')).map h |>.hom x) := by
    intro e e' h x
    induction x using TensorProduct.induction_on with
    | zero => repeat erw [map_zero]
    | add x y hx hy => (repeat erw [map_add]); erw [hx, hy]
    | tmul z r =>
      have key : A' e ∘ₗ (((P.comp Q).functor.map h.op).app c).hom =
          (A' e').compl₂ ((R.functor.obj (op f)).map h).hom := by
        refine coend_linearMap_ext (((P.compIntegrand Q).obj (op e')).obj c) fun d x => ?_
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · repeat erw [map_zero]
        · intro p q
          refine LinearMap.ext fun r => ?_
          refine (congrArg (fun y => (A' e y) r) (comp_map_app_tmul P Q h c d p q)).trans ?_
          refine (LinearMap.congr_fun (hA' e d (p ⊗ₜ[k] ((Q.functor.map h.op).app d).hom q)) r).trans ?_
          refine Eq.trans ?_ (LinearMap.congr_fun (hA' e' d (p ⊗ₜ[k] q))
            (((R.functor.obj (op f)).map h).hom r)).symm
          exact congrArg (fun y => ιR d (p ⊗ₜ[k] y)) (congrArg (fun φ => ModuleCat.Hom.hom φ
            (q ⊗ₜ[k] r)) (coend.condition (((Q.compIntegrand R).obj (op f)).obj d) h))
        · intro a b ha hb
          (repeat erw [map_add]); erw [ha, hb]
      exact LinearMap.congr_fun (LinearMap.congr_fun key z) r
  obtain ⟨F₁, hF₁⟩ := exists_coendDesc ((((P.comp Q).compIntegrand R).obj (op f)).obj c) g hg
  -- the backward map on the summand of `d` and `e`
  let B : ∀ (d : D) (e : E),
      (Q.functor.obj (op e)).obj d ⊗[k] (R.functor.obj (op f)).obj e →ₗ[k]
        ((P.functor.obj (op d)).obj c →ₗ[k] (((P.comp Q).comp R).functor.obj (op f)).obj c) :=
    fun d e => TensorProduct.lift (LinearMap.mk₂ k
      (fun q r => ιL e ∘ₗ (TensorProduct.mk k _ _).flip r ∘ₗ ιPQ e d ∘ₗ
        (TensorProduct.mk k _ _).flip q)
      (fun q q' r => by ext p; simp)
      (fun a q r => by ext p; simp)
      (fun q r r' => by ext p; simp)
      (fun a q r => by ext p; simp))
  have hB : ∀ (d : D) ⦃e e' : E⦄ (h : e ⟶ e')
      (x : (Q.functor.obj (op e')).obj d ⊗[k] (R.functor.obj (op f)).obj e),
      B d e ((((((Q.compIntegrand R).obj (op f)).obj d).map h.op).app e).hom x) =
        B d e' (((((Q.compIntegrand R).obj (op f)).obj d).obj (op e')).map h |>.hom x) := by
    intro d e e' h x
    induction x using TensorProduct.induction_on with
    | zero => repeat erw [map_zero]
    | add x y hx hy => (repeat erw [map_add]); erw [hx, hy]
    | tmul q r =>
      refine LinearMap.ext fun p => ?_
      refine Eq.trans ?_ (congrArg (fun φ => ModuleCat.Hom.hom φ (ιPQ e' d (p ⊗ₜ[k] q) ⊗ₜ[k] r))
        (coend.condition ((((P.comp Q).compIntegrand R).obj (op f)).obj c) h))
      exact congrArg (fun y => ιL e (y ⊗ₜ[k] r)) (comp_map_app_tmul P Q h c d p q).symm
  choose B' hB' using fun d => exists_coendDesc (((Q.compIntegrand R).obj (op f)).obj d) (B d) (hB d)
  let g' : ∀ d : D, (P.functor.obj (op d)).obj c ⊗[k] ((Q.comp R).functor.obj (op f)).obj d →ₗ[k]
      (((P.comp Q).comp R).functor.obj (op f)).obj c := fun d => TensorProduct.lift (B' d).flip
  have hg' : ∀ ⦃d d' : D⦄ (h : d ⟶ d')
      (x : (P.functor.obj (op d')).obj c ⊗[k] ((Q.comp R).functor.obj (op f)).obj d),
      g' d ((((((P.compIntegrand (Q.comp R))).obj (op f)).obj c).map h.op).app d |>.hom x) =
        g' d' (((((P.compIntegrand (Q.comp R)).obj (op f)).obj c).obj (op d')).map h |>.hom x) := by
    intro d d' h x
    induction x using TensorProduct.induction_on with
    | zero => repeat erw [map_zero]
    | add x y hx hy => (repeat erw [map_add]); erw [hx, hy]
    | tmul p z =>
      have key : (B' d).compl₂ ((P.functor.map h.op).app c).hom =
          B' d' ∘ₗ (((Q.comp R).functor.obj (op f)).map h).hom := by
        refine coend_linearMap_ext (((Q.compIntegrand R).obj (op f)).obj d) fun e x => ?_
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · repeat erw [map_zero]
        · intro q r
          refine LinearMap.ext fun p => ?_
          refine (LinearMap.congr_fun (hB' d e (q ⊗ₜ[k] r)) (((P.functor.map h.op).app c).hom p)).trans ?_
          refine Eq.trans ?_ (congrArg (fun y => (B' d' y) p) (comp_obj_map_tmul Q R f h e q r)).symm
          refine Eq.trans ?_ (LinearMap.congr_fun
            (hB' d' e (((Q.functor.obj (op e)).map h).hom q ⊗ₜ[k] r)) p).symm
          exact congrArg (fun y => ιL e (y ⊗ₜ[k] r)) (congrArg (fun φ => ModuleCat.Hom.hom φ
            (p ⊗ₜ[k] q)) (coend.condition (((P.compIntegrand Q).obj (op e)).obj c) h))
        · intro a b ha hb
          (repeat erw [map_add]); erw [ha, hb]
      exact LinearMap.congr_fun (LinearMap.congr_fun key z) p
  obtain ⟨F₂, hF₂⟩ := exists_coendDesc (((P.compIntegrand (Q.comp R)).obj (op f)).obj c) g' hg'
  have e₁ : ∀ d e p q r, F₁ (ιL e (ιPQ e d (p ⊗ₜ[k] q) ⊗ₜ[k] r)) =
      ιR d (p ⊗ₜ[k] ιQR d e (q ⊗ₜ[k] r)) := fun d e p q r =>
    (hF₁ e _).trans (LinearMap.congr_fun (hA' e d (p ⊗ₜ[k] q)) r)
  have e₂ : ∀ d e p q r, F₂ (ιR d (p ⊗ₜ[k] ιQR d e (q ⊗ₜ[k] r))) =
      ιL e (ιPQ e d (p ⊗ₜ[k] q) ⊗ₜ[k] r) := fun d e p q r =>
    (hF₂ d _).trans (LinearMap.congr_fun (hB' d e (q ⊗ₜ[k] r)) p)
  have h₁₂ : F₂ ∘ₗ F₁ = LinearMap.id := by
    refine coend_linearMap_ext ((((P.comp Q).compIntegrand R).obj (op f)).obj c) fun e x => ?_
    refine LinearMap.congr_fun (TensorProduct.ext' (g := (F₂ ∘ₗ F₁) ∘ₗ ιL e) (h := ιL e)
      fun z r => ?_) x
    refine LinearMap.congr_fun (show ((F₂ ∘ₗ F₁) ∘ₗ ιL e) ∘ₗ (TensorProduct.mk k _ _).flip r =
      ιL e ∘ₗ (TensorProduct.mk k _ _).flip r from
        coend_linearMap_ext (((P.compIntegrand Q).obj (op e)).obj c) fun d x => ?_) z
    exact LinearMap.congr_fun (TensorProduct.ext'
      (g := (((F₂ ∘ₗ F₁) ∘ₗ ιL e) ∘ₗ (TensorProduct.mk k _ _).flip r) ∘ₗ ιPQ e d)
      (h := (ιL e ∘ₗ (TensorProduct.mk k _ _).flip r) ∘ₗ ιPQ e d)
      fun p q => (congrArg F₂ (e₁ d e p q r)).trans (e₂ d e p q r)) x
  have h₂₁ : F₁ ∘ₗ F₂ = LinearMap.id := by
    refine coend_linearMap_ext (((P.compIntegrand (Q.comp R)).obj (op f)).obj c) fun d x => ?_
    refine LinearMap.congr_fun (TensorProduct.ext' (g := (F₁ ∘ₗ F₂) ∘ₗ ιR d) (h := ιR d)
      fun p z => ?_) x
    refine LinearMap.congr_fun (show ((F₁ ∘ₗ F₂) ∘ₗ ιR d) ∘ₗ TensorProduct.mk k _ _ p =
      ιR d ∘ₗ TensorProduct.mk k _ _ p from
        coend_linearMap_ext (((Q.compIntegrand R).obj (op f)).obj d) fun e x => ?_) z
    exact LinearMap.congr_fun (TensorProduct.ext'
      (g := (((F₁ ∘ₗ F₂) ∘ₗ ιR d) ∘ₗ TensorProduct.mk k _ _ p) ∘ₗ ιQR d e)
      (h := (ιR d ∘ₗ TensorProduct.mk k _ _ p) ∘ₗ ιQR d e)
      fun q r => (congrArg F₁ (e₂ d e p q r)).trans (e₁ d e p q r)) x
  exact ⟨(LinearEquiv.ofLinearMap F₁ F₂ h₂₁ h₁₂).toModuleIso, e₁⟩

end Assoc

section BoxTimes

open scoped TensorProduct

variable {k : Type u} [CommRing k] {C C' D D' : Type u} [Category.{u} C] [Preadditive C]
  [Linear k C] [Category.{u} C'] [Preadditive C'] [Linear k C'] [Category.{u} D] [Preadditive D]
  [Linear k D] [Category.{u} D'] [Preadditive D'] [Linear k D']

/-- The monoidal product takes identity bimodules to the identity bimodule of the product of the
linear categories, `Hom_C ⊠ Hom_C' ≅ Hom_{C ⊠ C'}`, by the identity of each
`C(c₁, c₂) ⊗ C'(c₁', c₂')`. -/
theorem boxTimes_id_iso :
    Nonempty ((LinearProfunctor.id k C).boxTimes (LinearProfunctor.id k C') ≅
      LinearProfunctor.id k (TensorCat.LinearProduct k C C')) := by
  have hc : ∀ {a b c : TensorCat.LinearProduct k C C'} (s : b ⟶ c) (x : a ⟶ b),
      ((LinearProfunctor.id k C).boxTimesCovariant (LinearProfunctor.id k C') a b c s).hom x =
        x ≫ s := by
    intro a b c s x
    induction s using TensorCat.LinearProduct.hom_induction with
    | homMk f f' =>
      induction x using TensorCat.LinearProduct.hom_induction with
      | homMk g g' => rfl
      | add x y hx hy =>
        refine Eq.trans (LinearMap.map_add (ModuleCat.Hom.hom ((LinearProfunctor.id k C).boxTimesCovariant
          (LinearProfunctor.id k C') a b c (TensorCat.LinearProduct.homMk f f'))) x y) ?_
        exact
          ((congrArg₂ (· + ·) hx hy).trans (Preadditive.add_comp _ _ _ _ _ _).symm)
    | add s t hs ht =>
      refine Eq.trans (congrArg (fun φ => ModuleCat.Hom.hom φ x) (LinearMap.map_add
        ((LinearProfunctor.id k C).boxTimesCovariant (LinearProfunctor.id k C') a b c) s t)) ?_
      exact
        ((congrArg₂ (· + ·) hs ht).trans (Preadditive.comp_add _ _ _ _ _ _).symm)
  have hd : ∀ {a b c : TensorCat.LinearProduct k C C'} (s : a ⟶ b) (x : b ⟶ c),
      ((LinearProfunctor.id k C).boxTimesContravariant (LinearProfunctor.id k C') c a b s).hom x =
        s ≫ x := by
    intro a b c s x
    induction s using TensorCat.LinearProduct.hom_induction with
    | homMk f f' =>
      induction x using TensorCat.LinearProduct.hom_induction with
      | homMk g g' => rfl
      | add x y hx hy =>
        refine Eq.trans (LinearMap.map_add (ModuleCat.Hom.hom ((LinearProfunctor.id k C).boxTimesContravariant
          (LinearProfunctor.id k C') c a b (TensorCat.LinearProduct.homMk f f'))) x y) ?_
        exact
          ((congrArg₂ (· + ·) hx hy).trans (Preadditive.comp_add _ _ _ _ _ _).symm)
    | add s t hs ht =>
      refine Eq.trans (congrArg (fun φ => ModuleCat.Hom.hom φ x) (LinearMap.map_add
        ((LinearProfunctor.id k C).boxTimesContravariant (LinearProfunctor.id k C') c a b) s t)) ?_
      exact
        ((congrArg₂ (· + ·) hs ht).trans (Preadditive.add_comp _ _ _ _ _ _).symm)
  let i : ((LinearProfunctor.id k C).boxTimes (LinearProfunctor.id k C')).functor ≅
      (LinearProfunctor.id k (TensorCat.LinearProduct k C C')).functor :=
    NatIso.ofComponents (fun e => NatIso.ofComponents (fun c => Iso.refl _) fun s =>
      ModuleCat.hom_ext (LinearMap.ext fun x => hc s x))
      fun s => NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => hd s.unop x))
  exact ⟨⟨⟨i.hom⟩, ⟨i.inv⟩, InducedCategory.hom_ext i.hom_inv_id,
    InducedCategory.hom_ext i.inv_hom_id⟩⟩

/-- In `P ⊠ P'` a tensor `f ⊗ f'` of morphisms of `C` and `C'` acts on a tensor of elements
factorwise: `p ⊗ p' ↦ f·p ⊗ f'·p'`. -/
theorem boxTimes_obj_map_tmul (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D')
    (e : TensorCat.LinearProduct k D D') {a b : TensorCat.LinearProduct k C C'} (f : a.1 ⟶ b.1)
    (f' : a.2 ⟶ b.2) (p : (P.functor.obj (op e.1)).obj a.1)
    (p' : (P'.functor.obj (op e.2)).obj a.2) :
    (((P.boxTimes P').functor.obj (op e)).map (TensorCat.LinearProduct.homMk f f')).hom
        (p ⊗ₜ[k] p') =
      ((P.functor.obj (op e.1)).map f).hom p ⊗ₜ[k] ((P'.functor.obj (op e.2)).map f').hom p' :=
  rfl

/-- In `P ⊠ P'` a tensor `g ⊗ g'` of morphisms of `D` and `D'` acts on a tensor of elements
factorwise: `p ⊗ p' ↦ p·g ⊗ p'·g'`. -/
theorem boxTimes_map_app_tmul (P : LinearProfunctor k C D) (P' : LinearProfunctor k C' D')
    (c : TensorCat.LinearProduct k C C') {a b : TensorCat.LinearProduct k D D'} (g : a.1 ⟶ b.1)
    (g' : a.2 ⟶ b.2) (p : (P.functor.obj (op b.1)).obj c.1)
    (p' : (P'.functor.obj (op b.2)).obj c.2) :
    (((P.boxTimes P').functor.map (TensorCat.LinearProduct.homMk g g').op).app c).hom
        (p ⊗ₜ[k] p') =
      ((P.functor.map g.op).app c.1).hom p ⊗ₜ[k] ((P'.functor.map g'.op).app c.2).hom p' :=
  rfl

/-- A computed monoidal product: the regular bimodule of `M₂(ℚ)` times itself has a value of
dimension `16`, that of `M₂(ℚ) ⊗ M₂(ℚ)`, at the single objects. -/
theorem boxTimes_regularMat2_finrank :
    Module.finrank ℚ ((((regularMat2.boxTimes regularMat2).functor.obj (op (starMat2, starMat2))).obj
      (starMat2, starMat2)) : Type) = 16 :=
  (Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := Mat2) (M' := Mat2)).trans
    (by rw [show Module.finrank ℚ Mat2 = 4 from singleObj_matrix])

end BoxTimes

section Centre

variable {k : Type u} [CommRing k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]

/-- The 2-morphisms are natural in both variables: the endomorphisms of the identity bimodule
commute with each other, as the centre of `C` is commutative. A family natural in the covariant
variable alone would give all right multiplications, which do not commute for `M₂(ℚ)`. -/
theorem id_endomorphisms_commute (η θ : LinearProfunctor.id k C ⟶ LinearProfunctor.id k C) :
    η ≫ θ = θ ≫ η := by
  let one : ∀ (ζ : LinearProfunctor.id k C ⟶ LinearProfunctor.id k C) (c : C), c ⟶ c :=
    fun ζ c => ((ζ.hom.app (op c)).app c).hom (𝟙 c)
  have right : ∀ (ζ : LinearProfunctor.id k C ⟶ LinearProfunctor.id k C) {d c : C} (x : d ⟶ c),
      ((ζ.hom.app (op d)).app c).hom x = x ≫ one ζ c := fun ζ d c x => by
    have h := congrArg (fun φ => (φ.app c).hom (𝟙 c)) (ζ.hom.naturality x.op)
    exact ((congrArg ((ζ.hom.app (op d)).app c).hom (Category.comp_id x)).symm.trans h :)
  have left : ∀ (ζ : LinearProfunctor.id k C ⟶ LinearProfunctor.id k C) {d c : C} (x : d ⟶ c),
      ((ζ.hom.app (op d)).app c).hom x = one ζ d ≫ x := fun ζ d c x => by
    have h := congrArg (fun φ => φ.hom (𝟙 d)) ((ζ.hom.app (op d)).naturality x)
    exact ((congrArg ((ζ.hom.app (op d)).app c).hom (Category.id_comp x)).symm.trans h :)
  apply InducedCategory.hom_ext
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ModuleCat.hom_ext
    (LinearMap.ext fun x => ?_)))
  have h : one η c ≫ one θ c = one θ c ≫ one η c :=
    (right θ (one η c)).symm.trans (left θ (one η c))
  have key : ∀ y : d.unop ⟶ c,
      ((θ.hom.app (op d.unop)).app c).hom (((η.hom.app (op d.unop)).app c).hom y) =
        ((η.hom.app (op d.unop)).app c).hom (((θ.hom.app (op d.unop)).app c).hom y) := fun y =>
    ((congrArg _ (right η y)).trans (right θ (y ≫ one η c))).trans
      (((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) h).trans
        (Category.assoc _ _ _).symm)).trans
        ((congrArg _ (right θ y)).trans (right η (y ≫ one θ c))).symm)
  exact key x

end Centre

end CategoryTheory.MoritaAlgSanity

namespace CategoryTheory.MoritaAlgTensorSanity

open CategoryTheory

/-- The carrier of `A ⊗_K B` is the tensor product `A ⊗[K] B` of the two carriers.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem tensorObj_carrier (K : Type u) [CommRing K] (A B : AlgCat.{u} K) :
    (MoritaAlg.tensorObj A B : Type u) = TensorProduct K A B :=
  rfl

/-- `M₂(ℚ) ⊗_ℚ M₂(ℚ)` has dimension `16 = 4 · 4` over `ℚ` (not `4`, the dimension of one
factor).
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem tensorObj_matrix_finrank :
    Module.finrank ℚ (MoritaAlg.tensorObj
      (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) = 16 := by
  change Module.finrank ℚ
    (TensorProduct ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) = 16
  rw [Module.finrank_tensorProduct, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]

section TensorHom

open MoritaAlg
open scoped TensorProduct

attribute [local instance] Bimod.monBicategory

variable {K : Type u} [CommRing K] {A A' B B' : AlgCat.{u} K}

/-- The carrier of the product of two bimodules `M`, `M'` is `M ⊗[K] M'`. -/
theorem tensorHom_carrier (f : MoritaAlg.of A ⟶ MoritaAlg.of B)
    (g : MoritaAlg.of A' ⟶ MoritaAlg.of B') :
    ((tensorHom f g).hom.X : Type u) = (f.hom.X ⊗[K] g.hom.X) :=
  rfl

/-- `(a ⊗ a') (x ⊗ x') = a x ⊗ a' x'`. -/
theorem tensorHom_left (f : MoritaAlg.of A ⟶ MoritaAlg.of B)
    (g : MoritaAlg.of A' ⟶ MoritaAlg.of B') (a : A) (a' : A') (x : f.hom.X) (x' : g.hom.X) :
    (tensorHom f g).hom.actLeft.hom ((a ⊗ₜ[K] a') ⊗ₜ[K] (x ⊗ₜ[K] x')) =
      f.hom.actLeft.hom (a ⊗ₜ[K] x) ⊗ₜ[K] g.hom.actLeft.hom (a' ⊗ₜ[K] x') :=
  rfl

/-- `(x ⊗ x') (b ⊗ b') = x b ⊗ x' b'`. -/
theorem tensorHom_right (f : MoritaAlg.of A ⟶ MoritaAlg.of B)
    (g : MoritaAlg.of A' ⟶ MoritaAlg.of B') (x : f.hom.X) (x' : g.hom.X) (b : B) (b' : B') :
    (tensorHom f g).hom.actRight.hom ((x ⊗ₜ[K] x') ⊗ₜ[K] (b ⊗ₜ[K] b')) =
      f.hom.actRight.hom (x ⊗ₜ[K] b) ⊗ₜ[K] g.hom.actRight.hom (x' ⊗ₜ[K] b') :=
  rfl

/-- The product of the two regular bimodules is the regular bimodule of `A ⊗_K A'`: on simple
tensors both actions are the multiplication of that algebra. -/
theorem tensorHom_id_act (a c : A) (a' c' : A') :
    (tensorHom (𝟙 (MoritaAlg.of A)) (𝟙 (MoritaAlg.of A'))).hom.actLeft.hom
        ((a ⊗ₜ[K] a') ⊗ₜ[K] (c ⊗ₜ[K] c')) = ((a * c) ⊗ₜ[K] (a' * c') : A ⊗[K] A') ∧
      (tensorHom (𝟙 (MoritaAlg.of A)) (𝟙 (MoritaAlg.of A'))).hom.actRight.hom
        ((a ⊗ₜ[K] a') ⊗ₜ[K] (c ⊗ₜ[K] c')) = ((a * c) ⊗ₜ[K] (a' * c') : A ⊗[K] A') :=
  ⟨rfl, rfl⟩

/-- The product of two bimodule maps is their tensor product of linear maps. -/
theorem tensorHom₂_apply {f f' : MoritaAlg.of A ⟶ MoritaAlg.of B}
    {g g' : MoritaAlg.of A' ⟶ MoritaAlg.of B'} (η : f ⟶ f') (θ : g ⟶ g') (x : f.hom.X)
    (x' : g.hom.X) :
    (tensorHom₂ η θ).hom.hom.hom (x ⊗ₜ[K] x') = η.hom.hom.hom x ⊗ₜ[K] θ.hom.hom.hom x' :=
  rfl

/-- The product of the identities is the identity. -/
theorem tensorHom₂_id (f : MoritaAlg.of A ⟶ MoritaAlg.of B)
    (g : MoritaAlg.of A' ⟶ MoritaAlg.of B') :
    (tensorHom₂ (𝟙 f) (𝟙 g)).hom.hom = 𝟙 (tensorHom f g).hom.X :=
  ModuleCat.hom_ext TensorProduct.map_id

end TensorHom

end CategoryTheory.MoritaAlgTensorSanity
