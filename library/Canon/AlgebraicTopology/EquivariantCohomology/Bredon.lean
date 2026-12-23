import Canon.CategoryTheory.Action.OrbitCategory
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Category.TopCat.EpiMono

open CategoryTheory Limits Opposite

universe u

/-- The tensor product `A ⊗_ℤ B` of abelian groups as a bifunctor, a map acting on each factor.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-computing-bredon-co-homology-via-coend-and-hom-over-ho. -/
noncomputable def AddCommGrpCat.curriedTensor :
    AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A :=
    { obj B := AddCommGrpCat.of (TensorProduct ℤ A B)
      map g := AddCommGrpCat.ofHom (LinearMap.lTensor A g.hom.toIntLinearMap).toAddMonoidHom
      map_id B := by ext x; exact LinearMap.congr_fun (LinearMap.lTensor_id A B) x
      map_comp f g := by
        ext x; exact LinearMap.congr_fun (LinearMap.lTensor_comp A g.hom.toIntLinearMap
          f.hom.toIntLinearMap) x }
  map {A A'} f :=
    { app B := AddCommGrpCat.ofHom (LinearMap.rTensor B f.hom.toIntLinearMap).toAddMonoidHom
      naturality B B' g := by
        ext x
        change (LinearMap.rTensor B' f.hom.toIntLinearMap ∘ₗ
            LinearMap.lTensor A g.hom.toIntLinearMap) x =
          (LinearMap.lTensor A' g.hom.toIntLinearMap ∘ₗ LinearMap.rTensor B f.hom.toIntLinearMap) x
        rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor] }
  map_id A := by ext B x; exact LinearMap.congr_fun (LinearMap.rTensor_id B A) x
  map_comp f g := by
    ext B x; exact LinearMap.congr_fun (LinearMap.rTensor_comp B g.hom.toIntLinearMap
      f.hom.toIntLinearMap) x

namespace CategoryTheory.OrbitCategory

variable {G : Type u} [Group G]

/-- The singular chains `G/H ↦ C_*(F(G/H); ℤ)` of a diagram of spaces `F` on `hOᵒᵖ`, as a chain
complex of coefficient systems. In this file `G` is a discrete group, `hO` is `OrbitCategory G`,
and a coefficient system is a functor `(OrbitCategory G)ᵒᵖ ⥤ Ab`; the coefficient systems of a
topological group are `CategoryTheory.BredonCoefficientSystem`, in a file above.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-cellular-chain-complex-equivariant. -/
noncomputable def singularChains :
    ((OrbitCategory G)ᵒᵖ ⥤ TopCat.{u}) ⥤
      ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ where
  obj F :=
    let S := (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
    { X k := F ⋙ S ⋙ HomologicalComplex.eval _ _ k
      d k l := Functor.whiskerLeft (F ⋙ S) (HomologicalComplex.dNatTrans _ _ k l)
      shape k l h := by ext H : 2; exact (S.obj (F.obj H)).shape k l h
      d_comp_d' k l m _ _ := by ext H : 2; exact (S.obj (F.obj H)).d_comp_d k l m }
  map α :=
    let S := (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
    { f k := Functor.whiskerRight α (S ⋙ HomologicalComplex.eval _ _ k)
      comm' k l _ := by ext H : 2; exact (S.map (α.app H)).comm k l }

/-- The coend `C ⊗_{hO} N = ∫^{G/H} C(G/H) ⊗ N(G/H)` of a coefficient system `C` with a covariant
functor `N : hO ⥤ Ab`, as a functor of `C`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-computing-bredon-co-homology-via-coend-and-hom-over-ho. -/
noncomputable def tensorOver (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) :
    ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N) ⋙
    coendFunctor (OrbitCategory G) AddCommGrpCat.{u}

/-- The coefficient map `C ⊗_{hO} N ⟶ C ⊗_{hO} N'` induced by `α : N ⟶ N'`, acting as `C(G/H) ⊗ α`
on the summand at `G/H`; natural in `C`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-computing-bredon-co-homology-via-coend-and-hom-over-ho. -/
noncomputable def tensorOverMap {N N' : OrbitCategory G ⥤ AddCommGrpCat.{u}} (α : N ⟶ N') :
    tensorOver N ⟶ tensorOver N' :=
  Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map
      (Functor.whiskerLeft AddCommGrpCat.curriedTensor ((Functor.whiskeringLeft _ _ _).map α)))
    (coendFunctor (OrbitCategory G) AddCommGrpCat.{u})

/-- `- ⊗_{hO} N` sends zero maps to zero maps, so it acts on chain complexes. -/
instance (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) : (tensorOver N).PreservesZeroMorphisms :=
  ⟨fun C C' => coend.hom_ext fun j => by
    have h : AddCommGrpCat.curriedTensor.{u}.map (0 : C.obj (op j) ⟶ C'.obj (op j)) = 0 := by
      refine NatTrans.ext (funext fun B => ?_)
      show AddCommGrpCat.ofHom (LinearMap.rTensor B
        (0 : C.obj (op j) →ₗ[ℤ] C'.obj (op j))).toAddMonoidHom = AddCommGrpCat.ofHom 0
      rw [LinearMap.rTensor_zero]
      rfl
    change coend.ι _ j ≫ coend.map (((Functor.whiskeringRight _ _ _).obj _).map (0 : C ⟶ C')) =
      coend.ι _ j ≫ 0
    rw [coend.ι_map]
    simp only [h, Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map,
      Functor.whiskerRight_app, NatTrans.app_zero, Functor.comp_map,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, zero_comp]
    exact comp_zero.symm⟩

/-- The Bredon chain complex `C_* ⊗_{hO} N` of a chain complex of coefficient systems.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-computing-bredon-co-homology-via-coend-and-hom-over-ho. -/
noncomputable def bredonChainComplex
    (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) : ChainComplex AddCommGrpCat.{u} ℕ :=
  ((tensorOver N).mapHomologicalComplex _).obj C

/-- The Bredon cochain complex `Hom_{hO}(C_*, M)`: degree `n` is the group of natural
transformations `Cₙ ⟶ M`, the differential precomposition with `d`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-computing-bredon-co-homology-via-coend-and-hom-over-ho. -/
noncomputable def bredonCochainComplex
    (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((preadditiveYoneda.obj M).mapHomologicalComplex _).obj C.op

end CategoryTheory.OrbitCategory

namespace SubMulAction

open CategoryTheory.OrbitCategory

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- For a `G`-invariant subspace `p`, the diagram `G/H ↦ p^H` on `hOᵒᵖ`, modelled as the space of
`G`-maps `G/H → p` (pointwise topology); a `G`-map `G/K → G/H` acts by precomposition. It is a
functor of `p`, an inclusion `p ≤ q` acting by inclusion.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-cellular-chain-complex-equivariant. -/
def orbitFixedPoints : SubMulAction G X ⥤ (OrbitCategory G)ᵒᵖ ⥤ TopCat.{u} where
  obj p :=
    { obj H := TopCat.of {f : G ⧸ H.unop.subgroup → X //
        (∀ (g : G) (q : G ⧸ H.unop.subgroup), f (g • q) = g • f q) ∧ ∀ q, f q ∈ p}
      map {H K} φ := TopCat.ofHom
        ⟨fun f => ⟨f.1 ∘ φ.unop.hom.hom, fun g q => by
            exact (congrArg f.1 (ConcreteCategory.congr_hom (φ.unop.hom.comm g) q : _)).trans
              (f.2.1 g _), fun q => f.2.2 _⟩,
          by refine Continuous.subtype_mk ?_ _
             exact continuous_pi fun q => (continuous_apply _).comp continuous_subtype_val⟩
      map_id _ := TopCat.ext fun _ => rfl
      map_comp _ _ := TopCat.ext fun _ => rfl }
  map {p q} h :=
    { app H := TopCat.ofHom ⟨fun f => ⟨f.1, f.2.1, fun x => h.le (f.2.2 x)⟩,
        continuous_subtype_val.subtype_mk _⟩
      naturality _ _ _ := TopCat.ext fun _ => rfl }

/-- A continuous `G`-map `φ : X → Y` carrying `p` into `q` induces `p^H → q^H`, `f ↦ φ ∘ f`,
naturally in `G/H`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-cellular-chain-complex-equivariant. -/
def orbitFixedPointsMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {p : SubMulAction G X}
    {q : SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hpq : ∀ x ∈ p, φ x ∈ q) : orbitFixedPoints.obj p ⟶ orbitFixedPoints.obj q where
  app _ := TopCat.ofHom
    ⟨fun f => ⟨φ ∘ f.1, fun g r => by simp only [Function.comp_apply, f.2.1 g r, hφ],
        fun r => hpq _ (f.2.2 r)⟩,
      by refine Continuous.subtype_mk ?_ _
         exact continuous_pi fun r =>
           φ.continuous.comp ((continuous_apply r).comp continuous_subtype_val)⟩
  naturality _ _ _ := TopCat.ext fun _ => rfl

/-- The cellular chain complex `C_*(X, A)` of coefficient systems of a `G`-CW pair with skeleta
`skel n = Xⁿ`: `Cₙ(X, A)(G/H) = Hₙ(((Xⁿ ∪ A)^H, (X^{n-1} ∪ A)^H); ℤ)` (`X^{-1} = ∅`), the
differential `dₙ₊₁` the connecting homomorphism of the triple
`((X^{n+1} ∪ A)^H, (Xⁿ ∪ A)^H, (X^{n-1} ∪ A)^H)`.
Here `G` is a discrete group (no topology on `G` enters) and `hO` is `OrbitCategory G`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-cellular-chain-complex-equivariant. -/
noncomputable def bredonCellularChains (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X) :
    ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  let L : ℕ → SubMulAction G X := fun n => Nat.casesOn n A fun k => skel k ⊔ A
  have hL : ∀ n, L n ≤ L (n + 1) := fun n =>
    n.casesOn le_sup_right fun k => sup_le_sup_right (skel.monotone k.le_succ) A
  let i : ∀ n, _ := fun n => singularChains.map (orbitFixedPoints.map (homOfLE (hL n)))
  have hS : ∀ n, (ShortComplex.cokernelSequence (i n)).ShortExact := fun n =>
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (HomologicalComplex.mono_of_mono_f _ fun k => (NatTrans.mono_iff_mono_app _).2 fun H => by
        have : Mono ((orbitFixedPoints.map (homOfLE (hL n))).app H) :=
          (TopCat.mono_iff_injective _).2 fun a b e => by
            exact Subtype.ext (congrArg (·.1) e :)
        change Mono ((((AlgebraicTopology.singularChainComplexFunctor _).obj _).map _).f k)
        infer_instance) inferInstance
  ChainComplex.of (fun n => (cokernel (i n)).homology n)
    (fun n => (hS (n + 1)).δ (n + 1) n rfl ≫
      HomologicalComplex.homologyMap (ShortComplex.cokernelSequence (i n)).g n)
    (fun n => (Category.assoc _ _ _).trans <| by
      erw [(hS (n + 1)).comp_δ_assoc (n + 1) n rfl, zero_comp, comp_zero])

/-- The chain map `C_*(X, A) ⟶ C_*(Y, B)` induced by a continuous `G`-map `φ : X → Y` with
`φ(A) ⊆ B` and `φ(skel n) ⊆ skel' n`: in degree `n` the map of relative homology
`Hₙ((Xⁿ ∪ A)^H, (X^{n-1} ∪ A)^H) → Hₙ((Yⁿ ∪ B)^H, (Y^{n-1} ∪ B)^H)` induced by `φ`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-con-cellular-chain-complex-equivariant. -/
noncomputable def bredonCellularChainsMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {A : SubMulAction G X} {skel : ℕ →o SubMulAction G X} {B : SubMulAction G Y}
    {skel' : ℕ →o SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hA : ∀ x ∈ A, φ x ∈ B) (hskel : ∀ n, ∀ x ∈ skel n, φ x ∈ skel' n) :
    A.bredonCellularChains skel ⟶ B.bredonCellularChains skel' :=
  have hL : ∀ n, (Nat.casesOn n A fun k => skel k ⊔ A : SubMulAction G X) ≤
      Nat.casesOn (n + 1) A fun k => skel k ⊔ A := fun n =>
    n.casesOn le_sup_right fun k => sup_le_sup_right (skel.monotone k.le_succ) A
  have hL' : ∀ n, (Nat.casesOn n B fun k => skel' k ⊔ B : SubMulAction G Y) ≤
      Nat.casesOn (n + 1) B fun k => skel' k ⊔ B := fun n =>
    n.casesOn le_sup_right fun k => sup_le_sup_right (skel'.monotone k.le_succ) B
  have hφL : ∀ n, ∀ x ∈ (Nat.casesOn n A fun k => skel k ⊔ A : SubMulAction G X),
      φ x ∈ (Nat.casesOn n B fun k => skel' k ⊔ B : SubMulAction G Y) := fun n =>
    n.casesOn hA fun k x hx => hx.elim (fun h => Or.inl (hskel k x h)) fun h => Or.inr (hA x h)
  have sq : ∀ {a b : SubMulAction G X} {a' b' : SubMulAction G Y} (hab : a ≤ b) (hab' : a' ≤ b')
      (ha : ∀ x ∈ a, φ x ∈ a') (hb : ∀ x ∈ b, φ x ∈ b'),
      singularChains.map (orbitFixedPoints.map (homOfLE hab)) ≫
          singularChains.map (orbitFixedPointsMap φ hφ hb) =
        singularChains.map (orbitFixedPointsMap φ hφ ha) ≫
          singularChains.map (orbitFixedPoints.map (homOfLE hab')) := fun _ _ _ _ => by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  { f := fun n => HomologicalComplex.homologyMap
      (cokernel.map _ _ _ _ (sq (hL n) (hL' n) (hφL n) (hφL (n + 1)))) n
    comm' := by
      rintro _ n rfl
      have hS : ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] {a b : SubMulAction G Z}
          (h : a ≤ b), (ShortComplex.cokernelSequence
            (singularChains.map (orbitFixedPoints.map (homOfLE h)))).ShortExact := fun h =>
        ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
          (HomologicalComplex.mono_of_mono_f _ fun k =>
            (NatTrans.mono_iff_mono_app _).2 fun H => by
              have : Mono ((orbitFixedPoints.map (homOfLE h)).app H) :=
                (TopCat.mono_iff_injective _).2 fun a b e => by
                  exact Subtype.ext (congrArg (·.1) e :)
              change Mono ((((AlgebraicTopology.singularChainComplexFunctor _).obj _).map _).f k)
              infer_instance) inferInstance
      let ψ : ∀ m, ShortComplex.cokernelSequence
          (singularChains.map (orbitFixedPoints.map (homOfLE (hL m)))) ⟶
            ShortComplex.cokernelSequence
              (singularChains.map (orbitFixedPoints.map (homOfLE (hL' m)))) := fun m =>
        { τ₁ := _, τ₂ := _, τ₃ := cokernel.map _ _ _ _ (sq (hL m) (hL' m) (hφL m) (hφL (m + 1)))
          comm₁₂ := (sq (hL m) (hL' m) (hφL m) (hφL (m + 1))).symm
          comm₂₃ := (cokernel.π_desc _ _ _).symm }
      have e₁ := HomologicalComplex.HomologySequence.δ_naturality (ψ (n + 1)) (hS (hL (n + 1)))
        (hS (hL' (n + 1))) (n + 1) n rfl
      have e₂ := congrArg (fun f => HomologicalComplex.homologyMap f n) (ψ n).comm₂₃
      simp only [HomologicalComplex.homologyMap_comp] at e₂
      simp only [ψ] at e₁ e₂
      simp only [bredonCellularChains, ChainComplex.of_d]
      exact (Category.assoc _ _ _).symm.trans ((eq_whisker e₁.symm _).trans
        ((Category.assoc _ _ _).trans ((whisker_eq _ e₂).trans
          (Category.assoc _ _ _).symm))) }

/-- Bredon homology `H_n^G(X, A; N)` of a `G`-CW pair with coefficients in a covariant functor
`N : hO ⥤ Ab`: the homology of `C_*(X, A) ⊗_{hO} N`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-homology. -/
noncomputable def bredonHomology (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  (bredonChainComplex (A.bredonCellularChains skel) N).homology n

/-- Bredon cohomology `H^n_G(X, A; M)` of a `G`-CW pair with coefficients in a coefficient system
`M`: the cohomology of `Hom_{hO}(C_*(X, A), M)`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-cohomology. -/
noncomputable def bredonCohomology (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  (bredonCochainComplex (A.bredonCellularChains skel) M).homology n

/-- The map `H_n^G(X, A; N) ⟶ H_n^G(Y, B; N)` induced by a continuous `G`-map `φ : X → Y` with
`φ(A) ⊆ B` and `φ(skel k) ⊆ skel' k`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-homology. -/
noncomputable def bredonHomologyMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {A : SubMulAction G X} {skel : ℕ →o SubMulAction G X} {B : SubMulAction G Y}
    {skel' : ℕ →o SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hA : ∀ x ∈ A, φ x ∈ B) (hskel : ∀ n, ∀ x ∈ skel n, φ x ∈ skel' n)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    A.bredonHomology skel N n ⟶ B.bredonHomology skel' N n :=
  HomologicalComplex.homologyMap
    (((tensorOver N).mapHomologicalComplex _).map (bredonCellularChainsMap φ hφ hA hskel)) n

/-- The map `H_n^G(X, A; N) ⟶ H_n^G(X, A; N')` induced by a map of coefficients `α : N ⟶ N'`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-homology. -/
noncomputable def bredonHomologyCoeffMap (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    {N N' : OrbitCategory G ⥤ AddCommGrpCat.{u}} (α : N ⟶ N') (n : ℕ) :
    A.bredonHomology skel N n ⟶ A.bredonHomology skel N' n :=
  HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex (tensorOverMap α) _).app (A.bredonCellularChains skel)) n

/-- The map `H^n_G(Y, B; M) ⟶ H^n_G(X, A; M)` induced by a continuous `G`-map `φ : X → Y` with
`φ(A) ⊆ B` and `φ(skel k) ⊆ skel' k` (cohomology is contravariant).
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-cohomology. -/
noncomputable def bredonCohomologyMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {A : SubMulAction G X} {skel : ℕ →o SubMulAction G X} {B : SubMulAction G Y}
    {skel' : ℕ →o SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hA : ∀ x ∈ A, φ x ∈ B) (hskel : ∀ n, ∀ x ∈ skel n, φ x ∈ skel' n)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    B.bredonCohomology skel' M n ⟶ A.bredonCohomology skel M n :=
  HomologicalComplex.homologyMap (((preadditiveYoneda.obj M).mapHomologicalComplex _).map
    ((HomologicalComplex.opFunctor _ _).map (bredonCellularChainsMap φ hφ hA hskel).op)) n

/-- The map `H^n_G(X, A; M) ⟶ H^n_G(X, A; M')` induced by a map of coefficient systems
`β : M ⟶ M'`, `f ↦ f ≫ β` on cochains.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Ordinary cohomology theory, p. 9.
Catalogue: ht-def-bredon-cohomology. -/
noncomputable def bredonCohomologyCoeffMap (A : SubMulAction G X)
    (skel : ℕ →o SubMulAction G X) {M M' : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (β : M ⟶ M') (n : ℕ) :
    A.bredonCohomology skel M n ⟶ A.bredonCohomology skel M' n :=
  HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (preadditiveYoneda.map β)
    _).app (A.bredonCellularChains skel).op) n

end SubMulAction
