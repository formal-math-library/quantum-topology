import Canon.AlgebraicGeometry.Prestack.Basic
import Canon.Lemmas.ComplementaryLemmas.ClassicalPrestack.FiberProduct
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

universe u v u'

open CategoryTheory Limits Opposite Simplicial

namespace AlgebraicGeometry

section DerivedRing

variable {k : Type u} [CommRing k]

/-- The simplices of a derived commutative ring commute: `x * y = y * x` in `A_n` (not merely an
`E₁`/associative simplicial algebra).
Catalogue: rt-def-derived-commutative-ring. -/
theorem SimplicialCommAlgebra.mul_comm_simplex (A : SimplicialCommAlgebra k) (n : ℕ)
    (x y : A _⦋n⦌) : x * y = y * x :=
  mul_comm x y

/-- `π_0` of the discrete (constant) simplicial algebra on `A` is `A` as a `k`-module.
Catalogue: rt-def-derived-commutative-ring. -/
theorem SimplicialCommAlgebra.homotopyModule_const_zero (A : CommAlgCat.{u} k) :
    Nonempty (SimplicialCommAlgebra.homotopyModule ((Functor.const SimplexCategoryᵒᵖ).obj A) 0 ≅
      (forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).obj
        ((forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k)).obj A)) := by
  let K := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).obj
    ((Functor.const SimplexCategoryᵒᵖ).obj A ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
  have hd : K.d 1 0 = 0 := by
    change (AlgebraicTopology.AlternatingFaceMapComplex.obj _).d (0 + 1) 0 = 0
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp only [Nat.reduceAdd, AlgebraicTopology.AlternatingFaceMapComplex.obj_X,
      Functor.comp_obj, Functor.const_obj_obj, CommAlgCat.forget₂_algCat_obj,
      AlgCat.forget₂_module_obj, Int.reduceNeg, SimplicialObject.δ, Functor.comp_map,
      Functor.const_obj_map, CommAlgCat.forget₂_algCat_map, CommAlgCat.hom_id, AlgCat.ofHom_id,
      AlgCat.forget₂_module_map, AlgCat.hom_id, AlgHom.toLinearMap_id, ModuleCat.ofHom_id,
      Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul,
      Nat.mod_succ, pow_one, neg_smul, add_neg_cancel]
  exact ⟨K.isoHomologyι₀ ≪≫
    (K.pOpcyclesIso 1 0 (by simp only [ChainComplex.prev, zero_add]) hd).symm⟩

/-- A discrete (constant) simplicial algebra has no higher homotopy: `π_{n+1} A = 0` for every
`n`. This is homology, not chains: the Moore complex of a constant simplicial module has
`A` in every degree, with differentials alternately `0` and `𝟙`.
Catalogue: rt-def-derived-commutative-ring. -/
theorem SimplicialCommAlgebra.isZero_homotopyModule_const_succ (A : CommAlgCat.{u} k) (n : ℕ) :
    IsZero (SimplicialCommAlgebra.homotopyModule
      ((Functor.const SimplexCategoryᵒᵖ).obj A) (n + 1)) := by
  unfold SimplicialCommAlgebra.homotopyModule
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  set K := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).obj
    ((Functor.const SimplexCategoryᵒᵖ).obj A ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
  have hd : ∀ j, K.d (j + 1) j = (if Even (j + 2) then (0 : ℤ) else 1) • 𝟙 _ := by
    intro j
    rw [← neg_one_geom_sum, ← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i),
      Finset.sum_smul]
    simp only [K, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD, SimplicialObject.δ]
    rfl
  rw [HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n
      (by simp only [ChainComplex.prev, Nat.reduceEqDiff])
      (by simp only [ChainComplex.next_nat_succ]),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g] at hx ⊢
  rcases Nat.even_or_odd n with h | h
  · refine ⟨x, ?_⟩
    have : ¬ Even (n + 1 + 2) := by
      rw [Nat.not_even_iff_odd]
      exact (h.add_odd (by decide : Odd 1)).add_even (by decide : Even 2)
    rw [hd (n + 1), if_neg this, one_smul]; rfl
  · refine ⟨0, ?_⟩
    have : ¬ Even (n + 2) := by rw [Nat.not_even_iff_odd]; exact h.add_even (by decide : Even 2)
    rw [hd n, if_neg this, one_smul] at hx
    rw [map_zero]; exact hx.symm

end DerivedRing

section NonconstantDerivedRing

/-- The non-constant simplicial commutative algebra `⦋n⦌ ↦ (Fin (n + 1) → k)` with the
pointwise algebra structure; a map `θ : ⦋m⦌ ⟶ ⦋n⦌` acts by `b ↦ b ∘ θ`. Its vertices are `k`. -/
noncomputable def nonconstAlg (k : Type u) [Field k] :
    SimplicialObject (CommAlgCat.{u} k) where
  obj n := CommAlgCat.of k (Fin (n.unop.len + 1) → k)
  map θ := CommAlgCat.ofHom (AlgHom.pi fun i => Pi.evalAlgHom k _ (θ.unop.toOrderHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Non-constant case: for the simplicial algebra `⦋n⦌ ↦ (Fin (n + 1) → k)` the Moore
differential `b ↦ b 1 - b 0` out of degree `1` is onto, so `π_0` is zero and is not the
vertex algebra `k`. A reading of `π_0` off the vertices alone fails here.
Catalogue: rt-def-derived-commutative-ring. -/
theorem homotopyModule_zero_nonconstAlg_not_iso (k : Type u) [Field k] :
    IsEmpty
      (AlgebraicGeometry.SimplicialCommAlgebra.homotopyModule (nonconstAlg k) 0 ≅
        (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
          forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).obj ((nonconstAlg k) _⦋0⦌)) := by
  refine ⟨fun e => ?_⟩
  have hz : IsZero (SimplicialCommAlgebra.homotopyModule (nonconstAlg k) 0) := by
    unfold SimplicialCommAlgebra.homotopyModule
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    set K := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).obj
      (nonconstAlg k ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
        forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
    rw [HomologicalComplex.exactAt_iff' K 1 0 0 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x _
    refine ⟨fun i => ((i : ℕ) : k) * x 0, ?_⟩
    let X : SimplicialObject (ModuleCat.{u} k) := nonconstAlg k ⋙
      forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)
    have hd : K.d 1 0 = X.δ 0 - X.δ 1 := by
      change (AlgebraicTopology.AlternatingFaceMapComplex.obj X).d (0 + 1) 0 = _
      rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    simp only [HomologicalComplex.shortComplexFunctor'_obj_f]
    rw [hd]
    funext j
    fin_cases j
    change (((1 : Fin 2) : ℕ) : k) * x 0 - (((0 : Fin 2) : ℕ) : k) * x 0 = x 0
    simp
  have hk : IsZero ((forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).obj ((nonconstAlg k) _⦋0⦌)) := hz.of_iso e.symm
  have h1 := congrArg (fun f : (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)).obj ((nonconstAlg k) _⦋0⦌) ⟶ _ =>
      (f.hom (1 : Fin 1 → k) : Fin 1 → k) 0) (hk.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h1

end NonconstantDerivedRing

section Prestack

variable (C : Type u') [Category.{v} C]

/-- Every test affine `T` is a prestack via Yoneda, fully faithfully:
maps `Spec T → Spec T'` of prestacks are the maps `T → T'`.
Catalogue: rt-def-prestack. -/
theorem Prestack.yoneda_full_faithful :
    (Prestack.yoneda C).Full ∧ (Prestack.yoneda C).Faithful := by
  have : IsConnected SimplexCategoryᵒᵖ := isConnected_of_hasInitial _
  have h : (Prestack.yoneda C).FullyFaithful :=
    Yoneda.fullyFaithful.comp ((Functor.FullyFaithful.ofFullyFaithful
      (Functor.const SimplexCategoryᵒᵖ)).whiskeringRight Cᵒᵖ)
  exact ⟨h.full, h.faithful⟩

/-- `Spec T` is discrete: its `S`-points in every simplicial degree `n` are the maps `S → T`.
Catalogue: rt-def-prestack. -/
theorem Prestack.nonempty_yoneda_simplex_equiv (T : C) (S : Cᵒᵖ) (n : ℕ) :
    Nonempty (((Prestack.yoneda C).obj T).obj S _⦋n⦌ ≃ (S.unop ⟶ T)) :=
  ⟨Equiv.refl _⟩

/-- Prestacks take values in spaces, not sets: some prestack has an `S`-point path (a
`1`-simplex) between two distinct points.
Catalogue: rt-def-prestack. -/
theorem Prestack.exists_path (S : Cᵒᵖ) :
    ∃ (Y : Prestack C) (e : (Y.obj S) _⦋1⦌), (Y.obj S).δ 0 e ≠ (Y.obj S).δ 1 e :=
  ⟨(Functor.const _).obj Δ[1], SSet.stdSimplex.edge 1 0 1 (by decide),
    show (Δ[1] : SSet.{v}).δ 0 (SSet.stdSimplex.edge 1 0 1 (by decide)) ≠
      (Δ[1] : SSet.{v}).δ 1 (SSet.stdSimplex.edge 1 0 1 (by decide)) by decide⟩

/-- A prestack with Kan-complex values is a categorical prestack along
`∞-Grpd ⊆ ∞-Cat`, fully faithfully.
Catalogue: rt-def-categorical-prestack. -/
theorem Prestack.toCategoricalPrestack_full_faithful :
    (Prestack.toCategoricalPrestack C).Full ∧ (Prestack.toCategoricalPrestack C).Faithful := by
  have h : (Prestack.toCategoricalPrestack C).FullyFaithful :=
    (ObjectProperty.fullyFaithfulιOfLE _).whiskeringRight Cᵒᵖ
  exact ⟨h.full, h.faithful⟩

/-- Categorical prestacks take values in `∞`-categories, not only `∞`-groupoids: the nerve of any
small category `D` is the value of a (constant) categorical prestack.
Catalogue: rt-def-categorical-prestack. -/
theorem CategoricalPrestack.exists_const_nerve (D : Type v) [SmallCategory D] :
    ∃ Y : CategoricalPrestack C, ∀ S, (Y.obj S).obj = nerve D :=
  ⟨(Functor.const _).obj ⟨nerve D, inferInstance⟩, fun _ => rfl⟩

end Prestack

/-- Every value of a categorical prestack is a quasicategory (an `∞`-category), not merely some
simplicial set.
Catalogue: rt-def-categorical-prestack. -/
theorem categoricalPrestack_obj_quasicategory {C : Type u'} [Category.{v} C]
    (Y : AlgebraicGeometry.CategoricalPrestack C) (S : Cᵒᵖ) :
    SSet.Quasicategory (Y.obj S).obj :=
  (Y.obj S).property

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `Spec k` is terminal among prestacks (`k` is initial among derived `k`-algebras). -/
noncomputable def isTerminalSpecOne :
    IsTerminal ((Prestack.yoneda M.AffineScheme).obj (M.spec M.one)) :=
  IsTerminal.ofUniqueHom
    (fun _ => { app S := { app _ := TypeCat.ofHom fun _ => M.isInitial_one.op.from S.unop
                           naturality := fun _ _ _ => rfl }
                naturality := fun _ _ _ => by ext; exact M.isInitial_one.op.hom_ext _ _ })
    (fun _ _ => by ext; exact M.isInitial_one.op.hom_ext _ _)

/-- Degenerate case: the point `Spec k` is the terminal object of `PreStk`.
Catalogue: rt-not-sch-aff-prestk-appendix. -/
theorem nonempty_isTerminal_spec_one :
    Nonempty (IsTerminal ((Prestack.yoneda M.AffineScheme).obj (M.spec M.one) : M.PreStk)) :=
  ⟨M.isTerminalSpecOne⟩

/-- Every derived affine scheme (no finiteness condition) is an object of `PreStk`, fully
faithfully.
Catalogue: rt-not-sch-aff-prestk-appendix. -/
theorem yoneda_full_faithful_preStk :
    (Prestack.yoneda M.AffineScheme : M.AffineScheme ⥤ M.PreStk).Full ∧
      (Prestack.yoneda M.AffineScheme : M.AffineScheme ⥤ M.PreStk).Faithful :=
  Prestack.yoneda_full_faithful _

end ConnectiveCommAlgebraModel

end AlgebraicGeometry

namespace ComplementaryLemmas.ClassicalPrestack

open DerivedGeometry DerivedGeometry.ClassicalPrestack Polynomial TensorProduct

variable {k : Type u} [CommRing k]

/-- A point of `Spec A`: an algebra `S` with a map `A ⟶ S`. -/
abbrev specPoint {A S : CommAlgCat.{u} k} (a : A ⟶ S) : (coyoneda.obj (op A)).Elements :=
  ⟨S, a⟩

/-- Equal maps of algebras give isomorphic points, over the identity. -/
def specIso {A S : CommAlgCat.{u} k} {a b : A ⟶ S} (h : a = b) : specPoint a ≅ specPoint b :=
  CategoryOfElements.isoMk _ _ (Iso.refl S) ((Category.comp_id _).trans h)

/-- A point of `Spec A' ⊗_A B` given by two maps of algebras that agree on `A`. -/
def tensorPoint {A A' B S : CommAlgCat.{u} k} {f : A ⟶ A'} {g : A ⟶ B} (a : A' ⟶ S) (b : B ⟶ S)
    (h : f ≫ a = g ≫ b) : FiberProductPoint (ofFunctorMap (coyoneda.map f.op))
      (ofFunctorMap (coyoneda.map g.op)) where
  fst := specPoint a
  snd := specPoint b
  iso := specIso h
  isHomLift := by
    have := IsHomLift.map (CategoryOfElements.π (coyoneda.obj (op A))) (specIso h).hom
    exact this

/-- **The base change of an affine scheme is affine**: for a pushout `P` of maps of algebras
`A ⟶ A'` and `A ⟶ B`, the prestack `Spec A' ⊗_A B` is equivalent to `Spec P`. -/
theorem exists_equivalence_spec_tensorOver {A A' B P : CommAlgCat.{u} k} {f : A ⟶ A'} {g : A ⟶ B}
    {i : A' ⟶ P} {j : B ⟶ P} (h : IsPushout f g i j) :
    ∃ E : (ofFunctor (coyoneda.obj (op P))).toBasedCategory ⥤ᵇ
      (tensorOver (ofFunctorMap (coyoneda.map f.op)) g).toBasedCategory,
      E.toFunctor.IsEquivalence := by
  have hval {p q : (coyoneda.obj (op P)).Elements} (m : p ⟶ q) : p.2 ≫ m.val = q.2 := m.2
  let E : (coyoneda.obj (op P)).Elements ⥤
      FiberProductPoint (ofFunctorMap (coyoneda.map f.op)) (ofFunctorMap (coyoneda.map g.op)) :=
    { obj p := tensorPoint (i ≫ p.2) (j ≫ p.2) (by rw [h.w_assoc])
      map {p q} m :=
        { fst := CategoryOfElements.homMk (specPoint (i ≫ p.2)) (specPoint (i ≫ q.2)) m.val
            ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (hval m)))
          snd := CategoryOfElements.homMk (specPoint (j ≫ p.2)) (specPoint (j ≫ q.2)) m.val
            ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (hval m)))
          w := CategoryOfElements.ext _ _ _
            ((Category.comp_id m.val).trans (Category.id_comp m.val).symm) }
      map_id _ := rfl
      map_comp _ _ := rfl }
  refine ⟨⟨E, rfl⟩, ?_⟩
  have hw {p q : (coyoneda.obj (op P)).Elements} (m : E.obj p ⟶ E.obj q) : m.fst.val = m.snd.val :=
    (Category.comp_id _).symm.trans ((congrArg Subtype.val m.w).trans (Category.id_comp _))
  have hff : E.FullyFaithful :=
    { preimage {p q} m := CategoryOfElements.homMk p q m.fst.val (by
        refine h.hom_ext ?_ ?_
        · exact (Category.assoc _ _ _).symm.trans m.fst.2
        · refine (Category.assoc _ _ _).symm.trans ?_
          rw [hw m]
          exact m.snd.2)
      map_preimage m := FiberProductPoint.Hom.ext rfl (CategoryOfElements.ext _ _ _ (hw m))
      preimage_map m := rfl }
  have : E.Full := hff.full
  have : E.Faithful := hff.faithful
  have : E.EssSurj := by
    refine ⟨fun Q => ?_⟩
    obtain ⟨⟨S, a⟩, ⟨T, b⟩, t, ht⟩ := Q
    let e : S ≅ T := (CategoryOfElements.π (coyoneda.obj (op A))).mapIso t
    have he : (f ≫ a) ≫ e.hom = g ≫ b := t.hom.2
    let φ : P ⟶ S := h.desc a (b ≫ e.inv)
      ((e.eq_comp_inv.2 he).trans (Category.assoc _ _ _))
    have ha : i ≫ φ = a := h.inl_desc _ _ _
    have hb : (j ≫ φ) ≫ e.hom = b := e.eq_comp_inv.1 (h.inr_desc _ _ _)
    let u : specPoint (i ≫ φ) ≅ specPoint a := specIso ha
    let v : specPoint (j ≫ φ) ≅ specPoint b := CategoryOfElements.isoMk _ _ e hb
    refine ⟨specPoint φ, ⟨⟨⟨u.hom, v.hom, ?_⟩, ⟨u.inv, v.inv, ?_⟩, ?_, ?_⟩⟩⟩
    · exact CategoryOfElements.ext _ _ _ rfl
    · exact CategoryOfElements.ext _ _ _ ((Category.comp_id _).trans e.hom_inv_id.symm)
    · exact FiberProductPoint.Hom.ext u.hom_inv_id v.hom_inv_id
    · exact FiberProductPoint.Hom.ext u.inv_hom_id v.inv_hom_id
  exact ⟨‹_›, ‹_›, ‹_›⟩

/-- **`X ⊗_A A` is `X`.** -/
theorem exists_equivalence_tensorOver_id {X : ClassicalPrestack k} {A : CommAlgCat.{u} k}
    (f : X.toBasedCategory ⥤ᵇ (ofFunctor (coyoneda.obj (op A))).toBasedCategory) :
    ∃ E : (tensorOver f (𝟙 A)).toBasedCategory ⥤ᵇ X.toBasedCategory,
      E.toFunctor.IsEquivalence := by
  have : (ofFunctorMap (coyoneda.map (𝟙 A).op)).toFunctor.IsEquivalence := by
    rw [op_id, coyoneda.map_id]
    exact (inferInstance : (𝟭 (coyoneda.obj (op A)).Elements).IsEquivalence)
  exact ⟨_, isEquivalence_fiberProductFst f (ofFunctorMap (coyoneda.map (𝟙 A).op))⟩

/-- **`X ⊗_k R` is the base change `X_R`**: over `A = k` the two meanings of the symbol agree. -/
theorem exists_equivalence_tensorOver_baseChange (X : ClassicalPrestack k) (R : CommAlgCat.{u} k)
    (f : X.toBasedCategory ⥤ᵇ (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).toBasedCategory)
    (g : CommAlgCat.of k k ⟶ R) :
    ∃ E : (tensorOver f g).toBasedCategory ⥤ᵇ (baseChange X R).toBasedCategory,
      E.toFunctor.IsEquivalence := by
  have := (full_faithful_toFinal_spec (k := k)).1
  have := (full_faithful_toFinal_spec (k := k)).2
  rw [baseChange, DerivedGeometry.ClassicalPrestack.prod, ← eq_toFinal (f.comp (toFinal _)),
    ← eq_toFinal ((ofFunctorMap (coyoneda.map g.op)).comp (toFinal _))]
  exact ⟨_, isEquivalence_fiberProductExtend f (ofFunctorMap (coyoneda.map g.op)) (toFinal _)⟩

/-- **The base change of `Spec A` to `R` is `Spec (A ⊗_k R)`.** -/
theorem exists_equivalence_spec_baseChange (A R : CommAlgCat.{u} k) :
    ∃ E : (ofFunctor (coyoneda.obj (op (CommAlgCat.of k (A ⊗[k] R))))).toBasedCategory ⥤ᵇ
      (baseChange (ofFunctor (coyoneda.obj (op A))) R).toBasedCategory,
      E.toFunctor.IsEquivalence := by
  obtain ⟨E, hE⟩ := exists_equivalence_spec_tensorOver
    (IsPushout.of_is_coproduct (CommAlgCat.binaryCofanIsColimit A R) CommAlgCat.isInitialSelf)
  obtain ⟨E', hE'⟩ := exists_equivalence_tensorOver_baseChange (ofFunctor (coyoneda.obj (op A))) R
    (ofFunctorMap (coyoneda.map (CommAlgCat.isInitialSelf.to A).op)) (CommAlgCat.isInitialSelf.to R)
  exact ⟨E.comp E', @Functor.isEquivalence_trans _ _ _ _ _ _ E.toFunctor E'.toFunctor hE hE'⟩

/-- The ring of the equation `x ^ 2 = 0` is a pushout: the fibre at the origin of the squaring map
of the affine line. -/
theorem isPushout_square_dualNumber (k : Type u) [CommRing k] :
    IsPushout (CommAlgCat.ofHom (aeval (X ^ 2) : k[X] →ₐ[k] k[X]))
      (CommAlgCat.ofHom (aeval 0 : k[X] →ₐ[k] k))
      (CommAlgCat.ofHom (aeval DualNumber.eps : k[X] →ₐ[k] DualNumber k))
      (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k))) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => CommAlgCat.ofHom (DualNumber.lift
    ⟨(s.inr.hom, s.inl.hom X), ?_, fun a => Commute.all _ _⟩)) (fun s => ?_) (fun s => ?_)
    (fun s m h _ => ?_)⟩⟩
  · refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
    simp
  · have h := congrArg (fun t : k[X] →ₐ[k] s.pt => t X) (congrArg CommAlgCat.Hom.hom s.condition)
    simpa [sq] using h
  · ext
    simp
  · exact CommAlgCat.isInitialSelf.hom_ext _ _
  · have h := congrArg (fun t : k[X] →ₐ[k] s.pt => t X) (congrArg CommAlgCat.Hom.hom h)
    refine CommAlgCat.hom_ext (DualNumber.algHom_ext ?_)
    simpa using h

/-- **The fibre at the origin of the squaring map of the line is `Spec k[x] / (x ^ 2)`**, which is
affine and not reduced. -/
theorem exists_equivalence_square_tensorOver (k : Type u) [CommRing k] :
    ∃ E : (ofFunctor (coyoneda.obj (op (CommAlgCat.of k (DualNumber k))))).toBasedCategory ⥤ᵇ
      (tensorOver (ofFunctorMap (coyoneda.map
        (CommAlgCat.ofHom (aeval (X ^ 2) : k[X] →ₐ[k] k[X])).op))
        (CommAlgCat.ofHom (aeval 0 : k[X] →ₐ[k] k))).toBasedCategory,
      E.toFunctor.IsEquivalence :=
  exists_equivalence_spec_tensorOver (isPushout_square_dualNumber k)

end ComplementaryLemmas.ClassicalPrestack
