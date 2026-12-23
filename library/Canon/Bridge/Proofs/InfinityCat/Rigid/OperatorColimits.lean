import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Operators preserve colimits in each variable

An operator to a family with one member, over a map that sends every index to it, is naturally
equivalent to a multilinear operation followed by the isomorphism of the member with the product,
so it preserves small colimits separately in each variable.  Over the fold map of two points this
gives functors of two variables that preserve colimits in each variable, also after changing the
variables by equivalences.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.

## Main results

* `InfinityCat.ProductOperators.isPresentable_product_single`
* `InfinityCat.ProductOperators.preservesColimitsSeparately_functorOf`
* `InfinityCat.ProductOperators.preservesColimitsInEachVariable_pairing_functorOf`
* `InfinityCat.ProductOperators.preservesSmallColimits_functorOf`
* `InfinityCat.ProductOperators.preservesColimitsInEachVariable_of_functorOf`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- The projection of a product with one member is an isomorphism. -/
theorem isIso_piSSetProj_fin_one (X : Fin 1 → SSet.{u}) :
    IsIso (piSSetProj (X := X) 0) := by
  refine ⟨piSSetLift fun k => eqToHom (congrArg X (Subsingleton.elim (0 : Fin 1) k)),
    piSSet_hom_ext fun k => ?_, ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [Category.assoc, piSSetLift_proj, eqToHom_refl, Category.comp_id, Category.id_comp]
  · rw [piSSetLift_proj, eqToHom_refl]

/-- The product of a family with one member is equivalent to the member. -/
theorem isEquivalence_piSSetProj_single (D : Fin 1 → PresentableObj.{w, u}) :
    IsEquivalence (piSSetProj (X := fun k => (D k).carrier) 0) := by
  have := isIso_piSSetProj_fin_one fun k => (D k).carrier
  exact isEquivalence_of_isIso _

/-- The product of a family with one member is presentable. -/
theorem isPresentable_product_single (D : Fin 1 → PresentableObj.{w, u}) :
    IsPresentable.{w} (product (⟨1, D⟩ : PresentableFamily.{w, u})) :=
  (isEquivalence_piSSetProj_single D).isPresentable_iff.2 (D 0).isPresentable

/-- The product of a family with one stable member is stable. -/
theorem isStableCategory_product_single (D : Fin 1 → PresentableObj.{w, u})
    (hD : IsStableCategory (D 0).carrier) :
    IsStableCategory (product (⟨1, D⟩ : PresentableFamily.{w, u})) := by
  obtain ⟨h₀, h₁, e, a, b⟩ := isEquivalence_piSSetProj_single D
  exact isStableCategory_of_isEquivalence ⟨h₁, h₀, _, b.symm, a.symm⟩ hD

/-- An operator is naturally equivalent to the functor of products under a multilinear morphism
over the same map of pointed finite sets. -/
theorem exists_multilinear_areNaturallyEquivalent {X Y : ProductOperators.{w, u}} (f : X ⟶ Y) :
    ∃ g : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y,
      CatFamily.index g = indexFunctor.map f ∧ PresentableFamily.IsMultilinear.{w} g ∧
        AreNaturallyEquivalent (CatFamily.productHom g) (functorOf f) := by
  have hf : IsOperator X Y f.1.2 (homEquiv' (base X).fst (base Y).fst f.1.1) := by
    have h := (vertex_mem_fullSubcomplex_iff _).1 (homEquiv' X Y f).2
    change IsOperator X Y _ _ at h
    rw [homEquiv'_operator] at h
    exact h
  obtain ⟨g, hg, hm, ⟨e⟩⟩ := hf
  refine ⟨g, hg, hm, CatTransfer.areNaturallyEquivalent_of_edge (X := (base X).fst)
    (Y := (base Y).fst) (g := f.1.1) e.edge (e.src_eq.trans ?_) e.tgt_eq⟩
  refine ((homEquiv'_catObj (A := (base X).fst) (B := (base Y).fst)
    (CatFamily.productHom g)).trans (Subtype.ext ?_)).symm
  refine ((homEquiv' _ _).eq_symm_apply).1 (piSSet_hom_ext fun j => ?_)
  ext d x
  rfl

/-- **An operator to one member over a map to it preserves colimits separately.** -/
theorem preservesColimitsSeparately_functorOf {n : ℕ} {C : Fin n → PresentableObj.{w, u}}
    {D : Fin 1 → PresentableObj.{w, u}}
    (f : @Quiver.Hom ProductOperators.{w, u} _ ⟨n, C⟩ ⟨1, D⟩)
    (hf : ∀ i : Fin n, (indexFunctor.map f : Fin n → Option (Fin 1)) i = some (0 : Fin 1)) :
    PreservesColimitsSeparately.{w} (X := fun i => (C i).carrier) (functorOf f) := by
  obtain ⟨g, hg, hm, he⟩ := exists_multilinear_areNaturallyEquivalent f
  have hidx : ∀ q : Fin n, CatFamily.index g q = some (0 : Fin 1) := fun q =>
    (congrFun hg q).trans (hf q)
  intro i x
  have hP := isPresentable_product_single D
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hP.hasColimitsOfShape hK) ?_ (he.comp_left (piSSetInsert i x))
  have key : piSSetInsert i x ≫ CatFamily.productHom g ≫
      piSSetProj (X := fun k => (D k).carrier) 0 =
        piSSetInsert (X := fun q : {q : Fin n // CatFamily.index g q = some (0 : Fin 1)} =>
          (C q.1).carrier) ⟨i, hidx i⟩
            (fun q hq => x q.1 fun h => hq (Subtype.ext h)) ≫
          CatFamily.operation g (0 : Fin 1) :=
    congrArg (· ≫ CatFamily.operation g (0 : Fin 1)) (piSSetInsert_comp_reindex
      (X := fun q => (C q).carrier) (fun q : {q : Fin n //
        CatFamily.index g q = some (0 : Fin 1)} => q.1) Subtype.val_injective ⟨i, hidx i⟩ x)
  have hi := isIso_piSSetProj_fin_one fun k => (D k).carrier
  refine (congrArg PreservesSmallColimits.{w}
    ((@IsIso.eq_comp_inv _ _ _ _ _ _ hi _ _).2 ((Category.assoc _ _ _).trans key))).mpr ?_
  have := hi
  exact PresentableObj.preservesSmallColimits_comp (hm (0 : Fin 1) _ _)
    (isEquivalence_of_isIso _).preservesSmallColimits

/-- **An operator over the fold map of two points preserves colimits in each variable.** -/
theorem preservesColimitsInEachVariable_pairing_functorOf {C : Fin 2 → PresentableObj.{w, u}}
    {D : Fin 1 → PresentableObj.{w, u}}
    (f : @Quiver.Hom ProductOperators.{w, u} _ ⟨2, C⟩ ⟨1, D⟩)
    (hf : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    {pr : (C 0).carrier ⊗ (C 1).carrier ⟶ product (⟨2, C⟩ : PresentableFamily.{w, u})}
    (h₀ : pr ≫ piSSetProj (X := fun i => (C i).carrier) 0 = fst _ _)
    (h₁ : pr ≫ piSSetProj (X := fun i => (C i).carrier) 1 = snd _ _) :
    PreservesColimitsInEachVariable.{w} (pr ≫ functorOf f) := by
  obtain ⟨j, j₀, j₁, hj⟩ := PrLTensor.exists_pairing_preservesColimitsInEachVariable rfl
    (fun i => (C i).carrier) (functorOf f)
    (preservesColimitsSeparately_functorOf f fun i => congrFun hf i)
  obtain rfl : pr = j := piSSet_hom_ext fun i => by
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact h₀.trans j₀.symm
    · exact h₁.trans j₁.symm
  exact hj

/-- **An operator over the identity preserves small colimits.** -/
theorem preservesSmallColimits_functorOf {C D : Fin 1 → PresentableObj.{w, u}}
    (g : @Quiver.Hom ProductOperators.{w, u} _ ⟨1, C⟩ ⟨1, D⟩)
    (hg : indexFunctor.map g = 𝟙 (FinPtd.of.{u + 1} 1)) :
    PreservesSmallColimits.{w} (functorOf g) := by
  have h := preservesColimitsSeparately_functorOf g
    (fun i => (congrFun hg i).trans (congrArg some (Subsingleton.elim _ _))) 0
    fun i hi => absurd (Subsingleton.elim i 0) hi
  refine (congrArg PreservesSmallColimits.{w} ?_).mp (PresentableObj.preservesSmallColimits_comp
    (isEquivalence_piSSetProj_single C).preservesSmallColimits h)
  rw [← Category.assoc]
  refine (congrArg (· ≫ functorOf g) (piSSet_hom_ext (g := 𝟙 _) fun k => ?_)).trans
    (Category.id_comp _)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [Category.assoc, piSSetInsert_proj_self, Category.id_comp]
  exact Category.comp_id _

/-- **A functor of two variables that corresponds to an operator over the fold map through
equivalences of the variables preserves colimits in each variable.** -/
theorem preservesColimitsInEachVariable_of_functorOf {C : Fin 2 → PresentableObj.{w, u}}
    {D : Fin 1 → PresentableObj.{w, u}}
    (f : @Quiver.Hom ProductOperators.{w, u} _ ⟨2, C⟩ ⟨1, D⟩)
    (hf : indexFunctor.map f = FinPtd.fold.{u + 1} 2) {V V' : SSet.{u}} [Quasicategory V]
    [Quasicategory V'] {E₀ : (C 0).carrier ⟶ V} (hE₀ : IsEquivalence E₀)
    {E₁ : (C 1).carrier ⟶ V'} (hE₁ : IsEquivalence E₁)
    {r₀ : product (⟨2, C⟩ : PresentableFamily.{w, u}) ⟶ V}
    (hr₀ : AreNaturallyEquivalent r₀ (piSSetProj (X := fun i => (C i).carrier) 0 ≫ E₀))
    {r₁ : product (⟨2, C⟩ : PresentableFamily.{w, u}) ⟶ V'}
    (hr₁ : AreNaturallyEquivalent r₁ (piSSetProj (X := fun i => (C i).carrier) 1 ≫ E₁))
    {m : V ⊗ V' ⟶ product (⟨1, D⟩ : PresentableFamily.{w, u})}
    (h : AreNaturallyEquivalent (lift r₀ r₁ ≫ m) (functorOf f)) :
    PreservesColimitsInEachVariable.{w} m := by
  let j : (C 0).carrier ⊗ (C 1).carrier ⟶ product (⟨2, C⟩ : PresentableFamily.{w, u}) :=
    piSSetLift fun l => match l with
      | 0 => fst _ _
      | 1 => snd _ _
  have j₀ : j ≫ piSSetProj (X := fun i => (C i).carrier) 0 = fst _ _ := piSSetLift_proj _ _
  have j₁ : j ≫ piSSetProj (X := fun i => (C i).carrier) 1 = snd _ _ := piSSetLift_proj _ _
  have hP := preservesColimitsInEachVariable_pairing_functorOf f hf j₀ j₁
  have hm : AreNaturallyEquivalent ((E₀ ⊗ₘ E₁) ≫ m) (j ≫ functorOf f) := by
    refine AreNaturallyEquivalent.trans (AreNaturallyEquivalent.symm ?_) (h.comp_left j)
    have e := ((hr₀.comp_left j).prod_lift (hr₁.comp_left j)).comp_right m
    rw [reassoc_of% j₀, reassoc_of% j₁, lift_fst_comp_snd_comp, ← comp_lift, Category.assoc] at e
    exact e
  obtain ⟨q₀, _, G₀, a₀, b₀⟩ := id hE₀
  obtain ⟨q₁, _, G₁, a₁, b₁⟩ := id hE₁
  have hG₀ : IsEquivalence G₀ := ⟨inferInstance, q₀, E₀, b₀.symm, a₀.symm⟩
  have hG₁ : IsEquivalence G₁ := ⟨inferInstance, q₁, E₁, b₁.symm, a₁.symm⟩
  have hG : AreNaturallyEquivalent ((G₀ ⊗ₘ G₁) ≫ (E₀ ⊗ₘ E₁) ≫ m) m := by
    have e := ((b₀.comp_left (fst V V')).prod_lift (b₁.comp_left (snd V V'))).comp_right m
    rw [Category.comp_id, Category.comp_id, ← Category.assoc, ← Category.assoc,
      lift_fst_snd, Category.id_comp] at e
    rw [← Category.assoc, tensorHom_comp_tensorHom, ← lift_fst_comp_snd_comp, ← Category.assoc,
      ← Category.assoc]
    exact e
  refine PreservesColimitsInEachVariable.of_areNaturallyEquivalent
    (fun _ hK => (isPresentable_product_single D).hasColimitsOfShape hK) ?_
    (((hm.comp_left (G₀ ⊗ₘ G₁))).symm.trans hG)
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact (hP.whiskerLeft_comp hG₁.preservesSmallColimits).whiskerRight_comp
    hG₀.preservesSmallColimits

end ProductOperators

end InfinityCat
