/-
Restriction of symmetric monoidal functors along an equivalence over pointed finite sets.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Restriction along an equivalence over pointed finite sets

A transformation of maps over pointed finite sets between symmetric monoidal functors acts on
symmetric monoidal functors by precomposition, invertibly if it is invertible.  An equivalence over
pointed finite sets whose source is coCartesian fibred over them has an inverse over them.  So
restriction along it is an equivalence of ∞-categories of symmetric monoidal functors.

## Main results

* `RefinedNotions.isEquivalence_restriction`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace RefinedNotions

variable {C D V X K S : SSet.{u}} {p : C ⟶ NFin.{u}} {p' : D ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A map that is constant in one variable is constant when curried. -/
theorem curry_fst_comp_eq_const (g : X ⟶ S) :
    MonoidalClosed.curry (fst X K ≫ g) = SSet.const (homVertexEquiv X S g) := by
  ext m t
  apply Functor.functorHom_ext
  intro Y g
  rfl

/-- The evaluation of symmetric monoidal functors lies over pointed finite sets. -/
theorem uncurry_funTensor_ι_comp :
    MonoidalClosed.uncurry (FunTensor p q).ι ≫ q = fst C _ ≫ p := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, curry_fst_comp_eq_const]
  exact Subcomplex.homOfLE (inf_le_left : FunTensor p q ≤ _) ≫=
    fibre_ι_comp ((ihom C).map q) (homVertexEquiv C NFin p)

/-- A transformation between families of symmetric monoidal functors is invertible if its values
are. -/
theorem isInvertibleTransformation_funTensor [InnerFibration q] [Quasicategory V]
    (T : K ⊗ Δ[1] ⟶ (FunTensor p q : SSet.{u}))
    (h : IsInvertibleTransformation
      ((α_ C K Δ[1]).hom ≫ MonoidalClosed.uncurry (T ≫ (FunTensor p q).ι))) :
    IsInvertibleTransformation T := by
  intro k
  let e := yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ T)
  have he : IsInvertibleEdge (Edge.mk' e.1) := by
    have hk : IsInvertibleTransformation (MonoidalClosed.uncurry
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ T ≫ (FunTensor p q).ι)) := fun c => by
      refine isInvertibleEdge_of_edge_eq (congrArg yonedaEquiv ?_) (h (c, k))
      rw [MonoidalClosed.uncurry_natural_left]
      ext m t
      rfl
    obtain ⟨I⟩ := hk.isInvertibleEdge_curry
    have hf : IsInvertibleEdge (Edge.mk' (X := (ihom C).obj V) (yonedaEquiv (MonoidalClosed.curry
        (MonoidalClosed.uncurry (lift (SSet.const k) (𝟙 Δ[1]) ≫ T ≫ (FunTensor p q).ι))))) :=
      isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    refine isInvertibleEdge_of_edge_eq ?_ hf
    exact congrArg yonedaEquiv (MonoidalClosed.curry_uncurry _)
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
  obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
  obtain ⟨e', he', hinv⟩ := exists_invertible_fibre_edge (q := (ihom C).map q) he
    (s := homVertexEquiv C NFin.{u} p) hf.symm
  obtain rfl : (Subcomplex.homOfLE (inf_le_left :
      FunTensor p q ≤ fibre _ (homVertexEquiv C NFin.{u} p))).app _ e = e' := Subtype.ext he'.symm
  exact isInvertibleEdge_inf_fullSubcomplex e hinv

/-- A transformation over pointed finite sets between symmetric monoidal functors acts on symmetric
monoidal functors by precomposition, invertibly if it is invertible. -/
theorem areNaturallyEquivalent_restriction [InnerFibration q] [Quasicategory V] {a b : C ⟶ D}
    (ha : IsSymMonFunctor p p' a) (hb : IsSymMonFunctor p p' b) (H : C ⊗ Δ[1] ⟶ D)
    (H₀ : ι₀ ≫ H = a) (H₁ : ι₁ ≫ H = b) (hH : H ≫ p' = fst C Δ[1] ≫ p)
    (hi : IsInvertibleTransformation H) :
    AreNaturallyEquivalent
      (Subcomplex.lift ((FunTensor p' q).ι ≫ (MonoidalClosed.pre a).app V)
        (range_pre_le_funTensor ha q))
      (Subcomplex.lift ((FunTensor p' q).ι ≫ (MonoidalClosed.pre b).app V)
        (range_pre_le_funTensor hb q)) := by
  let F := (FunTensor p' q : SSet.{u})
  let ev : D ⊗ F ⟶ V := MonoidalClosed.uncurry (FunTensor p' q).ι
  let G : C ⊗ (F ⊗ Δ[1]) ⟶ V :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫ ev
  have hG : G ≫ q = fst _ _ ≫ p := by
    rw [Category.assoc, show ev ≫ q = fst _ _ ≫ p' from uncurry_funTensor_ι_comp, lift_fst_assoc,
      Category.assoc, hH, lift_fst_assoc]
  have hend : ∀ (i : Fin 2) (f : C ⟶ D)
      (_ : lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = f),
      lift (𝟙 F) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.curry G =
        (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V := by
    rintro i f rfl
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_pre_app]
    rfl
  have hle : Subcomplex.range (MonoidalClosed.curry G) ≤ FunTensor p q := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y => ?_)
    · exact range_le_fibre _ _ _
        (by rw [← MonoidalClosed.curry_natural_right, hG, curry_fst_comp_eq_const])
    · obtain ⟨x, t⟩ := y
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have hx : ∀ (f : C ⟶ D) (_ : IsSymMonFunctor p p' f)
          (_ : lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = f),
          (MonoidalClosed.curry G).app _ (x, stdSimplex.obj₀Equiv.symm i) ∈
            {F | IsSymMonFunctor p q ((homVertexEquiv C V).symm F)} := fun f hf hi => by
        have h := ((range_pre_le_funTensor hf q) _ ⟨x, rfl⟩).2
        rw [← hend i f hi] at h
        have h' := (vertex_mem_fullSubcomplex_iff _).1 h
        exact h'
      fin_cases i
      · exact hx a ha H₀
      · exact hx b hb H₁
  refine ⟨Subcomplex.lift (MonoidalClosed.curry G) hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact hend 0 a H₀
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact hend 1 b H₁
  · refine isInvertibleTransformation_funTensor _ ?_
    rintro ⟨c, x⟩
    rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
    refine isInvertibleEdge_of_edge_eq ?_ ((hi c).map (lift (𝟙 D) (SSet.const x) ≫ ev))
    exact ((SSet.yonedaEquiv_comp _ (lift (𝟙 D) (SSet.const x) ≫ ev)).symm.trans
      (congrArg SSet.yonedaEquiv (by rfl)) :)

/-- An equivalence over pointed finite sets is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_isEquivalence {f : C ⟶ D} (hf : IsEquivalence f) (h : f ≫ p' = p) :
    IsSymMonFunctor p p' f := by
  subst h
  exact ⟨rfl, fun _ he => hf.isCoCartesianEdge_app (D := FinPtd.{u}) (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) he⟩

/-- **Restriction along an equivalence over pointed finite sets is an equivalence** of ∞-categories
of symmetric monoidal functors, if its source is coCartesian fibred over them. -/
theorem isEquivalence_restriction [InnerFibration p'] [InnerFibration q]
    (hp : IsCoCartesianFibration p) {f : C ⟶ D} (hf : IsEquivalence f) (hfp : f ≫ p' = p)
    {R : (FunTensor p' q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})}
    (hR : R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V) :
    IsEquivalence R := by
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨hC, hD, -⟩ := id hf
  obtain ⟨g, H, K, hg, ⟨H₀, H₁, Hp, hH⟩, ⟨K₀, K₁, Kp, hK⟩⟩ :=
    hf.exists_inverse_over_isofibration (isIsofibration_of_isCoCartesianFibration hp) hfp
  have hg' : IsEquivalence g :=
    ⟨hD, hC, f, AreNaturallyEquivalent.symm ⟨K, K₀, K₁, hK⟩, ⟨H, H₀, H₁, hH⟩⟩
  have hfm : IsSymMonFunctor p p' f := isSymMonFunctor_of_isEquivalence hf hfp
  have hgm : IsSymMonFunctor p' p g := isSymMonFunctor_of_isEquivalence hg' hg
  have hid : ∀ {X : SSet.{u}} {r : X ⟶ NFin.{u}}, IsSymMonFunctor r r (𝟙 X) := fun {_ r} =>
    ⟨Category.id_comp r, fun _ he => he⟩
  refine ⟨inferInstance, inferInstance, Subcomplex.lift ((FunTensor p q).ι ≫
    (MonoidalClosed.pre g).app V) (range_pre_le_funTensor hgm q), ?_, ?_⟩
  · convert (areNaturallyEquivalent_restriction (q := q) (a := g ≫ f) (p := p') (p' := p')
      ⟨by rw [Category.assoc, hfm.1, hgm.1], fun e he => hfm.2 _ (hgm.2 e he)⟩ hid K K₀ K₁ Kp
      hK).symm using 1
    all_goals
      rw [← cancel_mono (FunTensor p' q).ι]
      simp [MonoidalClosed.pre_id, MonoidalClosed.pre_map, reassoc_of% hR]
  · convert areNaturallyEquivalent_restriction (q := q) (a := f ≫ g) (p := p) (p' := p)
      ⟨by rw [Category.assoc, hgm.1, hfm.1], fun e he => hgm.2 _ (hfm.2 e he)⟩ hid H H₀ H₁ Hp
      hH using 1
    all_goals
      rw [← cancel_mono (FunTensor p q).ι]
      simp [MonoidalClosed.pre_id, MonoidalClosed.pre_map, hR]

end RefinedNotions
