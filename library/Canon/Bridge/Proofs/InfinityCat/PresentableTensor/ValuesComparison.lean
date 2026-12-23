import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesPresheaf
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits

/-!
# The presheaves of values are those of the tensor product

Let `J`, `J'` and `J ⊗ J'` give `C`, `D` and `T` through their presheaves and let `b` be a map of
two variables with a universal family of arrows to `Θ : Cᵒᵖ ⊗ T ⟶ D`.  The presheaf of `t` on
`J ⊗ J'` and that of the values of `Θ (-, t)` both classify the arrows from the values of `b` to
`t`, so they are equivalent.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.natEquiv_valuesPresheaf`
* `InfinityCat.exists_vertexIso_column`: its columns are presheaves of `C`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityFoundations (evaluation IsYonedaEmbedding)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- Naturally equivalent maps stay so when paired with a fixed map and followed by a map of two
variables. -/
theorem natEquiv_lift_comp {K X Y Z : SSet.{u}} (a : K ⟶ X) {f g : K ⟶ Y}
    (h : NatEquiv f g) (b : X ⊗ Y ⟶ Z) : NatEquiv (lift a f ≫ b) (lift a g ≫ b) := by
  have key : ∀ f : K ⟶ Y, lift (𝟙 K) (𝟙 K) ≫ uncurry (f ≫ curry (a ▷ Y ≫ b)) =
      lift a f ≫ b := fun f => by
    rw [uncurry_natural_left, uncurry_curry, lift_whiskerLeft_assoc, Category.id_comp,
      lift_whiskerRight_assoc, Category.id_comp]
  rw [← key f, ← key g]
  exact natEquiv_comp_left _ (natEquiv_uncurry (natEquiv_comp_right h _))

variable {C D J J' T : SSet.{w + 1}} [Quasicategory C] [Quasicategory D] [Quasicategory T]
  [Quasicategory J] [Quasicategory J'] [∀ n, Small.{w} (J'.obj n)]
  [Quasicategory (J ⊗ J')] [∀ n, Small.{w} ((J ⊗ J').obj n)]

omit [Quasicategory C] [Quasicategory J] in
/-- **The presheaves of values of the evaluation of `T` are those of `T`.** -/
theorem natEquiv_valuesPresheaf {i : J ⟶ C} {i' : J' ⟶ D} {yD : J' ⟶ presheaves.{w} J'}
    (hyD : IsYonedaEmbedding yD) {LD : presheaves.{w} J' ⟶ D} {ιD : D ⟶ presheaves.{w} J'}
    (hLD : IsLeftAdjoint LD ιD) (hi' : NatEquiv (yD ≫ LD) i')
    {y₂ : J ⊗ J' ⟶ presheaves.{w} (J ⊗ J')} (hy₂ : IsYonedaEmbedding y₂)
    {L₂ : presheaves.{w} (J ⊗ J') ⟶ T} {ι₂ : T ⟶ presheaves.{w} (J ⊗ J')}
    (hL₂ : IsLeftAdjoint L₂ ι₂) {b : C ⊗ D ⟶ T} (hk : NatEquiv (y₂ ≫ L₂) ((i ⊗ₘ i') ≫ b))
    {Θ : C.op ⊗ T ⟶ D} {φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D}
    (hφ : IsArrowFamily (snd C D) (evalPair Θ) b φ)
    (hu : IsUniversalFamily (snd C D) (evalPair Θ) b φ)
    {Θhat : T ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1})}
    (hι : Θhat ≫ (rightAdjointFunctors C.op D).ι = curry Θ) :
    NatEquiv ι₂ (Θhat ≫ valuesPresheaf i ιD) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (presheaves.{w} J') := inferInstance
  have : Quasicategory (presheaves.{w} (J ⊗ J')) := inferInstance
  have : Quasicategory (J ⊗ J').op := SSet.JoyalHorn.quasicategory_op
  -- the family through the values
  let k : (J ⊗ J' : SSet.{w + 1}) ⟶ C ⊗ D := i ⊗ₘ (yD ≫ LD)
  have hφk := hφ.precomp k
  have huk := hu.precomp hφ k
  rw [show k ≫ snd C D = (snd J J' ≫ yD) ≫ LD by
    rw [tensorHom_snd, Category.assoc]] at hφk huk
  obtain ⟨φ₁, hφ₁, hu₁⟩ := huk.exists_comp_rightAdjoint hφk hLD
  -- the family through presheaves on the product
  have hV : NatEquiv (y₂ ≫ L₂) (k ≫ b) := by
    refine natEquiv_trans hk ?_
    have h := natEquiv_lift_comp (fst J J' ≫ i) (natEquiv_comp_left (snd J J')
      (natEquiv_symm hi')) b
    have e : ∀ m : J' ⟶ D, (i ⊗ₘ m) = lift (fst J J' ≫ i) (snd J J' ≫ m) := fun m =>
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    simp only [k, e]
    exact h
  obtain ⟨φ₂, hφ₂, hu₂⟩ := exists_isUniversalFamily_leftAdjoint y₂ hL₂ hV
  have h := IsUniversalFamily.natEquiv_evaluation (k := snd J J') (k' := 𝟙 (J ⊗ J')) hyD hy₂
    hu₁ hφ₁ (by rwa [Category.id_comp]) (by rwa [Category.id_comp]) (φ' := φ₂)
  rw [pairValues_eq i ιD k (tensorHom_fst _ _) Θ] at h
  have h' := natEquiv_curry (natEquiv_comp_left (β_ (J ⊗ J').op T).hom h)
  have e₁ : (β_ (J ⊗ J').op T).hom ≫ lift (snd T _ ≫ opFunctor.map (𝟙 (J ⊗ J')))
      (fst T _ ≫ ι₂) ≫ evaluation (J ⊗ J') = uncurry ι₂ := by
    rw [uncurry_eq]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evaluation (J ⊗ J')) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have e₂ : (β_ (J ⊗ J').op T).hom ≫ pairValues i ιD Θ =
      uncurry (Θhat ≫ valuesPresheaf i ιD) := by
    rw [valuesPresheaf, uncurry_natural_left, uncurry_curry,
      BraidedCategory.braiding_naturality_right_assoc, pairValues_whiskerRight,
      ← uncurry_natural_left, hι, uncurry_curry]
  rw [e₁, e₂, curry_uncurry, curry_uncurry] at h'
  exact natEquiv_symm h'

variable [∀ n, Small.{w} (J.obj n)]

omit [Quasicategory T] [Quasicategory (J ⊗ J')] [∀ n, Small.{w} ((J ⊗ J').obj n)] in
/-- **The columns of the presheaf of values of a functor with a left adjoint are presheaves of
`C`.** -/
theorem exists_vertexIso_column {i : J ⟶ C} {yC : J ⟶ presheaves.{w} J}
    (hyC : IsYonedaEmbedding yC) {LC : presheaves.{w} J ⟶ C} {ιC : C ⟶ presheaves.{w} J}
    (hLC : IsLeftAdjoint LC ιC) (hi : NatEquiv (yC ≫ LC) i) {yD : J' ⟶ presheaves.{w} J'}
    (hyD : IsYonedaEmbedding yD) {LD : presheaves.{w} J' ⟶ D} {ιD : D ⟶ presheaves.{w} J'}
    (hLD : IsLeftAdjoint LD ιD) (h : (rightAdjointFunctors C.op D : SSet.{w + 1}) _⦋0⦌)
    (d : J' _⦋0⦌) :
    ∃ c : C _⦋0⦌, (presheaves.{w} J).VertexIso (ιC.app _ c)
      (((MonoidalClosed.pre (opFunctor.map (lift (𝟙 J) (SSet.const d)))).app
        kanComplexNerve.{w}).app _ ((valuesPresheaf i ιD).app _ h)) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory J.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨Lh, hLh⟩ := (vertex_mem_fullSubcomplex_iff _).1 h.2
  let hm : C.op ⟶ D := homOfVertex h.1
  -- arrows of the opposite of `C` out of the value of the left adjoint
  obtain ⟨φ₁, hφ₁, hu₁⟩ := exists_isUniversalFamily_leftAdjoint yD hLD ⟨Iso.refl _⟩
  obtain ⟨φ₁', hφ₁', hu₁'⟩ := hu₁.exists_comp_leftAdjoint hφ₁ (T := Lh) (U := hm) hLh
  rw [whiskerRight_fst_assoc] at hφ₁' hu₁'
  rw [← Category.id_comp yD] at hφ₁' hu₁'
  have hc₁ := (hu₁'.isClassifiedBySpaces hyD hφ₁').comp (isPullback_map_snd
    C.op.twistedDiagonal (lift (opFunctor.map i) (opFunctor.map (SSet.const d : J ⟶ J'))) rfl)
  -- arrows of `C` out of the generators
  obtain ⟨φ₂, hφ₂, hu₂⟩ := exists_isUniversalFamily_leftAdjoint yC hLC hi
  rw [← Category.id_comp yC] at hφ₂ hu₂
  let c : C _⦋0⦌ := opObjEquiv (Lh.app _ (LD.app _ (yD.app _ d)))
  have hc₂ := (hu₂.isClassifiedBySpaces hyC hφ₂).comp (isPullback_map_snd
    C.twistedDiagonal (lift (SSet.const c) (𝟙 J.op)) rfl)
  refine ⟨c, ?_⟩
  -- exchanging the ends
  have e : lift (SSet.const c ≫ SSet.TwistedArrow.toOpOp C) (opFunctor.map i) =
      lift (opFunctor.map i) (opFunctor.map (SSet.const d : J ⟶ J')) ≫
        lift (snd C.op J'.op ≫ opFunctor.map (((𝟙 J' ≫ yD) ≫ LD) ≫ Lh)) (fst C.op J'.op) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp only [Category.assoc, lift_fst, lift_snd_assoc]
    rw [opFunctor_map_const, const_comp, const_comp]
    exact congrArg SSet.const rfl
  have hP := SSet.TwistedArrow.isPullback_flipIso (opFunctor.map i) (SSet.const c)
  rw [e] at hP
  have hc₁' := hc₁.comp (IsPullback.of_horiz_isIso
    (fst := hP.isoPullback.hom) (g := 𝟙 J.op) (snd := Limits.pullback.snd C.twistedDiagonal
      (lift (opFunctor.map i) (SSet.const c))) ⟨by rw [hP.isoPullback_hom_snd, Category.comp_id]⟩)
  have hm₂ : lift (SSet.const c) (𝟙 J.op) ≫ lift (snd C J.op ≫ opFunctor.map i) (fst C J.op) =
      lift (opFunctor.map i) (SSet.const c) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [hm₂] at hc₂
  have h' := (natEquiv_iff_vertexIso _ _).1 (hc₂.natEquiv hc₁')
  have e₂ : lift (SSet.const c) (𝟙 J.op) ≫ lift (snd C J.op ≫ opFunctor.map (𝟙 J))
      (fst C J.op ≫ ιC) ≫ evaluation J = homOfVertex (ιC.app _ c) := by
    rw [homOfVertex_app_eq_lift_comp_uncurry, uncurry_eq, lift_whiskerLeft_assoc, const_comp,
      ← Category.assoc]
    refine congrArg (· ≫ evaluation J) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [const_comp])
  have e₁ : 𝟙 J.op ≫ lift (opFunctor.map i) (opFunctor.map (SSet.const d : J ⟶ J')) ≫
      lift (snd C.op J'.op ≫ opFunctor.map (𝟙 J')) (fst C.op J'.op ≫ hm ≫ ιD) ≫ evaluation J' =
      homOfVertex (((MonoidalClosed.pre (opFunctor.map (lift (𝟙 J) (SSet.const d)))).app
        kanComplexNerve.{w}).app _ ((valuesPresheaf i ιD).app _ h)) := by
    rw [homOfVertex_pre_app_vertex, homOfVertex_app_eq_lift_comp_uncurry, valuesPresheaf,
      uncurry_curry, pairValues]
    simp only [← Category.assoc]
    refine congrArg (· ≫ evaluation J') ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [← Functor.map_comp]
    · have hh : hm = lift (𝟙 C.op) (SSet.const h) ≫ uncurry (rightAdjointFunctors C.op D).ι :=
        homOfVertex_app_eq_lift_comp_uncurry (rightAdjointFunctors C.op D).ι h
      rw [hh]
      simp [← Functor.map_comp, comp_lift_assoc]
  rw [e₂, e₁] at h'
  simpa only [diagramVertex_homOfVertex_eq] using h'

end InfinityCat
