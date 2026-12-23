import Canon.CategoryTheory.Enriched.SmallObject
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe w u u₁ u₂ u₃ v₁ v₂

open CategoryTheory Category Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type u₂} [Category.{v₂} C] {D : Type u₁} [Category.{v₁} D] (F : C ⥤ D)

/-- For a dense functor `F`, `Lan_F F = 𝟭` and the density comonad has identity counit. -/
theorem densityComonad_ε_eq_id_of_isDense [F.IsDense] :
    (F.densityComonad (𝟭 D) F.rightUnitor.inv).ε = 𝟙 (𝟭 D) :=
  (𝟭 D).hom_ext_of_isLeftKanExtension F.rightUnitor.inv _ _ (by
    simp [densityComonad, densityCounit])

/-- For a dense functor `F`, on `Lan_F F = 𝟭` the density comonad has identity
comultiplication. -/
theorem densityComonad_δ_eq_id_of_isDense [F.IsDense] :
    (F.densityComonad (𝟭 D) F.rightUnitor.inv).δ = 𝟙 (𝟭 D) :=
  (𝟭 D).hom_ext_of_isLeftKanExtension F.rightUnitor.inv _ _ (by
    ext X
    simp only [densityComonad, densityComult, descOfIsLeftKanExtension_fac, NatTrans.comp_app,
      whiskerRight_app, associator_hom_app, whiskerLeft_app, NatTrans.id_app, id_obj, comp_obj,
      rightUnitor_inv_app, id_map, comp_id])

/-- The density comonad of the Yoneda embedding is the identity comonad. -/
theorem densityComonad_yoneda :
    (yoneda.densityComonad (𝟭 _) (yoneda (C := C)).rightUnitor.inv).ε = 𝟙 _ ∧
      (yoneda.densityComonad (𝟭 _) (yoneda (C := C)).rightUnitor.inv).δ = 𝟙 _ :=
  ⟨densityComonad_ε_eq_id_of_isDense _, densityComonad_δ_eq_id_of_isDense _⟩

variable (T : D ⥤ D) (α : F ⟶ F ⋙ T) [T.IsLeftKanExtension α]

/-- For a dense functor `F`, the counit of the density comonad is an isomorphism for every left
Kan extension `(T, α)` of `F` along itself (one direction of the density characterisation). -/
theorem isIso_densityComonad_ε_of_isDense [F.IsDense] : IsIso (F.densityComonad T α).ε :=
  (isLeftKanExtension_iff_isIso (densityCounit F T α) α F.rightUnitor.inv
    (descOfIsLeftKanExtension_fac _ _ _ _)).mp inferInstance

/-- The counit of the density comonad restricted along the unit `α` is the identity of `F`. -/
theorem unit_comp_densityComonad_ε (X : C) :
    α.app X ≫ (F.densityComonad T α).ε.app (F.obj X) = 𝟙 (F.obj X) := by
  simp [densityComonad, densityCounit]

/-- The comultiplication of the density comonad restricted along `α` is `α ≫ T α`. -/
theorem unit_comp_densityComonad_δ (X : C) :
    α.app X ≫ (F.densityComonad T α).δ.app (F.obj X) = α.app X ≫ T.map (α.app X) := by
  simp [densityComonad, densityComult]

end CategoryTheory.Functor

namespace CategoryTheory.Enriched

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {K : Type u₁} [Category.{v₁} K]
  [EnrichedOrdinaryCategory V K]
  (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)

namespace SmallObject

variable [HasPullbacks V]

/-- Identities have the enriched left lifting property against every map: the corner map
`K(A, X) ⟶ Sq(𝟙_A, f)` has the projection `Sq(𝟙_A, f) ⟶ K(A, X)` as a section. -/
theorem hasEnrichedLiftingProperty_id {A X Y : K} (f : X ⟶ Y) :
    HasEnrichedLiftingProperty V (𝟙 A) f :=
  ⟨⟨(eHomSq V (𝟙 A) f).fst, (eHomSq V (𝟙 A) f).isPullback.hom_ext
    (by
      rw [assoc, Functor.PullbackObjObj.π_fst, id_comp]
      exact (congrArg _ (eHomWhiskerRight_id V A X)).trans (comp_id _)) (by
      rw [assoc, Functor.PullbackObjObj.π_snd, id_comp]
      exact (eHomSq V (𝟙 A) f).isPullback.w.trans
        ((congrArg _ (eHomWhiskerRight_id V A Y)).trans (comp_id _)))⟩⟩

/-- With no generating arrows, `L0 f` has initial domain: maps out of it are unique. -/
theorem stepZero_left_hom_ext_of_empty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) {X : K}
    (a b : ((stepZero V ht J).obj f).left ⟶ X) : a = b :=
  Limits.Sigma.hom_ext _ _ fun i ↦ i.elim

variable {ι : Type u₃} (J : ι → Arrow K) [HasColimitsOfShape (Discrete ι) K]

/-- On the `j`-th summand the counit `L0 f ⟶ f` has domain leg adjunct to the projection
`Sq(j, f) ⟶ K(j₀, f₀)`: the generic lifting problem. -/
theorem stepZeroCounit_left_adjunct (f : Arrow K) (i : ι) :
    copowerUnit V ht (eHomSq V (J i).hom f.hom).pt (J i).left ≫ eHomWhiskerLeft V (J i).left
      (Sigma.ι (fun i ↦ copowerObj V ht (eHomSq V (J i).hom f.hom).pt (J i).left) i ≫
        ((stepZeroCounit V ht J).app f).left) = (eHomSq V (J i).hom f.hom).fst :=
  (congrArg (fun φ ↦ copowerUnit V ht _ _ ≫ eHomWhiskerLeft V (J i).left φ)
    (Limits.Sigma.ι_desc (fun i ↦ copowerDesc V ht (m := (J i).left) (x := f.left)
      (eHomSq V (J i).hom f.hom).fst) i)).trans
    (copowerUnit_comp_eHomWhiskerLeft_copowerDesc V ht _)

/-- On the `j`-th summand the counit `L0 f ⟶ f` has codomain leg adjunct to the projection
`Sq(j, f) ⟶ K(j₁, f₁)`. -/
theorem stepZeroCounit_right_adjunct (f : Arrow K) (i : ι) :
    copowerUnit V ht (eHomSq V (J i).hom f.hom).pt (J i).right ≫ eHomWhiskerLeft V (J i).right
      (Sigma.ι (fun i ↦ copowerObj V ht (eHomSq V (J i).hom f.hom).pt (J i).right) i ≫
        ((stepZeroCounit V ht J).app f).right) = (eHomSq V (J i).hom f.hom).snd :=
  (congrArg (fun φ ↦ copowerUnit V ht _ _ ≫ eHomWhiskerLeft V (J i).right φ)
    (Limits.Sigma.ι_desc (fun i ↦ copowerDesc V ht (m := (J i).right) (x := f.right)
      (eHomSq V (J i).hom f.hom).snd) i)).trans
    (copowerUnit_comp_eHomWhiskerLeft_copowerDesc V ht _)

variable [HasPushouts K]

/-- The step-one factors compose to `f`: `R f ∘ L f = f`. -/
theorem stepOneLeft_comp_stepOneRight (f : Arrow K) :
    (stepOneLeft V ht J f).hom ≫ (stepOneRight V ht J f).hom = f.hom :=
  pushout.inr_desc (f := ((stepZero V ht J).obj f).hom)
    (g := ((stepZeroCounit V ht J).app f).left) _ _ _

/-- With no generating arrows every map carries a step-one `R`-algebra (is a fibration). -/
theorem nonempty_stepOneAlgebra_of_empty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) :
    Nonempty (StepOneAlgebra V ht J f) :=
  ⟨{ s := pushout.desc (f := ((stepZero V ht J).obj f).hom)
        (g := ((stepZeroCounit V ht J).app f).left)
        (Limits.Sigma.desc fun i ↦ i.elim) (𝟙 f.left) (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)
     unit := pushout.inr_desc (f := ((stepZero V ht J).obj f).hom)
        (g := ((stepZeroCounit V ht J).app f).left) _ _ _
     over := pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)
        ((pushout.inr_desc_assoc (f := ((stepZero V ht J).obj f).hom)
          (g := ((stepZeroCounit V ht J).app f).left) _ _ _ _).trans ((id_comp _).trans
          (pushout.inr_desc (f := ((stepZero V ht J).obj f).hom)
            (g := ((stepZeroCounit V ht J).app f).left) _ _ _).symm)) }⟩

/-- With no generating arrows, the comparison `E f ⟶ f₀` to the identity factorization: the
pushout of the empty map and `𝟙 f₀`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def comparisonOfEmpty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) :
    stepOneObj V ht J f ⟶ f.left :=
  pushout.desc (f := ((stepZero V ht J).obj f).hom) (g := ((stepZeroCounit V ht J).app f).left)
    (Limits.Sigma.desc fun i ↦ i.elim) (𝟙 f.left) (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)

/-- The comparison to the identity factorization retracts `L f`. -/
theorem stepOneLeft_comp_comparisonOfEmpty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) :
    pushout.inr ((stepZero V ht J).obj f).hom ((stepZeroCounit V ht J).app f).left ≫
      comparisonOfEmpty V ht J f = 𝟙 f.left :=
  pushout.inr_desc _ _ _

/-- `stepOneLeft_comp_comparisonOfEmpty` postcomposed with any map out of `f₀`. -/
theorem stepOneLeft_comp_comparisonOfEmpty_assoc (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) {X : K} (h : f.left ⟶ X) :
    pushout.inr ((stepZero V ht J).obj f).hom ((stepZeroCounit V ht J).app f).left ≫
      comparisonOfEmpty V ht J f ≫ h = h :=
  (assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) (stepOneLeft_comp_comparisonOfEmpty V ht J f)).trans (id_comp h))

/-- The comparison to the identity factorization is natural: `E φ ≫ λ g = λ f ≫ φ₀`. -/
theorem stepOneMap_comp_comparisonOfEmpty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] {f g : Arrow K} (φ : f ⟶ g) :
    stepOneMap V ht J φ ≫ comparisonOfEmpty V ht J g = comparisonOfEmpty V ht J f ≫ φ.left :=
  pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)
    (((pushout.inr_desc_assoc _ _ _ _).trans ((assoc _ _ _).trans
      ((congrArg (φ.left ≫ ·) (stepOneLeft_comp_comparisonOfEmpty V ht J g)).trans
        (comp_id _)))).trans (stepOneLeft_comp_comparisonOfEmpty_assoc V ht J f φ.left).symm)

/-- Non-vacuity of the rung-4 carrier: with no generating arrows the identity factorization
`f = f ∘ 𝟙` (`Z = dom`, `δ = μ = 𝟙`, `zMap = Sq(j, f) ⟶ K(j₀, f₀)`) is a Garner factorization;
both algebra types are singletons. -/
theorem nonempty_algebraicFactorization_of_empty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] :
    Nonempty (AlgebraicFactorization V ht J) :=
  ⟨{  Z := Arrow.leftFunc
      i := 𝟙 _
      p := Arrow.leftToRight
      hi := fun _ _ _ _ _ ↦ hasEnrichedLiftingProperty_id V _
      hp := fun _ _ _ _ hj ↦ by cases hj with | mk i => exact i.elim
      zMap := fun j f ↦ (eHomSq V j.hom f.hom).fst
      zMap_point := fun _ _ _ _ h₀ _ ↦ h₀
      zMap_comp := fun _ _ _ _ hc₀ _ ↦ hc₀.symm
      i_natural := fun j f ↦ (congrArg _ (eHomWhiskerRight_id V j.left f.left)).trans
        (congrArg _ (eHomWhiskerLeft_id V j.left f.left).symm)
      p_natural := fun j f ↦ (eHomSq V j.hom f.hom).isPullback.w
      δ := fun _ ↦ 𝟙 _
      i_δ := fun _ ↦ id_comp _
      δ_p := fun _ ↦ id_comp _
      δ_Zε := fun _ ↦ id_comp _
      δ_δ := fun _ ↦ rfl
      δ_natural := fun _ ↦ (id_comp _).trans (comp_id _).symm
      μ := fun _ ↦ 𝟙 _
      μ_p := fun _ ↦ id_comp _
      i_μ := fun _ ↦ id_comp _
      Zη_μ := fun _ ↦ comp_id _
      μ_μ := fun _ ↦ rfl
      μ_natural := fun _ ↦ (comp_id _).trans (id_comp _).symm
      distrib := fun _ ↦ (id_comp _).trans ((id_comp _).trans (comp_id _)).symm
      comparison := comparisonOfEmpty V ht J
      stepOneLeft_comp_comparison := stepOneLeft_comp_comparisonOfEmpty V ht J
      comparison_comp_p := fun f ↦ by
        change comparisonOfEmpty V ht J f ≫ f.hom = _
        exact pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)
          ((stepOneLeft_comp_comparisonOfEmpty_assoc V ht J f f.hom).trans
            (stepOneLeft_comp_stepOneRight V ht J f).symm)
      algebraEquiv := fun f ↦
        { toFun := fun s ↦
            { s := comparisonOfEmpty V ht J f ≫ s.1
              unit := (stepOneLeft_comp_comparisonOfEmpty_assoc V ht J f s.1).trans
                ((id_comp _).symm.trans s.2.1)
              over := by
                obtain ⟨h, -⟩ := s.2.2
                change s.1 ≫ f.hom = f.hom at h
                exact pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun i ↦ i.elim)
                  ((congrArg (_ ≫ ·) (assoc _ _ _)).trans
                    ((stepOneLeft_comp_comparisonOfEmpty_assoc V ht J f _).trans
                      (h.trans (stepOneLeft_comp_stepOneRight V ht J f).symm))) }
          invFun := fun _ ↦ ⟨𝟙 _, id_comp _, id_comp _, rfl⟩
          left_inv := fun s ↦ Subtype.ext ((id_comp _).symm.trans s.2.1).symm
          right_inv := fun a ↦ by
            obtain ⟨s, hu, ho⟩ := a
            have : comparisonOfEmpty V ht J f ≫ 𝟙 _ = s :=
              pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun (i : PEmpty) ↦ i.elim)
                ((stepOneLeft_comp_comparisonOfEmpty_assoc V ht J f _).trans hu.symm)
            subst this
            rfl }
      comparison_natural := stepOneMap_comp_comparisonOfEmpty V ht J
      algebraEquiv_s := fun _ _ ↦ rfl
      algebraEquiv_hom_iff := fun φ s t ↦ by
        obtain ⟨s, hs, -⟩ := s
        obtain ⟨t, ht', -⟩ := t
        change 𝟙 _ ≫ s = 𝟙 _ at hs
        change 𝟙 _ ≫ t = 𝟙 _ at ht'
        rw [id_comp] at hs ht'
        subst hs ht'
        change 𝟙 _ ≫ φ.left = φ.left ≫ 𝟙 _ ↔ (comparisonOfEmpty V ht J _ ≫ 𝟙 _) ≫ φ.left =
          stepOneMap V ht J φ ≫ comparisonOfEmpty V ht J _ ≫ 𝟙 _
        simp only [id_comp, comp_id, stepOneMap_comp_comparisonOfEmpty] }⟩

/-- The comonad `C` of a Garner factorization as a Mathlib `Comonad` on `K²`: `C f = i_f`,
`ε_f = (𝟙, p_f)`, `δ_f = (𝟙, δ f)`; the hand-written laws are Mathlib's comonad laws.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Garner, Understanding
the small object argument, arXiv:0712.0724.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def AlgebraicFactorization.comonad (A : AlgebraicFactorization V ht J) :
    Comonad (Arrow K) where
  obj f := Arrow.mk (A.i.app f)
  map φ := Arrow.homMk φ.left (A.Z.map φ) (A.i.naturality φ)
  map_id f := Arrow.hom_ext _ _ rfl (A.Z.map_id f)
  map_comp φ ψ := Arrow.hom_ext _ _ rfl (A.Z.map_comp φ ψ)
  ε :=
    { app f := Arrow.homMk (𝟙 f.left) (A.p.app f)
        ((id_comp _).trans (NatTrans.congr_app A.fac f).symm)
      naturality _ _ φ := Arrow.hom_ext _ _ ((comp_id _).trans (id_comp _).symm)
        (A.p.naturality φ) }
  δ :=
    { app f := Arrow.homMk (g := Arrow.mk (A.i.app (Arrow.mk (A.i.app f)))) (𝟙 f.left) (A.δ f)
        ((id_comp _).trans (A.i_δ f).symm)
      naturality _ _ φ := Arrow.hom_ext _ _ ((comp_id _).trans (id_comp _).symm)
        (A.δ_natural φ).symm }
  coassoc f := Arrow.hom_ext _ _ rfl (A.δ_δ f).symm
  left_counit f := Arrow.hom_ext _ _ (id_comp _) (A.δ_p f)
  right_counit f := Arrow.hom_ext _ _ (id_comp _) (A.δ_Zε f)

/-- The monad `F` of a Garner factorization as a Mathlib `Monad` on `K²`: `F f = p_f`,
`η_f = (i_f, 𝟙)`, `μ_f = (μ f, 𝟙)`; the hand-written laws are Mathlib's monad laws.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Garner, Understanding
the small object argument, arXiv:0712.0724.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def AlgebraicFactorization.monad (A : AlgebraicFactorization V ht J) :
    Monad (Arrow K) where
  obj f := Arrow.mk (A.p.app f)
  map φ := Arrow.homMk (A.Z.map φ) φ.right (A.p.naturality φ)
  map_id f := Arrow.hom_ext _ _ (A.Z.map_id f) rfl
  map_comp φ ψ := Arrow.hom_ext _ _ (A.Z.map_comp φ ψ) rfl
  η :=
    { app f := Arrow.homMk (g := Arrow.mk (A.p.app f)) (A.i.app f) (𝟙 f.right)
        ((NatTrans.congr_app A.fac f).trans (comp_id _).symm)
      naturality _ _ φ := Arrow.hom_ext _ _ (A.i.naturality φ)
        ((comp_id _).trans (id_comp _).symm) }
  μ :=
    { app f := Arrow.homMk (f := Arrow.mk (A.p.app (Arrow.mk (A.p.app f)))) (A.μ f) (𝟙 f.right)
        ((A.μ_p f).trans (comp_id _).symm)
      naturality _ _ φ := Arrow.hom_ext _ _ (A.μ_natural φ)
        ((comp_id _).trans (id_comp _).symm) }
  assoc f := Arrow.hom_ext _ _ (A.μ_μ f).symm rfl
  left_unit f := Arrow.hom_ext _ _ (A.i_μ f) (id_comp _)
  right_unit f := Arrow.hom_ext _ _ (A.Zη_μ f) (id_comp _)

/-- Supplement (true of every term of the type): in any Garner factorization, the free algebra
`μ f` makes `F f` a step-one `R`-algebra. -/
theorem AlgebraicFactorization.nonempty_stepOneAlgebra_p (A : AlgebraicFactorization V ht J)
    (f : Arrow K) : Nonempty (StepOneAlgebra V ht J (Arrow.mk (A.p.app f))) :=
  ⟨A.algebraEquiv _ ⟨A.μ f, A.i_μ f, A.μ_p f, A.μ_μ f⟩⟩

/-- The first Quillen stage is the step-one right factor `R f` (iteration is on `R`, not `L`). -/
theorem quillenStage_one (f : Arrow K) :
    (quillenStage V ht J f 1).2 = (stepOneRight V ht J f).hom :=
  rfl

variable [HasColimitsOfShape ℕ K]

/-- Quillen's factors compose to `f`: `R_ω f ∘ L_ω f = f`. -/
theorem quillenLeft_comp_quillenRight (f : Arrow K) :
    (quillenLeft V ht J f).hom ≫ (quillenRight V ht J f).hom = f.hom :=
  colimit.ι_desc (F := quillenDiagram V ht J f) _ _

/-- `R_ω f` restricts on the `n`-th stage to `R_n f`; `R_1 f` is the step-one `R f`. -/
theorem quillenRight_stage (f : Arrow K) (n : ℕ) :
    colimit.ι (quillenDiagram V ht J f) n ≫ (quillenRight V ht J f).hom =
      (quillenStage V ht J f n).2 :=
  colimit.ι_desc (F := quillenDiagram V ht J f) _ _

/-- If every step-one left factor `L g` is invertible, then so is `L_ω f`: the sequence of the
`L (R_n f)` is constant from stage `0`. -/
theorem isIso_quillenLeft_of_isIso_stepOneLeft
    (hL : ∀ g : Arrow K, IsIso (stepOneLeft V ht J g).hom) (f : Arrow K) :
    IsIso (quillenLeft V ht J f).hom := by
  have hF : (quillenDiagram V ht J f).IsEventuallyConstantFrom 0 := by
    intro n φ
    induction n with
    | zero =>
      rw [Subsingleton.elim φ (𝟙 0), Functor.map_id]
      infer_instance
    | succ n ih =>
      rw [Subsingleton.elim φ (homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n)),
        Functor.map_comp]
      have := ih (homOfLE (Nat.zero_le n))
      have : IsIso ((quillenDiagram V ht J f).map (homOfLE (Nat.le_succ n))) :=
        (congrArg (fun φ ↦ IsIso φ) (Functor.ofSequence_map_homOfLE_succ
          (X := fun n ↦ (quillenStage V ht J f n).1)
          (fun n ↦ (stepOneLeft V ht J (Arrow.mk (quillenStage V ht J f n).2)).hom) n)).mpr
          (hL _)
      infer_instance
  exact hF.isIso_ι_of_isColimit (colimit.isColimit _)

/-- With no generating arrows each `L (R_n f)` is invertible, so `L_ω f` is an isomorphism. -/
theorem isIso_quillenLeft_of_empty (J : PEmpty.{u₃ + 1} → Arrow K)
    [HasColimitsOfShape (Discrete PEmpty.{u₃ + 1}) K] (f : Arrow K) :
    IsIso (quillenLeft V ht J f).hom :=
  isIso_quillenLeft_of_isIso_stepOneLeft V ht J (fun g ↦ by
    have : IsIso ((stepZero V ht J).obj g).hom :=
      ⟨Limits.Sigma.desc fun i ↦ i.elim, Limits.Sigma.hom_ext _ _ fun i ↦ i.elim,
        Limits.Sigma.hom_ext _ _ fun i ↦ i.elim⟩
    exact pushout_inr_iso_of_left_iso _ _) f

/-- If every generating arrow is an isomorphism, then every `L0 g = ∐ Sq(j, g) ⊙ j` and hence
every `L (R_n f)` is invertible, so `L_ω f` is an isomorphism. -/
theorem isIso_quillenLeft_of_isIso (hJ : ∀ i, IsIso (J i).hom) (f : Arrow K) :
    IsIso (quillenLeft V ht J f).hom :=
  isIso_quillenLeft_of_isIso_stepOneLeft V ht J (fun g ↦ by
    have (i : ι) : IsIso (copowerMap V ht (𝟙 (eHomSq V (J i).hom g.hom).pt) (J i).hom) :=
      ⟨copowerMap V ht (𝟙 _) (inv (J i).hom), by
        rw [copowerMap_comp, id_comp, IsIso.hom_inv_id, copowerMap_id], by
        rw [copowerMap_comp, id_comp, IsIso.inv_hom_id, copowerMap_id]⟩
    have : IsIso ((stepZero V ht J).obj g).hom :=
      Limits.Sigma.map_isIso (f := fun i ↦ copowerObj V ht (eHomSq V (J i).hom g.hom).pt (J i).left)
        (fun i ↦ copowerMap V ht (𝟙 (eHomSq V (J i).hom g.hom).pt) (J i).hom)
    exact pushout_inr_iso_of_left_iso _ _) f

end SmallObject

end CategoryTheory.Enriched

namespace CategoryTheory.Enriched.SmallObject

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {K : Type u₁} [Category.{v₁} K]
  [EnrichedOrdinaryCategory V K]
  (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)
  [HasPullbacks V] {ι : Type u₃} (J : ι → Arrow K) [HasColimitsOfShape (Discrete ι) K]

/-- Agreement of the alias `copowerObj` with the source's `L0 f = ∐_{j ∈ J} Sq(j, f) ⊗ j`: the
domain and codomain of `L0 f` are the coproducts over `J` of the chosen objects
`copowerObj (Sq(j, f)) j₀` and `copowerObj (Sq(j, f)) j₁`, and each `copowerObj v m` is a tensor
`v ⊗ m` in the enriched sense (universal for the unit `copowerUnit v m : v ⟶ K(m, v ⊗ m)`).
Catalogue: ht-con-the-v-functor-l0-enriched-step-zero-left-factor. -/
theorem stepZero_copowerObj_agreement (f : Arrow K) :
    ((stepZero V ht J).obj f).left =
        (∐ fun i ↦ copowerObj V ht (eHomSq V (J i).hom f.hom).pt (J i).left) ∧
      ((stepZero V ht J).obj f).right =
        (∐ fun i ↦ copowerObj V ht (eHomSq V (J i).hom f.hom).pt (J i).right) ∧
      ∀ (v : V) (m : K), IsTensor v m (copowerObj V ht v m) (copowerUnit V ht v m) :=
  ⟨rfl, rfl, isTensor_copowerUnit V ht⟩

end CategoryTheory.Enriched.SmallObject

namespace CategoryTheory.Enriched.SmallObject.TypeWitness

open scoped MonoidalClosed

/-- Morphisms in `Type` are determined by their values. -/
lemma typeHom_ext {X Y : Type} {g h : X ⟶ Y} (H : ∀ a, g a = h a) : g = h :=
  TypeCat.homEquiv.injective (funext H)

/-- `Type` has all tensors over itself: `v ⊙ m` is `m ⊗ v`, exhibited by the coevaluation
`curry (𝟙 _) : v → [m, m ⊗ v]`. -/
theorem hasTensors_type :
    ∀ (v m : Type), ∃ (t : Type) (e : v ⟶ (ihom m).obj t), IsTensor v m t e := by
  intro v m
  refine ⟨m ⊗ v, MonoidalClosed.curry (𝟙 _), ?_⟩
  intro A x μ
  have key : ∀ g : A ⟶ (ihom (m ⊗ v)).obj x,
      MonoidalClosed.uncurry ((MonoidalClosed.curry (𝟙 (m ⊗ v)) ⊗ₘ g) ≫
        eComp Type m (m ⊗ v) x) = (α_ m v A).inv ≫ MonoidalClosed.uncurry g := by
    intro g
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose,
      MonoidalClosed.uncurry_eq g]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, id_whiskerRight, Category.id_comp]
  refine ⟨MonoidalClosed.curry ((α_ m v A).hom ≫ MonoidalClosed.uncurry μ), ?_,
    fun g hg ↦ ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [key]
    simp
  · apply MonoidalClosed.uncurry_injective
    rw [← hg, key]
    simp

/-- The generating arrow `∅ → 1`. -/
def emptyToUnit : Arrow Type := Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)

/-- The generating family `J = {∅ → 1}`. -/
abbrev genJ : PUnit.{1} → Arrow Type := fun _ ↦ emptyToUnit

/-- An element of a hom-object of `Type` read as a morphism. -/
abbrev toHom {X Y : Type} (e : (ihom X).obj Y) : X ⟶ Y := e

/-- An element of `Sq(j, f)` is determined by its two legs. -/
lemma sq_ext {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) {x y : (eHomSq Type j f).pt}
    (h₀ : (eHomSq Type j f).fst x = (eHomSq Type j f).fst y)
    (h₁ : (eHomSq Type j f).snd x = (eHomSq Type j f).snd y) : x = y := by
  have := (eHomSq Type j f).isPullback.hom_ext (W := 𝟙_ Type)
    (k := TypeCat.ofHom fun _ ↦ x) (l := TypeCat.ofHom fun _ ↦ y)
    (typeHom_ext fun _ ↦ h₀) (typeHom_ext fun _ ↦ h₁)
  exact congrArg (fun g ↦ g PUnit.unit) this

/-- The element of `Sq(j, f)` with legs `a`, `b`. -/
noncomputable def sqMk {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) (a : j₀ ⟶ f₀)
    (b : j₁ ⟶ f₁) (w : a ≫ f = j ≫ b) : (eHomSq Type j f).pt :=
  (eHomSq Type j f).isPullback.lift (W := 𝟙_ Type) (TypeCat.ofHom fun _ ↦ a)
    (TypeCat.ofHom fun _ ↦ b) (typeHom_ext fun _ ↦ w) PUnit.unit

/-- The second leg of `sqMk`. -/
lemma sqMk_snd {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) (a : j₀ ⟶ f₀)
    (b : j₁ ⟶ f₁) (w : a ≫ f = j ≫ b) : (eHomSq Type j f).snd (sqMk j f a b w) = b :=
  congrArg (fun g ↦ g PUnit.unit) ((eHomSq Type j f).isPullback.lift_snd _ _ _)

/-- The commutativity of an element of `Sq(j, f)`. -/
lemma sq_w' {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) (x : (eHomSq Type j f).pt) :
    (eHomSq Type j f).fst x ≫ f = j ≫ (eHomSq Type j f).snd x :=
  congrArg (fun g ↦ g x) (eHomSq Type j f).isPullback.w

/-- The corner map sends `l` to the square `(j ≫ l, l ≫ f)`. -/
lemma π_fst {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) (l : j₁ ⟶ f₀) :
    (eHomSq Type j f).fst ((eHomSq Type j f).π l) = j ≫ l :=
  congrArg (fun g ↦ g l) (eHomSq Type j f).π_fst

/-- The second leg of the corner map. -/
lemma π_snd {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁) (f : f₀ ⟶ f₁) (l : j₁ ⟶ f₀) :
    (eHomSq Type j f).snd ((eHomSq Type j f).π l) = l ≫ f :=
  congrArg (fun g ↦ g l) (eHomSq Type j f).π_snd

/-- In `Type`, a surjective corner map gives the enriched lifting property. -/
lemma hasEnrichedLiftingProperty_of_surjective {j₀ j₁ f₀ f₁ : Type} (j : j₀ ⟶ j₁)
    (f : f₀ ⟶ f₁) (h : Function.Surjective (eHomSq Type j f).π) :
    HasEnrichedLiftingProperty Type j f := by
  have : Epi (eHomSq Type j f).π := (epi_iff_surjective _).2 h
  exact isSplitEpi_of_epi _

/-- `eHomWhiskerLeft` on `Type` is postcomposition. -/
lemma eHomWhiskerLeft_apply {X Y₁ Y₂ : Type} (g : Y₁ ⟶ Y₂) (h : X ⟶ Y₁) :
    (eHomWhiskerLeft Type X g) h = h ≫ g := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]; rfl

/-- The middle functor `Z f = f₀ ⊕ f₁`. -/
noncomputable def sumZ : Arrow Type ⥤ Type where
  obj j := j.left ⊕ j.right
  map φ := TypeCat.ofHom (Sum.map φ.left φ.right)
  map_id _ := by ext (_ | _) <;> rfl
  map_comp _ _ := by ext (_ | _) <;> rfl

/-- `p_f = [f, id]` has the enriched right lifting property against `∅ → 1`. -/
lemma hasEnrichedLiftingProperty_p (f : Arrow Type) :
    HasEnrichedLiftingProperty Type emptyToUnit.hom
      (TypeCat.ofHom (Sum.elim f.hom id) : (f.left ⊕ f.right : Type) ⟶ f.right) :=
  hasEnrichedLiftingProperty_of_surjective _ _ fun x ↦
    ⟨TypeCat.ofHom fun u ↦ Sum.inr (toHom ((eHomSq Type _ _).snd x) u),
      sq_ext _ _
      (by rw [π_fst]; exact typeHom_ext fun a ↦ (a : PEmpty).elim)
      (by rw [π_snd]; exact typeHom_ext fun u ↦ rfl)⟩

/-- A map with the enriched right lifting property against `∅ → 1` is surjective. -/
lemma surjective_of_hasEnrichedLiftingProperty {X Y : Type} (g : X ⟶ Y)
    (h : HasEnrichedLiftingProperty Type emptyToUnit.hom g) : Function.Surjective g := by
  obtain ⟨⟨σ, hσ⟩⟩ := h
  intro y
  let x := sqMk emptyToUnit.hom g (TypeCat.ofHom fun a ↦ (a : PEmpty).elim)
    (TypeCat.ofHom fun _ ↦ y) (typeHom_ext fun a ↦ (a : PEmpty).elim)
  refine ⟨toHom (σ x) PUnit.unit, ?_⟩
  have h1 : (eHomSq Type emptyToUnit.hom g).π (σ x) = x := congrArg (fun m ↦ m x) hσ
  have h2 : toHom (σ x) ≫ g = TypeCat.ofHom fun _ ↦ y := by
    rw [← π_snd]
    erw [h1]
    exact sqMk_snd _ _ _ _ _
  exact congrArg (fun m ↦ m PUnit.unit) h2

/-- The left class `⧄(J^⧄)` contains every coproduct inclusion `f₀ ⟶ f₀ ⊕ f₁`. -/
lemma inl_mem (f : Arrow Type) :
    (((MorphismProperty.ofHoms fun i ↦ (genJ i).hom).enrichedRlp Type).enrichedLlp Type)
      (TypeCat.ofHom Sum.inl : f.left ⟶ (f.left ⊕ f.right : Type)) := by
  intro X Y g hg
  have hs := surjective_of_hasEnrichedLiftingProperty g
    (hg _ (MorphismProperty.ofHoms.mk PUnit.unit))
  refine hasEnrichedLiftingProperty_of_surjective _ _ fun x ↦ ?_
  refine ⟨TypeCat.ofHom (Sum.elim (toHom ((eHomSq Type _ g).fst x))
    fun b ↦ Function.surjInv hs (toHom ((eHomSq Type _ g).snd x) (Sum.inr b))),
    sq_ext _ _ ?_ ?_⟩
  · rw [π_fst]; exact typeHom_ext fun a ↦ rfl
  · rw [π_snd]
    refine typeHom_ext ?_
    rintro (a | b)
    · exact congrArg (fun k ↦ k a) (sq_w' _ _ x)
    · exact Function.surjInv_eq hs _

/-- The right class `J^⧄` contains every `[f, id] : f₀ ⊕ f₁ ⟶ f₁`. -/
lemma p_mem (f : Arrow Type) :
    ((MorphismProperty.ofHoms fun i ↦ (genJ i).hom).enrichedRlp Type)
      (TypeCat.ofHom (Sum.elim f.hom id) : (f.left ⊕ f.right : Type) ⟶ f.right) := by
  intro A B j hj
  cases hj
  exact hasEnrichedLiftingProperty_p f

/-- Maps out of a tensor with `∅` are unique. -/
lemma copower_empty_hom_ext {v x : Type}
    (φ ψ : copowerObj Type hasTensors_type v emptyToUnit.left ⟶ x) : φ = ψ :=
  copower_hom_ext Type hasTensors_type
    (typeHom_ext fun _ ↦ typeHom_ext (X := PEmpty) fun a ↦ a.elim)

/-- `copowerDesc μ` on the point `(e, u)` of the tensor is `μ e u`. -/
lemma copowerDesc_copowerUnit_apply {v m x : Type} (μ : v ⟶ (ihom m).obj x) (e : v) (u : m) :
    copowerDesc Type hasTensors_type μ (toHom (copowerUnit Type hasTensors_type v m e) u) =
      toHom (μ e) u := by
  have := congrArg (fun k ↦ toHom (k e) u)
    (copowerUnit_comp_eHomWhiskerLeft_copowerDesc Type hasTensors_type μ)
  exact this

/-- The square `(∅, y) : (∅ → 1) ⟶ f` picking out `y : f₁`. -/
noncomputable def sqOf (f : Arrow Type) (y : f.right) :
    (eHomSq Type emptyToUnit.hom f.hom).pt :=
  sqMk emptyToUnit.hom f.hom (TypeCat.ofHom fun a ↦ (a : PEmpty).elim)
    (TypeCat.ofHom fun _ ↦ y) (typeHom_ext fun a ↦ (a : PEmpty).elim)

/-- The second leg of `sqOf f y` is the constant map at `y`. -/
lemma sqOf_snd (f : Arrow Type) (y : f.right) :
    (eHomSq Type emptyToUnit.hom f.hom).snd (sqOf f y) = TypeCat.ofHom fun _ ↦ y :=
  sqMk_snd _ _ _ _ _

/-- The comonad's comultiplication `δ f : f₀ ⊕ f₁ ⟶ f₀ ⊕ (f₀ ⊕ f₁)`, `a ↦ a`, `b ↦ b`. -/
def delta (f : Arrow Type) :
    (f.left ⊕ f.right : Type) ⟶ (f.left ⊕ (f.left ⊕ f.right) : Type) :=
  TypeCat.ofHom (Sum.elim Sum.inl fun b ↦ Sum.inr (Sum.inr b))

/-- The monad's multiplication `μ f : (f₀ ⊕ f₁) ⊕ f₁ ⟶ f₀ ⊕ f₁`, folding the two copies of
`f₁`. -/
def mu (f : Arrow Type) :
    ((f.left ⊕ f.right) ⊕ f.right : Type) ⟶ (f.left ⊕ f.right : Type) :=
  TypeCat.ofHom (Sum.elim id Sum.inr)

/-- The arrow `n ↦ n / 2 : ℕ ⟶ ℕ`, a split surjection with section `m ↦ 2 * m`. -/
abbrev halve : Arrow Type := Arrow.mk (TypeCat.ofHom fun n : ℕ ↦ n / 2)

/-- The section `m ↦ 2 * m` of `halve`. -/
def twice (m : ℕ) : ℕ := 2 * m

/-- `twice` is a section of `halve`. -/
lemma twice_div_two (m : ℕ) : twice m / 2 = m := by
  unfold twice
  omega

end CategoryTheory.Enriched.SmallObject.TypeWitness

namespace CategoryTheory.Enriched.SmallObject.TypeWitness

open scoped MonoidalClosed

/-- The comparison on the `j`-th summand: a square `(∅, y)` goes to `inr y`. -/
noncomputable def cmpSummand (f : Arrow Type) (i : PUnit.{1}) :
    copowerObj Type hasTensors_type (eHomSq Type (genJ i).hom f.hom).pt (genJ i).right ⟶
      (f.left ⊕ f.right : Type) :=
  copowerDesc Type hasTensors_type ((eHomSq Type (genJ i).hom f.hom).snd ≫
    eHomWhiskerLeft Type (genJ i).right (TypeCat.ofHom Sum.inr))

/-- The comparison `λ f : E f ⟶ f₀ ⊕ f₁`. -/
noncomputable def cmp (f : Arrow Type) :
    stepOneObj Type hasTensors_type genJ f ⟶ (f.left ⊕ f.right : Type) :=
  pushout.desc (Limits.Sigma.desc (cmpSummand f)) (TypeCat.ofHom Sum.inl)
    (Limits.Sigma.hom_ext _ _ fun _ ↦ copower_empty_hom_ext _ _)

/-- The point `κ y` of `E f` over `y : f₁`: the square `(∅, y)` in the `j`-th summand. -/
noncomputable def kappa (f : Arrow Type) (y : f.right) :
    stepOneObj Type hasTensors_type genJ f :=
  pushout.inl ((stepZero Type hasTensors_type genJ).obj f).hom
    ((stepZeroCounit Type hasTensors_type genJ).app f).left
    (Limits.Sigma.ι (fun i ↦ copowerObj Type hasTensors_type (eHomSq Type (genJ i).hom f.hom).pt
      (genJ i).right) PUnit.unit (toHom (copowerUnit Type hasTensors_type _ _
        (sqOf f y)) PUnit.unit))

/-- The comparison sends `κ y` to `inr y`. -/
lemma cmp_kappa (f : Arrow Type) (y : f.right) : cmp f (kappa f y) = Sum.inr y := by
  have h1 : pushout.inl _ _ ≫ cmp f = Limits.Sigma.desc (cmpSummand f) :=
    pushout.inl_desc _ _ _
  have h2 : Limits.Sigma.ι _ PUnit.unit ≫ Limits.Sigma.desc (cmpSummand f) =
      cmpSummand f PUnit.unit :=
    Limits.Sigma.ι_desc _ _
  have h3 := congrArg (fun k ↦ k (toHom (copowerUnit Type hasTensors_type _ _
        (sqOf f y)) PUnit.unit))
    ((congrArg (Limits.Sigma.ι _ PUnit.unit ≫ ·) h1).trans h2)
  refine h3.trans ((copowerDesc_copowerUnit_apply _ _ _).trans ?_)
  erw [eHomWhiskerLeft_apply]
  exact congrArg
    (fun k : emptyToUnit.right ⟶ f.right ↦ (Sum.inr (k PUnit.unit) : f.left ⊕ f.right))
    (sqOf_snd f y)

/-- The comparison restricts to `inl` on `f₀`. -/
lemma cmp_inr (f : Arrow Type) (a : f.left) :
    cmp f (pushout.inr ((stepZero Type hasTensors_type genJ).obj f).hom
      ((stepZeroCounit Type hasTensors_type genJ).app f).left a) = Sum.inl a :=
  congrArg (fun k : f.left ⟶ (f.left ⊕ f.right : Type) ↦ k a)
    (pushout.inr_desc _ _ _ : pushout.inr _ _ ≫ cmp f = _)

/-- `R f` sends `κ y` to `y`. -/
lemma stepOneRight_kappa (f : Arrow Type) (y : f.right) :
    (stepOneRight Type hasTensors_type genJ f).hom (kappa f y) = y := by
  have h1 : pushout.inl _ _ ≫ (stepOneRight Type hasTensors_type genJ f).hom =
      ((stepZeroCounit Type hasTensors_type genJ).app f).right := pushout.inl_desc _ _ _
  have h2 := congrArg (fun k ↦ k (toHom (copowerUnit Type hasTensors_type _ _
      (sqOf f y)) PUnit.unit)) (congrArg (Limits.Sigma.ι _ PUnit.unit ≫ ·) h1)
  refine h2.trans ?_
  erw [Limits.Sigma.ι_desc]
  refine (copowerDesc_copowerUnit_apply _ _ _).trans ?_
  exact congrArg (fun k : emptyToUnit.right ⟶ f.right ↦ k PUnit.unit) (sqOf_snd f y)

/-- `R f` restricts to `f` on `f₀`. -/
lemma stepOneRight_inr (f : Arrow Type) (a : f.left) :
    (stepOneRight Type hasTensors_type genJ f).hom
      (pushout.inr ((stepZero Type hasTensors_type genJ).obj f).hom
        ((stepZeroCounit Type hasTensors_type genJ).app f).left a) = f.hom a :=
  congrArg (fun k : f.left ⟶ f.right ↦ k a)
    (pushout.inr_desc _ _ _ :
      pushout.inr _ _ ≫ (stepOneRight Type hasTensors_type genJ f).hom = _)

/-- Maps out of `E f` are determined by their values on `f₀` and on the points `κ y`. -/
lemma stepOneObj_hom_ext (f : Arrow Type) {X : Type}
    {φ ψ : stepOneObj Type hasTensors_type genJ f ⟶ X}
    (h₀ : ∀ a, φ (pushout.inr ((stepZero Type hasTensors_type genJ).obj f).hom
        ((stepZeroCounit Type hasTensors_type genJ).app f).left a) =
      ψ (pushout.inr ((stepZero Type hasTensors_type genJ).obj f).hom
        ((stepZeroCounit Type hasTensors_type genJ).app f).left a))
    (h₁ : ∀ y, φ (kappa f y) = ψ (kappa f y)) : φ = ψ := by
  refine pushout.hom_ext (Limits.Sigma.hom_ext _ _ fun i ↦ ?_) (typeHom_ext h₀)
  cases i
  refine copower_hom_ext Type hasTensors_type (typeHom_ext fun sq ↦ typeHom_ext fun u ↦ ?_)
  cases u
  erw [eHomWhiskerLeft_apply, eHomWhiskerLeft_apply]
  have hsq : sq = sqOf f (toHom ((eHomSq Type emptyToUnit.hom f.hom).snd sq) PUnit.unit) :=
    sq_ext _ _ (typeHom_ext fun a ↦ (a : PEmpty).elim)
      (by rw [sqOf_snd]; exact typeHom_ext fun u ↦ by cases u; rfl)
  rw [hsq]
  exact h₁ _

/-- The comparison `λ f` lies over `f₁`. -/
lemma cmp_comp_p (f : Arrow Type) :
    cmp f ≫ (TypeCat.ofHom (Sum.elim f.hom id) : (f.left ⊕ f.right : Type) ⟶ f.right) =
      (stepOneRight Type hasTensors_type genJ f).hom :=
  stepOneObj_hom_ext f (fun a ↦ by
      erw [stepOneRight_inr]; exact congrArg (fun w ↦ Sum.elim f.hom id w) (cmp_inr f a))
    (fun y ↦ by
      erw [stepOneRight_kappa]; exact congrArg (fun w ↦ Sum.elim f.hom id w) (cmp_kappa f y))

/-- The comparison `λ` is natural. -/
lemma stepOneMap_cmp {f g : Arrow Type} (φ : f ⟶ g) :
    stepOneMap Type hasTensors_type genJ φ ≫ cmp g = cmp f ≫ sumZ.map φ := by
  refine pushout.hom_ext ?_ ?_
  · have e1 : pushout.inl _ _ ≫ stepOneMap Type hasTensors_type genJ φ =
        ((stepZero Type hasTensors_type genJ).map φ).right ≫ pushout.inl _ _ :=
      pushout.inl_desc _ _ _
    have e2 : pushout.inl _ _ ≫ cmp g = Limits.Sigma.desc (cmpSummand g) :=
      pushout.inl_desc _ _ _
    have e3 : pushout.inl _ _ ≫ cmp f = Limits.Sigma.desc (cmpSummand f) :=
      pushout.inl_desc _ _ _
    refine ((reassoc_of% e1) (cmp g)).trans ((congrArg (_ ≫ ·) e2).trans
      (Eq.trans ?_ ((reassoc_of% e3) (sumZ.map φ)).symm))
    refine Limits.Sigma.hom_ext _ _ fun i ↦ ?_
    cases i
    erw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    simp only [cmpSummand, copowerMap_comp_copowerDesc]
    refine Eq.trans ?_ (copowerDesc_comp Type hasTensors_type _ _).symm
    congr 1
    have hM : ((eHomSq Type (genJ PUnit.unit).hom f.hom).mapArrowRight
        (eHomSq Type (genJ PUnit.unit).hom g.hom) φ).right ≫
          (eHomSq Type (genJ PUnit.unit).hom g.hom).snd =
        (eHomSq Type (genJ PUnit.unit).hom f.hom).snd ≫
          eHomWhiskerLeft Type (genJ PUnit.unit).right φ.right :=
      IsPullback.lift_snd _ _ _ _
    simp only [eHomWhiskerRight_id, comp_id]
    refine ((reassoc_of% hM) _).trans ?_
    refine (assoc _ _ _).trans (Eq.trans ?_ (assoc _ _ _).symm)
    refine congrArg ((eHomSq Type (genJ PUnit.unit).hom f.hom).snd ≫ ·) ?_
    refine (eHomWhiskerLeft_comp Type (genJ PUnit.unit).right φ.right
      (TypeCat.ofHom Sum.inr : g.right ⟶ (g.left ⊕ g.right : Type))).symm.trans
      (Eq.trans ?_ (eHomWhiskerLeft_comp Type (genJ PUnit.unit).right
        (TypeCat.ofHom Sum.inr : f.right ⟶ (f.left ⊕ f.right : Type)) (sumZ.map φ)))
    rfl
  · have e1 : pushout.inr _ _ ≫ stepOneMap Type hasTensors_type genJ φ =
        φ.left ≫ pushout.inr _ _ := pushout.inr_desc _ _ _
    have e2 : pushout.inr _ _ ≫ cmp g = TypeCat.ofHom Sum.inl := pushout.inr_desc _ _ _
    have e3 : pushout.inr _ _ ≫ cmp f = TypeCat.ofHom Sum.inl := pushout.inr_desc _ _ _
    refine ((reassoc_of% e1) (cmp g)).trans ((congrArg (_ ≫ ·) e2).trans
      (Eq.trans ?_ ((reassoc_of% e3) (sumZ.map φ)).symm))
    rfl

/-- Two step-one `R`-algebras with the same structure map are equal. -/
lemma stepOneAlgebra_ext {f : Arrow Type} {a b : StepOneAlgebra Type hasTensors_type genJ f}
    (h : a.s = b.s) : a = b := by
  cases a; cases b; cases h; rfl

end CategoryTheory.Enriched.SmallObject.TypeWitness

namespace CategoryTheory.Enriched.SmallObject

open scoped MonoidalClosed
open TypeWitness

/-- Garner's algebraic factorization for `J = {∅ → 1}` on `Type` (enriched over itself):
`Z f = f₀ ⊕ f₁`, `C f = inl`, `F f = [f, id]`, with `δ`, `μ` the folding maps and
`λ f : E f ≅ f₀ ⊕ f₁`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, Examples 3.11; Examples
2.10(i) (the `Set`-enriched case, generating set `{∅ → 1}`).
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def garnerAF : AlgebraicFactorization Type hasTensors_type genJ where
  Z := sumZ
  i := { app f := TypeCat.ofHom Sum.inl }
  p :=
    { app f := TypeCat.ofHom (Sum.elim f.hom id)
      naturality _ _ φ := by
        ext (a | b)
        · exact congrArg (fun g ↦ g.hom a) φ.w
        · rfl }
  hi f := inl_mem f
  hp f := p_mem f
  zMap j f := TypeCat.ofHom fun x ↦ TypeCat.ofHom
    (Sum.map (toHom ((eHomSq Type j.hom f.hom).fst x))
      (toHom ((eHomSq Type j.hom f.hom).snd x)))
  zMap_point j f φ s h₀ h₁ := by
    ext ⟨⟩
    apply typeHom_ext (X := j.left ⊕ j.right) (Y := f.left ⊕ f.right)
    rintro (a | b)
    · exact congrArg (fun g ↦ Sum.inl ((g.hom PUnit.unit : j.left ⟶ f.left) a)) h₀
    · exact congrArg (fun g ↦ Sum.inr ((g.hom PUnit.unit : j.right ⟶ f.right) b)) h₁
  zMap_comp j f g c hc₀ hc₁ := by
    ext ⟨x, y⟩
    apply typeHom_ext (X := j.left ⊕ j.right) (Y := g.left ⊕ g.right)
    rintro (a | b)
    · exact congrArg (fun k ↦ Sum.inl ((k.hom (x, y) : j.left ⟶ g.left) a)) hc₀.symm
    · exact congrArg (fun k ↦ Sum.inr ((k.hom (x, y) : j.right ⟶ g.right) b)) hc₁.symm
  i_natural j f := by
    ext x
    exact typeHom_ext (X := j.left) (Y := f.left ⊕ f.right) fun a ↦ rfl
  p_natural j f := by
    ext x
    apply typeHom_ext (X := j.left ⊕ j.right) (Y := f.right)
    rintro (a | b)
    · exact congrArg (fun k ↦ k a) (sq_w' j.hom f.hom x)
    · rfl
  δ f := delta f
  i_δ f := rfl
  δ_p f := by ext (a | b) <;> rfl
  δ_Zε f := by ext (a | b) <;> rfl
  δ_δ f := by ext (a | b) <;> rfl
  δ_natural φ := by ext (a | b) <;> rfl
  μ f := mu f
  μ_p f := by ext ((a | b) | c) <;> rfl
  i_μ f := by ext (a | b) <;> rfl
  Zη_μ f := by ext (a | b) <;> rfl
  μ_μ f := by ext (((a | b) | c) | d) <;> rfl
  μ_natural φ := by ext ((a | b) | c) <;> rfl
  distrib f := by ext ((a | b) | c) <;> rfl
  comparison f := cmp f
  stepOneLeft_comp_comparison f := pushout.inr_desc _ _ _
  comparison_comp_p f := cmp_comp_p f
  algebraEquiv f :=
    { toFun s :=
        { s := cmp f ≫ s.1
          unit := (assoc _ _ _).symm.trans
            ((congrArg (· ≫ s.1) (pushout.inr_desc _ _ _)).trans s.2.1)
          over := by
            obtain ⟨h, -⟩ := s.2.2
            exact (assoc _ _ _).trans ((congrArg (cmp f ≫ ·) h).trans (cmp_comp_p f)) }
      invFun t := ⟨TypeCat.ofHom (Sum.elim id fun y ↦ t.s (kappa f y)), by ext a; rfl,
        by
          ext (a | y)
          · rfl
          · exact (congrArg (fun k ↦ k (kappa f y)) t.over).trans (stepOneRight_kappa f y),
        by ext ((a | b) | c) <;> rfl⟩
      left_inv s := Subtype.ext (typeHom_ext (by
        rintro (a | y)
        · exact (congrArg (fun k ↦ k a) s.2.1).symm
        · exact congrArg s.1 (cmp_kappa f y)))
      right_inv t := stepOneAlgebra_ext (stepOneObj_hom_ext f
        (fun a ↦ (congrArg (Sum.elim id fun y ↦ t.s (kappa f y)) (cmp_inr f a)).trans
          (congrArg (fun k ↦ k a) t.unit).symm)
        (fun y ↦ congrArg (Sum.elim id fun y ↦ t.s (kappa f y)) (cmp_kappa f y))) }
  comparison_natural φ := stepOneMap_cmp φ
  algebraEquiv_s f s := rfl
  algebraEquiv_hom_iff {f g} φ s t := by
    have : Epi (cmp f) := (epi_iff_surjective _).2 (by
      rintro (a | y)
      exacts [⟨_, cmp_inr f a⟩, ⟨_, cmp_kappa f y⟩])
    show _ ↔ (cmp f ≫ s.1) ≫ φ.left = stepOneMap Type hasTensors_type genJ φ ≫ cmp g ≫ t.1
    constructor
    · intro h
      exact (assoc _ _ _).trans ((congrArg (cmp f ≫ ·) h).trans
        ((reassoc_of% (stepOneMap_cmp φ)) t.1).symm)
    · intro h
      exact (cancel_epi (cmp f)).1 ((assoc _ _ _).symm.trans
        (h.trans ((reassoc_of% (stepOneMap_cmp φ)) t.1)))

/-- A step-one `R`-algebra for `J = {∅ → 1}` on the surjection `n ↦ n / 2`: the retraction
`E halve ⟶ ℕ` of `L halve` over `ℕ` that sends the new point `κ m` added over `m` to `2 * m`
(the `F`-algebra `[id, 2 ·]` restricted along the comparison `λ`).
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §4.1, after (4.1); §4.3 (J = {∅ → 1} on
Set) (f is a fibration if`f` it is an `R`-algebra; `Set`, `J = {∅ → 1}`).
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def halveAlg_prepWitness : StepOneAlgebra Type hasTensors_type genJ halve :=
  garnerAF.algebraEquiv halve
    ⟨TypeCat.ofHom (Sum.elim id (twice : halve.right → halve.left)), by ext a; rfl,
      by
        ext (a | m)
        · rfl
        · exact twice_div_two m,
      by ext ((a | b) | c) <;> rfl⟩

/-- The algebra sends the point `κ m` of `E halve` to `2 * m`. -/
theorem halveAlg_prepWitness_s_kappa (m : ℕ) :
    halveAlg_prepWitness.s (kappa halve m) = 2 * m :=
  congrArg (Sum.elim id (twice : halve.right → halve.left)) (cmp_kappa halve m)

/-- Quillen's sequence starts at `R_0 f = f`: for `n ↦ n / 2` on `Type` (`J = {∅ → 1}`) the
zeroth right factor sends `4` to `2`. Catches a sequence started at the wrong basepoint
(`R_0 f = 𝟙 f₁`, which sends `4` to `4`).
Catalogue: ht-con-enriched-quillen-small-object-argument-factorization-l-omega. -/
theorem quillenStage_zero_halve :
    @Eq ℕ ((quillenStage Type hasTensors_type genJ halve 0).2 (4 : ℕ)) 2 :=
  rfl

end CategoryTheory.Enriched.SmallObject

