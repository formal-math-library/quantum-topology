import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Homotopic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Pullbacks along Kan fibrations

The pullback along a Kan fibration is weakly equivalent to the homotopy fibre product: a lift of
the tautological homotopy moves a point of the homotopy fibre product into the pullback. In
particular a fibre is weakly equivalent to the homotopy fibre.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {E B Y W : SSet.{u}} [SSet.KanComplex B] (p : E ⟶ B) (g : Y ⟶ B)

/-- The homotopy fibre product of `p` and `g`. -/
abbrev hofib : SSet.{u} :=
  homotopyFiberProduct p g

/-- The first point of a simplex of the homotopy fibre product. -/
def hofibSource : hofib p g ⟶ E where
  app l := ↾fun s ↦ s.fst

/-- The second point of a simplex of the homotopy fibre product. -/
def hofibTarget : hofib p g ⟶ Y where
  app l := ↾fun s ↦ s.snd

/-- The tautological homotopy on the homotopy fibre product. -/
def hofibEval : hofib p g ⊗ Δ[1] ⟶ B where
  app l := ↾fun x ↦ SSet.yonedaEquiv (n := l.unop)
    (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path)
  naturality l l' a := by
    ext x
    have hy : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2) =
        SSet.stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      (SSet.yonedaEquiv_symm_naturality_left a.unop x.2).symm
    change SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2)) ≫
        SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ x.1.path) =
      B.map a (SSet.yonedaEquiv (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path))
    rw [hy]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left a.unop (X := B) _)
    rw [Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
    congr 1

lemma ι₀_hofibEval : SSet.ι₀ ≫ hofibEval p g = hofibSource p g ≫ p := by
  refine SSet.hom_ext fun l ↦ ?_
  ext s
  refine SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv.symm_apply_apply _).trans (Eq.trans ?_ s.path_zero))
  congr 1

lemma ι₁_hofibEval : SSet.ι₁ ≫ hofibEval p g = hofibTarget p g ≫ g := by
  refine SSet.hom_ext fun l ↦ ?_
  ext s
  refine SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv.symm_apply_apply _).trans (Eq.trans ?_ s.path_one))
  congr 1

omit [SSet.KanComplex B] in
/-- A homotopy lifts along a Kan fibration from any lift of its start. -/
private lemma exists_lift_homotopy [Fibration p] {A : SSet.{u}} (e : A ⟶ E)
    (H : A ⊗ Δ[1] ⟶ B) (w : e ≫ p = SSet.ι₀ ≫ H) :
    ∃ G : A ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ G = e ∧ G ≫ p = H := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hΛ : ∀ (l) (x : (Δ[1] : SSet.{u}).obj l), x ∈ Λ[1, 0].obj l ↔
      ∀ i, SSet.stdSimplex.asOrderHom x i = 0 := by
    intro l x
    rw [SSet.mem_horn_iff]
    constructor
    · intro h i
      by_contra hi
      refine h (Set.eq_univ_of_forall fun j ↦ ?_)
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl ⟨i, Fin.eq_one_of_ne_zero _ hi⟩
    · intro h hu
      obtain ⟨i, hi⟩ | h' := hu.ge (Set.mem_univ (1 : Fin 2))
      · exact absurd ((h i).symm.trans hi) (by decide)
      · exact absurd h' (by decide)
  let toHorn : A ⟶ (Λ[1, 0] : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.const v) (fun l ↦ by
      rintro _ ⟨a, rfl⟩
      exact (hΛ l _).2 fun _ ↦ rfl)
  have e₁ : A ◁ Λ[1, 0].ι = fst A (Λ[1, 0] : SSet.{u}) ≫ SSet.ι₀ := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨a, x⟩
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ ?_))))
    exact (hΛ l x.1).1 x.2 i
  have e₀ : SSet.ι₀ = lift (𝟙 A) toHorn ≫ A ◁ Λ[1, 0].ι := by
    rw [e₁, lift_fst_assoc, Category.id_comp]
  have sq : CommSq (fst A (Λ[1, 0] : SSet.{u}) ≫ e) (A ◁ Λ[1, 0].ι) p H :=
    ⟨by rw [e₁, Category.assoc, Category.assoc, w]⟩
  have : HasLiftingProperty (A ◁ Λ[1, 0].ι) p :=
    (SSet.anodyneExtensions.horn_ι 0).whiskerLeft A p
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  rw [e₀, Category.assoc, sq.fac_left, lift_fst_assoc, Category.id_comp]

/-- A pullback square along a Kan fibration is a homotopy pullback square. -/
theorem isWeakEquivalence_pullback_lift [Fibration p] {a : W ⟶ E} {c : W ⟶ Y}
    (pb : IsPullback a c p g) : IsWeakEquivalence (homotopyFiberProduct.lift a c pb.w) := by
  let j := homotopyFiberProduct.lift a c pb.w
  obtain ⟨G, hG₀, hG⟩ := exists_lift_homotopy p (hofibSource p g) (hofibEval p g)
    (ι₀_hofibEval p g).symm
  let r : hofib p g ⟶ W := pb.lift (SSet.ι₁ ≫ G) (hofibTarget p g)
    (by rw [Category.assoc, hG, ι₁_hofibEval])
  have hr : r ≫ a = SSet.ι₁ ≫ G := pb.lift_fst _ _ _
  have hr' : r ≫ c = hofibTarget p g := pb.lift_snd _ _ _
  -- the homotopy in the homotopy fibre product: run along the rest of each path
  let h : hofib p g ⊗ Δ[1] ⟶ hofib p g :=
    { app := fun l ↦ ↾fun x ↦
        { fst := G.app l x
          snd := x.1.snd
          path := lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm x.2) (snd _ _) ≫
            intervalMax) ≫ x.1.path
          path_zero := by
            refine Eq.trans ?_ (congrArg SSet.yonedaEquiv.symm
              (ConcreteCategory.congr_hom (NatTrans.congr_app hG l) x)).symm
            refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply
              (lift (𝟙 _) (SSet.yonedaEquiv.symm x.2) ≫ x.1.path)).symm
            rw [← Category.assoc]
            congr 1
            refine hom_ext _ _ (by simp) ?_
            apply SSet.hom_ext
            intro a
            ext z
            refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun i ↦ ?_)))
            exact sup_bot_eq _
          path_one := by
            refine Eq.trans ?_ x.1.path_one
            rw [← Category.assoc]
            congr 1
            refine hom_ext _ _ (by simp) ?_
            apply SSet.hom_ext
            intro a
            ext z
            refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun i ↦ ?_)))
            exact sup_top_eq _ }
      naturality := fun l l' a ↦ by
        ext x
        have hy : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2) =
            SSet.stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x.2 :=
          (SSet.yonedaEquiv_symm_naturality_left a.unop x.2).symm
        refine HomotopyFiberProductSimplex.ext ?_ rfl ?_
        · exact NatTrans.naturality_apply G a x
        change lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map a x.2))
          (snd _ _) ≫ intervalMax) ≫ SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ x.1.path =
          SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ lift (fst _ _)
            (lift (fst _ _ ≫ SSet.yonedaEquiv.symm x.2) (snd _ _) ≫ intervalMax) ≫ x.1.path
        rw [hy]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.1.path) ?_).trans
          (Category.assoc _ _ _))
        refine hom_ext _ _ ?_ ?_ <;> simp [comp_lift_assoc] }
  have h₀ : SSet.ι₀ ≫ h = 𝟙 _ := by
    refine SSet.hom_ext fun l ↦ ?_
    ext s
    refine HomotopyFiberProductSimplex.ext ?_ rfl ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ l) s
    refine Eq.trans ?_ (Category.id_comp s.path)
    refine congrArg (· ≫ s.path) ?_
    refine hom_ext _ _ (lift_fst _ _) ?_
    apply SSet.hom_ext
    intro a
    ext z
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ ?_)))
    exact bot_sup_eq _
  have h₁ : SSet.ι₁ ≫ h = r ≫ j := by
    refine SSet.hom_ext fun l ↦ ?_
    ext s
    refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hr l) s).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hr' l) s).symm
    refine Eq.trans ?_ (congrArg (fst _ Δ[1] ≫ ·) (s.path_one.trans (congrArg SSet.yonedaEquiv.symm
      ((congrArg (g.app l) (ConcreteCategory.congr_hom (NatTrans.congr_app hr' l) s).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app pb.w l) (r.app l s)).symm))))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ s.path) ?_
    refine hom_ext _ _ (by simp) ?_
    apply SSet.hom_ext
    intro a
    ext z
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ ?_)))
    exact top_sup_eq _
  -- the lift of a constant path stays over its point of `Y`
  have hjG : (j ▷ Δ[1] ≫ G) ≫ p = (fst W Δ[1] ≫ c) ≫ g := by
    refine SSet.hom_ext fun l ↦ ?_
    ext x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG l) _).trans
      (SSet.yonedaEquiv.symm.injective ?_)
    refine (SSet.yonedaEquiv.symm_apply_apply _).trans ?_
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app pb.w l) x.1))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SSet.yonedaEquiv.symm
      (p.app l (a.app l x.1))) (lift_fst _ _)).trans (Category.id_comp _))
  let k : W ⊗ Δ[1] ⟶ W := pb.lift _ _ hjG
  have k₀ : SSet.ι₀ ≫ k = 𝟙 _ := by
    refine pb.hom_ext ?_ ?_
    · rw [Category.assoc, pb.lift_fst, Category.id_comp, SSet.ι₀_comp_assoc, hG₀]
      exact SSet.hom_ext fun _ ↦ rfl
    · rw [Category.assoc, pb.lift_snd, Category.id_comp]
      exact SSet.hom_ext fun _ ↦ rfl
  have k₁ : SSet.ι₁ ≫ k = j ≫ r := by
    refine pb.hom_ext ?_ ?_
    · rw [Category.assoc, pb.lift_fst, Category.assoc, hr, SSet.ι₁_comp_assoc]
    · rw [Category.assoc, pb.lift_snd, Category.assoc, hr']
      exact SSet.hom_ext fun _ ↦ rfl
  exact IsWeakEquivalence.of_isHomotopic (g := r) (IsHomotopic.of_homotopy k k₀ k₁).symm
    (IsHomotopic.of_homotopy h h₀ h₁).symm

/-- The fibre of a Kan fibration over a point is weakly equivalent to its homotopy fibre. -/
theorem isWeakEquivalence_fibre_lift (b : B _⦋0⦌) [Fibration p] (F : E.Subcomplex)
    (hF : ∀ l s, s ∈ F.obj l ↔ p.app l s = (SSet.const (X := E) b).app l s)
    (w : F.ι ≫ p = SSet.stdSimplex.isTerminalObj₀.from F.toSSet ≫ SSet.const b) :
    IsWeakEquivalence (homotopyFiberProduct.lift F.ι
      (SSet.stdSimplex.isTerminalObj₀.from F.toSSet) w) := by
  refine isWeakEquivalence_pullback_lift p (SSet.const b) (IsPullback.of_isLimit' ⟨w⟩ ?_)
  refine Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift s.fst fun l ↦ by
      rintro _ ⟨x, rfl⟩
      exact (hF l _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition l) x))
    (fun s ↦ SSet.Subcomplex.lift_ι _ _)
    (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m hm _ ↦ (cancel_mono F.ι).1 (hm.trans (SSet.Subcomplex.lift_ι _ _).symm))

/-- A weak equivalence onto a fibre product along a Kan fibration gives a homotopy pullback
square. -/
theorem isHomotopyPullback_of_lift {W X Y Z : SSet.{u}} [SSet.KanComplex Z] {f : X ⟶ Z}
    {g : Y ⟶ Z} [Fibration f]
    {p : W ⟶ X} {q : W ⟶ Y} (w : p ≫ f = q ≫ g) {P : SSet.{u}} {p' : P ⟶ X} {q' : P ⟶ Y}
    (pb : IsPullback p' q' f g) (h : IsWeakEquivalence (pb.lift p q w)) :
    IsHomotopyPullback p q w := by
  have e : homotopyFiberProduct.lift p q w =
      pb.lift p q w ≫ homotopyFiberProduct.lift p' q' pb.w := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pb.lift_fst p q w) l) x).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pb.lift_snd p q w) l) x).symm
    · exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm ·)
        (congrArg (f.app l) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pb.lift_fst p q w) l) x)).symm
  rw [IsHomotopyPullback, e]
  exact h.comp (isWeakEquivalence_pullback_lift f g pb)

end Canon
