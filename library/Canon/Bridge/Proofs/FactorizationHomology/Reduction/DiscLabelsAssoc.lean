/-
Associativity of discs labelled through a multiplication by strips.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripAssociativity
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.DiscAssociative
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.DiscLabels
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths

/-!
# Associativity of labelled discs

Let planes map to discs and three planes to three discs over two discs and a disc, so that the
isotopy of associativity of discs is that of strips. Then the associativity of the product of
discs is the associator of the labels.

* `FactorizationHomology.Bridge.DiscLabels.assoc_mulIso`: the equation.
-/

universe v w uA vA vC uC

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates Disk2Op

variable {C' : Type uC} [Category.{vC} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {F : DiskFunctor.{v, v + 1} hC' P'}
  {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {Φ : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) ⥤ C'}
  {hΦ : ∀ X Y : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false), Continuous fun f : X ⟶ Y => Φ.map f}
  {hP : ∀ X, P X → P' (Φ.obj X)} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {D : F.DiscOperations} {K : PlaneCoordinates (F.comap (hC := hC) Φ hΦ hP) A}
  (L : DiscLabels D K) (S : StripMultiplication K)

variable {O : AttachSite D} (T : O.ThriceData) {l' : ∀ a : A, 𝟙_ A ⊗ a ≅ a}
  {r' : ∀ a : A, a ⊗ 𝟙_ A ≅ a} {β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a} {θ : ∀ a : A, a ≅ a}

namespace DiscLabels

/-- **The product of labelled discs is associative by the associator of the labels**, when three
planes lie over the three discs. -/
theorem assoc_mulIso (hS : S.HasCells (fun a b c => α_ a b c) l' r' β' θ)
    (u : Φ.obj (planes.{w} 3) ⟶ T.three.1)
    (hu₁ : u ≫ T.pairThree.fst = Φ.map (pick (firstTwo 1)) ≫ L.ofTwo)
    (hu₂ : u ≫ T.pairThree.snd = Φ.map (planeProj (2 : Fin 3)) ≫ L.ofOne)
    (hu : ∀ t, u ≫ T.assocDiscPath t = Φ.map (assocIsotopy t).toHom ≫ L.ofOne) (a b c : A) :
    (T.assocDisc (L.label.obj a) (L.label.obj b) (L.label.obj c)).hom ≫
        (D.mul.obj (L.label.obj a)).map (L.mulIso S b c).hom ≫ (L.mulIso S a (b ⊗ c)).hom =
      (D.mul.map (L.mulIso S a b).hom).app (L.label.obj c) ≫ (L.mulIso S (a ⊗ b) c).hom ≫
        L.label.map (α_ a b c).hom := by
  let x : Fin 3 → A := Fin.cons a (pairObj b c)
  have hz : ∀ j, x (firstTwo 1 j) = pairObj a b j := fun j => by fin_cases j <;> rfl
  have hz' : ∀ j, x (Fin.succ j) = pairObj b c j := fun j => by fin_cases j <;> rfl
  let s := K.sel (firstTwo 1) (firstTwo_injective 1) x (pairObj a b) hz
  let s' := K.sel Fin.succ (Fin.succ_injective 2) x (pairObj b c) hz'
  let p : comapElement (K.pt 3 x) ⟶ D.pair.pt (L.label.obj a) (L.label.obj b) :=
    comapHom s ≫ L.pairMor a b
  let p' : comapElement (K.pt 3 x) ⟶ D.pair.pt (L.label.obj b) (L.label.obj c) :=
    comapHom s' ≫ L.pairMor b c
  have hp₁ : p ≫ D.pair.proj₁ _ _ = L.readLabel (a := a) (K.π x 0) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s ≫ ·) (L.pairMor_proj₁ a b)).trans
      ((L.readLabel_comp _ _).trans
        (congrArg (L.readLabel (a := a)) ((K.sel_π _ _ _ _ _).trans (K.πTo_rfl _ _)))))
  have hp₂ : p ≫ D.pair.proj₂ _ _ = L.readLabel (a := b) (K.π x 1) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s ≫ ·) (L.pairMor_proj₂ a b)).trans
      ((L.readLabel_comp _ _).trans
        (congrArg (L.readLabel (a := b)) ((K.sel_π _ _ _ _ _).trans (K.πTo_rfl _ _)))))
  have hp'₁ : p' ≫ D.pair.proj₁ _ _ = L.readLabel (a := b) (K.π x 1) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s' ≫ ·) (L.pairMor_proj₁ b c)).trans
      ((L.readLabel_comp _ _).trans
        (congrArg (L.readLabel (a := b)) ((K.sel_π _ _ _ _ _).trans (K.πTo_rfl _ _)))))
  have hp'₂ : p' ≫ D.pair.proj₂ _ _ = L.readLabel (a := c) (K.π x 2) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s' ≫ ·) (L.pairMor_proj₂ b c)).trans
      ((L.readLabel_comp _ _).trans
        (congrArg (L.readLabel (a := c)) ((K.sel_π _ _ _ _ _).trans (K.πTo_rfl _ _)))))
  have hpμ : p ≫ D.toMul _ _ ≫ lift (L.mulIso S a b).hom =
      L.readLabel (a := a ⊗ b) (s ≫ S.mulS (pairObj a b)) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s ≫ ·) (L.comp_mulIso S a b)).trans
      (L.readLabel_comp _ _))
  have hp'μ : p' ≫ D.toMul _ _ ≫ lift (L.mulIso S b c).hom =
      L.readLabel (a := b ⊗ c) (s' ≫ S.mulS (pairObj b c)) :=
    (Category.assoc _ _ _).trans ((congrArg (comapHom s' ≫ ·) (L.comp_mulIso S b c)).trans
      (L.readLabel_comp _ _))
  have hsel : s ≫ S.mulS (pairObj a b) = S.leftS x ≫ K.π (pairObj (a ⊗ b) c) 0 := by
    refine Eq.trans ?_ (K.pairTo_π_zero _ _ _ _ _).symm
    refine ((S.sel_mulS_congr (firstTwo_injective 1) x (funext hz) (fun _ => rfl) hz).symm).trans
      (congrArg (_ ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) ((congrArg lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)
  have hsel' : s' ≫ S.mulS (pairObj b c) = S.rightS x ≫ K.π (pairObj a (b ⊗ c)) 1 := by
    refine Eq.trans ?_ (K.pairTo_π_one _ _ _ _ _).symm
    refine ((S.sel_mulS_congr (Fin.succ_injective 2) x (funext hz') (fun _ => rfl) hz').symm).trans
      (congrArg (_ ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) ((congrArg lift (K.one.map_id _)).trans (lift_id _))).trans
      (Category.comp_id _)
  let r : comapElement (K.pt 3 x) ⟶ ⟨D.disc, L.label.obj c⟩ := L.readLabel (a := c) (K.π x 2)
  have : IsIso (Hom.fibre r) :=
    L.isIso_readLabel (a := c) (K.π x 2) (inferInstanceAs (IsIso (Hom.fibre (K.π x 2))))
  have : IsIso (Hom.fibre s) := K.isIso_ofProj _ _ _
  have : IsIso (Hom.fibre (comapHom s)) := isIso_comapHom s
  have : IsIso (Hom.fibre p) := Elements.isIso_comp_fibre _ (comapHom s) (L.pairMor a b)
  let e : comapElement (K.pt 3 x) ⟶
      T.threePt (L.label.obj a) (L.label.obj b) (L.label.obj c) :=
    T.pairThree.toPair _ _ p r u hu₁ hu₂
  have : IsIso (Hom.fibre e) := T.pairThree.isIso_toPair _ _ _ _ _ _ _
  have he₁ : e ≫ T.pairThree.proj₁ _ _ = p := T.pairThree.toPair_proj₁ ..
  have he₂ : e ≫ T.pairThree.proj₂ _ _ = r := T.pairThree.toPair_proj₂ ..
  have hfirst : e ≫ T.mulFirstMor _ _ _ ≫ D.pair.liftMap (L.mulIso S a b).hom (𝟙 _) =
      comapHom (S.leftS x) ≫ L.pairMor (a ⊗ b) c := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        AttachSite.ThriceData.mulFirstMor_proj₁_assoc, ← Category.assoc e, he₁]
      refine hpμ.trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (comapHom (S.leftS x) ≫ ·) (L.pairMor_proj₁ (a ⊗ b) c)).trans ?_
      exact (L.readLabel_comp _ _).trans (congrArg L.readLabel hsel.symm)
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        AttachSite.ThriceData.mulFirstMor_proj₂_assoc, ← Category.assoc e, he₂]
      refine (congrArg (_ ≫ ·) (lift_id _)).trans ((Category.comp_id _).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (comapHom (S.leftS x) ≫ ·) (L.pairMor_proj₂ (a ⊗ b) c)).trans ?_
      exact (L.readLabel_comp _ _).trans (congrArg L.readLabel (K.pairTo_π_one _ _ _ _ _))
  have htwo : e ≫ T.lastTwoMor _ _ _ = p' := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, AttachSite.ThriceData.lastTwoMor_proj₁, ← Category.assoc e, he₁, hp₂,
        hp'₁]
    · rw [Category.assoc, AttachSite.ThriceData.lastTwoMor_proj₂, he₂, hp'₂]
  have hlast : e ≫ T.mulLastMor _ _ _ ≫ D.pair.liftMap (𝟙 _) (L.mulIso S b c).hom =
      comapHom (S.rightS x) ≫ L.pairMor a (b ⊗ c) := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        AttachSite.ThriceData.mulLastMor_proj₁_assoc, ← Category.assoc e, he₁]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp₁)).trans ?_
      refine (congrArg (_ ≫ ·) (lift_id _)).trans ((Category.comp_id _).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (comapHom (S.rightS x) ≫ ·) (L.pairMor_proj₁ a (b ⊗ c))).trans ?_
      exact (L.readLabel_comp _ _).trans (congrArg L.readLabel (K.pairTo_π_zero _ _ _ _ _))
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        AttachSite.ThriceData.mulLastMor_proj₂_assoc, ← Category.assoc e, htwo]
      refine hp'μ.trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
      refine (congrArg (comapHom (S.rightS x) ≫ ·) (L.pairMor_proj₂ a (b ⊗ c))).trans ?_
      exact (L.readLabel_comp _ _).trans (congrArg L.readLabel hsel'.symm)
  have hleft : e ≫ T.firstLabels L.label (L.mulIso S) a b c =
      L.readLabel (S.leftS x ≫ S.mulS (pairObj (a ⊗ b) c)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfirst).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (comapHom (S.leftS x) ≫ ·) (L.comp_mulIso S (a ⊗ b) c)).trans
      (L.readLabel_comp _ _)
  have hright : e ≫ T.lastLabels L.label (L.mulIso S) a b c =
      L.readLabel (S.rightS x ≫ S.mulS (pairObj a (b ⊗ c))) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlast).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (comapHom (S.rightS x) ≫ ·) (L.comp_mulIso S a (b ⊗ c))).trans
      (L.readLabel_comp _ _)
  have hbase : Hom.base (T.firstLabels L.label (L.mulIso S) a b c) = T.mulFirst ≫ D.mulMap :=
    congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)
  let γ := T.assocDiscPath.cast hbase rfl
  refine T.assocDisc_labels L.label (L.mulIso S) a b c γ (fun _ => rfl) (eq_of_comp_eq e ?_ ?_)
  · exact (Category.comp_id _).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id T.mulLast) (Category.comp_id D.mulMap)).symm
  let δ : Path (Hom.base (S.leftS x ≫ S.mulS (pairObj (a ⊗ b) c))) _ := planesAssocPath.{w}
  refine ((Category.assoc _ _ _).symm.trans ?_).trans hright.symm
  refine Eq.trans ?_ (congrArg L.readLabel (hS.move_leftS a b c δ fun _ => rfl))
  refine Eq.trans (congrArg (· ≫ _) ?_) (L.readLabel_lift _ _)
  refine (comp_move e _ γ).trans ((move_ext hleft _
    (pathPostcomp hC' (δ.map (hΦ _ _)) L.ofOne rfl rfl) fun t => ?_).trans
      (L.move_readLabel _ δ _ fun t => pathPostcomp_apply hC' _ _ _ _ t))
  exact (pathPrecomp_apply _ _ _ _ _ t).trans
    ((hu t).trans (pathPostcomp_apply hC' (δ.map (hΦ _ _)) L.ofOne rfl rfl t).symm)

end DiscLabels

end FactorizationHomology.Bridge

end
