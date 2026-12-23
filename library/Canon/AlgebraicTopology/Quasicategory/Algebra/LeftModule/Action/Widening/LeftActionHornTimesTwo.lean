import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace LeftActionWideningProbe

open SSet

theorem not_isLeftActionObject_of_two_points {C : SSet.{u}}
    (π : C ⟶ nerve (Discrete (ULift.{u} Bool))) (x y : C _⦋0⦌)
    (hx : π.app _ x = nerveEquiv.symm ⟨⟨true⟩⟩) (hy : π.app _ y = nerveEquiv.symm ⟨⟨false⟩⟩)
    (H : deltaOpArrowNerve.{u} ⟶ C) : ¬ IsLeftActionObject H := by
  intro h
  obtain ⟨L⟩ := h.1 0 Δ[0]
  have hce₀ : (curry (snd Δ[0] C) ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ≫
      (ihom.ev Δ[0]).app C = 𝟙 C := by
    have h1 : lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C) ≫
        uncurry (curry (snd Δ[0] C)) = 𝟙 C := by
      rw [uncurry_curry, lift_snd]
    rw [← h1, uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp, comp_lift,
      Category.comp_id]
    congr 2
  have hce : curry (snd Δ[0] C) ≫
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app C) = 𝟙 C :=
    (Category.assoc _ _ _).symm.trans hce₀
  let G := (hoFunctor.map (curry (snd Δ[0] C))).toFunctor
  let E := (hoFunctor.map
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app C)).toFunctor
  have hGE : G ⋙ E = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← CategoryTheory.Functor.map_comp, hce,
      CategoryTheory.Functor.map_id]
    rfl
  let T : hoFunctor.obj (nerve (Discrete (ULift.{u} Bool))) ⥤ Discrete (ULift.{u} Bool) :=
    Truncated.HomotopyCategory.descOfTruncation (𝟙 _)
  let D := (hoFunctor.map π).toFunctor ⋙ T
  have hobj : ∀ z, (G ⋙ E ⋙ D).obj z = D.obj z := fun z => by
    rw [← Functor.assoc, hGE]; rfl
  let v : C _⦋0⦌ → hoFunctor.obj C := fun z =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) z
  have hD : ∀ z : C _⦋0⦌, D.obj (v z) = nerveEquiv (π.app _ z) := fun _ => rfl
  have key : ∀ z : C _⦋0⦌, (G ⋙ E ⋙ D).obj (v z) =
      (G ⋙ E ⋙ D).obj ((hoShadow (deltaOpArrowEnd 1 ≫ H)).obj (op ⦋0⦌)) := fun z =>
    Discrete.ext (Discrete.eq_of_hom ((E ⋙ D).map (L.lift
      { pt := G.obj (v z)
        π := { app j := j.as.elim0, naturality j := j.as.elim0 } } :
          G.obj (v z) ⟶ G.obj ((hoShadow (deltaOpArrowEnd 1 ≫ H)).obj (op ⦋0⦌)))))
  have hb := (key x).trans (key y).symm
  rw [hobj, hobj, hD, hD, hx, hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
  exact Bool.noConfusion (congrArg ULift.down (congrArg Discrete.as hb))

theorem not_isLeftActionObject_horn_prod_two
    (H : deltaOpArrowNerve.{u} ⟶ (Λ[2, 1] : SSet.{u}) ⊗ nerve (Discrete (ULift.{u} Bool))) :
    ¬ IsLeftActionObject H := by
  have h0 : stdSimplex.obj₀Equiv.symm 0 ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := by
    rw [horn_obj_zero]; trivial
  let w : Bool → (Λ[2, 1] : SSet.{u}) _⦋0⦌ × (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    fun b => (⟨_, h0⟩, nerveEquiv.symm ⟨⟨b⟩⟩)
  exact not_isLeftActionObject_of_two_points (snd _ _) (w true) (w false) rfl rfl H

theorem not_quasicategory_horn_prod_two :
    ¬ ((Λ[2, 1] : SSet.{u}) ⊗ nerve (Discrete (ULift.{u} Bool))).Quasicategory := by
  intro hq
  obtain ⟨τ, hτ⟩ := hq.hornFilling' (n := 0) (i := 1)
    (lift (𝟙 _) (SSet.const (nerveEquiv.symm ⟨⟨true⟩⟩))) (by decide) (by decide)
  let σ := τ ≫ fst _ _
  have hσ : 𝟙 _ = Λ[2, 1].ι ≫ σ := by
    rw [← Category.assoc, ← hτ, lift_fst]
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

theorem quasicategory_and_isLeftActionObject_terminal :
    (Δ[0] : SSet.{u}).Quasicategory ∧
      ∀ H : deltaOpArrowNerve.{u} ⟶ Δ[0], IsLeftActionObject H := by
  have hlim : ∀ {D : Cat.{u, u}} (_ : IsTerminal D) {J : Type} [Category J] {F : J ⥤ D}
      (c : Cone F), Nonempty (IsLimit c) := by
    intro D hD J _ F c
    let e := Cat.equivOfIso (hD.uniqueUpToIso isTerminalHoFunctorDeltaZero.{u})
    have hdisc : IsDiscrete (hoFunctor.{u}.obj Δ[0]) :=
      inferInstanceAs (IsDiscrete ((truncation.{u} 2).obj Δ[0]).HomotopyCategory)
    have hsub : ∀ a b : D, Subsingleton (a ⟶ b) := fun a b =>
      ⟨fun f g => e.functor.map_injective
        ((hdisc.subsingleton (e.functor.obj a) (e.functor.obj b)).elim _ _)⟩
    have hne : ∀ a b : D, Nonempty (a ⟶ b) := fun a b => ⟨e.functor.preimage (eqToHom (by
      exact Subsingleton.elim (α := ((truncation.{u} 2).obj Δ[0]).HomotopyCategory) _ _))⟩
    exact ⟨{ lift s := (hne s.pt c.pt).some
             fac s j := (hsub _ _).elim _ _
             uniq s m _ := (hsub _ _).elim _ _ }⟩
  have hprod : ∀ {ι : Type} {G : Discrete ι ⥤ hoFunctor.obj (Δ[0] : SSet.{u})} (c : Cone G),
      IsProductCone c := fun _ K =>
    hlim (IsTerminal.isTerminalObj hoFunctor _
      (IsTerminal.isTerminalObj (ihom K) _ stdSimplex.isTerminalObj₀)) _
  exact ⟨⟨fun _ _ _ _ _ =>
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩,
    fun _ => ⟨fun _ => hprod _, fun _ => hprod _⟩⟩

end LeftActionWideningProbe
