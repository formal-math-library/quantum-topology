import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory


universe u

noncomputable section

namespace SSet.RightModulesOverLMWidening

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory


theorem stdSimplex_zero_ext' (n : SimplexCategory) (a b : (Δ[0] : SSet.{u}).obj (op n)) : a = b :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem mem_largestWith_zero' {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌} (h : R s) :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hs (t : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ t = s := by
    rw [stdSimplex_zero_ext' _ t (yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  refine (show Subcomplex.range (yonedaEquiv.symm s) ≤ Subcomplex.largestWith X 0 R from
    le_sSup ?_) (op ⦋0⦌) ⟨yonedaEquiv (𝟙 _), hs _⟩
  rintro _ ⟨t, rfl⟩
  rw [hs]
  exact h

theorem homOfVertex_curry_fst' {X Y : SSet.{u}} (g : X ⟶ Y) :
    homOfVertex (yonedaEquiv (curry (fst X Δ[0] ≫ g))) = g := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem comp_fst_relativeFunctorSpace {A X Z : SSet.{u}} (f : A ⟶ X)
    (x : Z ⟶ relativeFunctorSpace f (𝟙 X)) :
    x ≫ pullback.fst _ _ = const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
  have e : (ihom A).map (𝟙 X) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  calc x ≫ pullback.fst _ _ = x ≫ pullback.fst _ _ ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = x ≫ pullback.fst _ _ ≫ (ihom A).map (𝟙 X) :=
      congrArg (fun φ => x ≫ pullback.fst _ _ ≫ φ) e.symm
    _ = x ≫ pullback.snd _ _ ≫ const _ := by rw [pullback.condition]
    _ = const _ := by rw [← Category.assoc, comp_const]

def functorPoint {A X : SSet.{u}} (f : A ⟶ X) : Δ[0] ⟶ relativeFunctorSpace f (𝟙 X) :=
  pullback.lift (const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

theorem toHom_functorPoint {A X : SSet.{u}} (f : A ⟶ X) :
    relativeFunctorSpace.toHom (yonedaEquiv (functorPoint f)) = f := by
  rw [relativeFunctorSpace.toHom, ← yonedaEquiv_comp, comp_fst_relativeFunctorSpace,
    yonedaEquiv_const, homOfVertex_curry_fst']


abbrev lmRightModuleVertex : (edgePreservingFunctors (𝟙 lmNerve.{u}) (𝟙 lmNerve.{u})
    (IsInertOver lmProj) (IsInertOver (𝟙 _ ≫ lmProj)) : SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (functorPoint (𝟙 lmNerve.{u})), mem_largestWith_zero' fun e he => by
    rw [toHom_functorPoint, Category.id_comp]
    exact he⟩

def lmRightModule :
    Δ[0] ⟶ operadRightModules lmProj.{u} (𝟙 _) (𝟙 _) (assReverse ≫ assToLM) :=
  pullback.lift (yonedaEquiv.symm lmRightModuleVertex) (𝟙 _) (by
    have h1 : yonedaEquiv.symm lmRightModuleVertex.{u} ≫ Subcomplex.ι _ =
        functorPoint (𝟙 lmNerve.{u}) := by
      rw [yonedaEquiv_symm_comp]
      exact yonedaEquiv.symm_apply_apply _
    rw [reassoc_of% h1, reassoc_of% (comp_fst_relativeFunctorSpace _ (functorPoint _)), const_comp,
      Category.id_comp, ← yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc,
      Category.comp_id])

theorem nonempty_isTerminal_operadRightModules_lm :
    Nonempty (IsTerminal
      (operadRightModules lmProj.{u} (𝟙 _) (𝟙 _) (assReverse ≫ assToLM))) :=
  ⟨IsTerminal.ofUniqueHom (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ lmRightModule)
    fun _ _ => by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [← cancel_mono (Subcomplex.ι _)]
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [comp_fst_relativeFunctorSpace, comp_fst_relativeFunctorSpace]⟩


theorem isEmpty_hom_a_m : IsEmpty (LM.ofColor .a ⟶ LM.ofColor .m) := ⟨fun f => by
  obtain ⟨k, hk⟩ := LM.Hom.coloring f (⟨0, Nat.one_pos⟩ : Fin 1)
  have hm : LM.Color.m ∈ (f.toAss.fibre (⟨0, Nat.one_pos⟩ : Fin 1)).map (LM.ofColor .a).col := by
    rw [hk]
    simp [LM.ofColor]
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
  exact absurd hi (by simp [LM.ofColor])⟩

theorem not_forall_edge_lm :
    ¬ ∀ x y : lmNerve.{u} _⦋0⦌, lmProj.app _ x = finStarVertex 1 →
      lmProj.app _ y = finStarVertex 1 →
        ∃ e : lmNerve.{u} _⦋1⦌, lmNerve.δ 1 e = x ∧ lmNerve.δ 0 e = y := by
  intro h
  obtain ⟨e, h1, h0⟩ := h (lmVertex (LM.ofColor .a)) (lmVertex (LM.ofColor .m))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have ha : e.down.obj' 0 = LM.ofColor .a :=
    congrArg (fun v : lmNerve.{u} _⦋0⦌ => v.down.obj 0) h1
  have hb : e.down.obj' 1 = LM.ofColor .m :=
    congrArg (fun v : lmNerve.{u} _⦋0⦌ => v.down.obj 0) h0
  exact isEmpty_hom_a_m.elim (eqToHom ha.symm ≫ e.down.map' 0 1 ≫ eqToHom hb)

end SSet.RightModulesOverLMWidening
