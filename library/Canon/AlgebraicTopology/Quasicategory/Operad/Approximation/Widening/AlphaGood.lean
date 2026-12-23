import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ApproximationWidening.AlphaGood

theorem isCocartesianEdge_of_isIso {C X : SSet.{u}} (q : C ⟶ X) [IsIso q] (e : C _⦋1⦌) :
    IsCocartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by
        rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

theorem isIso_pullback_snd_point {X Y : SSet.{u}} (g : Δ[0] ⟶ X) (k : Y ⟶ Δ[0]) :
    IsIso (pullback.snd g (k ≫ g)) :=
  ⟨⟨pullback.lift k (𝟙 _) (Category.id_comp _).symm, by
    apply pullback.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp],
    pullback.lift_snd _ _ _⟩⟩

theorem isLocallyCocartesianEdge_point {X : SSet.{u}} (g : Δ[0] ⟶ X) (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    IsLocallyCocartesianEdge g e := by
  have h : yonedaEquiv.symm (g.app _ e) = yonedaEquiv.symm e ≫ g :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have : IsIso (pullback.snd g (yonedaEquiv.symm (g.app _ e))) := by
    rw [h]
    exact isIso_pullback_snd_point g _
  exact isCocartesianEdge_of_isIso _ _

theorem not_isInfinityOperad_point_one :
    ¬ IsInfinityOperad (const (X := Δ[0]) (finStarVertex.{u} 1)) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, -, hx, -⟩ := h 0 Fin.elim0 (fun i => i.elim0)
  have := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => (y.down.obj 0 : ℕ)) hx
  change (1 : ℕ) = 0 at this
  omega

abbrev pointFamily : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ finPointedNerve.{u} :=
  lift (𝟙 _) (const (finStarVertex.{u} 1))

abbrev pointEdge : (Δ[0] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[1])

theorem not_isInfinityOperad_pointFamily :
    ¬ IsInfinityOperad (pointFamily.{u} ≫ snd _ _) := by
  rw [lift_snd]
  exact not_isInfinityOperad_point_one

theorem pointFamily_snd_app_pointEdge :
    (pointFamily.{u} ≫ snd _ _).app _ pointEdge = finStarEdge (𝟙 (FinPointed.of 1)) := by
  rw [lift_snd]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem isAlphaGood_pointFamily :
    IsAlphaGood pointFamily.{u} (𝟙 (FinPointed.of 1)) pointEdge :=
  ⟨isLocallyCocartesianEdge_point _ _, pointFamily_snd_app_pointEdge,
    fun _ _ f' _ _ _ _ _ _ _ _ _ => isLocallyCocartesianEdge_point _ f'⟩

theorem eq_const_of_horn_zero {m : ℕ} (τ : Δ[m + 2] ⟶ finPointedNerve.{u})
    (h : Λ[m + 2, 0].ι ≫ τ = const (finStarVertex.{u} 1)) : τ = const (finStarVertex.{u} 1) := by
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have key : ∀ j : Fin (m + 3),
      finPointedNerve.{u}.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le _)).op t =
        SSet.yonedaEquiv (const (X := Δ[1]) (finStarVertex.{u} 1)) := by
    intro j
    let x : (Λ[m + 2, 0] : SSet.{u}) _⦋1⦌ := horn.edge (m + 2) 0 0 j (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))
    have hedge : SSet.yonedaEquiv.symm x ≫ Λ[m + 2, 0].ι =
        SSet.stdSimplex.map (SimplexCategory.mkOfLe 0 j (Fin.zero_le _)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
      exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    have := congrArg (fun φ => SSet.yonedaEquiv.symm x ≫ φ) h
    simp only [← Category.assoc, hedge, comp_const, SSet.yonedaEquiv_symm_naturality_left] at this
    rw [← this, Equiv.apply_symm_apply]
  have hobj : ∀ j, t.down.obj j = FinPointed.of 1 := fun j =>
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.obj 1) (key j)
  have hmap : ∀ j, t.down.map (homOfLE (Fin.zero_le j)) =
      eqToHom ((hobj 0).trans (hobj j).symm) := by
    intro j
    have := Functor.congr_hom (congrArg ULift.down (key j))
      (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))
    refine this.trans ?_
    have h1 : (SSet.yonedaEquiv (const (X := Δ[1]) (finStarVertex.{u} 1))).down.map
        (homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)) = 𝟙 _ := rfl
    rw [h1]
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  rw [← SSet.yonedaEquiv.symm_apply_apply (const (finStarVertex.{u} 1) : Δ[m + 2] ⟶ _)]
  congr 1
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun j => hobj j) (fun i j f => ?_)
  have h1 : (SSet.yonedaEquiv (const (X := Δ[m + 2]) (finStarVertex.{u} 1))).down.map f =
      𝟙 _ := rfl
  rw [h1]
  have hc : t.down.map (homOfLE (Fin.zero_le i)) ≫ t.down.map f =
      t.down.map (homOfLE (Fin.zero_le j)) :=
    (t.down.map_comp _ _).symm
  rw [hmap, hmap, eqToHom_comp_iff] at hc
  rw [hc]
  exact (eqToHom_trans _ _).trans ((eqToHom_trans _ _).symm.trans
    (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm))

theorem isCocartesianEdge_const_pullback {Y : SSet.{u}} (a b : Δ[0] ⟶ Y)
    (e : (pullback a b) _⦋1⦌) :
    IsCocartesianEdge (const (X := pullback a b) (finStarVertex.{u} 1)) e := by
  have hab : stdSimplex.isTerminalObj₀.from Δ[1] ≫ a = stdSimplex.isTerminalObj₀.from Δ[1] ≫ b := by
    have := congrArg (SSet.yonedaEquiv.symm e ≫ ·) (pullback.condition (f := a) (g := b))
    simp only [← Category.assoc] at this
    rwa [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.fst a b)
      (stdSimplex.isTerminalObj₀.from _), stdSimplex.isTerminalObj₀.hom_ext
      (_ ≫ pullback.snd a b) (stdSimplex.isTerminalObj₀.from _)] at this
  intro n σ τ _ sq
  have hab': stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ a =
      stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ b := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[n + 2])
      ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 2] ⟶ Δ[1]) ≫
        stdSimplex.isTerminalObj₀.from Δ[1]), Category.assoc, Category.assoc, hab]
  let l : Δ[n + 2] ⟶ pullback a b := pullback.lift (stdSimplex.isTerminalObj₀.from Δ[n + 2])
    (stdSimplex.isTerminalObj₀.from Δ[n + 2]) hab'
  have hl : Λ[n + 2, 0].ι ≫ l = σ := pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hr : l ≫ const (finStarVertex.{u} 1) = τ := (eq_const_of_horn_zero τ sq.w.symm).symm
  exact ⟨⟨⟨l, hl, hr⟩⟩⟩

theorem comp_pointFamily_snd {Y : SSet.{u}} (k : Y ⟶ Δ[0]) :
    k ≫ pointFamily.{u} ≫ snd _ _ = const (finStarVertex.{u} 1) := by
  rw [lift_snd, comp_const]

theorem const_app_edge {Y : SSet.{u}} (y : Y _⦋1⦌) :
    (const (X := Y) (finStarVertex.{u} 1)).app _ y = finStarEdge (𝟙 (FinPointed.of 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem isFiberwiseCocartesianLift_pointFamily :
    IsFiberwiseCocartesianLift pointFamily.{u} (stdSimplex.obj₀Equiv.symm 0)
      (𝟙 (FinPointed.of 1)) pointEdge := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (stdSimplex.isTerminalObj₀.from Δ[1])
    (stdSimplex.isTerminalObj₀.from Δ[1]) (stdSimplex.isTerminalObj₀.hom_ext _ _)),
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _,
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _), ?_, ?_⟩
  · rw [comp_pointFamily_snd]
    exact const_app_edge _
  · rw [comp_pointFamily_snd]
    exact isCocartesianEdge_const_pullback _ _ _

end ApproximationWidening.AlphaGood
