import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SimplicialCategory

noncomputable section

namespace ApproximationWidening.WeakApproximation


abbrev pointOne : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u} :=
  const (finStarVertex.{u} 1)

theorem not_isInfinityOperad_pointOne : ¬ IsInfinityOperad pointOne.{u} := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, -, hx, -⟩ := h 0 Fin.elim0 (fun i => i.elim0)
  have := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => (y.down.obj 0 : ℕ)) hx
  change (1 : ℕ) = 0 at this
  omega


abbrev emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

def emptyMap (O : SSet.{u}) : emptySSet.{u} ⟶ O where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

theorem emptyMap_isIsofibration (O : SSet.{u}) : IsIsofibration (emptyMap O) := by
  refine ⟨?_, fun x => PEmpty.elim x⟩
  intro A B i hi
  cases hi
  exact ⟨fun {f} {_} _ => PEmpty.elim (f.app (op ⦋0⦌) (horn.const _ _ 0 (op ⦋0⦌)))⟩

theorem isFibrantWeakApproximation_pointOne :
    IsFibrantWeakApproximation pointOne.{u} (emptyMap Δ[0]) :=
  ⟨emptyMap_isIsofibration _, fun c => PEmpty.elim c, fun c => PEmpty.elim c⟩


theorem map_eqToHom_of_eq_id {C : Type u} [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} C C) (hF : F = EnrichedFunctor.id SSet.{u} C) (a b : C) (h) :
    F.map a b ≫ eqToHom h = 𝟙 _ := by
  subst hF
  exact Category.comp_id _

theorem eqToHom_map {C D : Type u} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {a a' b b' : C} (ha : a = a') (hb : b = b') (h h') :
    eqToHom h ≫ F.map a' b' = F.map a b ≫ eqToHom h' := by
  subst ha hb
  simp

theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K => Nonempty (Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        exact .rel _ _ ⟨RelativeMorphism.Homotopy.precomp hab.some
          (RelativeMorphism.botEquiv.symm (inv f)) (Subcomplex.isInitialBot.hom_ext _ _)⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

theorem isDwyerKanEquivalence_of_inverse {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (G : EnrichedFunctor SSet.{u} D C) (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} C)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} D) : F.IsDwyerKanEquivalence :=
  ⟨⟨fun y => ⟨G.obj y, ⟨eqToIso (X := (show HomotopyCategory D from F.obj (G.obj y)))
    (Y := (show HomotopyCategory D from y))
    (congrArg (fun H : EnrichedFunctor SSet.{u} D D => H.obj y) hGF)⟩⟩⟩,
  fun x y => by
    have hx : G.obj (F.obj x) = x := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj x) hFG
    have hy : G.obj (F.obj y) = y := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj y) hFG
    have h₁ : (G.obj (F.obj x) ⟶[SSet.{u}] G.obj (F.obj y)) = (x ⟶[SSet.{u}] y) := by rw [hx, hy]
    have h₂ : (F.obj (G.obj (F.obj x)) ⟶[SSet.{u}] F.obj (G.obj (F.obj y))) =
        (F.obj x ⟶[SSet.{u}] F.obj y) := by rw [hx, hy]
    have : IsIso (F.map x y) := ⟨G.map _ _ ≫ eqToHom h₁,
      map_eqToHom_of_eq_id _ hFG x y h₁, by
        rw [Category.assoc, eqToHom_map F hx hy h₁ h₂, ← Category.assoc]
        exact map_eqToHom_of_eq_id _ hGF _ _ h₂⟩
    exact isWeakEquivalence_of_isIso _⟩

theorem rigidification_map_id_comp {X : SSet.{u}} (R S : Rigidification X) :
    (Rigidification.map (𝟙 X) R S).comp SSet.{u} (Rigidification.map (𝟙 X) S R) =
      EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (𝟙 X ≫ S.unit))) (Rigidification.map (𝟙 X) S R) = _
    rw [R.fac]
    exact S.fac _ n σ).trans
  (R.uniq R.unit _ fun _ _ => rfl).symm

theorem isWeakCategoricalEquivalence_id (X : SSet.{u}) : IsWeakCategoricalEquivalence (𝟙 X) :=
  isDwyerKanEquivalence_of_inverse _ (Rigidification.map (𝟙 X) _ _)
    (rigidification_map_id_comp _ _) (rigidification_map_id_comp _ _)

theorem isWeakApproximation_pointOne : IsWeakApproximation pointOne.{u} (emptyMap Δ[0]) :=
  ⟨emptySSet, 𝟙 _, emptyMap Δ[0], Category.id_comp _, isWeakCategoricalEquivalence_id _,
    isFibrantWeakApproximation_pointOne⟩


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

theorem isCocartesianEdge_pointOne (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge pointOne.{u} e := fun _ _ τ _ sq =>
  ⟨⟨{ l := stdSimplex.isTerminalObj₀.from _
      fac_left := stdSimplex.isTerminalObj₀.hom_ext _ _
      fac_right := (eq_const_of_horn_zero τ sq.w.symm).symm }⟩⟩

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

theorem isLocallyCocartesianEdge_pointOne (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    IsLocallyCocartesianEdge pointOne.{u} e := by
  have h : SSet.yonedaEquiv.symm (pointOne.{u}.app _ e) =
      SSet.yonedaEquiv.symm e ≫ pointOne :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have : IsIso (pullback.snd pointOne.{u} (SSet.yonedaEquiv.symm (pointOne.{u}.app _ e))) := by
    rw [h]
    exact isIso_pullback_snd_point _ _
  exact isCocartesianEdge_of_isIso _ _

theorem isInertOver_pointOne (e : (Δ[0] : SSet.{u}) _⦋1⦌) : IsInertOver pointOne.{u} e :=
  ⟨by
    change FinPointed.inert (𝟙 (FinPointed.of 1))
    exact fun j => ⟨some j, rfl, fun _ hy => hy⟩, isCocartesianEdge_pointOne e⟩

theorem proj_one_zero : FinPointed.proj 1 0 = 𝟙 (FinPointed.of 1) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · rfl
  · fin_cases x
    rfl

theorem pointOne_app_edge (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    pointOne.{u}.app _ e = finStarEdge (FinPointed.proj 1 0) := by
  rw [proj_one_zero]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

abbrev pointEdge : (Δ[0] : SSet.{u}) _⦋1⦌ :=
  SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[1])

theorem hasInertLocalLifts_pointOne_id : HasInertLocalLifts pointOne.{u} (𝟙 Δ[0]) := by
  intro c n hc i
  have hn : 1 = n := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => (y.down.obj 0 : ℕ)) hc
  subst hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨pointEdge, stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _), ?_, ?_,
    isInertOver_pointOne _⟩
  · rw [Category.id_comp]
    exact pointOne_app_edge _
  · rw [Category.id_comp]
    exact isLocallyCocartesianEdge_pointOne _

theorem approximationFactorizations_hom_ext (c : (Δ[0] : SSet.{u}) _⦋0⦌)
    (α : (Δ[0] : SSet.{u}) _⦋1⦌) {A : SSet.{u}}
    (f g : A ⟶ approximationFactorizations pointOne.{u} (𝟙 Δ[0]) c α) : f = g := by
  apply (cancel_mono (Subcomplex.ι _)).1
  apply pullback.hom_ext
  · exact MonoidalClosed.uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · apply pullback.hom_ext
    · exact MonoidalClosed.uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem largestWith_eq_top {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} (h : ∀ s, R s) :
    Subcomplex.largestWith X n R = ⊤ :=
  top_le_iff.1 (le_sSup fun s _ => h s)

noncomputable def approximationFactorizationsPoint (c : (Δ[0] : SSet.{u}) _⦋0⦌)
    (α : (Δ[0] : SSet.{u}) _⦋1⦌) :
    Δ[0] ⟶ approximationFactorizations pointOne.{u} (𝟙 Δ[0]) c α :=
  Subcomplex.lift (pullback.lift (MonoidalClosed.curry (stdSimplex.isTerminalObj₀.from _))
    (pullback.lift (MonoidalClosed.curry (stdSimplex.isTerminalObj₀.from _)) (𝟙 _)
      (MonoidalClosed.uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    (CartesianMonoidalCategory.hom_ext _ _
      (MonoidalClosed.uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    (le_top.trans (largestWith_eq_top fun _ => isInertOver_pointOne _).ge)

theorem contractibleSpace_approximationFactorizations (c : (Δ[0] : SSet.{u}) _⦋0⦌)
    (α : (Δ[0] : SSet.{u}) _⦋1⦌) :
    ContractibleSpace (toTop.obj (approximationFactorizations pointOne.{u} (𝟙 Δ[0]) c α)) :=
  let e : approximationFactorizations pointOne.{u} (𝟙 Δ[0]) c α ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := approximationFactorizationsPoint c α
      hom_inv_id := approximationFactorizations_hom_ext c α _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  ((TopCat.homeoOfIso (toTop.mapIso e)).trans (SimplexCategory.toTopHomeo ⦋0⦌)).contractibleSpace

theorem isFibrantWeakApproximation_pointOne_id :
    IsFibrantWeakApproximation pointOne.{u} (𝟙 Δ[0]) :=
  ⟨⟨fun _ _ _ _ => inferInstance, fun _ e hx he => ⟨e, hx, rfl, he⟩⟩,
    hasInertLocalLifts_pointOne_id,
    fun c α _ => contractibleSpace_approximationFactorizations c α⟩

theorem isWeakApproximation_pointOne_id : IsWeakApproximation pointOne.{u} (𝟙 Δ[0]) :=
  ⟨Δ[0], 𝟙 _, 𝟙 _, Category.id_comp _, isWeakCategoricalEquivalence_id _,
    isFibrantWeakApproximation_pointOne_id⟩

end ApproximationWidening.WeakApproximation
