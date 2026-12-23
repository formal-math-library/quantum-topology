import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory

universe u

noncomputable section

namespace ModelsWidening

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

/-- The declaration at the instance: the identity of the discrete simplicial set on two objects
is a model of `finDiscrete 2` in `finDiscrete 2`, a vertex of `models (finDiscrete 2)
(finDiscrete 2)`. -/
theorem diagramVertex_id_mem_models :
    diagramVertex (𝟙 (finDiscrete.{u} 2)) ∈
      (models (finDiscrete.{u} 2) (finDiscrete.{u} 2)).obj (op ⦋0⦌) := by
  intro f
  rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
    CategoryTheory.Functor.map_id, types_id_apply]
  have hv : homOfVertex (diagramVertex (𝟙 (finDiscrete.{u} 2))) = 𝟙 _ := by
    simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  rw [hv]
  intro K _ _ p c hc
  rw [MapsToColimit, CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨c, rfl, ?_, hc⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The dropped assumption fails at the instance: `finDiscrete 2` has no finite products. Its
empty product would be a terminal object, with an edge to it from each of the two objects;
but every edge of a discrete simplicial set is an identity, and the two objects differ. -/
theorem not_hasFiniteProducts_finDiscrete_two : ¬ HasFiniteProducts (finDiscrete.{u} 2) := by
  intro h
  have edge_of_homSpace : ∀ {X : SSet.{u}} {a b : X _⦋0⦌} (_ : (homSpace X a b) _⦋0⦌),
      ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
    intro X a b h
    unfold homSpace at h
    let x := yonedaEquiv.symm h
    have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
        const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
          x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
        exact hm
    have hw := x ≫= pullback.condition
    have h0 := hw =≫ fst _ _
    have h1 := hw =≫ snd _ _
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
      (ihom.ev Δ[1]).app X), ?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
        yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
        yonedaEquiv_const]
  have vertex_of_trivialFibrations : ∀ {Y : SSet.{u}} (_ : trivialFibrations (toUnit Y)),
      Nonempty (Y _⦋0⦌) := by
    intro Y h
    have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
        (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
    exact ⟨yonedaEquiv sq.lift⟩
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have hEmpty (T : SSet.{u}) (n : SimplexCategoryᵒᵖ) : IsEmpty ((E ⊗ T).obj n) :=
    ⟨fun x => by simpa only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false]
      using x.1.2⟩
  have hI (T : SSet.{u}) : IsInitial (E ⊗ T) :=
    IsInitial.ofUniqueHom
      (fun _ => { app := fun n => ↾fun x => (hEmpty T n).elim x
                  naturality := fun _ _ _ => by ext x; exact (hEmpty T _).elim x })
      (fun _ _ => by ext n x; exact (hEmpty T n).elim x)
  have hT (Z : SSet.{u}) : IsTerminal ((ihom E).obj Z) :=
    IsTerminal.ofUniqueHom (fun T => curry ((hI T).to Z))
      (fun _ _ => uncurry_injective ((hI _).hom_ext _ _))
  have hTT (Z W : SSet.{u}) : IsTerminal ((ihom E).obj Z ⊗ (ihom E).obj W) :=
    IsTerminal.ofUniqueHom (fun T => lift ((hT Z).from T) ((hT W).from T))
      (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ ((hT Z).hom_ext _ _)
        ((hT W).hom_ext _ _))
  let p : E ⟶ (finDiscrete.{u} 2).op := Subcomplex.isInitialBot.to _
  have cocone (y : (finDiscrete.{u} 2).op _⦋0⦌) : ∃ w : (coconeSpace p) _⦋0⦌, coconeApex w = y :=
    ⟨yonedaEquiv (pullback.lift ((hT _).from Δ[0]) (yonedaEquiv.symm y)
      ((hTT _ _).hom_ext _ _)), by
        rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩
  obtain ⟨c, hc⟩ := h E p
  have key (y : (finDiscrete.{u} 2).op _⦋0⦌) : coconeApex c = y := by
    obtain ⟨w, hw⟩ := cocone y
    obtain ⟨e, h1, h0⟩ := edge_of_homSpace (vertex_of_trivialFibrations (hc w)).some
    let z := (pullback.snd _ _ : coconeSpace p ⟶ _).app _ e
    have e1 : (finDiscrete.{u} 2).op.δ 1 z = coconeApex c := by
      rw [coconeApex, ← h1, δ_naturality_apply]
    have e0 : (finDiscrete.{u} 2).op.δ 0 z = coconeApex w := by
      rw [coconeApex, ← h0, δ_naturality_apply]
    have hz : (finDiscrete.{u} 2).op.δ 1 z = (finDiscrete.{u} 2).op.δ 0 z := rfl
    exact e1.symm.trans (hz.trans (e0.trans hw))
  have h01 := (key (opObjEquiv.symm ⟨0⟩)).symm.trans (key (opObjEquiv.symm ⟨1⟩))
  exact absurd (congrArg ULift.down h01) (by decide)

/-- So `finDiscrete 2`, at which `models` was evaluated above, carries no structure of an
algebraic theory. -/
theorem not_exists_algebraicTheory_finDiscrete_two :
    ¬ ∃ A : AlgebraicTheory.{u}, A.carrier = finDiscrete.{u} 2 := by
  rintro ⟨A, hA⟩
  exact not_hasFiniteProducts_finDiscrete_two (hA ▸ A.hasFiniteProducts)

end ModelsWidening
