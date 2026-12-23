import Canon.CategoryTheory.Enriched.FunctorCategory


universe w u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

section Coend

open scoped MonoidalClosed
variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- A cowedge is universal in the underlying category of `M` when each cowedge factors through it
by exactly one map `𝟙 ⟶ M(pt, pt')`; for a tensored `M` with the coproducts of (7.6.1) these
cowedges are the coequalizers of (7.6.1). -/
def EnrichedCowedge.IsUnderlyingUniversal {G : EnrichedFunctor V Dᵒᵖ V}
    {F : EnrichedFunctor V D M} (c : EnrichedCowedge G F) : Prop :=
  ∀ c' : EnrichedCowedge G F, ∃! g : 𝟙_ V ⟶ (c.pt ⟶[V] c'.pt),
    ∀ d : D, c.ι d ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V (F.obj d) c.pt c'.pt = c'.ι d

theorem EnrichedCowedge.cofork_iff_condition (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M) (m : M) (d d' : D)
    (f : ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d)) ⟶ ForgetEnrichment.of V m)
    (f' : ForgetEnrichment.of V (T (G.obj (op d')) (F.obj d')) ⟶ ForgetEnrichment.of V m) :
    (tens ((d ⟶[V] d') ⊗ G.obj (op d')) (F.obj d) _).symm
          (G.contraAction d d' ≫
            tens (G.obj (op d)) (F.obj d) _ (𝟙 _)) ≫ f =
      (tens ((d ⟶[V] d') ⊗ G.obj (op d')) (F.obj d) _).symm
          ((F.map d d' ⊗ₘ tens (G.obj (op d')) (F.obj d') _ (𝟙 _)) ≫ eComp V _ _ _) ≫ f' ↔
    G.contraAction d d' ≫ tens (G.obj (op d)) (F.obj d) m f =
      (F.map d d' ⊗ₘ tens (G.obj (op d')) (F.obj d') m f') ≫
        eComp V (F.obj d) (F.obj d') m := by
  have unit : ∀ (A : V) (x m : M) (g : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m),
      tens A x (T A x) (𝟙 _) ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V g ≫
        eComp V x (T A x) m = tens A x m g := by
    intro A x m g
    rw [← tens_comp, Category.id_comp]
  have post : ∀ (x y m m' : M) (h : 𝟙_ V ⟶ (m ⟶[V] m')),
      eComp V x y m ≫ (ρ_ _).inv ≫ _ ◁ h ≫ eComp V x m m' =
        _ ◁ ((ρ_ _).inv ≫ _ ◁ h ≫ eComp V y m m') ≫ eComp V x y m' := by
    intro x y m m' h
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← e_assoc',
      rightUnitor_tensor_inv, Category.assoc, ← associator_inv_naturality_right_assoc,
      Iso.inv_hom_id_assoc]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  have post' : ∀ (x y m m' : M) (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      eComp V x y m ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m' =
        _ ◁ ((ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V y m m') ≫ eComp V x y m' :=
    fun x y m m' h => post x y m m' (ForgetEnrichment.homTo V h)
  rw [← (tens _ _ m).apply_eq_iff_eq, tens_comp, tens_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [Category.assoc]
  erw [unit, post', tensorHom_comp_whiskerLeft_assoc, unit]

open Limits in
theorem EnrichedCowedge.cofork_iff (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))]
    [HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1))]
    (m : M) (h : ∐ (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) ⟶
      ForgetEnrichment.of V m) :
    Sigma.desc (fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          (G.contraAction p.1 p.2 ≫
            tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1) ≫ h =
      Sigma.desc (fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2) ≫ h ↔
    ∀ d d' : D, G.contraAction d d' ≫ tens (G.obj (op d)) (F.obj d) m
          (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d ≫ h) =
      (F.map d d' ⊗ₘ tens (G.obj (op d')) (F.obj d') m
          (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d' ≫ h)) ≫
        eComp V (F.obj d) (F.obj d') m := by
  constructor
  · intro hh d d'
    have e := congrArg (Sigma.ι _ (d, d') ≫ ·) hh
    simp only [Sigma.ι_desc_assoc, Category.assoc] at e
    exact (EnrichedCowedge.cofork_iff_condition T tens tens_comp G F m d d' _ _).1
      (by simpa only [Category.assoc] using e)
  · intro hc
    refine Sigma.hom_ext _ _ fun p => ?_
    simpa only [Sigma.ι_desc_assoc, Category.assoc] using
      (EnrichedCowedge.cofork_iff_condition T tens tens_comp G F m p.1 p.2 _ _).2 (hc p.1 p.2)

open Limits in
theorem EnrichedCowedge.exists_coforkEquiv (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))]
    [HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1))] :
    ∃ e : EnrichedCowedge G F ≃ Σ m : M,
      { h : ∐ (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) ⟶
          ForgetEnrichment.of V m //
        Sigma.desc (fun p : D × D =>
            (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
              (G.contraAction p.1 p.2 ≫
                tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
            Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1) ≫ h =
          Sigma.desc (fun p : D × D =>
            (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
              ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
            Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2) ≫ h },
      ∀ c : EnrichedCowedge G F, ∃ hc, e c = ⟨c.pt,
        Sigma.desc fun d => (tens (G.obj (op d)) (F.obj d) c.pt).symm (c.ι d), hc⟩ := by
  refine ⟨
    { toFun := fun c => ⟨c.pt,
        Sigma.desc fun d => (tens (G.obj (op d)) (F.obj d) c.pt).symm (c.ι d),
        (EnrichedCowedge.cofork_iff T tens tens_comp G F c.pt _).2 fun d d' => by
          simp only [Sigma.ι_desc, Equiv.apply_symm_apply]
          exact c.condition d d'⟩
      invFun := fun x =>
        { pt := x.1
          ι := fun d => tens (G.obj (op d)) (F.obj d) x.1
            (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d ≫ x.2.1)
          condition := (EnrichedCowedge.cofork_iff T tens tens_comp G F x.1 x.2.1).1 x.2.2 }
      left_inv := fun c => by
        rcases c with ⟨pt, ι, hι⟩
        dsimp only
        congr 1
        funext d
        simp only [Sigma.ι_desc, Equiv.apply_symm_apply]
      right_inv := fun x => by
        rcases x with ⟨m, h, hh⟩
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Sigma.hom_ext _ _ fun d => ?_)))
        simp only [Sigma.ι_desc, Equiv.symm_apply_apply] }, fun c => ⟨_, rfl⟩⟩

end Coend

end CategoryTheory
