import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.CoendCofork
import Canon.CategoryTheory.Enriched.Limits.Weighted


universe w u u₁ u₂

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

section CoendOfCotensors

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  {G : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}

theorem EnrichedCowedge.IsUnderlyingUniversal.isUniversal_of_isCotensor (cot : V → M → M)
    (e : ∀ (A : V) (m : M), A ⟶ (cot A m ⟶[V] m))
    (he : ∀ (A : V) (m : M), Enriched.IsCotensor A m (cot A m) (e A m))
    {c : EnrichedCowedge G F} (hc : c.IsUnderlyingUniversal) : c.IsUniversal := by
  have eassoc : ∀ {P Q R : V} {W X Y Z : M} (f : P ⟶ (W ⟶[V] X)) (g : Q ⟶ (X ⟶[V] Y))
      (h : R ⟶ (Y ⟶[V] Z)),
      (((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h) ≫ eComp V W Y Z =
        (α_ P Q R).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z)) ≫ eComp V W X Z := by
    intro P Q R W X Y Z f g h
    have h₁ : ((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h = ((f ⊗ₘ g) ⊗ₘ h) ≫ eComp V W X Y ▷ _ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h₂ : f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z) = (f ⊗ₘ (g ⊗ₘ h)) ≫ _ ◁ eComp V X Y Z := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h₁, h₂, Category.assoc, Category.assoc, ← e_assoc, ← associator_naturality_assoc,
      Iso.hom_inv_id_assoc]
  have key : ∀ {P A : V} {X Y K m : M} (x : P ⟶ (X ⟶[V] Y)) (h : 𝟙_ V ⟶ (Y ⟶[V] K))
      (k : A ⟶ (K ⟶[V] m)),
      (x ⊗ₘ ((λ_ A).inv ≫ (h ⊗ₘ k) ≫ eComp V Y K m)) ≫ eComp V X Y m =
        ((x ≫ (ρ_ _).inv ≫ _ ◁ h ≫ eComp V X Y K) ⊗ₘ k) ≫ eComp V X K m := by
    intro P A X Y K m x h k
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← whiskerRight_comp_tensorHom,
      Category.assoc, eassoc, triangle_assoc_comp_right_inv_assoc,
      whiskerLeft_comp_tensorHom_assoc]
  have wr : ∀ {P Q R : V} {X Y m : M} (a : P ⟶ Q) (b : Q ⟶ (X ⟶[V] Y))
      (k : R ⟶ (Y ⟶[V] m)),
      ((a ≫ b) ⊗ₘ k) ≫ eComp V X Y m = a ▷ R ≫ (b ⊗ₘ k) ≫ eComp V X Y m := by
    intro P Q R X Y m a b k
    rw [whiskerRight_comp_tensorHom_assoc]
  intro m A ι' hι'
  have hg : ∀ d : D, ∃! g : G.obj (op d) ⟶ (F.obj d ⟶[V] cot A m),
      (g ⊗ₘ e A m) ≫ eComp V (F.obj d) (cot A m) m = ι' d :=
    fun d => he A m (G.obj (op d)) (F.obj d) (ι' d)
  let c' : EnrichedCowedge G F :=
    { pt := cot A m
      ι := fun d => (hg d).exists.choose
      condition := fun d d' => by
        refine (he A m _ (F.obj d) ((α_ _ _ _).hom ≫ (F.map d d' ⊗ₘ ι' d') ≫
          eComp V (F.obj d) (F.obj d') m)).unique ?_ ?_
        · rw [wr (G.contraAction d d') (hg d).exists.choose (e A m),
            (hg d).exists.choose_spec, ← Iso.inv_comp_eq]
          exact hι' d d'
        · rw [eassoc, (hg d').exists.choose_spec] }
  obtain ⟨h, hh, hu⟩ := hc c'
  refine ⟨(λ_ A).inv ≫ (h ⊗ₘ e A m) ≫ eComp V c.pt (cot A m) m, fun d => ?_, fun g' hg' => ?_⟩
  · rw [key, hh d]
    exact (hg d).exists.choose_spec
  · obtain ⟨h', hh', -⟩ := he A m (𝟙_ V) c.pt ((λ_ A).hom ≫ g')
    have hfac : ∀ d : D, c.ι d ≫ (ρ_ _).inv ≫ _ ◁ h' ≫ eComp V (F.obj d) c.pt (cot A m) =
        c'.ι d := by
      intro d
      refine (hg d).unique ?_ (hg d).exists.choose_spec
      rw [← key, hh', Iso.inv_hom_id_assoc]
      exact hg' d
    rw [← hu h' hfac, hh', Iso.inv_hom_id_assoc]

open Limits in
theorem EnrichedCowedge.exists_isUnderlyingUniversal_of_isColimit_cofork (T : V → M → M)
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
    (s : Cofork
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          (G.contraAction p.1 p.2 ≫
            tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1)
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2))
    (hs : IsColimit s) :
    ∃ c : EnrichedCowedge G F, c.pt = ForgetEnrichment.to V s.pt ∧ c.IsUnderlyingUniversal := by
  let c : EnrichedCowedge G F :=
    { pt := ForgetEnrichment.to V s.pt
      ι := fun d => tens (G.obj (op d)) (F.obj d) (ForgetEnrichment.to V s.pt)
        (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d ≫ s.π)
      condition :=
        (EnrichedCowedge.cofork_iff T tens tens_comp G F (ForgetEnrichment.to V s.pt) s.π).1
          s.condition }
  refine ⟨c, rfl, fun c' => ?_⟩
  have hc' := (EnrichedCowedge.cofork_iff T tens tens_comp G F c'.pt
      (Sigma.desc fun d => (tens (G.obj (op d)) (F.obj d) c'.pt).symm (c'.ι d))).2
    fun d d' => by
      simp only [Sigma.ι_desc, Equiv.apply_symm_apply]
      exact c'.condition d d'
  obtain ⟨u, hu, huu⟩ := Cofork.IsColimit.existsUnique hs _ hc'
  refine ⟨ForgetEnrichment.homTo V u, fun d => ?_, fun g hg => ?_⟩
  · refine (tens_comp _ _ (ForgetEnrichment.to V s.pt) _
      (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d ≫ s.π)
      u).symm.trans ?_
    rw [Category.assoc, hu, Sigma.ι_desc, Equiv.apply_symm_apply]
  · have hgu : ForgetEnrichment.homOf V g = u := huu _ (Sigma.hom_ext _ _ fun d => by
      apply (tens (G.obj (op d)) (F.obj d) c'.pt).injective
      rw [← Category.assoc]
      refine (tens_comp _ _ (ForgetEnrichment.to V s.pt) _
        (Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) d ≫ s.π)
        (ForgetEnrichment.homOf V g)).trans ?_
      rw [Sigma.ι_desc, Equiv.apply_symm_apply]
      exact hg d)
    rw [← hgu]
    rfl

open Limits in
theorem EnrichedCowedge.exists_isUniversal_of_isColimit_cofork (T : V → M → M)
    (tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)))
    (tens_comp : ∀ (A : V) (x m m' : M)
      (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m')
    (cot : V → M → M) (e : ∀ (A : V) (m : M), A ⟶ (cot A m ⟶[V] m))
    (he : ∀ (A : V) (m : M), Enriched.IsCotensor A m (cot A m) (e A m))
    (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))]
    [HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1))]
    (s : Cofork
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          (G.contraAction p.1 p.2 ≫
            tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1)
      (Sigma.desc fun p : D × D =>
        (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2))
    (hs : IsColimit s) :
    ∃ c : EnrichedCowedge G F, c.pt = ForgetEnrichment.to V s.pt ∧ c.IsUniversal := by
  obtain ⟨c, hpt, hc⟩ := EnrichedCowedge.exists_isUnderlyingUniversal_of_isColimit_cofork T tens
    tens_comp G F s hs
  exact ⟨c, hpt, hc.isUniversal_of_isCotensor cot e he⟩

end CoendOfCotensors

end CategoryTheory
