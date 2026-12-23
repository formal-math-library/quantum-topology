import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses

/-!
# CoCartesian sections over a product with a space

Let the base of a family over `P × K` not depend on the Kan complex `K`.  The edges of `K` are
invertible, so a coCartesian section over `P × K` is the same as a map from `K` to the coCartesian
sections over `P`.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.exists_iso_spaceSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

variable {P P' K C D E B T : SSet.{u}} {q : E ⟶ B} {G : P ⊗ T ⟶ B} {G' : P' ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- A family of coCartesian sections takes an edge of the shape and an invertible edge of sections
to a coCartesian edge. -/
theorem isCoCartesianEdge_family [Quasicategory B] [InnerFibration q] (f : P ⊗ C ⟶ E)
    (hf : ∀ (y : C _⦋0⦌) (e : P _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 P) (SSet.const y) ≫ f).app _ e))
    (a : P _⦋1⦌) {c : C _⦋1⦌} (hc : Nonempty (Edge.mk' c).InvStruct) :
    IsCoCartesianEdge q (f.app _ (a, c)) := by
  let s : (P ⊗ C : SSet.{u}) _⦋2⦌ := (P.σ 1 a, C.σ 0 c)
  have h₁ : (P ⊗ C : SSet.{u}).δ 1 s = (a, c) := Prod.ext
    (δ_comp_σ_self_apply (i := 1) a) (δ_comp_σ_succ_apply (i := 0) c)
  have h₂ : (P ⊗ C : SSet.{u}).δ 2 s = (a, C.σ 0 (C.δ 1 c)) := Prod.ext
    (δ_comp_σ_succ_apply (i := 1) a) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) Nat.one_pos c)
  have h₀ : (P ⊗ C : SSet.{u}).δ 0 s = (P.σ 0 (P.δ 0 a), c) := Prod.ext
    (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl a) (δ_comp_σ_self_apply (i := 0) c)
  have h := IsCoCartesianEdge.long_of_triangle (p := q) inferInstance (f.app _ s) ?_ ?_
  · rwa [← δ_naturality_apply, h₁] at h
  · rw [← δ_naturality_apply, h₂]
    have hv := hf (C.δ 1 c) a
    rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at hv
  · rw [← δ_naturality_apply, h₀]
    obtain ⟨I⟩ := hc
    exact isCoCartesianEdge_of_invStruct q ⟨(I.map (lift (SSet.const (P.δ 0 a)) (𝟙 C) ≫ f)).ofEq
      (congrArg (f.app _) (Prod.ext (const_app_one (P.δ 0 a) c) rfl))⟩

/-- The family over `P'` of the maps from `K` to the parameters of a family over `P`. -/
abbrev spread (f : P ⊗ C ⟶ E) (π : P' ⟶ P) (σ : P' ⟶ K) : P' ⊗ (ihom K).obj C ⟶ E :=
  lift (fst _ _ ≫ π) (σ ▷ _ ≫ MonoidalClosed.uncurry (𝟙 ((ihom K).obj C))) ≫ f

/-- The spread family lies over the base. -/
theorem spread_comp {f : P ⊗ C ⟶ E} {b : P ⟶ B} (hf : f ≫ q = fst _ _ ≫ b) (π : P' ⟶ P)
    (σ : P' ⟶ K) : spread f π σ ≫ q = fst _ _ ≫ π ≫ b := by
  rw [Category.assoc, hf, lift_fst_assoc, Category.assoc]

/-- A map from a space to the parameters takes every edge of the shape to a coCartesian edge. -/
theorem isCoCartesianEdge_spread [KanComplex K] [Quasicategory C] [Quasicategory B]
    [InnerFibration q] (f : P ⊗ C ⟶ E)
    (hf : ∀ (y : C _⦋0⦌) (e : P _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 P) (SSet.const y) ≫ f).app _ e))
    (π : P' ⟶ P) (σ : P' ⟶ K) (y : ((ihom K).obj C) _⦋0⦌) (e : P' _⦋1⦌) :
    IsCoCartesianEdge q ((lift (𝟙 P') (SSet.const y) ≫ spread f π σ).app _ e) := by
  let φ : K ⟶ C := lift (𝟙 K) (SSet.const y) ≫ MonoidalClosed.uncurry (𝟙 ((ihom K).obj C))
  have h : lift (𝟙 P') (SSet.const y) ≫ spread f π σ = lift π (σ ≫ φ) ≫ f := by
    rw [← Category.assoc]
    refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, lift_snd, lift_snd, lift_whiskerRight_assoc, Category.id_comp,
      ← Category.assoc, comp_lift, Category.comp_id, comp_const]
  rw [h, NatTrans.comp_app_apply]
  obtain ⟨I⟩ := (isInvertibleEdge_of_kanComplex (Edge.mk' (σ.app _ e))).nonempty_invStruct
  exact isCoCartesianEdge_family f hf (π.app _ e) (c := (σ ≫ φ).app _ e) ⟨(I.map φ).ofEq rfl⟩

/-- The sections over `P` at the parameters of a family over `P'`. -/
abbrev gather (g : P' ⊗ D ⟶ E) (j : P ⊗ K ⟶ P') : P ⊗ (K ⊗ D) ⟶ E :=
  (α_ P K D).inv ≫ j ▷ D ≫ g

/-- The spread family at the constant maps. -/
theorem whiskerLeft_constFunctor_spread (f : P ⊗ C ⟶ E) (π : P' ⟶ P) (σ : P' ⟶ K) :
    P' ◁ constFunctor K C ≫ spread f π σ = π ▷ C ≫ f := by
  rw [spread, ← Category.assoc]
  refine congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [Category.assoc, lift_snd, whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, MonoidalClosed.uncurry_curry, whiskerRight_snd, whiskerRight_snd]

/-- **A coCartesian section over a product with a space is a map from the space to the sections**
over the other factor, and restriction to the product gives the constant maps. -/
theorem exists_iso_spaceSections [KanComplex K] [Quasicategory (sectionsAt q G t : SSet.{u})]
    [Quasicategory B] [InnerFibration q] (π : P' ⟶ P) (σ : P' ⟶ K) (hG : π ▷ T ≫ G = G')
    (j : P ⊗ K ⟶ P') (h₁ : lift π σ ≫ j = 𝟙 P') (h₂ : j ≫ lift π σ = 𝟙 (P ⊗ K)) :
    ∃ Φ : (ihom K).obj (sectionsAt q G t : SSet.{u}) ≅ (sectionsAt q G' t : SSet.{u}),
      ∀ R : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u}),
        P' ◁ R ≫ sectionsAt.family q G' t = π ▷ _ ≫ sectionsAt.family q G t →
          constFunctor K _ ≫ Φ.hom = R := by
  have hb : sectionsAt.base G' t = π ≫ sectionsAt.base G t := by
    subst hG
    rw [sectionsAt.base, sectionsAt.base, ← Category.assoc, ← Category.assoc]
    congr 1
  have hj₁ : j ≫ π = fst P K := by
    simpa only [Category.assoc, lift_fst, Category.id_comp] using congrArg (· ≫ fst _ _) h₂
  have hj₂ : j ≫ σ = snd P K := by
    simpa only [Category.assoc, lift_snd, Category.id_comp] using congrArg (· ≫ snd _ _) h₂
  obtain ⟨Φ, hΦ⟩ := sectionsAt.exists_lift (q := q) (G := G') (t := t)
    (spread (sectionsAt.family q G t) π σ) (by rw [spread_comp sectionsAt.family_comp, hb])
    (isCoCartesianEdge_spread _ sectionsAt.isCoCartesianEdge_value π σ)
  obtain ⟨Ψ, hΨ⟩ := sectionsAt.exists_lift (q := q) (G := G) (t := t)
    (gather (sectionsAt.family q G' t) j) (by
      rw [Category.assoc, Category.assoc, sectionsAt.family_comp, whiskerRight_fst_assoc, hb,
        reassoc_of% hj₁, associator_inv_fst_fst_assoc]) (fun y e => by
      have h : lift (𝟙 P) (SSet.const y) ≫ gather (sectionsAt.family q G' t) j =
          (lift (𝟙 P) (SSet.const y.1) ≫ j) ≫ sectionsAt.value q G' t y.2 := by
        have h₃ : lift (𝟙 P) (SSet.const y) ≫ (α_ P K _).inv =
            lift (lift (𝟙 P) (SSet.const y.1)) (SSet.const y.2) := by
          refine CartesianMonoidalCategory.hom_ext _ _
            (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
          · simp
          · simp only [Category.assoc, associator_inv_fst_snd, lift_snd_assoc, lift_fst, lift_snd]
            exact const_comp _ _
          · simp only [Category.assoc, associator_inv_snd, lift_snd_assoc, lift_snd]
            exact const_comp _ _
        rw [reassoc_of% h₃, lift_whiskerRight_assoc, sectionsAt.value, ← Category.assoc (_ ≫ j),
          comp_lift, Category.comp_id, comp_const]
      rw [h, NatTrans.comp_app_apply]
      exact sectionsAt.isCoCartesianEdge_value _ _)
  refine ⟨⟨Φ, MonoidalClosed.curry Ψ, ?_, ?_⟩, fun R hR => sectionsAt.hom_ext ?_⟩
  · rw [← MonoidalClosed.curry_natural_left]
    refine (MonoidalClosed.uncurry_injective ?_)
    rw [MonoidalClosed.uncurry_curry]
    refine sectionsAt.hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hΨ, gather,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, hΦ, spread, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ sectionsAt.family q G t) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [hj₁]
    · rw [Category.assoc, lift_snd, Category.assoc, ← comp_whiskerRight_assoc, hj₂,
        whiskerLeft_snd, ← Category.assoc]
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · refine sectionsAt.hom_ext ?_
    have h₃ : P' ◁ MonoidalClosed.curry Ψ ≫
        lift (fst _ _ ≫ π) (σ ▷ _ ≫ MonoidalClosed.uncurry (𝟙 _)) =
          (lift π σ) ▷ _ ≫ (α_ P K _).hom ≫ P ◁ Ψ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, lift_snd, whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
        Category.comp_id, MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc,
        whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ Ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hΦ, spread, reassoc_of% h₃, hΨ, gather,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h₁, id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [hR, MonoidalCategory.whiskerLeft_comp, Category.assoc, hΦ, whiskerLeft_constFunctor_spread]

end ComplementaryLemmas.ContractiblePrestack

end
