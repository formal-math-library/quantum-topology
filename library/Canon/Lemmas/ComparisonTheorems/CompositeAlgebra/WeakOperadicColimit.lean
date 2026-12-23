import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ApexSubset
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ContractibleShape
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Weak operadic colimits are colimits after the pushforward

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a map from a quasicategory and let `F` be a diagram of active morphisms
in `C` with an active pushforward `F'` to the fibre over the corolla.  The active morphisms from `F`
to objects over the corolla are equivalent to the objects under `F'` in the fibre.  So a cone of
active morphisms is a weak operadic colimit if and only if its pushforward is a colimit cocone in
the fibre (Gepner and Haugseng, *Enriched infinity-categories via non-symmetric infinity-operads*,
Appendix A.2).

## Main results

* `ComparisonTheorems.CompositeAlgebra.isEquivalence_activeUnder_restrict_iff`: the comparison of the
  slices.
* `ComparisonTheorems.CompositeAlgebra.isWeakDeltaOperadicColimit_iff`: weak operadic colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {C K L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-! ### Active morphisms -/

/-- The fibre over the corolla consists of active morphisms. -/
theorem deltaUnderlying_le_activePart (p : C ⟶ NDelta.{u} n) :
    deltaUnderlying n p ≤ activePart p := by
  intro d x hx e
  obtain ⟨f, hf⟩ := hx
  have h : p.app _ (C.map e.op x) = (NDelta.{u} n).map (f ≫ e.op) (NDelta.corolla n) := by
    rw [Functor.map_comp_apply, hf, NatTrans.naturality_apply]
  change NDelta.IsActiveEdge (p.app _ (C.map e.op x))
  rw [h]
  exact fun _ => ⟨rfl, rfl⟩

/-- The edges of a map to the active part lie over active edges. -/
theorem isActiveEdge_app (f : K ⟶ (activePart p : SSet.{u})) (e : K _⦋1⦌) :
    NDelta.IsActiveEdge ((f ≫ (activePart p).ι ≫ p).app _ e) :=
  edge_mem_of_mem_edgeSubcomplex (f.app _ e).2

/-- Restriction of the active morphisms under a transformation with coCartesian components to the
start of the transformation lifts boundaries of simplices. -/
theorem hasLiftingProperty_activeUnder_zero (hp : InnerFibration p)
    (W : L ⊗ Δ[1] ⟶ (activePart p : SSet.{u}))
    (hW : ∀ k, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ W ≫ (activePart p).ι)))
    (hW₁ : ∀ k, (ι₁ ≫ W ≫ (activePart p).ι ≫ p).app _ k = NDelta.corolla n) (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
      (restrictApex ((deltaUnderlying n p).preimage (activePart p).ι) ι₀ (rfl : ι₀ ≫ W = _)) := by
  refine hasLiftingProperty_restrictApex_zero _ W (fun m g w v hv hwv g₀ g₁ hgw => ?_) m
  let A := ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (snd L Δ[m])).unionProd
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hA : ∀ b : ((L ⊗ Δ[m]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  let V : Δ[1] ⊗ ((L ⊗ Δ[m]) ⊗ Δ[1]) ⟶ (L ⊗ Δ[m]) ⊗ Δ[1] :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ supSquare)
  have hV : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((L ⊗ Δ[m]) ⊗ Δ[1])) ≫ V = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [V]) ?_
    rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
      Category.id_comp, lift_zero_const_supSquare]
  have hV₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 ((L ⊗ Δ[m]) ⊗ Δ[1])) ≫ V =
      fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [V]) ?_
    rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc,
      Category.id_comp, lift_one_const_supSquare]
    rfl
  have hvp : ∀ b, (v ≫ (activePart p).ι ≫ p).app _ b = NDelta.corolla n := fun b =>
    (vertex_mem_fibre_iff p _ _).1 (hv _ ⟨b, rfl⟩)
  have hgv : (g ≫ (activePart p).ι) ≫ p = Δ[1] ◁ A.ι ≫ V ≫ w ≫ (activePart p).ι ≫ p := by
    rw [← cancel_epi (β_ (A : SSet.{u}) Δ[1]).hom]
    refine cylinder_ext_of_isActiveEdge ?_ ?_ ?_ ?_ ?_
    · exact isActiveEdge_app ((β_ (A : SSet.{u}) Δ[1]).hom ≫ g)
    · exact isActiveEdge_app ((β_ (A : SSet.{u}) Δ[1]).hom ≫ Δ[1] ◁ A.ι ≫ V ≫ w)
    · refine (congrArg (· ≫ (activePart p).ι ≫ p) hgw).trans ?_
      exact (congrArg (fun f => A.ι ≫ f ≫ w ≫ (activePart p).ι ≫ p) hV).symm
    · rintro ⟨⟨⟨k, b⟩, t⟩, hz⟩
      obtain ⟨j, rfl⟩ : ∃ j, t = endSimplex _ j :=
        exists_eq_endSimplex_of_mem_boundary (by simp [boundary_obj_eq_univ])
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · exact (congrArg (((activePart p).ι ≫ p).app _) (g₀ _ (endSimplex _ 1) ⟨_, hz⟩ rfl)).trans
          (hW₁ k)
      · exact (congrArg (((activePart p).ι ≫ p).app _) (g₁ _ (endSimplex _ 1) ⟨_, hz⟩ rfl)).trans
          (hvp b)
    · rintro ⟨⟨⟨k, b⟩, t⟩, hz⟩
      refine (congrArg (fun f => (f ≫ w ≫ (activePart p).ι ≫ p).app _ ((k, b), t)) hV₁).trans ?_
      exact (congrArg (fun f => (f ≫ (activePart p).ι ≫ p).app _ (k, b)) hwv).trans (hvp b)
  obtain ⟨l, hlA, hlw, hlv⟩ := exists_lift_homotopy_zero (p := p) A hA (g ≫ (activePart p).ι)
    (w ≫ (activePart p).ι) (V ≫ w ≫ (activePart p).ι ≫ p)
    (by rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ _) hgw) hgv
    (by rw [reassoc_of% hV, Category.assoc]) (fun j b _ hb => by
      have hfirst : stdSimplex.asOrderHom b.2 0 = 0 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        rw [show b.2 = endSimplex _ 1 from SSet.stdSimplex.ext _ _ fun i => le_antisymm
          (Fin.le_last _) (((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
            ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)))]
        exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
      refine Eq.mp (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_))
        (hW (L.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.1.1))
      ext d s
      symm
      refine congrArg ((activePart p).ι.app d) (g₀ d s _ ?_)
      exact SSet.stdSimplex.ext _ _ fun _ => hfirst)
  have hl : Subcomplex.range l ≤ activePart p := range_le_edgeSubcomplex _ _ fun e => by
    have := isActiveEdge_app (V ≫ w) e
    rwa [Category.assoc, ← hlv] at this
  refine ⟨Subcomplex.lift l hl, ?_, ?_⟩
  · rw [← cancel_mono (activePart p).ι, Category.assoc, Subcomplex.lift_ι, hlA]
  · rw [← cancel_mono (activePart p).ι, Category.assoc, Subcomplex.lift_ι]
    exact hlw

/-- Edges over active edges are closed under composition. -/
theorem δ_one_mem_activeEdges (p : C ⟶ NDelta.{u} n) (t : C _⦋2⦌)
    (h₂ : NDelta.IsActiveEdge (p.app _ (C.δ 2 t))) (h₀ : NDelta.IsActiveEdge (p.app _ (C.δ 0 t))) :
    NDelta.IsActiveEdge (p.app _ (C.δ 1 t)) := by
  rw [δ_naturality_apply] at h₂ h₀ ⊢
  exact isActiveEdge_δ_one _ h₂ h₀

/-- The active morphisms form a quasicategory. -/
theorem quasicategory_activePart [Quasicategory C] (p : C ⟶ NDelta.{u} n) :
    Quasicategory (activePart p : SSet.{u}) :=
  quasicategory_edgeSubcomplex _ (δ_one_mem_activeEdges p)

/-- The active morphisms under a diagram to objects of the underlying infinity-category form a
quasicategory. -/
theorem quasicategory_activeUnder [Quasicategory C] (p : C ⟶ NDelta.{u} n)
    (F : L ⟶ (activePart p : SSet.{u})) : Quasicategory (activeUnder p F : SSet.{u}) := by
  have := quasicategory_activePart p
  have := (altSlice.leftFibrations_forget F).innerFibration
  have : Quasicategory (altSlice F) := quasicategory_of_innerFibration (altSlice.forget F)
  have : InnerFibration (altSlice.forget F ≫ (activePart p).ι ≫ p) :=
    innerFibration_of_quasicategory_nerve _
  exact quasicategory_fibre (altSlice.forget F ≫ (activePart p).ι ≫ p) (NDelta.corolla n)

/-! ### Diagrams in the underlying infinity-category -/

/-- The slice of the underlying infinity-category under a diagram consists of the active morphisms
under that diagram. -/
noncomputable def underlyingSlice (F' : L ⟶ (deltaUnderlying n p : SSet.{u})) :
    altSlice F' ⟶ activeUnder p (F' ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) :=
  Subcomplex.lift (altSlice.postcomp (Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) rfl) (by
    rintro m _ ⟨x, rfl⟩
    exact ((altSlice.forget F').app m x).2)

/-- The comparison is an isomorphism: a cocone of active morphisms whose cone point lies over the
corolla lies over the corolla when its diagram does. -/
theorem isIso_underlyingSlice (F' : L ⟶ (deltaUnderlying n p : SSet.{u})) :
    IsIso (underlyingSlice F') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (cancel_mono (Subcomplex.homOfLE (deltaUnderlying_le_activePart p))).1
        (congrArg (fun z => z.1.1.1) h)
    · exact (cancel_mono (Subcomplex.homOfLE (deltaUnderlying_le_activePart p))).1
        (congrArg (fun z => z.1.1.2) h)
  · rintro ⟨⟨⟨G, v⟩, h₀, h₁⟩, hv⟩
    have hv' : Subcomplex.range (v ≫ (activePart p).ι) ≤ deltaUnderlying n p := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact hv
    have hG : (G ≫ (activePart p).ι) ≫ p = const (NDelta.corolla n) := by
      rw [Category.assoc]
      refine eq_const_corolla (isActiveEdge_app G) ?_
      rintro ⟨⟨k, b⟩, t⟩
      obtain ⟨j, rfl⟩ : ∃ j, t = endSimplex _ j :=
        exists_eq_endSimplex_of_mem_boundary (by simp [boundary_obj_eq_univ])
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · refine (congrArg (fun f => (f ≫ (activePart p).ι ≫ p).app _ (k, b)) h₀).trans ?_
        exact (vertex_mem_fibre_iff p _ _).1 (F'.app _ k).2
      · refine (congrArg (fun f => (f ≫ (activePart p).ι ≫ p).app _ (k, b)) h₁).trans ?_
        exact (vertex_mem_fibre_iff p _ _).1 (hv' _ ⟨b, rfl⟩)
    refine ⟨⟨⟨Subcomplex.lift _ (range_le_fibre p _ _ hG), Subcomplex.lift _ hv'⟩, ?_, ?_⟩, ?_⟩
    · rw [← cancel_mono (Subcomplex.homOfLE (deltaUnderlying_le_activePart p)),
        Category.assoc, Category.assoc, ← h₀]
      rfl
    · rw [← cancel_mono (Subcomplex.homOfLE (deltaUnderlying_le_activePart p)),
        Category.assoc]
      exact h₁
    · rfl

/-! ### Change of the diagram along the pushforward -/

/-- In a commutative square with two opposite sides equivalences, one of the other two sides is an
equivalence if and only if the other is. -/
theorem isEquivalence_iff_of_square {A B A' B' : SSet.{u}} {a : A ⟶ B} {b : A' ⟶ B'} {f : A ⟶ A'}
    {g : B ⟶ B'} (w : a ≫ g = f ≫ b) (hf : IsEquivalence f) (hg : IsEquivalence g) :
    IsEquivalence a ↔ IsEquivalence b :=
  ⟨fun h => hf.of_comp_left (w ▸ h.comp hg), fun h => hg.of_comp_right (w ▸ hf.comp h)⟩

/-- A pushforward to the fibre over the corolla is a transformation of active morphisms. -/
theorem exists_activeTransformation {F : L ⟶ (activePart p : SSet.{u})}
    {F' : L ⟶ (deltaUnderlying n p : SSet.{u})} {G : L ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G)
    (h₀ : ι₀ ≫ G = F ≫ (activePart p).ι) (h₁ : ι₁ ≫ G = F' ≫ (deltaUnderlying n p).ι) :
    ∃ W : L ⊗ Δ[1] ⟶ (activePart p : SSet.{u}), ι₀ ≫ W = F ∧
      ι₁ ≫ W = F' ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p) ∧
        ∀ k, IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ W ≫ (activePart p).ι)) := by
  have hr : Subcomplex.range G ≤ activePart p := range_le_edgeSubcomplex _ _ fun w =>
    app_mem_of_homotopy G h₀ h₁ (δ_one_mem_activeEdges p) w (isActiveEdge_app F _)
      (isActiveEdge_app (F' ≫ Subcomplex.homOfLE (deltaUnderlying_le_activePart p)) _) (hG _).2
  refine ⟨Subcomplex.lift G hr, ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (activePart p).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (activePart p).ι, Category.assoc, Subcomplex.lift_ι, h₁]
    rfl
  · rw [Subcomplex.lift_ι]
    exact (hG k).1

/-- Restriction of the active morphisms under a transformation to its end is an equivalence. -/
theorem isEquivalence_restrictApex_one [Quasicategory C] (W : L ⊗ Δ[1] ⟶ (activePart p : SSet.{u}))
    {F : L ⟶ (activePart p : SSet.{u})} (hF : ι₁ ≫ W = F) :
    IsEquivalence (restrictApex ((deltaUnderlying n p).preimage (activePart p).ι) ι₁ hF) := by
  subst hF
  have := quasicategory_activePart p
  have := quasicategory_activeUnder p W
  have := quasicategory_activeUnder p (ι₁ ≫ W)
  refine @isEquivalence_of_trivialFibration _ _ (quasicategory_activeUnder p W)
    (quasicategory_activeUnder p (ι₁ ≫ W)) _ fun m => ?_
  have := altSlice.trivialFibrations_precompOf_one W _
    (MorphismProperty.monomorphisms.infer_property (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι)
  exact hasLiftingProperty_restrictApex _ _ ι₁ rfl

/-- Restriction of the active morphisms under a transformation with coCartesian components to its
start is an equivalence. -/
theorem isEquivalence_restrictApex_zero [Quasicategory C]
    (W : L ⊗ Δ[1] ⟶ (activePart p : SSet.{u}))
    (hW : ∀ k, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ W ≫ (activePart p).ι)))
    (hW₁ : ∀ k, (ι₁ ≫ W ≫ (activePart p).ι ≫ p).app _ k = NDelta.corolla n)
    {F : L ⟶ (activePart p : SSet.{u})} (hF : ι₀ ≫ W = F) :
    IsEquivalence (restrictApex ((deltaUnderlying n p).preimage (activePart p).ι) ι₀ hF) := by
  subst hF
  exact @isEquivalence_of_trivialFibration _ _ (quasicategory_activeUnder p W)
    (quasicategory_activeUnder p (ι₀ ≫ W)) _
    (hasLiftingProperty_activeUnder_zero (innerFibration_of_quasicategory_nerve p) W hW hW₁)

/-- **Active morphisms under a diagram are the objects under its pushforward.**  Restriction of the
active morphisms under `F` along `j` is an equivalence if and only if restriction of the slice under
the pushforward `F'` of `F` is. -/
theorem isEquivalence_activeUnder_restrict_iff [Quasicategory C] (j : K ⟶ L)
    {F : L ⟶ (activePart p : SSet.{u})} {F' : L ⟶ (deltaUnderlying n p : SSet.{u})}
    {G : L ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G) (h₀ : ι₀ ≫ G = F ≫ (activePart p).ι)
    (h₁ : ι₁ ≫ G = F' ≫ (deltaUnderlying n p).ι) :
    IsEquivalence (activeUnder.restrict p j F) ↔ IsEquivalence (altSlice.restrict j F') := by
  obtain ⟨W, rfl, h₁, hW⟩ := exists_activeTransformation hG h₀ h₁
  have hW₁ : ∀ k, (ι₁ ≫ W ≫ (activePart p).ι ≫ p).app _ k = NDelta.corolla n := fun k =>
    (congrArg (fun f => (f ≫ (activePart p).ι ≫ p).app _ k) h₁).trans
      ((vertex_mem_fibre_iff p _ _).1 (F'.app _ k).2)
  let S : (activePart p : SSet.{u}).Subcomplex := (deltaUnderlying n p).preimage (activePart p).ι
  let u : (deltaUnderlying n p : SSet.{u}) ⟶ activePart p :=
    Subcomplex.homOfLE (deltaUnderlying_le_activePart p)
  have e₀ : ι₀ ≫ j ▷ Δ[1] ≫ W = j ≫ ι₀ ≫ W := ι₀_comp_assoc _ _
  have e : j ≫ F' ≫ u = (j ≫ F') ≫ u := (Category.assoc _ _ _).symm
  have e₁ : ι₁ ≫ j ▷ Δ[1] ≫ W = (j ≫ F') ≫ u := by rw [ι₁_comp_assoc, h₁, e]
  have E₀ := isEquivalence_restrictApex_zero W hW hW₁ rfl
  have E₀' := isEquivalence_restrictApex_zero (j ▷ Δ[1] ≫ W) (fun k => by
      have e : lift (const k) (𝟙 Δ[1]) ≫ (j ▷ Δ[1] ≫ W) ≫ (activePart p).ι =
          lift (const (j.app _ k)) (𝟙 Δ[1]) ≫ W ≫ (activePart p).ι := by
        rw [Category.assoc, lift_whiskerRight_assoc, const_comp]
      rw [e]
      exact hW _) (fun k => (congrArg (fun f => (f ≫ (activePart p).ι ≫ p).app _ k) e₁).trans
        ((vertex_mem_fibre_iff p _ _).1 (F'.app _ (j.app _ k)).2)) e₀
  have E₁ := isEquivalence_restrictApex_one W h₁
  have E₁' := isEquivalence_restrictApex_one (j ▷ Δ[1] ≫ W) e₁
  have s₀ : IsEquivalence (restrictApex S (j ▷ Δ[1]) (rfl : _ ≫ W = _)) ↔
      IsEquivalence (restrictApex S j (rfl : j ≫ ι₀ ≫ W = _)) :=
    isEquivalence_iff_of_square (restrictApex_comp_comm S (ι₀_comp j) rfl e₀ rfl rfl) E₀ E₀'
  have s₁ : IsEquivalence (restrictApex S (j ▷ Δ[1]) (rfl : _ ≫ W = _)) ↔
      IsEquivalence (restrictApex S j e) :=
    isEquivalence_iff_of_square (restrictApex_comp_comm S (ι₁_comp j) rfl e₁ h₁ e) E₁ E₁'
  refine (s₀.symm.trans s₁).trans ?_
  have hE : ∀ {M : SSet.{u}} (D : M ⟶ (deltaUnderlying n p : SSet.{u})),
      IsEquivalence (underlyingSlice D) := fun D => by
    have := isIso_underlyingSlice D
    have := quasicategory_activeUnder p (D ≫ u)
    have : InnerFibration p := innerFibration_of_quasicategory_nerve p
    have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
    have := (altSlice.leftFibrations_forget D).innerFibration
    have := quasicategory_of_innerFibration (altSlice.forget D)
    exact isEquivalence_of_isIso_map _
  have sq : altSlice.restrict j F' ≫ underlyingSlice (j ≫ F') =
      underlyingSlice F' ≫ restrictApex S j e := rfl
  exact (isEquivalence_iff_of_square sq (hE F') (hE (j ≫ F'))).symm

/-- **Weak operadic colimits.**  A cone of active morphisms with an active pushforward `F'` to the
fibre over the corolla is a weak operadic colimit if and only if `F'` is a colimit cocone in the
fibre. -/
theorem isWeakDeltaOperadicColimit_iff [Quasicategory C] {F : cone K ⟶ (activePart p : SSet.{u})}
    {F' : cone K ⟶ (deltaUnderlying n p : SSet.{u})} {G : cone K ⊗ Δ[1] ⟶ C}
    (hG : IsActivePushforward p G) (h₀ : ι₀ ≫ G = F ≫ (activePart p).ι)
    (h₁ : ι₁ ≫ G = F' ≫ (deltaUnderlying n p).ι) :
    IsWeakDeltaOperadicColimit p F ↔ IsColimitCocone (pushout.inl _ _ ≫ F')
      (F'.app _ ((conePoint K).app _ (stdSimplex.obj₀Equiv.symm 0))) := by
  have : InnerFibration p := innerFibration_of_quasicategory_nerve p
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  have sq : IsPushout (ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K) (pushout.inl _ _)
      (conePoint K) := IsPushout.of_hasPushout _ _
  exact (isEquivalence_activeUnder_restrict_iff (coneBase K) hG h₀ h₁).trans
    (isEquivalence_restrict_iff_of_isPushout sq F')

end ComparisonTheorems.CompositeAlgebra
