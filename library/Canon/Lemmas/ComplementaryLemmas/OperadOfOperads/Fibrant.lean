import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.OperationSpace
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.SSet.UliftUniverse

/-!
# The simplicial coloured operad of ∞-operads is fibrant

The simplicial set of multilinear maps from ∞-operads `X i` to an ∞-operad `Y` is a Kan fibration
over the groupoid of smash product functors of pointed sets.  A homotopy of such functors lifts from
its start: at each object it is an isomorphism of pointed sets, which has a coCartesian lift to `Y`,
and these lifts extend to the other simplices.  The result sends inert morphisms to inert morphisms
at its end, because this holds at its start and the components are inert.  As the base is a Kan
complex, the multilinear maps form one.

## Main results

* `ComplementaryLemmas.Fibrant.isInertOver_homotopy`: homotopies with inert components.
* `ComplementaryLemmas.Fibrant.fibration_proj`: the Kan fibration.
* `ComplementaryLemmas.Fibrant.isFibrant_simplicialColoredOperad`: the operad of ∞-operads is fibrant.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet
open SSet.InfinityOperad SSet.InfinityOperad.Aux HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.Fibrant

attribute [local instance 2000] Classical.decEq

variable {I : Type} {X : I → InfinityOperad.{u}} {Y : InfinityOperad.{u}} {K K' : SSet.{u}}

/-- The nerve of the pointed finite sets is a quasicategory. -/
theorem quasicategory_finPointedNerve : Quasicategory finPointedNerve.{u} :=
  quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (innerFibrations.id_mem _)

open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

/-- A composite of inert morphisms is inert. -/
theorem isInertOver_long (t : Y.toSSet _⦋2⦌) (h₂ : IsInertOver Y.proj (Y.toSSet.δ 2 t))
    (h₀ : IsInertOver Y.proj (Y.toSSet.δ 0 t)) : IsInertOver Y.proj (Y.toSSet.δ 1 t) := by
  have := quasicategory_finPointedNerve.{u}
  refine ⟨?_, (isCocartesianEdge_iff _ _).2 (InfinityCat.IsCoCartesianEdge.long_of_triangle
    ⟨Y.isInfinityOperad.1⟩ t ((isCocartesianEdge_iff _ _).1 h₂.2)
      ((isCocartesianEdge_iff _ _).1 h₀.2))⟩
  have h₂' := h₂.1
  have h₀' := h₀.1
  rw [δ_naturality_apply] at h₂' h₀' ⊢
  generalize Y.proj.app _ t = s at h₂' h₀' ⊢
  obtain ⟨s⟩ := s
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  exact FinPointed.inert_comp f g h₂' h₀'

/-- If an inert morphism and a composite with it are inert, then so is the second factor. -/
theorem isInertOver_second (t : Y.toSSet _⦋2⦌) (h₂ : IsInertOver Y.proj (Y.toSSet.δ 2 t))
    (h₁ : IsInertOver Y.proj (Y.toSSet.δ 1 t)) : IsInertOver Y.proj (Y.toSSet.δ 0 t) := by
  have := quasicategory_finPointedNerve.{u}
  refine ⟨?_, (isCocartesianEdge_iff _ _).2 (InfinityCat.IsCoCartesianEdge.second_of_triangle
    ⟨Y.isInfinityOperad.1⟩ t ((isCocartesianEdge_iff _ _).1 h₂.2)
      ((isCocartesianEdge_iff _ _).1 h₁.2))⟩
  have h₂' := h₂.1
  have h₁' := h₁.1
  rw [δ_naturality_apply] at h₂' h₁' ⊢
  generalize Y.proj.app _ t = s at h₂' h₁' ⊢
  obtain ⟨s⟩ := s
  obtain ⟨a, b, c, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  exact FinPointed.inert_of_comp f g h₂' h₁'

/-- The edges of the interval. -/
theorem edge_interval (r : (Δ[1] : SSet.{u}) _⦋1⦌) :
    r = (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1]))) ∨
      r = yonedaEquiv (𝟙 Δ[1]) ∨
        r = (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))) := by
  have h (s : (Δ[1] : SSet.{u}) _⦋1⦌) (h₀ : stdSimplex.asOrderHom r 0 = stdSimplex.asOrderHom s 0)
      (h₁ : stdSimplex.asOrderHom r 1 = stdSimplex.asOrderHom s 1) : r = s :=
    SSet.stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  have hr : stdSimplex.asOrderHom r 0 ≤ stdSimplex.asOrderHom r 1 :=
    (stdSimplex.asOrderHom r).monotone (Fin.zero_le _)
  have hc : ∀ a : Fin 2, a = 0 ∨ a = 1 := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  rcases hc (stdSimplex.asOrderHom r 0) with h₀ | h₀
  · rcases hc (stdSimplex.asOrderHom r 1) with h₁ | h₁
    · exact Or.inl (h _ h₀ h₁)
    · exact Or.inr (Or.inl (h _ h₀ h₁))
  · exact Or.inr (Or.inr (h _ h₀ (le_antisymm (Fin.le_last _) (h₀.symm.trans_le hr))))

/-- In a homotopy of maps to an ∞-operad with inert components, every edge over a morphism that is
sent to an inert morphism at the start is inert. -/
theorem isInertOver_homotopy (G : K ⊗ Δ[1] ⟶ Y.toSSet)
    (hG : ∀ k : K _⦋0⦌, IsInertOver Y.proj (G.app _ (K.σ 0 k, yonedaEquiv (𝟙 Δ[1]))))
    (e : K _⦋1⦌) (he : IsInertOver Y.proj (G.app _ (e, (Δ[1] : SSet.{u}).σ 0
      ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))))) (r : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsInertOver Y.proj (G.app _ (e, r)) := by
  let w : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 Δ[1])
  have hδ (i : Fin 3) (a : K _⦋2⦌) (b : (Δ[1] : SSet.{u}) _⦋2⦌) {a' : K _⦋1⦌}
      {b' : (Δ[1] : SSet.{u}) _⦋1⦌} (ha : K.δ i a = a') (hb : (Δ[1] : SSet.{u}).δ i b = b') :
      IsInertOver Y.proj (Y.toSSet.δ i (G.app _ (a, b))) =
        IsInertOver Y.proj (G.app _ (a', b')) :=
    congrArg _ ((δ_naturality_apply G i (show (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ from (a, b))).symm.trans
      (congrArg (G.app _) (Prod.ext ha hb)))
  have h : IsInertOver Y.proj (G.app _ (e, w)) :=
    (hδ 1 _ _ (δ_comp_σ_self_apply (1 : Fin 2) e) (δ_comp_σ_succ_apply (0 : Fin 2) w)).mp
      (isInertOver_long _ ((hδ 2 _ _ (δ_comp_σ_succ_apply (1 : Fin 2) e)
        (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) Fin.zero_lt_one w)).mpr he)
        ((hδ 0 _ _ (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (Fin.zero_le _) e)
          (δ_comp_σ_self_apply (0 : Fin 2) w)).mpr (hG _)))
  rcases edge_interval r with rfl | rfl | rfl
  · exact he
  · exact h
  · exact (hδ 0 _ _ (δ_comp_σ_self_apply (0 : Fin 2) e)
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (Fin.zero_le _) w)).mp
        (isInertOver_second _ ((hδ 2 _ _
          (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) Fin.zero_lt_one e)
            (δ_comp_σ_succ_apply (1 : Fin 2) w)).mpr (hG _))
          ((hδ 1 _ _ (δ_comp_σ_succ_apply (0 : Fin 2) e)
            (δ_comp_σ_self_apply (1 : Fin 2) w)).mpr h))

/-- The map of a degenerate edge of the nerve of the pointed finite sets is invertible. -/
theorem isIso_hom_σ (x : finPointedNerve.{u} _⦋0⦌) {i j : Fin 2} (f : i ⟶ j) :
    IsIso ((finPointedNerve.{u}.σ 0 x).down.map f) := by
  have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) : IsIso (a.map φ) := by
    obtain rfl : i = j := Subsingleton.elim _ _
    obtain rfl : φ = 𝟙 i := Subsingleton.elim _ _
    rw [a.map_id]
    infer_instance
  exact key x.down _ _ _

/-- Degenerate edges of an ∞-operad are inert. -/
theorem isInertOver_σ (O : InfinityOperad.{u}) (x : O.toSSet _⦋0⦌) :
    IsInertOver O.proj (O.toSSet.σ 0 x) := by
  have := quasicategory_finPointedNerve.{u}
  refine ⟨?_, (isCocartesianEdge_iff _ _).2
    (InfinityCat.isCoCartesianEdge_σ ⟨O.isInfinityOperad.1⟩ x)⟩
  rw [σ_naturality_apply]
  have := isIso_hom_σ (O.proj.app _ x) (homOfLE (Fin.zero_le (1 : Fin 2)))
  exact FinPointed.inert_of_isIso _

/-- A change of the functor of pointed sets alone gives an isomorphism of pointed sets. -/
theorem inert_multiEvaluation (x : (∏ᶜ fun i ↦ (X i).toSSet) _⦋0⦌)
    (β : (smashFunctorsNerve.{u} I) _⦋1⦌) :
    FinPointed.inert ((multiEvaluation X).app _ ((∏ᶜ fun i ↦ (X i).toSSet).σ 0 x, β)).down.hom := by
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  have h (i : I) : IsIso (((X i).proj.app _ ((Pi.π (fun i ↦ (X i).toSSet) i).app _
      ((∏ᶜ fun i ↦ (X i).toSSet).σ 0 x))).down.map f) := by
    rw [σ_naturality_apply, σ_naturality_apply]
    exact isIso_hom_σ _ f
  have h' : IsIso ((β.down.prod' (Functor.pi' fun i ↦ ((X i).proj.app _
      ((Pi.π (fun i ↦ (X i).toSSet) i).app _ ((∏ᶜ fun i ↦ (X i).toSSet).σ 0 x))).down)).map f) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (β.down.map f)), (isIso_pi_iff _).2 h⟩
  exact FinPointed.inert_of_isIso (FinPointed.smashEvaluation.map
    ((β.down.prod' (Functor.pi' fun i ↦ ((X i).proj.app _ ((Pi.π (fun i ↦ (X i).toSSet) i).app _
      ((∏ᶜ fun i ↦ (X i).toSSet).σ 0 x))).down)).map f))

open OperationSpace

/-- The component of a homotopy at a vertex. -/
theorem component_apply {Z : SSet.{u}} (G : K ⊗ Δ[1] ⟶ Z) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G) = G.app _ (K.σ 0 k, yonedaEquiv (𝟙 Δ[1])) :=
  congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ ↦ G.app _ (K.map r.op k, yonedaEquiv (𝟙 Δ[1])))
    (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))

/-- The multilinear maps of ∞-operads form a left fibration over the functors of pointed sets. -/
theorem leftFibrations_proj (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u}) :
    leftFibrations (multimorphismSpace.proj X Y) := by
  have := quasicategory_finPointedNerve.{u}
  have hY : InnerFibration Y.proj := ⟨Y.isInfinityOperad.1⟩
  refine leftFibrations_of_homotopy_lift _ fun n A g w v hgv hwv hgw ↦ ?_
  let P : SSet.{u} := ∏ᶜ fun i ↦ (X i).toSSet
  let A' : (P ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := A.preimage (snd P Δ[n + 1])
  let g' : (A' : SSet.{u}) ⊗ Δ[1] ⟶ Y.toSSet :=
    lift (fst _ _ ≫ A'.ι ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ A.fromPreimage (snd P Δ[n + 1]))) ≫
      value g
  let v' : (P ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ finPointedNerve.{u} :=
    lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫ P ◁ v ≫ multiEvaluation X
  have hw₀ : P ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ value g =
      P ◁ A.ι ≫ value w := by rw [← value_comp, ← value_comp, hgw]
  have hgp : value g ≫ Y.proj = P ◁ (Δ[1] ◁ A.ι ≫ v) ≫ multiEvaluation X := by
    rw [value_comp_proj, hgv]
  have hwp : value w ≫ Y.proj = P ◁ (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v) ≫
      multiEvaluation X := by rw [value_comp_proj, hwv]
  have hav : value w ≫ Y.proj = ι₀ ≫ v' := by
    ext d ⟨x, t⟩
    exact congrArg (fun φ : P ⊗ Δ[n + 1] ⟶ finPointedNerve.{u} ↦ φ.app d (x, t)) hwp
  have hin (b : (P ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      FinPointed.inert (yonedaEquiv (lift (const b) (𝟙 Δ[1]) ≫ v')).down.hom := by
    rw [component_apply]
    exact inert_multiEvaluation b.1 (v.app _ (yonedaEquiv (𝟙 Δ[1]), (Δ[n + 1] : SSet.{u}).σ 0 b.2))
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := InfinityCat.exists_coCartesian_homotopy_extension
    (p := Y.proj) A' g' (value w) v' (by
      ext d ⟨⟨x, t⟩, ht⟩
      exact congrArg (fun φ : P ⊗ (A : SSet.{u}) ⟶ Y.toSSet ↦ φ.app d (x, ⟨t, ht⟩)) hw₀) (by
      ext d ⟨⟨⟨x, t⟩, ht⟩, r⟩
      exact congrArg (fun φ : P ⊗ (Δ[1] ⊗ (A : SSet.{u})) ⟶ finPointedNerve.{u} ↦
        φ.app d (x, (r, ⟨t, ht⟩))) hgp) hav (fun k ↦ by
      rw [component_apply]
      refine (isCocartesianEdge_iff _ _).1 (isInertOver_value g (P.σ 0 k.1.1)
        ((yonedaEquiv (𝟙 Δ[1]), (A : SSet.{u}).σ 0 ⟨k.1.2, k.2⟩) :
          (Δ[1] ⊗ (A : SSet.{u}) : SSet.{u}) _⦋1⦌) fun i ↦ ?_).2
      rw [σ_naturality_apply]
      exact isInertOver_σ _ _) (fun b _ ↦ by
      obtain ⟨e, h₁, h₂, h₃⟩ := Y.isInfinityOperad.2.1 ((value w).app _ b) _ (hin b)
        ((InfinityCat.δ_one_component v' b).trans (congrArg (fun φ ↦ φ.app _ b) hav).symm)
      exact ⟨e, h₁, h₂, (isCocartesianEdge_iff _ _).1 h₃⟩)
  obtain ⟨l, hl₁, hl₂⟩ := exists_value_eq (X := X) (Y := Y) (K := Δ[1] ⊗ Δ[n + 1])
    (lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _) ≫ G) v (by
      rw [Category.assoc, hG₃]
      rfl) fun e α he ↦ by
      refine isInertOver_homotopy G (fun k ↦ ?_) (e, α.2) ?_ α.1
      · rw [← component_apply]
        refine ⟨?_, (isCocartesianEdge_iff _ _).2 (hG₄ k)⟩
        rw [← yonedaEquiv_comp, Category.assoc, hG₃]
        exact hin k
      · have h := isInertOver_value w e α.2 he
        rw [← hG₂] at h
        rw [InfinityCat.stdSimplex_δ_one_id]
        exact h
  refine ⟨l, ext_value ?_ (by rw [Category.assoc, hl₂, hgv]), ext_value ?_
    (by rw [Category.assoc, hl₂, hwv]), hl₂⟩
  · rw [value_comp, hl₁]
    ext d ⟨x, r, t, ht⟩
    exact congrArg (fun φ : (A' : SSet.{u}) ⊗ Δ[1] ⟶ Y.toSSet ↦ φ.app d (⟨(x, t), ht⟩, r)) hG₁
  · rw [value_comp, hl₁]
    ext d ⟨x, t⟩
    exact congrArg (fun φ : P ⊗ Δ[n + 1] ⟶ Y.toSSet ↦ φ.app d (x, t)) hG₂

/-- The functors of pointed sets that are smash products form a Kan complex. -/
theorem kanComplex_smashFunctorsNerve (I : Type) : KanComplex (smashFunctorsNerve.{u} I) :=
  (SSet.Ulift.kanComplex_iff _).2 (HigherCat.kanComplex_nerve_of_groupoid _)

/-- **The multilinear maps of ∞-operads form a Kan fibration over the functors of pointed sets.** -/
theorem fibration_proj (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u}) :
    Fibration (multimorphismSpace.proj X Y) :=
  have := kanComplex_smashFunctorsNerve.{u} I
  (leftFibrations_proj X Y).fibration_of_kanComplex

/-- The multilinear maps between ∞-operads form a Kan complex. -/
theorem kanComplex_multimorphismSpace (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u}) :
    KanComplex (multimorphismSpace X Y : SSet.{u}) := by
  have := kanComplex_smashFunctorsNerve.{u} I
  have := fibration_proj X Y
  exact isFibrant_of_fibration (multimorphismSpace.proj X Y)

/-- **The simplicial coloured operad of ∞-operads is fibrant.** -/
theorem isFibrant_simplicialColoredOperad : simplicialColoredOperad.{u}.IsFibrant :=
  fun _ _ X Y ↦ kanComplex_multimorphismSpace X Y

end ComplementaryLemmas.Fibrant
