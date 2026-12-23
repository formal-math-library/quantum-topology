import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Negation is natural

Negation of modules commutes with maps of modules.  So a sheaf equivalent to one that a loop
negates is negated by that loop.

## Main results

* `DerivedGeometry.SemifreeTuple.negHom_natural`
* `DerivedGeometry.Prestack.IsNegatedBy.of_isInvertibleEdge`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
open DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Negation commutes with the maps of tuples that have one input over each position. -/
theorem SemifreeTuple.negHom_natural {X Y : (moduleTuples k).Obj} (f : X ⟶ Y)
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (j), ∃ a, fibre (f.1.app n).indexHom j = {a}) :
    SemifreeTuple.negHom X ≫ f = f ≫ SemifreeTuple.negHom Y := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  change SemifreeTuple.negLevel X n ≫ f.1.app n = f.1.app n ≫ SemifreeTuple.negLevel Y n
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
  obtain ⟨a, ha⟩ := hf n j
  change (Int.negOnePow (crossing _ _ _) : ℤ) • ((f.1.app n).maps j).toFun _ =
    (Int.negOnePow (crossing _ _ _) : ℤ) • -(((f.1.app n).maps j).toFun x)
  rw [crossing_eq_zero, crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, one_smul]
  · refine (MultilinearMap.map_signs _ (fun _ => 1) x _ fun b _ => ⟨?_, ?_⟩).trans ?_
    · change ∑ c ∈ fibre (𝟙 X.index : X.index ⟶ X.index) b, (x c).degree = _
      exact (congrArg (fun S => ∑ c ∈ S, (x c).degree) (ModuleTuple.fibre_id b)).trans
        (Finset.sum_singleton _ _)
    · rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
      rfl
    · refine (congrArg (fun S : Finset (Fin _) =>
        ((∑ _b ∈ S, (1 : ℤ)).negOnePow : ℤ) • ((f.1.app n).maps j).toFun x) ha).trans ?_
      rw [Finset.sum_singleton, Int.negOnePow_one, Units.val_neg, Units.val_one]
      exact neg_one_zsmul _
  · rintro b hb c hc ⟨hbc, -⟩
    have hS := (congrArg (fun φ => fibre φ j) (Category.comp_id (f.1.app n).indexHom)).trans ha
    exact hbc.ne ((Finset.mem_singleton.1 (hS ▸ hb)).trans (Finset.mem_singleton.1 (hS ▸ hc)).symm)
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

end DerivedGeometry

namespace CoherentNerve

variable {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D]

/-- The edge of a morphism starts at its source. -/
theorem δ_one_ofNerve_mk₁ {A B : C} (g : A ⟶ B) :
    (SimplicialNerve C).δ 1 ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ A) :=
  (SSet.δ_naturality_apply (ofNerve C) 1 _).symm.trans
    (congrArg ((ofNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The edge of a morphism ends at its target. -/
theorem δ_zero_ofNerve_mk₁ {A B : C} (g : A ⟶ B) :
    (SimplicialNerve C).δ 0 ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ B) :=
  (SSet.δ_naturality_apply (ofNerve C) 0 _).symm.trans
    (congrArg ((ofNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The edge of an identity is degenerate. -/
theorem σ_ofNerve_mk₀ (A : C) :
    (SimplicialNerve C).σ 0 ((ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 A)) :=
  (SSet.σ_naturality_apply (ofNerve C) 0 _).symm.trans
    (congrArg ((ofNerve C).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq A))

variable (G : EnrichedFunctor SSet.{u} C D)

/-- The image of a chain of two maps under a functor. -/
theorem mapOfEnriched_ofNerve {d : SimplexCategoryᵒᵖ} (x : (nerve C).obj d) :
    (mapOfEnriched G).app d ((ofNerve C).app d x) =
      (ofNerve D).app d ((nerveMap (underlying G)).app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G := G)) d) x

/-- If the second map of a chain goes to an identity, the triangle goes to a degenerate one. -/
theorem mapOfEnriched_triangle_right {A B : C} (f : A ⟶ B) (g : B ⟶ B)
    (hg : (underlying G).map g = 𝟙 _) :
    (mapOfEnriched G).app (op ⦋2⦌) ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
      (SimplicialNerve D).σ 1
        ((mapOfEnriched G).app (op ⦋1⦌) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  refine (mapOfEnriched_ofNerve G _).trans (Eq.trans ?_
    ((congrArg ((SimplicialNerve D).σ 1) (mapOfEnriched_ofNerve G _)).trans
      (SSet.σ_naturality_apply (ofNerve D) 1 _).symm).symm)
  refine congrArg _ (ComposableArrows.ext₂ rfl rfl rfl ?_ ?_)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact hg.trans ((underlying G).map_id _).symm

/-- If the first map of a chain goes to an identity, the triangle goes to a degenerate one. -/
theorem mapOfEnriched_triangle_left {A B : C} (g : A ⟶ A) (f : A ⟶ B)
    (hg : (underlying G).map g = 𝟙 _) :
    (mapOfEnriched G).app (op ⦋2⦌) ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ g f)) =
      (SimplicialNerve D).σ 0
        ((mapOfEnriched G).app (op ⦋1⦌) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  refine (mapOfEnriched_ofNerve G _).trans (Eq.trans ?_
    ((congrArg ((SimplicialNerve D).σ 0) (mapOfEnriched_ofNerve G _)).trans
      (SSet.σ_naturality_apply (ofNerve D) 0 _).symm).symm)
  refine congrArg _ (ComposableArrows.ext₂ rfl rfl rfl ?_ ?_)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact hg.trans ((underlying G).map_id _).symm
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

/-- An endomorphism that goes to an identity gives an edge that goes to a degenerate one. -/
theorem mapOfEnriched_mk₁_eq_σ {A : C} (g : A ⟶ A) (hg : (underlying G).map g = 𝟙 _) :
    (mapOfEnriched G).app (op ⦋1⦌) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (SimplicialNerve D).σ 0
        ((mapOfEnriched G).app (op ⦋0⦌) ((ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ A))) := by
  refine (mapOfEnriched_ofNerve G _).trans (Eq.trans ?_
    ((congrArg ((SimplicialNerve D).σ 0) (mapOfEnriched_ofNerve G _)).trans
      (SSet.σ_naturality_apply (ofNerve D) 0 _).symm).symm)
  refine congrArg _ (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact hg.trans ((underlying G).map_id _).symm

end CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : (DGAlgebra k) _⦋0⦌}

/-- Negation is the identity on algebras. -/
theorem underlying_negHom_eq_id (X : (moduleTuples k).Obj) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map (SemifreeTuple.negHom X) = 𝟙 _ := by
  apply (SimplicialCategory.homEquiv' _ _).injective
  rw [CoherentNerve.underlying_map]
  exact ((SimplicialCategory.homEquiv' _ _).apply_symm_apply _).trans rfl

/-- Around an edge of modules over one algebra, negation at its source and at its target agree in
the homotopy category. -/
theorem exists_natural_negEdges [Quasicategory (Mod R : SSet.{u + 1})]
    {a b : (Mod R : SSet.{u + 1}) _⦋0⦌} (h : Edge a b)
    (hfin : (moduleFamilyToNFin k).app _ h.edge.1 = NFin.σ 0 (NFin.pt.{u + 1} 1)) :
    ∃ (na : Edge a a) (nb : Edge b b), na.edge.1 = SemifreeTuple.negEdge (a.1.obj ⟨⟨0⟩⟩) ∧
      nb.edge.1 = SemifreeTuple.negEdge (b.1.obj ⟨⟨0⟩⟩) ∧
      Truncated.HomotopyCategory.homMk na.toTruncated ≫
          Truncated.HomotopyCategory.homMk h.toTruncated =
        Truncated.HomotopyCategory.homMk h.toTruncated ≫
          Truncated.HomotopyCategory.homMk nb.toTruncated := by
  let N := CoherentNerve.ofNerve (moduleTuples k).Obj
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : (moduleTuples k).Obj) (f : X ⟶ Y),
      h.edge.1 = N.app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ h.edge.1⟩
  have hsrc : a.1 = N.app (op ⦋0⦌) (ComposableArrows.mk₀ X) :=
    (congrArg Subtype.val h.src_eq).symm.trans ((congrArg ((moduleFamily k).δ 1) hf).trans
      (CoherentNerve.δ_one_ofNerve_mk₁ f))
  have htgt : b.1 = N.app (op ⦋0⦌) (ComposableArrows.mk₀ Y) :=
    (congrArg Subtype.val h.tgt_eq).symm.trans ((congrArg ((moduleFamily k).δ 0) hf).trans
      (CoherentNerve.δ_zero_ofNerve_mk₁ f))
  have ha : a.1.obj ⟨⟨0⟩⟩ = X := by rw [hsrc]; rfl
  have hb : b.1.obj ⟨⟨0⟩⟩ = Y := by rw [htgt]; rfl
  have hidx : ∀ (n : SimplexCategoryᵒᵖ) (j), ∃ i, fibre (f.1.app n).indexHom j = {i} := by
    have h₁ : ComposableArrows.mk₁ f ⋙ moduleTuplesToFinPtd k =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) := by
      refine ((CoherentNerve.toNerveApp_ofOrderFunctor
        (isConstantOnEdges_moduleTuplesToFinPtd k) 1 (ComposableArrows.mk₁ f)).symm.trans ?_).trans
          (nerve.σ₀_mk₀_eq (FinPtd.of.{u + 1} 1))
      exact (congrArg ((moduleFamilyToNFin k).app (op ⦋1⦌)) hf.symm).trans hfin
    let F : ComposableArrows FinPtd.{u + 1} 1 → Σ p q : ℕ, (Fin p → Option (Fin q)) := fun c =>
      ⟨(c.obj 0).card, (c.obj 1).card, c.map' 0 1⟩
    have h₂ : (⟨_, _, (f.1.app (op ⦋0⦌)).indexHom⟩ : Σ p q : ℕ, (Fin p → Option (Fin q))) =
        ⟨1, 1, some⟩ := congrArg F h₁
    intro n j
    have hn : (f.1.app n).indexHom = (f.1.app (op ⦋0⦌)).indexHom := by
      have := congrArg ModuleTuple.Hom.indexHom
        (f.1.naturality (SimplexCategory.const ⦋0⦌ n.unop 0).op)
      exact (Category.comp_id _).symm.trans (this.symm.trans (Category.id_comp _))
    have key : ∀ {p q : ℕ} (α : Fin p → Option (Fin q)),
        (⟨p, q, α⟩ : Σ p q : ℕ, (Fin p → Option (Fin q))) = ⟨1, 1, some⟩ →
          ∀ j, ∃ i, fibre α j = {i} := by
      intro p q α h
      cases h
      exact fun j => ⟨j, Finset.ext fun i => by simp [mem_fibre]⟩
    obtain ⟨i, hi⟩ := key _ h₂ j
    exact ⟨i, (congrArg (fun α => fibre α j) hn).trans hi⟩
  have key := SemifreeTuple.negHom_natural f hidx
  have hmem : ∀ {Z : (moduleTuples k).Obj} (v : (Mod R : SSet.{u + 1}) _⦋0⦌),
      v.1 = N.app (op ⦋0⦌) (ComposableArrows.mk₀ Z) →
        N.app (op ⦋1⦌) (ComposableArrows.mk₁ (SemifreeTuple.negHom Z)) ∈ (Mod R).obj _ := by
    intro Z v hv
    change (CoherentNerve.mapOfEnriched (moduleTuplesToAlgebras k)).app _
      ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (SemifreeTuple.negHom Z))) ∈ (SSet.Subcomplex.ofSimplex R).obj _
    rw [CoherentNerve.mapOfEnriched_mk₁_eq_σ _ _ (underlying_negHom_eq_id Z)]
    exact (SSet.Subcomplex.ofSimplex R).map (SimplexCategory.σ 0).op (hv ▸ v.2 :)
  let na : Edge a a := Edge.mk ⟨_, hmem a hsrc⟩
    (Subtype.ext ((CoherentNerve.δ_one_ofNerve_mk₁ _).trans hsrc.symm))
    (Subtype.ext ((CoherentNerve.δ_zero_ofNerve_mk₁ _).trans hsrc.symm))
  let nb : Edge b b := Edge.mk ⟨_, hmem b htgt⟩
    (Subtype.ext ((CoherentNerve.δ_one_ofNerve_mk₁ _).trans htgt.symm))
    (Subtype.ext ((CoherentNerve.δ_zero_ofNerve_mk₁ _).trans htgt.symm))
  refine ⟨na, nb, by rw [ha]; rfl, by rw [hb]; rfl, ?_⟩
  let T₁ := N.app (op ⦋2⦌) (ComposableArrows.mk₂ f (SemifreeTuple.negHom Y))
  let T₂ := N.app (op ⦋2⦌) (ComposableArrows.mk₂ (SemifreeTuple.negHom X) f)
  have hT₁ : T₁ ∈ (Mod R).obj _ := by
    change (CoherentNerve.mapOfEnriched (moduleTuplesToAlgebras k)).app _ T₁ ∈
      (SSet.Subcomplex.ofSimplex R).obj _
    rw [CoherentNerve.mapOfEnriched_triangle_right _ f _ (underlying_negHom_eq_id Y)]
    exact (SSet.Subcomplex.ofSimplex R).map (SimplexCategory.σ 1).op (hf ▸ h.edge.2 :)
  have hT₂ : T₂ ∈ (Mod R).obj _ := by
    change (CoherentNerve.mapOfEnriched (moduleTuplesToAlgebras k)).app _ T₂ ∈
      (SSet.Subcomplex.ofSimplex R).obj _
    rw [CoherentNerve.mapOfEnriched_triangle_left _ _ f (underlying_negHom_eq_id X)]
    exact (SSet.Subcomplex.ofSimplex R).map (SimplexCategory.σ 0).op (hf ▸ h.edge.2 :)
  let L : Edge a b := Edge.mk ⟨(moduleFamily k).δ 1 T₁,
      (Mod R).map (SimplexCategory.δ 1).op hT₁⟩
    (Subtype.ext (((congrArg ((moduleFamily k).δ 1) ((SSet.δ_naturality_apply N 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq _ _))))).trans
        ((CoherentNerve.δ_one_ofNerve_mk₁ _).trans hsrc.symm)))
    (Subtype.ext (((congrArg ((moduleFamily k).δ 0) ((SSet.δ_naturality_apply N 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq _ _))))).trans
        ((CoherentNerve.δ_zero_ofNerve_mk₁ _).trans htgt.symm)))
  have s₁ : Edge.CompStruct h nb L := Edge.CompStruct.mk ⟨T₁, hT₁⟩
    (Subtype.ext (((SSet.δ_naturality_apply N 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq _ _))).trans hf.symm))
    (Subtype.ext ((SSet.δ_naturality_apply N 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq _ _))))
    (Subtype.ext rfl)
  have s₂ : Edge.CompStruct na h L := Edge.CompStruct.mk ⟨T₂, hT₂⟩
    (Subtype.ext ((SSet.δ_naturality_apply N 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq _ _))))
    (Subtype.ext (((SSet.δ_naturality_apply N 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq _ _))).trans hf.symm))
    (Subtype.ext (((SSet.δ_naturality_apply N 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq _ _))).trans
        ((congrArg (fun φ => N.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) key).trans
          (((SSet.δ_naturality_apply N 1 _).symm.trans
            (congrArg _ (nerve.δ₁_mk₂_eq _ _))).symm))))
  exact (Truncated.HomotopyCategory.homMk_comp_homMk s₂.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk s₁.toTruncated).symm

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k}

/-- The modules over one algebra form a quasicategory. -/
theorem quasicategory_mod (R : (DGAlgebra k) _⦋0⦌) : Quasicategory (Mod R : SSet.{u + 1}) := by
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq R
  have := (isSymmetricMonoidal_modProj S).isCoCartesianFibration.1
  exact quasicategory_of_innerFibration (modProj (algebraVertex S))

/-- The family of modules of a sheaf is the family of all sheaves at it. -/
theorem sectionMap_eq_qcohFamily (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Y F = lift (𝟙 _) (SSet.const F) ≫ qcohFamily Y :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _) F

/-- A map of modules that carries one endomorphism to another carries its class of negation. -/
theorem nonempty_compStruct_transfer {C : SSet.{u + 1}} [Quasicategory C] {a b : C _⦋0⦌}
    (r : Edge a b) [IsIso (Truncated.HomotopyCategory.homMk r.toTruncated)] {ma na : Edge a a}
    {mb nb : Edge b b}
    (hm : Truncated.HomotopyCategory.homMk ma.toTruncated ≫
        Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk r.toTruncated ≫
        Truncated.HomotopyCategory.homMk mb.toTruncated)
    (hn : Truncated.HomotopyCategory.homMk na.toTruncated ≫
        Truncated.HomotopyCategory.homMk r.toTruncated =
      Truncated.HomotopyCategory.homMk r.toTruncated ≫
        Truncated.HomotopyCategory.homMk nb.toTruncated)
    (c : Edge.CompStruct ma (Edge.id a) na) : Nonempty (Edge.CompStruct mb (Edge.id b) nb) := by
  have hid : ∀ x : C _⦋0⦌, Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ :=
    fun x => Truncated.HomotopyCategory.homMk_id _
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  rw [hid, Category.comp_id] at hc
  refine (TwoCells.nonempty_compStruct_iff mb (Edge.id b) nb).2 ?_
  rw [hid, Category.comp_id, ← cancel_epi (Truncated.HomotopyCategory.homMk r.toTruncated),
    ← hm, ← hn, hc]

/-- A family of maps over an interval with equal ends carries an edge to a square. -/
theorem exists_square_of_eq_ends {Q C : SSet.{u + 1}} [Quasicategory C]
    (Ψ : (Δ[1] : SSet.{u + 1}) ⊗ Q ⟶ C) (ψ : Q ⟶ C)
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Q) ≫ Ψ = ψ)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Q) ≫ Ψ = ψ)
    {F G : Q _⦋0⦌} (h : Edge F G) (hi : Q.IsInvertibleEdge h.edge) :
    ∃ (ma : Edge (ψ.app _ F) (ψ.app _ F)) (mb : Edge (ψ.app _ G) (ψ.app _ G)),
      ma.edge = (lift (𝟙 Δ[1]) (SSet.const F) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) ∧
      mb.edge = (lift (𝟙 Δ[1]) (SSet.const G) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) ∧
      IsIso (Truncated.HomotopyCategory.homMk (h.map ψ).toTruncated) ∧
      Truncated.HomotopyCategory.homMk ma.toTruncated ≫
          Truncated.HomotopyCategory.homMk (h.map ψ).toTruncated =
        Truncated.HomotopyCategory.homMk (h.map ψ).toTruncated ≫
          Truncated.HomotopyCategory.homMk mb.toTruncated := by
  let i₀ : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i₁ : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let p : Edge i₀ i₁ := Edge.mk (SSet.yonedaEquiv (𝟙 _))
    (stdSimplex.objEquiv.injective (by ext (i : Fin 1); fin_cases i; rfl))
    (stdSimplex.objEquiv.injective (by ext (i : Fin 1); fin_cases i; rfl))
  have hend : ∀ (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (_ : lift (SSet.const i) (𝟙 Q) ≫ Ψ = ψ)
      (A : Q _⦋0⦌), Ψ.app _ (i, A) = ψ.app _ A := fun i hψ A => by
    rw [← hψ]
    exact congrArg (Ψ.app _) (Prod.ext (InfinityCat.const_app_zero i A).symm rfl)
  have hside : ∀ (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (_ : lift (SSet.const i) (𝟙 Q) ≫ Ψ = ψ),
      ((LocalizationExistence.pairEdge (Edge.id i) h).map Ψ).edge = (h.map ψ).edge :=
    fun i hψ => by
    rw [← hψ]
    exact congrArg (Ψ.app _) (Prod.ext (const_app_one i h.edge).symm rfl)
  let m : ∀ A, Edge (ψ.app _ A) (ψ.app _ A) := fun A =>
    Edge.mk ((LocalizationExistence.pairEdge p (Edge.id A)).map Ψ).edge
      (((LocalizationExistence.pairEdge p (Edge.id A)).map Ψ).src_eq.trans (hend i₀ h₀ A))
      (((LocalizationExistence.pairEdge p (Edge.id A)).map Ψ).tgt_eq.trans (hend i₁ h₁ A))
  have hm : ∀ A, (m A).edge =
      (lift (𝟙 Δ[1]) (SSet.const A) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := fun A =>
    congrArg (Ψ.app _) (Prod.ext rfl (const_app_one A (SSet.yonedaEquiv (𝟙 Δ[1]))).symm)
  refine ⟨m F, m G, hm F, hm G, ?_, ?_⟩
  · rw [← isInvertibleEdge_iff_isIso_homMk]
    obtain ⟨I⟩ := hi
    exact ⟨(I.map ψ).ofEq rfl⟩
  · exact HoCat.square_congr (LocalizationExistence.homMk_square Ψ p h) rfl (hside i₁ h₁)
      (hside i₀ h₀) rfl

/-- Along a loop over one algebra an edge of sheaves gives a square of modules over it. -/
theorem exists_loopSquare {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : Edge F G)
    (hi : (QCoh Y : SSet.{u + 1}).IsInvertibleEdge h.edge)
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (he₁ : (dgPoints Y : SSet.{u + 1}).δ 1 e = y) (he₀ : (dgPoints Y : SSet.{u + 1}).δ 0 e = y)
    {R : (DGAlgebra k) _⦋0⦌} (halg : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0 R) :
    ∃ (a b : (Mod R : SSet.{u + 1}) _⦋0⦌) (r : Edge a b) (ma : Edge a a) (mb : Edge b b),
      a.1 = (sectionMap Y F).app _ y ∧ b.1 = (sectionMap Y G).app _ y ∧
      ma.edge.1 = (sectionMap Y F).app _ e ∧ mb.edge.1 = (sectionMap Y G).app _ e ∧
      (moduleFamilyToNFin k).app _ r.edge.1 = NFin.σ 0 (NFin.pt.{u + 1} 1) ∧
      IsIso (Truncated.HomotopyCategory.homMk r.toTruncated) ∧
      Truncated.HomotopyCategory.homMk ma.toTruncated ≫
          Truncated.HomotopyCategory.homMk r.toTruncated =
        Truncated.HomotopyCategory.homMk r.toTruncated ≫
          Truncated.HomotopyCategory.homMk mb.toTruncated := by
  have := quasicategory_mod R
  have halgFam : qcohFamily Y ≫ moduleFamilyToAlgebra k = fst _ _ ≫ dgPoints.algebra Y := by
    have := qcohFamily_comp_proj Y =≫ fst _ _
    rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at this
  have hfinFam : qcohFamily Y ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have := qcohFamily_comp_proj Y =≫ snd _ _
    rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd,
      SSet.comp_const] at this
  have hconst : SSet.yonedaEquiv.symm ((DGAlgebra k).σ 0 R) =
      (SSet.const R : Δ[1] ⟶ DGAlgebra k) :=
    (Equiv.symm_apply_eq _).2
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map φ.op R) (Subsingleton.elim _ _))
  have hy : (dgPoints.algebra Y).app _ y = R := by
    rw [← he₁, SSet.δ_naturality_apply, halg]
    exact δ_comp_σ_succ_apply (0 : Fin 1) R
  let E : (Δ[1] : SSet.{u + 1}) ⟶ dgPoints Y := SSet.yonedaEquiv.symm e
  let Ψ : (Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ Mod R :=
    Subcomplex.lift (E ▷ _ ≫ qcohFamily Y) (range_le_fibre _ _ _ (by
      rw [Category.assoc, halgFam, whiskerRight_fst_assoc, SSet.yonedaEquiv_symm_comp, halg,
        hconst, SSet.comp_const]))
  let ψ : (QCoh Y : SSet.{u + 1}) ⟶ Mod R :=
    Subcomplex.lift (lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y) (range_le_fibre _ _ _ (by
      rw [Category.assoc, halgFam, lift_fst_assoc, SSet.const_comp, hy]))
  have hΨ : Ψ ≫ (Mod R).ι = E ▷ _ ≫ qcohFamily Y := Subcomplex.lift_ι _ _
  have hψ : ψ ≫ (Mod R).ι = lift (SSet.const y) (𝟙 _) ≫ qcohFamily Y := Subcomplex.lift_ι _ _
  have hend : ∀ i, E.app _ i = y → lift (SSet.const i) (𝟙 _) ≫ Ψ = ψ := fun i hi => by
    rw [← cancel_mono (Mod R).ι, Category.assoc, hΨ, hψ, lift_whiskerRight_assoc,
      SSet.const_comp, hi]
  obtain ⟨ma, mb, hma, hmb, hiso, hsq⟩ := exists_square_of_eq_ends Ψ ψ
    (hend _ ((yonedaEquiv_symm_app_zero e).trans he₁))
    (hend _ ((yonedaEquiv_symm_app_one e).trans he₀)) h hi
  have hval : ∀ A : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (ψ.app _ A).1 = (sectionMap Y A).app _ y := fun A => by
    rw [sectionMap_eq_qcohFamily]
    exact congrArg ((qcohFamily Y).app _) (Prod.ext (InfinityCat.const_app_zero y A)
      (InfinityCat.const_app_zero A y).symm)
  have hloop : ∀ A : (QCoh Y : SSet.{u + 1}) _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const A) ≫ Ψ ≫ (Mod R).ι =
      E ≫ sectionMap Y A := fun A => by
    rw [hΨ, lift_whiskerRight_assoc, Category.id_comp, sectionMap_eq_qcohFamily, comp_lift_assoc,
      Category.comp_id, SSet.comp_const]
  have hedge : ∀ A : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      ((lift (𝟙 Δ[1]) (SSet.const A) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))).1 =
        (sectionMap Y A).app _ e := fun A => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hloop A) (op ⦋1⦌)) _).trans
      (congrArg ((sectionMap Y A).app _) ?_)
    exact (SSet.yonedaEquiv_comp (𝟙 _) E).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp E)).trans (Equiv.apply_symm_apply _ e))
  refine ⟨_, _, h.map ψ, ma, mb, hval F, hval G, (congrArg Subtype.val hma).trans (hedge F),
    (congrArg Subtype.val hmb).trans (hedge G), ?_, hiso, hsq⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfinFam (op ⦋1⦌)) _).trans
    (const_app_one _ _)

/-- The modules of a sheaf are modules over the algebras of the points. -/
theorem sectionMap_comp_toAlgebra (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Y F ≫ moduleFamilyToAlgebra k = dgPoints.algebra Y := by
  have := qcohFamily_comp_proj Y =≫ fst _ _
  rw [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at this
  rw [sectionMap_eq_qcohFamily, Category.assoc, this, lift_fst_assoc, Category.id_comp]

/-- A loop that negates a sheaf lies over one algebra. -/
theorem IsNegatedBy.algebra_eq {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} (hF : IsNegatedBy Y F e) :
    (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)) := by
  obtain ⟨σ, hσ, h₂, -, -⟩ := hF
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσ
  refine (congrArg (fun f : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k => f.app _ e)
    (sectionMap_comp_toAlgebra F)).symm.trans ((congrArg _ h₂.symm).trans
      ((SSet.δ_naturality_apply _ 2 σ).trans ((congrArg ((DGAlgebra k).δ 2) hφ.symm).trans ?_)))
  refine (Functor.map_comp_apply (DGAlgebra k) φ.op (SimplexCategory.δ 2).op _).symm.trans ?_
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map r.op _) (Subsingleton.elim _ _)

/-- A sheaf with an invertible edge from one that a loop negates is negated by that loop. -/
theorem IsNegatedBy.of_isInvertibleEdge {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : Edge F G)
    (hi : (QCoh Y : SSet.{u + 1}).IsInvertibleEdge h.edge)
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e)
    (hF : IsNegatedBy Y F e) : IsNegatedBy Y G e := by
  have halg := hF.algebra_eq
  obtain ⟨σ, hσR, h₂, h₁, h₀⟩ := hF
  have := quasicategory_mod ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e))
  obtain ⟨a, b, r, ma, mb, ha, hb, hma, hmb, hfin, hiso, hm⟩ :=
    exists_loopSquare h hi rfl he halg
  obtain ⟨na, nb, hna, hnb, hn⟩ := exists_natural_negEdges r hfin
  obtain ⟨c⟩ := nonempty_compStruct_transfer r hm hn (Edge.CompStruct.mk ⟨σ, hσR⟩
    (Subtype.ext (h₂.trans hma.symm))
    (Subtype.ext (h₀.trans (congrArg _ ha.symm)))
    (Subtype.ext (h₁.trans ((congrArg (fun z : (moduleFamily k) _⦋0⦌ =>
      SemifreeTuple.negEdge (z.obj ⟨⟨0⟩⟩)) ha.symm).trans hna.symm))))
  exact ⟨c.simplex.1, c.simplex.2, (congrArg Subtype.val c.d₂).trans hmb,
    (congrArg Subtype.val c.d₁).trans (hnb.trans (congrArg (fun z : (moduleFamily k) _⦋0⦌ =>
      SemifreeTuple.negEdge (z.obj ⟨⟨0⟩⟩)) hb)),
    (congrArg Subtype.val c.d₀).trans (congrArg ((moduleFamily k).σ 0) hb)⟩

end Prestack

end DerivedGeometry
