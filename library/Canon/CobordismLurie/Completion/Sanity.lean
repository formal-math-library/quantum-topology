import Canon.Bordism.Higher.BordFrGamma.Sanity
import Canon.CobordismLurie.Completion
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.ToConstGamma
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Tests for completion of a `Γ`-object value by value

* In the universe of the bordisms the notion is the library's category of framed bordisms, and
  for a bundle it is the library's structured bordism category.
* Every value of a completion is complete, a completion of a symmetric monoidal complete object is
  one, a complete object is its own completion, completions
  are unique up to levelwise weak equivalence, and a completion stays one after a levelwise weak
  equivalence on the side of the source.
* The walking isomorphism is completed by the point and is no completion of itself, and the
  interval, whose levels are not Kan complexes, is completed by the point as well, so the
  replacement is needed.
* On values that are already n-fold Segal spaces it is completion value by value.
* What is completed must be Segal after replacement: the boundary of a triangle, with discrete
  levels, is not completed by the triangle, although it has the same objects and arrows.
* Completions exist for the framed points; two points are no completion of one point, and for
  `n ≥ 1` the bordisms are no completion of themselves.
-/

namespace CobordismLurie.CompletionSanity

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherBord Bundle

universe u

variable {n : ℕ}

/-- Every value of a completion is an `(∞, n)`-category. -/
theorem isCompleteNFoldSegal_obj {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B}
    (h : IsCompletionOfGamma k) (m : SegalGamma) : IsCompleteNFoldSegal (B.obj m) := by
  obtain ⟨P, j, i, -, -, hi⟩ := h
  exact (hi m).2.1

/-- A `Γ`-object is its own completion exactly when all its values are complete. -/
theorem id_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsCompletionOfGamma (𝟙 A) ↔ ∀ m, IsCompleteNFoldSegal (A.obj m) :=
  ⟨fun h => isCompleteNFoldSegal_obj h, fun h => ⟨A, 𝟙 A, 𝟙 A, Category.id_comp _,
    fun _ _ => isWeakEquivalence_id _, fun m => isCompletion_id_hom (h m)⟩⟩

/-- A levelwise weak equivalence of sources does not change the completions. -/
theorem of_levelwise_comp {A' A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (g : A' ⟶ A)
    (hg : ∀ m K, IsWeakEquivalence ((g.app m).app K)) {k : A ⟶ B} (h : IsCompletionOfGamma k) :
    IsCompletionOfGamma (g ≫ k) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := h
  exact ⟨P, g ≫ j, i, Category.assoc _ _ _, fun m K => (hg m K).comp (hj m K), hi⟩

/-- A completion of an object with complete values changes nothing: it is a weak homotopy
equivalence at every level. -/
theorem isWeakEquivalence_of_complete {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B}
    (h : IsCompletionOfGamma k) (hA : ∀ m, IsCompleteNFoldSegal (A.obj m)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((k.app m).app K) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := h
  exact (hi m).isWeakEquivalence_comp_app_of_isCompleteNFoldSegal (hj m)
    (i := 𝟙 (A.obj m)) (fun _ => isWeakEquivalence_id _) (hA m) K

/-- A completion of a symmetric monoidal `(∞, n)`-category is again one. -/
theorem isSymmetricMonoidalComplete_of_complete {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {k : A ⟶ B} (h : IsCompletionOfGamma k) (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete B := by
  have hB := isCompleteNFoldSegal_obj h
  have hk := isWeakEquivalence_of_complete h hA.2
  refine ⟨⟨fun m => (hB m).1, fun m K => IsWeakEquivalence.of_comp_left (hk m K) ?_⟩, hB⟩
  have hKan : SSet.KanComplex ((B.obj (1 : ℕ)).obj K) := (hB _).2.1 K.unop
  have e : (k.app m).app K ≫
      Limits.Pi.lift (fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app K) =
      Limits.Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map fun _ : Fin m => (k.app (1 : ℕ)).app K :=
    Limits.Pi.hom_ext _ _ fun β => by
      simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
      exact (NatTrans.congr_app (k.naturality (SegalGamma.segalMorphism m β)) K).symm
  rw [e]
  exact (hA.1.2 m K).comp
    (@isWeakEquivalence_pi_map_of_kanComplex_target _ _ _ (fun _ => hKan) _ fun _ => hk _ K)

/-- Completions are unique: a map between two completions of one `Γ`-object that commutes with
them is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_between {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B}
    {k' : A ⟶ B'} (h : IsCompletionOfGamma k) (h' : IsCompletionOfGamma k') (f : B ⟶ B')
    (hf : k ≫ f = k') (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((f.app m).app K) := by
  obtain ⟨_, _, _, rfl, hj, hi⟩ := h
  obtain ⟨_, _, _, rfl, hj', hi'⟩ := h'
  exact (hi m).isWeakEquivalence_app_of_comp_eq (hi' m) (hj m) (hj' m)
    (h := f.app m) (NatTrans.congr_app hf m) K

/-- On n-fold Segal values, `n ≥ 1`, it is completion value by value, as for symmetric monoidal
n-fold Segal spaces in the source. -/
theorem iff_forall_isCompletion {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : ∀ m, IsNFoldSegal (A.obj m)) (k : A ⟶ B) :
    IsCompletionOfGamma k ↔ ∀ m, IsCompletion (k.app m) := by
  refine ⟨?_, fun h => ⟨A, 𝟙 A, k, Category.id_comp _, fun _ _ => isWeakEquivalence_id _, h⟩⟩
  rintro ⟨P, j, i, rfl, hj, hi⟩ m
  exact (hi m).levelwise_comp (fun K => (hA m).1.kanComplex_obj 0 K.unop)
    (hi m).kanComplex_levels.1 (hj m)

/-- One point is no completion of two: completion keeps inequivalent objects apart. -/
theorem not_bool_to_point (n : ℕ) :
    ¬ IsCompletionOfGamma (toConstGamma
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const n (discrete.obj (ULift.{u} Bool) : SSet.{u})))
      (K := discrete.obj PUnit.{u + 1}) PUnit.unit) := fun h => by
  have hb := (isWeakEquivalence_of_complete h
    (fun _ => isCompleteNFoldSegal_const_of_kanComplex n _)
    (1 : ℕ) (op (zeroIndex n))).bijective_mapπ₀
  exact Bool.false_ne_true (congrArg ULift.down ((π₀DiscreteEquiv (ULift.{u} Bool)).symm.injective
    (hb.1 (a₁ := (π₀DiscreteEquiv _).symm ⟨false⟩) (a₂ := (π₀DiscreteEquiv _).symm ⟨true⟩) rfl)))

/-- For the framed bordisms this is the library's category of framed bordisms. -/
theorem iff_isFramedBordismCategory {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (k : PBordFrGamma n n ⟶ B) :
    IsCompletionOfGamma k ↔ IsFramedBordismCategory ((BordFrGammaSanity.liftIso n).hom ≫ k) := by
  constructor
  · rintro ⟨P, j, i, rfl, hj, hi⟩
    exact ⟨P, (BordFrGammaSanity.liftIso n).hom ≫ j, i, Category.assoc _ _ _, fun m K =>
      (isWeakEquivalence_of_isIso (((BordFrGammaSanity.liftIso n).hom.app m).app K)).comp
        (hj m K), hi⟩
  · rintro ⟨P, j, i, e, hj, hi⟩
    refine ⟨P, (BordFrGammaSanity.liftIso n).inv ≫ j, i, ?_, fun m K =>
      (isWeakEquivalence_of_isIso (((BordFrGammaSanity.liftIso n).inv.app m).app K)).comp
        (hj m K), hi⟩
    rw [Category.assoc, e, Iso.inv_hom_id_assoc]

/-- Out of structured bordisms a map is a completion exactly when it is the inclusion of one of
the library's structured bordism categories. -/
theorem iff_exists_bordStrGamma {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (k : PBordStrGamma F E n d ⟶ B) :
    IsCompletionOfGamma k ↔ ∃ G : BordStrGamma F E n d,
      (⟨G.obj, G.incl⟩ : Σ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d,
        PBordStrGamma F E n d ⟶ C) = ⟨B, k⟩ :=
  ⟨fun h => ⟨⟨B, k, h⟩, rfl⟩, fun ⟨G, e⟩ => by
    obtain ⟨C, i, hi⟩ := G
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    exact hi⟩

/-- For `n = 0` the framed bordisms have a completion. -/
theorem exists_framed_zero : ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0)
    (k : PBordFrGamma 0 0 ⟶ B), IsCompletionOfGamma k := by
  obtain ⟨B, k, hk⟩ := BordFrGammaSanity.exists_isFramedBordismCategory_zero.{0}
  refine ⟨B, (BordFrGammaSanity.liftIso 0).inv ≫ k, (iff_isFramedBordismCategory _).2 ?_⟩
  rwa [Iso.hom_inv_id_assoc]

/-- For `n ≥ 1` the framed bordisms are no completion of themselves. -/
theorem not_id_framed (n : ℕ) : ¬ IsCompletionOfGamma (𝟙 (PBordFrGamma (n + 1) (n + 1))) :=
  fun h => PBordFrGamma.not_isNFoldSegal (n + 1) n (isCompleteNFoldSegal_obj h (0 : ℕ)).1

/-- The walking isomorphism, with discrete levels, is completed by the point. -/
theorem codiscrete_bool_to_point :
    IsCompletionOfGamma ((Functor.const SegalGamma).map
      (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool))))) :=
  ⟨_, 𝟙 _, _, Category.id_comp _, fun _ _ => isWeakEquivalence_id _,
    fun _ => isCompletion_nerveMap_codiscrete_bool.1⟩

/-- The walking isomorphism is no completion of itself. -/
theorem not_id_codiscrete_bool :
    ¬ IsCompletionOfGamma
      (𝟙 ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool))))) :=
  fun h => isCompletion_nerveMap_codiscrete_bool.2
    (isCompletion_id_hom (isCompleteNFoldSegal_obj h (0 : ℕ)))

/-- The constant `Γ`-object at the interval is completed by the point, although its levels are not
Kan complexes, so that it is itself no fold Segal space for `n ≥ 1`. -/
theorem interval_to_point (n : ℕ) :
    IsCompletionOfGamma (toConstGamma
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})))
      (K := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  ⟨_, toConstGamma _ (K := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0), 𝟙 _, Category.comp_id _,
    fun _ _ => by
      have e : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) =
          SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      show IsWeakEquivalence (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0])
      rw [e]
      exact isWeakEquivalence_stdSimplex_one_from,
    fun _ => isCompletion_id_hom (isCompleteNFoldSegal_const_point n)⟩

/-- Two points are no completion of one: the second is equivalent to no image. -/
theorem not_point_to_bool (n : ℕ) :
    ¬ IsCompletionOfGamma (toConstGamma
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u})))
      (K := discrete.obj (ULift.{u} Bool)) ⟨false⟩) := by
  rintro ⟨P, j, i, e, hj, hi⟩
  obtain ⟨q, hq⟩ := (hi (1 : ℕ)).2.2.surjective_quot_map (Quot.mk _ ⟨true⟩)
  induction q using Quot.ind with | _ x => ?_
  obtain ⟨a, ha⟩ := (hj (1 : ℕ) (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective a
  let χ := fun y : (NUpleSimplicialSpace.const n (discrete.obj (ULift.{u} Bool) :
    SSet.{u})).Obj => y
  have h1 : Quot.mk (IsEquivalentObj (P.obj (1 : ℕ))) (objMap (j.app (1 : ℕ)) z) = Quot.mk _ x :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj (P.obj (1 : ℕ))) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  have h2 : Quot.mk (IsEquivalentObj _) (objMap ((j ≫ i).app (1 : ℕ)) z) = Quot.mk _ ⟨true⟩ :=
    (congrArg (Quot.map (objMap (i.app (1 : ℕ))) fun _ _ e => IsEquivalentObj.map _ e) h1).trans hq
  rw [e] at h2
  exact Bool.false_ne_true (congrArg ULift.down (congrArg
    (Quot.lift χ fun _ _ e => eq_of_isEquivalentObj_const_discrete e) h2))

/-- The boundary of a triangle, with discrete levels, is no fold Segal space up to levelwise
weak equivalence, so it is not completed by the triangle, whose objects and arrows are the same. -/
theorem not_boundary_to_triangle :
    ¬ IsCompletionOfGamma ((Functor.const SegalGamma).map (discreteSpace.map
      ((SSet.boundary.{u} 2).ι ≫ (SSet.stdSimplex.isoNerve 2).hom))) := by
  rintro ⟨P, j, i, -, hj, hi⟩
  have h := (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff
    (X := (SSet.boundary.{u} 2).toSSet ⋙ discrete)).1 ((isNFoldSegal_iff_of_levelwise
      (j.app (1 : ℕ)) (fun _ => discrete_kanComplex _)
      (hi (1 : ℕ)).kanComplex_levels.1 (hj (1 : ℕ))).2 (hi (1 : ℕ)).1)
  have := (isSegalSpace_comp_discrete_iff_isStrictSegal _).1 h
  let e : Fin 2 → (SSet.boundary.{u} 2).toSSet _⦋1⦌ := fun k =>
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfSucc k),
      (SSet.boundary_obj_eq_univ 1 2).symm ▸ Set.mem_univ _⟩
  obtain ⟨⟨x, hx⟩, ⟨hl, hr⟩, -⟩ := existsUnique_glue_of_strictSegal
    (SSet.StrictSegal.ofIsStrictSegal _) 1 1 (e 0) (e 1)
    (Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)))
  refine hx fun k => ⟨k, ?_⟩
  have hl' : ∀ l : Fin 2, _ := fun l =>
    DFunLike.congr_fun (congrArg SSet.stdSimplex.asOrderHom (congrArg Subtype.val hl)) l
  have hr' : ∀ l : Fin 2, _ := fun l =>
    DFunLike.congr_fun (congrArg SSet.stdSimplex.asOrderHom (congrArg Subtype.val hr)) l
  fin_cases k
  · exact hl' 0
  · exact hl' 1
  · exact hr' 1

end CobordismLurie.CompletionSanity
