import Canon.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad
import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet.ModuleOperadSanity

/-- Every edge is coCartesian over an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- A vertex lies in a full simplicial subset iff it satisfies the predicate. -/
theorem mem_fullSubcomplex_zero {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  constructor
  · intro h; simpa using h (𝟙 _)
  · intro h f
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf
    simpa using h

/-- The vertex of `Fun(Δ¹, X)` named by an edge. -/
noncomputable def arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- `arrowVertex` is a section of `edgeOfArrowVertex`. -/
theorem edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (arrowVertex e) = e := by
  simp [edgeOfArrowVertex, arrowVertex]

/-- A simplex map applied to a simplex, through the Yoneda bijection. -/
theorem yonedaEquiv_symm_app {X Y : SSet.{u}} (F : X ⟶ Y) {n : SimplexCategory}
    (x : X.obj (op n)) : yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := by
  rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Simplices of a pullback are determined by their two projections. -/
theorem pullback_obj_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategory}
    {z z' : (pullback f g).obj (op n)}
    (h₁ : (pullback.fst f g).app _ z = (pullback.fst f g).app _ z')
    (h₂ : (pullback.snd f g).app _ z = (pullback.snd f g).app _ z') : z = z' :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app, h₁])
    (by rw [← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app, h₂]))

/-- A full simplicial subset is the largest simplicial subset whose vertices satisfy the
predicate. -/
theorem fullSubcomplex_eq_largestWith {X : SSet.{u}} (S : X _⦋0⦌ → Prop) :
    fullSubcomplex X S = Subcomplex.largestWith X 0 S :=
  le_antisymm (le_sSup fun _ hs => mem_fullSubcomplex_zero.1 hs)
    (sSup_le fun A hA _ _ hσ f => hA _ (A.map f.op hσ))

/-- `IsSemiInertArrow` is `IsSemiInertOver` of `…Algebra.Bimodule.Basic`. -/
theorem isSemiInertArrow_eq {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    IsSemiInertArrow pO = IsSemiInertOver pO := rfl

/-- `fiberwiseSections` is `dependentSections` of `…Algebra.Bimodule.Basic`. -/
theorem fiberwiseSections_eq {C B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) :
    fiberwiseSections π r q = dependentSections π r q := rfl

/-- `fiberwiseSections.preserving` is `dependentSections.inertPreserving`. -/
theorem fiberwiseSections_preserving_eq {C B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S)
    (q : C ⟶ S) (IY : Y _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) :
    fiberwiseSections.preserving π r q IY IC = dependentSections.inertPreserving π r q IY IC :=
  fullSubcomplex_eq_largestWith _

/-- `semiInertArrowCategory` is `modOperadSemiInertArrows` (`…Algebra.Bimodule.Basic`). -/
theorem semiInertArrowCategory_eq {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    semiInertArrowCategory pO = modOperadSemiInertArrows pO :=
  rfl

open Classical in
/-- The family over `x` with value `r y` wherever it is defined, a simplex of
`Fun_B(-, S)` over `x` for `q = 𝟙 S`. -/
noncomputable def idSection {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S)
    {n : SimplexCategoryᵒᵖ} (x : B.obj n) : (fiberwiseSections π r (𝟙 S)).obj n :=
  ⟨(x, fun _ a y => if B.map a.op x = π.app _ y then some (r.app _ y) else none),
    fun k a y => by by_cases h : B.map a.op x = π.app _ y <;> simp [h],
    fun k j b a y c h => by
      dsimp only at h ⊢
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        subst h
        have e : B.map (b ≫ a).op x = π.app _ (Y.map b.op y) := by
          rw [op_comp, Functor.map_comp_apply, hx, NatTrans.naturality_apply]
        rw [if_pos e, NatTrans.naturality_apply]
      · rw [if_neg hx] at h; exact absurd h (by simp),
    fun k a y c h => by
      dsimp only at h
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h; exact h.symm
      · rw [if_neg hx] at h; exact absurd h (by simp)⟩

/-- For `q = 𝟙 S`, a simplex of `fiberwiseSections` is determined by its image in `B`. -/
theorem fiberwiseSections_id_injective {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S)
    (n : SimplexCategoryᵒᵖ) (m m' : (fiberwiseSections π r (𝟙 S)).obj n) (h : m.1.1 = m'.1.1) :
    m = m' := by
  refine Subtype.ext (Prod.ext h ?_)
  funext k a y
  by_cases hs : (m.1.2 k a y).isSome
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    have hs' : (m'.1.2 k a y).isSome :=
      (m'.2.1 k a y).2 (by rw [← h]; exact (m.2.1 k a y).1 hs)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs'
    rw [hc, hc']
    exact congrArg some ((m.2.2.2 k a y c hc).trans (m'.2.2.2 k a y c' hc').symm)
  · have hs' : ¬ (m'.1.2 k a y).isSome := fun h' =>
      hs ((m.2.1 k a y).2 (by rw [h]; exact (m'.2.1 k a y).1 h'))
    rw [Option.not_isSome_iff_eq_none] at hs hs'
    rw [hs, hs']

/-- For `q = 𝟙 S`, the projection `fiberwiseSections π r (𝟙 S) → B` is an isomorphism. -/
theorem isIso_proj_id {B S Y : SSet.{u}} (π : Y ⟶ B) (r : Y ⟶ S) :
    IsIso (fiberwiseSections.proj π r (𝟙 S)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact ⟨fun m m' h => fiberwiseSections_id_injective π r n m m' h,
    fun x => ⟨idSection π r x, rfl⟩⟩

/-- The identity of `⟨1⟩` (`fold 1`) is not a null arrow of `N(Fin∗)`. -/
theorem not_mem_nullArrows_of_fold_one
    (v : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌)
    (hv : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _ v) =
      finStarEdge (FinPointed.fold 1)) :
    v ∉ (nullArrows (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
  intro h
  have h1 := mem_fullSubcomplex_zero.1 h
  have h2 : ∀ i, (finStarEdge.{u} (FinPointed.fold 1)).down.hom.hom.toFun i = none := by
    rw [← hv]; exact h1
  exact Option.some_ne_none _ (h2 (some (0 : Fin 1)))

/-- The map `⟨0⟩ → ⟨1⟩` of `N(Fin∗)` is a null semi-inert arrow, a vertex of `K⁰_{Comm}`. -/
theorem exists_nullArrows_zero_to_one :
    ∃ v : (nullArrows (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋0⦌,
      edgeOfArrowVertex ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _
        ((nullArrows (𝟙 finPointedNerve.{u})).ι.app _ v)) =
        finStarEdge (FinPointed.ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1))) := by
  have hK : arrowVertex (finStarEdge.{u} (FinPointed.ofPartial
      (Fin.elim0 : Fin 0 → Option (Fin 1)))) ∈
      (semiInertArrowCategory (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := by
    refine mem_fullSubcomplex_zero.2 ?_
    rw [edgeOfArrowVertex_arrowVertex]
    refine ⟨?_, fun τ _ _ hin => ⟨hin, isCocartesianEdge_id _⟩⟩
    intro j i i' hi _
    rcases i with _ | ⟨k, hk⟩
    · exact (Option.some_ne_none j (show (none : Option _) = some j from hi).symm).elim
    · exact (Nat.not_lt_zero _ hk).elim
  refine ⟨⟨⟨_, hK⟩, mem_fullSubcomplex_zero.2 ?_⟩, edgeOfArrowVertex_arrowVertex _⟩
  show ∀ i, (edgeOfArrowVertex (arrowVertex (finStarEdge.{u} (FinPointed.ofPartial
    (Fin.elim0 : Fin 0 → Option (Fin 1)))))).down.hom.hom.toFun i = none
  rw [edgeOfArrowVertex_arrowVertex]
  rintro (_ | ⟨k, hk⟩)
  · rfl
  · exact (Nat.not_lt_zero _ hk).elim

/-- A vertex of `Alg~_{/O}(C)` over `Y` is defined at each null arrow out of `Y`, with value over
its target. -/
theorem algObjectsTilde_value {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (m : (algObjectsTilde pO q) _⦋0⦌) (y : (nullArrows pO : SSet.{u}) _⦋0⦌)
    (hy : (nullArrows.eval pO 0).app _ y = m.1.1) :
    ∃ c, m.1.2 ⦋0⦌ (𝟙 _) y = some c ∧ q.app _ c = (nullArrows.eval pO 1).app _ y := by
  have h1 : (m.1.2 ⦋0⦌ (𝟙 _) y).isSome :=
    (m.2.1 ⦋0⦌ (𝟙 _) y).2 (by simp only [op_id, Functor.map_id_apply]; exact hy.symm)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h1
  exact ⟨c, hc, m.2.2.2 _ _ _ _ hc⟩

/-- A vertex of `Alg_{/O}(C)` carries inert edges of `K⁰_O` to inert edges. -/
theorem algObjects_inert {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (m : (algObjectsTilde pO q) _⦋0⦌) (hm : m ∈ (algObjects pO q).obj (op ⦋0⦌))
    (a : ⦋1⦌ ⟶ ⦋0⦌) (y : (nullArrows pO : SSet.{u}) _⦋1⦌) (c : C _⦋1⦌)
    (hy : semiInertArrowCategory.IsInert pO ((nullArrows pO).ι.app _ y))
    (hc : m.1.2 ⦋1⦌ a y = some c) : IsInertOver (q ≫ pO) c :=
  by unfold algObjects fiberwiseSections.preserving at hm
     exact mem_fullSubcomplex_zero.1 hm a y c hy hc

/-- A vertex of `Mod~^O(C)^⊗` over `Y` is defined at each semi-inert arrow out of `Y`, with
value over its target. -/
theorem modObjectsTilde_value {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (m : (modObjectsTilde pO q) _⦋0⦌) (y : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌)
    (hy : (semiInertArrowCategory.eval pO 0).app _ y = m.1.1) :
    ∃ c, m.1.2 ⦋0⦌ (𝟙 _) y = some c ∧ q.app _ c = (semiInertArrowCategory.eval pO 1).app _ y := by
  have h1 : (m.1.2 ⦋0⦌ (𝟙 _) y).isSome :=
    (m.2.1 ⦋0⦌ (𝟙 _) y).2 (by simp only [op_id, Functor.map_id_apply]; exact hy.symm)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h1
  exact ⟨c, hc, m.2.2.2 _ _ _ _ hc⟩

/-- A vertex of `Mod^O(C)^⊗` carries inert edges of `K_O` to inert edges. -/
theorem modObjects_inert {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (m : (modObjectsTilde pO q) _⦋0⦌) (hm : m ∈ (modObjects pO q).obj (op ⦋0⦌))
    (a : ⦋1⦌ ⟶ ⦋0⦌) (y : (semiInertArrowCategory pO : SSet.{u}) _⦋1⦌) (c : C _⦋1⦌)
    (hy : semiInertArrowCategory.IsInert pO y) (hc : m.1.2 ⦋1⦌ a y = some c) :
    IsInertOver (q ≫ pO) c := by
  unfold modObjects fiberwiseSections.preserving at hm
  exact mem_fullSubcomplex_zero.1 hm a y c hy hc

/-- Test (strict half): for `C^⊗ = O^⊗`, `Mod~^O(O)^⊗ → O^⊗` is injective on simplices. -/
theorem modObjectsTilde_id_injective {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (n : SimplexCategoryᵒᵖ) (m m' : (modObjectsTilde pO (𝟙 O)).obj n) (h : m.1.1 = m'.1.1) :
    m = m' := by
  refine Subtype.ext (Prod.ext h ?_)
  funext k a y
  by_cases hs : (m.1.2 k a y).isSome
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    have hs' : (m'.1.2 k a y).isSome :=
      (m'.2.1 k a y).2 (by rw [← h]; exact (m.2.1 k a y).1 hs)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs'
    rw [hc, hc']
    exact congrArg some ((m.2.2.2 k a y c hc).trans (m'.2.2.2 k a y c' hc').symm)
  · have hs' : ¬ (m'.1.2 k a y).isSome := fun h' =>
      hs ((m.2.1 k a y).2 (by rw [h]; exact (m'.2.1 k a y).1 h'))
    rw [Option.not_isSome_iff_eq_none] at hs hs'
    rw [hs, hs']

/-- For `C^⊗ = O^⊗`, `Alg~_{/O}(O) → O^⊗` is an isomorphism. -/
theorem isIso_algObjectsTilde_proj_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    IsIso (fiberwiseSections.proj _ _ (𝟙 O) : algObjectsTilde pO (𝟙 O) ⟶ O) :=
  isIso_proj_id _ _

/-- With `C^⊗` empty, no vertex of `Alg~_{/O}(C)` lies over the source of a null semi-inert
arrow. -/
theorem algObjectsTilde_proj_ne_of_isEmpty {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) (hC : IsEmpty (C _⦋0⦌)) (y : (nullArrows pO : SSet.{u}) _⦋0⦌)
    (m : (algObjectsTilde pO q) _⦋0⦌) :
    (fiberwiseSections.proj _ _ q).app _ m ≠ (nullArrows.eval pO 0).app _ y := fun hy => by
  obtain ⟨c, -, -⟩ := algObjectsTilde_value pO q m y hy.symm
  exact hC.elim c

/-- For `C^⊗ = O^⊗`, `Mod~^O(O)^⊗ → O^⊗` is an isomorphism. -/
theorem isIso_modObjectsTilde_proj_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    IsIso (fiberwiseSections.proj _ _ (𝟙 O) : modObjectsTilde pO (𝟙 O) ⟶ O) :=
  isIso_proj_id _ _

/-- For `C^⊗ = O^⊗`, every simplex of `Mod~^O(O)^⊗` lies in `Mod^O(O)^⊗`. -/
theorem modObjects_id_eq_top {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    modObjects pO (𝟙 O) = ⊤ := by
  refine eq_top_iff.2 fun n m _ f a y c hy hc => ?_
  have hc' : c = (semiInertArrowCategory.eval pO 1).app _ y :=
    ((modObjectsTilde pO (𝟙 O)).map f.op m).2.2.2 _ _ _ _ hc
  rw [hc', Category.id_comp]
  exact hy.2

/-- The identity of `O^⊗`, a vertex of `Fun_{O^⊗}(O^⊗, O^⊗)`. -/
noncomputable def idFunctorVertex (O : SSet.{u}) : (relativeFunctorSpace (𝟙 O) (𝟙 O)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst O Δ[0])) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.comp_id,
      ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]))

theorem toHom_idFunctorVertex (O : SSet.{u}) :
    relativeFunctorSpace.toHom (idFunctorVertex O) = 𝟙 O := by
  rw [relativeFunctorSpace.toHom, homOfVertex, idFunctorVertex, ← yonedaEquiv_comp,
    pullback.lift_fst, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, lift_fst]

/-- Test (existence of the unit algebra): `𝟙 : O^⊗ → O^⊗` is a vertex of `Alg_O(O)`. -/
theorem exists_algSections_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) :
    ∃ A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌, relativeFunctorSpace.toHom A.1 = 𝟙 O := by
  refine ⟨⟨idFunctorVertex O, ?_⟩, toHom_idFunctorVertex O⟩
  change _ ∈ (Subcomplex.largestWith _ 0 _).obj _
  rw [← fullSubcomplex_eq_largestWith]
  refine mem_fullSubcomplex_zero.2 fun e he => ?_
  rw [toHom_idFunctorVertex, Category.id_comp]
  exact he

/-- Non-instance: with `C^⊗` empty and `O^⊗` nonempty there is no `O`-algebra. -/
theorem isEmpty_algSections {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (hC : IsEmpty (C _⦋0⦌)) (x : O _⦋0⦌) : IsEmpty ((algSections pO q : SSet.{u}) _⦋0⦌) :=
  ⟨fun A => hC.elim ((relativeFunctorSpace.toHom A.1).app _ x)⟩

/-- `Mod^O_A(C)^⊗ → O^⊗`. -/
noncomputable def modObjectsOverProj {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (A : (algSections pO q : SSet.{u}) _⦋0⦌) : modObjectsOver pO q A ⟶ O :=
  pullback.fst _ _ ≫ (modObjectsOperad pO q).ι ≫ fst _ _ ≫ (modObjects pO q).ι ≫
    fiberwiseSections.proj _ _ q

/-- The pairs `(M, A)` of `Mod^O(O)^⊗ ⊗ Alg_O(O)` whose second component is (degenerate at) `A`. -/
noncomputable def idAlgebraPairs {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) :
    ((modObjects pO (𝟙 O) : SSet.{u}) ⊗ (algSections pO (𝟙 O) : SSet.{u})).Subcomplex where
  obj n := {s | ∃ t, s.2 = (const (X := Δ[0]) A).app n t}
  map g _ := fun ⟨t, ht⟩ => ⟨Δ[0].map g t,
    (congrArg ((algSections pO (𝟙 O) : SSet.{u}).map g) ht).trans
      (NatTrans.naturality_apply (const A) g t).symm⟩

/-- For the identity algebra, `A ∘ pr : O^⊗ × Δⁿ → O^⊗` is the projection. -/
theorem uncurry_const_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O)
    {n : SimplexCategory} (t : (Δ[0] : SSet.{u}).obj (op n)) :
    uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _
      ((algSections pO (𝟙 O)).ι.app _ ((const (X := Δ[0]) A).app _ t)))) = fst O _ := by
  have hu : uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _ A.1)) = fst O Δ[0] := by
    have h1 : fst O Δ[0] ≫ lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.id_comp (uncurry _), ← h1, Category.assoc]
    change fst O Δ[0] ≫ relativeFunctorSpace.toHom A.1 = _
    rw [hA, Category.comp_id]
  have e : yonedaEquiv.symm A ≫ (algSections pO (𝟙 O)).ι ≫ algSections.toFun (𝟙 O) =
      yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _ A.1) := by
    rw [← Category.assoc, ← yonedaEquiv_symm_app, ← yonedaEquiv_symm_app]; rfl
  rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, yonedaEquiv_symm_app, ← yonedaEquiv_symm_zero,
    Category.assoc, Category.assoc, e, uncurry_natural_left, hu, whiskerLeft_fst]

theorem idAlgebraPairs_le {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O) :
    idAlgebraPairs pO A ≤ modObjectsOperad pO (𝟙 O) :=
  le_sSup fun n s ⟨t, ht⟩ k a y c _ hc => by
    change c = (uncurry (yonedaEquiv.symm ((algSections.toFun (𝟙 O)).app _
      ((algSections pO (𝟙 O)).ι.app _ s.2)))).app _ _
    rw [ht, uncurry_const_id pO A hA]
    exact s.1.1.2.2.2 k a y c hc

/-- Test (HA 3.3.3.8): for `C^⊗ = O^⊗` and `A` the identity algebra,
`Mod^O_A(O)^⊗ → O^⊗` is an isomorphism. -/
theorem isIso_modObjectsOverProj_id {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (A : (algSections pO (𝟙 O) : SSet.{u}) _⦋0⦌) (hA : relativeFunctorSpace.toHom A.1 = 𝟙 O) :
    IsIso (modObjectsOverProj pO (𝟙 O) A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro z z' h
    have hw (z : (modObjectsOver pO (𝟙 O) A).obj n) := congrArg (fun f => f.app n z)
      (pullback.condition (f := (modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (g := const A))
    have hsnd : (pullback.snd ((modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (const A)).app n z =
        (pullback.snd ((modObjectsOperad pO (𝟙 O)).ι ≫ snd _ _) (const A)).app n z' :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    refine pullback_obj_ext ?_ hsnd
    have h2 := (hw z).trans (Eq.trans (congrArg (fun w => (const A : Δ[0] ⟶ _).app n w) hsnd)
      (hw z').symm)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact modObjectsTilde_id_injective pO n _ _ h
    · exact h2
  · intro x
    let t : (Δ[0] : SSet.{u}).obj n := yonedaEquiv (stdSimplex.isTerminalObj₀.from _)
    let s : (modObjectsOperad pO (𝟙 O) : SSet.{u}).obj n :=
      ⟨(⟨idSection _ _ x, by rw [modObjects_id_eq_top]; trivial⟩, (const A).app n t),
        idAlgebraPairs_le pO A hA n ⟨t, rfl⟩⟩
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm s) (stdSimplex.isTerminalObj₀.from _)
      (yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl))), ?_⟩
    rw [modObjectsOverProj, NatTrans.comp_app_apply, ← yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply]
    rfl

/-- On a vertex `(M, A)` of `Mod^O(C)^⊗` (HA 3.3.3.8), `M` at a null arrow `y` is `A(e₁ y)`. -/
theorem modObjectsOperad_null {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (s : ((modObjects pO q : SSet.{u}) ⊗ (algSections pO q : SSet.{u})) _⦋0⦌)
    (hs : s ∈ (modObjectsOperad pO q).obj (op ⦋0⦌))
    (y : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌)
    (hy : y ∈ (nullArrows pO).obj (op ⦋0⦌)) (c : C _⦋0⦌) (hc : s.1.1.1.2 ⦋0⦌ (𝟙 _) y = some c) :
    c = (uncurry (yonedaEquiv.symm ((algSections.toFun q).app _ s.2.1))).app _
      ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm (𝟙 _)) := by
  rw [modObjectsOperad, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := hs
  exact hT _ s hsT ⦋0⦌ (𝟙 _) y c hy hc

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` (inert, not active) is not in `B ⊆ N(Fin∗)_{/⟨1⟩}`. -/
theorem not_mem_activeOverSlice_proj
    (v : (fiber (evalArrow finPointedNerve.{u} 1) (finStarVertex 1)) _⦋0⦌)
    (hv : edgeOfArrowVertex ((pullback.fst (evalArrow _ 1)
      (const (X := Δ[0]) (finStarVertex.{u} 1))).app _ v) = finStarEdge (FinPointed.proj 2 0)) :
    v ∉ (activeOverSlice (𝟙 finPointedNerve.{u}) (finStarVertex 1)).obj (op ⦋0⦌) := by
  intro h
  have h2 : FinPointed.IsActive (finStarEdge.{u} (FinPointed.proj 2 0)).down.hom := by
    rw [← hv]; exact mem_fullSubcomplex_zero.1 h
  exact Option.some_ne_none _ (h2 (some (1 : Fin 2)) rfl)

/-- The fold map `⟨2⟩ → ⟨1⟩` (active) is in `B ⊆ N(Fin∗)_{/⟨1⟩}`. -/
theorem mem_activeOverSlice_fold
    (v : (fiber (evalArrow finPointedNerve.{u} 1) (finStarVertex 1)) _⦋0⦌)
    (hv : edgeOfArrowVertex ((pullback.fst (evalArrow _ 1)
      (const (X := Δ[0]) (finStarVertex.{u} 1))).app _ v) = finStarEdge (FinPointed.fold 2)) :
    v ∈ (activeOverSlice (𝟙 finPointedNerve.{u}) (finStarVertex 1)).obj (op ⦋0⦌) := by
  have h2 : FinPointed.IsActive (finStarEdge.{u} (FinPointed.fold 2)).down.hom := by
    rintro (_ | i) hi
    · rfl
    · exact absurd hi (Option.some_ne_none _)
  refine mem_fullSubcomplex_zero.2 ?_
  show FinPointed.IsActive (edgeOfArrowVertex
    ((pullback.fst (evalArrow _ 1) (const (X := Δ[0]) (finStarVertex.{u} 1))).app _ v)).down.hom
  rw [hv]
  exact h2

/-- Non-instance: nothing reflects onto the empty subcategory of a nonempty `X`. -/
theorem isEmpty_reflector_bot {X : SSet.{u}} (x : X _⦋0⦌) :
    IsEmpty (⊥ : X.Subcomplex).Reflector :=
  ⟨fun L => by simpa using (L.toHom.app _ x).2⟩

/-- An arrow whose apex component is `ρ¹ : ⟨2⟩ → ⟨1⟩` (not active) is not in `A[σ]'_{/Z'}`. -/
theorem not_mem_activeTarget_of_apex (σ : (Λ[2, 0] : SSet.{u}) ⟶ finPointedNerve.{u})
    (Z : (spanUnderSlice σ) _⦋0⦌) (v : (fiber (evalArrow (spanUnderSlice σ) 1) Z) _⦋0⦌)
    (hv : (spanUnderSlice.apex σ).app _ (edgeOfArrowVertex ((pullback.fst (evalArrow _ 1)
      (const (X := Δ[0]) Z)).app _ v)) = finStarEdge (FinPointed.proj 2 0)) :
    v ∉ (activeTargetSubcategory (𝟙 finPointedNerve.{u}) σ Z).obj (op ⦋0⦌) := by
  intro h
  have h2 : FinPointed.IsActive (finStarEdge.{u} (FinPointed.proj 2 0)).down.hom := by
    rw [← hv]; exact (mem_fullSubcomplex_zero.1 h).2
  exact Option.some_ne_none _ (h2 (some (1 : Fin 2)) rfl)

section ConeEdge

open AugmentedSimplexCategory MonoidalCategory.ExternalProduct

/-- The face of a join simplex `(x, y)` opposite the right part lies in the left factor. -/
lemma presheafJoin_map_inl (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (Augmented.presheafJoin.obj (X, Y)).map (inl a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (Augmented.presheafJoinInl X Y (Y.map (WithInitial.starInitial.to b).op y)).app (op a) x := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    ((𝟙 (op a), (WithInitial.starInitial.to b).op) : (op a, op b) ⟶ (op a, 𝟙_ _))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [Augmented.presheafJoinInl] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- The face of a join simplex `(x, y)` opposite the left part lies in the right factor. -/
lemma presheafJoin_map_inr (X Y : AugmentedSimplexCategoryᵒᵖ ⥤ Type u)
    (a b : AugmentedSimplexCategory) (x : X.obj (op a)) (y : Y.obj (op b)) :
    (Augmented.presheafJoin.obj (X, Y)).map (inr a b).op
      (((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y))).app (op a, op b)
        ((x, y) : X.obj (op a) × Y.obj (op b))) =
    (Augmented.presheafJoinInr X Y (X.map (WithInitial.starInitial.to a).op x)).app (op b) y := by
  have h := NatTrans.naturality_apply
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app ((externalProductBifunctor _ _ _).obj (X, Y)))
    (((WithInitial.starInitial.to a).op, 𝟙 (op b)) : (op a, op b) ⟶ (𝟙_ _, op b))
    ((x, y) : X.obj (op a) × Y.obj (op b))
  dsimp [Augmented.presheafJoinInr] at h ⊢
  simp only [CategoryTheory.Functor.map_id] at h
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  rfl

/-- `d¹ : Δ⁰ → Δ¹` is the left summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_one_eq_inl : inclusion.map (SimplexCategory.δ (1 : Fin 2)) =
    inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inl' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inl'_eval]
  rfl

/-- `d⁰ : Δ⁰ → Δ¹` is the right summand inclusion of `⦋0⦌ ⊕ ⦋0⦌`. -/
lemma δ_zero_eq_inr : inclusion.map (SimplexCategory.δ (0 : Fin 2)) =
    inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
  change WithInitial.down _ = inr' ⦋0⦌ ⦋0⦌
  ext i : 3
  fin_cases i
  rw [inr'_eval]
  rfl

/-- Every vertex of `K` is joined to the cone point of `K^⊲` by an edge (any universe). -/
theorem rightCone_edge_to_point (K : SSet.{u}) (v : K _⦋0⦌) :
    ∃ ε : (rightCone K) _⦋1⦌, (rightCone K).δ 1 ε = (rightConeIncl.app K).app _ v ∧
      (rightCone K).δ 0 ε = yonedaEquiv (rightConePoint.app K) := by
  refine ⟨((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
    (trivAugmentationPresheaf K, trivAugmentationPresheaf Δ[0]))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌))
      ((v, yonedaEquiv (𝟙 _)) : K _⦋0⦌ × Δ[0] _⦋0⦌), ?_, ?_⟩
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf Δ[0])).map (inclusion.map (SimplexCategory.δ 1)).op _ = _
    rw [δ_one_eq_inl]
    refine (presheafJoin_map_inl (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) v (yonedaEquiv (𝟙 Δ[0]))).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInl (trivAugmentationPresheaf K)
      (trivAugmentationPresheaf Δ[0]) p).app (op (WithInitial.of ⦋0⦌)) v)
      (Subsingleton.elim _ _)
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf K,
      trivAugmentationPresheaf Δ[0])).map (inclusion.map (SimplexCategory.δ 0)).op _ = _
    rw [δ_zero_eq_inr]
    refine (presheafJoin_map_inr (trivAugmentationPresheaf K) (trivAugmentationPresheaf Δ[0])
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) v (yonedaEquiv (𝟙 Δ[0]))).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInr (trivAugmentationPresheaf K)
      (trivAugmentationPresheaf Δ[0]) p).app (op (WithInitial.of ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0])))
      (Subsingleton.elim _ _)

/-- The cone point of `K^◁` is joined to every vertex of `K` by an edge (any universe). -/
theorem leftCone_edge_from_point (K : SSet.{u}) (v : K _⦋0⦌) :
    ∃ ε : (leftCone K) _⦋1⦌, (leftCone K).δ 1 ε = yonedaEquiv (leftConePoint.app K) ∧
      (leftCone K).δ 0 ε = (leftConeIncl.app K).app _ v := by
  refine ⟨((tensor _).lanUnit.app ((externalProductBifunctor _ _ _).obj
    (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf K))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋0⦌))
      ((yonedaEquiv (𝟙 _), v) : Δ[0] _⦋0⦌ × K _⦋0⦌), ?_, ?_⟩
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 1)).op _ = _
    rw [δ_one_eq_inl]
    refine (presheafJoin_map_inl (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInl (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPresheaf K) p).app (op (WithInitial.of ⦋0⦌)) (yonedaEquiv (𝟙 Δ[0])))
      (Subsingleton.elim _ _)
  · change (Augmented.presheafJoin.obj (trivAugmentationPresheaf Δ[0],
      trivAugmentationPresheaf K)).map (inclusion.map (SimplexCategory.δ 0)).op _ = _
    rw [δ_zero_eq_inr]
    refine (presheafJoin_map_inr (trivAugmentationPresheaf Δ[0]) (trivAugmentationPresheaf K)
      (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) v).trans ?_
    exact congrArg (fun p ↦ (Augmented.presheafJoinInr (trivAugmentationPresheaf Δ[0])
      (trivAugmentationPresheaf K) p).app (op (WithInitial.of ⦋0⦌)) v)
      (Subsingleton.elim _ _)

end ConeEdge

/-- The edge `ε` of `(Λ²₀)^⊲` from the horn vertex `1` (`Y`) to the cone point (`Y''`) exists, so
the semi-inertness clause of `A[σ]'_{/Z'}` is not vacuous. -/
theorem exists_rightCone_horn_edge :
    ∃ ε : (rightCone (Λ[2, 0] : SSet.{u})) _⦋1⦌,
      (rightCone _).δ 1 ε = (rightConeIncl.app _).app _ (horn.const 0 0 1 _) ∧
      (rightCone _).δ 0 ε = yonedaEquiv (rightConePoint.app _ : Δ[0] ⟶ rightCone _) :=
  rightCone_edge_to_point _ _

/-- An arrow whose source square has `Y → Y''` the fold map (not semi-inert) is not in
`A[σ]'_{/Z'}`. -/
theorem not_mem_activeTarget_of_fold (σ : (Λ[2, 0] : SSet.{u}) ⟶ finPointedNerve.{u})
    (Z : (spanUnderSlice σ) _⦋0⦌) (v : (fiber (evalArrow (spanUnderSlice σ) 1) Z) _⦋0⦌)
    (hv : ∀ ε : (rightCone (Λ[2, 0] : SSet.{u})) _⦋1⦌,
      (rightCone _).δ 1 ε = (rightConeIncl.app _).app _ (horn.const 0 0 1 _) →
      (rightCone _).δ 0 ε = yonedaEquiv (rightConePoint.app _ : Δ[0] ⟶ rightCone _) →
      (homOfVertex ((spanUnderSlice.diagram σ).app _ ((spanUnderSlice σ).δ 1
        (edgeOfArrowVertex ((pullback.fst (evalArrow _ 1) (const (X := Δ[0]) Z)).app _ v))))).app
          _ ε = finStarEdge (FinPointed.fold 2)) :
    v ∉ (activeTargetSubcategory (𝟙 finPointedNerve.{u}) σ Z).obj (op ⦋0⦌) := by
  obtain ⟨ε, h1, h0⟩ := exists_rightCone_horn_edge.{u}
  intro h
  have h2 : FinPointed.idle (finStarEdge.{u} (FinPointed.fold 2)).down.hom := by
    rw [← hv ε h1 h0]; exact ((mem_fullSubcomplex_zero.1 h).1 ε h1 h0).1
  exact absurd (h2 (0 : Fin 1) (some (0 : Fin 2)) (some (1 : Fin 2)) rfl rfl) (by decide)

/-- The identity arrow at a `Z` whose edge `Y → Y''` is semi-inert is in `A[σ]'_{/Z'}`. -/
theorem mem_activeTarget_id (σ : (Λ[2, 0] : SSet.{u}) ⟶ finPointedNerve.{u})
    (Z : (spanUnderSlice σ) _⦋0⦌)
    (hZ : ∀ ε : (rightCone (Λ[2, 0] : SSet.{u})) _⦋1⦌,
      (rightCone _).δ 1 ε = (rightConeIncl.app _).app _ (horn.const 0 0 1 _) →
      (rightCone _).δ 0 ε = yonedaEquiv (rightConePoint.app _ : Δ[0] ⟶ rightCone _) →
      IsSemiInertArrow (𝟙 finPointedNerve.{u})
        ((homOfVertex ((spanUnderSlice.diagram σ).app _ Z)).app _ ε))
    (v : (fiber (evalArrow (spanUnderSlice σ) 1) Z) _⦋0⦌)
    (hv : edgeOfArrowVertex ((pullback.fst (evalArrow _ 1) (const (X := Δ[0]) Z)).app _ v) =
      (spanUnderSlice σ).σ 0 Z) :
    v ∈ (activeTargetSubcategory (𝟙 finPointedNerve.{u}) σ Z).obj (op ⦋0⦌) := by
  have key (w : finPointedNerve.{u} _⦋0⦌) :
      FinPointed.IsActive (finPointedNerve.{u}.σ 0 w).down.hom := by
    have h (F : Fin 1 ⥤ FinPointed) (a b : Fin 1) (g : a ⟶ b) : FinPointed.IsActive (F.map g) := by
      obtain rfl : a = b := Subsingleton.elim _ _
      rw [Subsingleton.elim g (𝟙 a), F.map_id]
      exact fun _ h => h
    exact h (ULift.down w) _ _ _
  refine mem_fullSubcomplex_zero.2 ?_
  dsimp only
  rw [hv, show (spanUnderSlice σ).δ 1 ((spanUnderSlice σ).σ 0 Z) = Z from
    SSet.δ_comp_σ_succ_apply (0 : Fin 1) Z]
  refine ⟨hZ, ?_⟩
  rw [show (spanUnderSlice.apex σ).app _ ((spanUnderSlice σ).σ 0 Z) =
    finPointedNerve.{u}.σ 0 ((spanUnderSlice.apex σ).app _ Z) from
      SSet.σ_naturality_apply (spanUnderSlice.apex σ) (0 : Fin 1) Z]
  exact key _

/-- The fold map `⟨2⟩ → ⟨1⟩` (active, not inert, not degenerate) is not marked in `P`. -/
theorem fold_not_mem_markedEdges :
    finStarEdge.{u} (FinPointed.fold 2) ∉
      (inertSquarePattern (𝟙 finPointedNerve.{u})).markedEdges := by
  rintro (⟨hin, -⟩ | hd)
  · have hin' : ∀ j : Fin 1, ∃! i : Option (Fin 2), (FinPointed.fold 2).hom.toFun i = some j :=
      hin
    obtain ⟨i, -, huniq⟩ := hin' 0
    exact absurd ((huniq (some 0) rfl).trans (huniq (some 1) rfl).symm) (by decide)
  · have hd' : finStarEdge.{u} (FinPointed.fold 2) ∈ finPointedNerve.{u}.degenerate (0 + 1) := hd
    rw [degenerate_eq_iUnion_range_σ] at hd'
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hd'
    fin_cases i
    have e1 : (finStarEdge.{u} (FinPointed.fold 2)).down.left =
        (finStarEdge.{u} (FinPointed.fold 2)).down.right := by
      rw [← hy]; rfl
    exact absurd (show (2 : ℕ) = 1 from e1) (by decide)

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` (inert) is marked in `P`. -/
theorem proj_mem_markedEdges :
    finStarEdge.{u} (FinPointed.proj 2 0) ∈
      (inertSquarePattern (𝟙 finPointedNerve.{u})).markedEdges := by
  refine Or.inl ⟨?_, isCocartesianEdge_id _⟩
  change ∀ j : Fin 1, ∃! i : Option (Fin 2), (FinPointed.proj 2 0).hom.toFun i = some j
  intro j
  fin_cases j
  refine ⟨some 0, by decide, ?_⟩
  rintro (_ | k) hk
  · exact absurd hk (by decide)
  · fin_cases k
    · rfl
    · exact absurd hk (by decide)

/-- The constant square at `⟨1⟩` (all four maps `id_⟨1⟩`) is a pushout square:
`⟨1⟩° ⊔_{⟨1⟩°} ⟨1⟩° ≅ ⟨1⟩°`. -/
theorem isPushoutInertSquare_const_one :
    IsPushoutInertSquare (const (finStarVertex.{u} 1) :
      leftCone (Λ[2, 2] : SSet.{u}) ⟶ finPointedNerve.{u}) := by
  intro i
  have hall (ε : (leftCone (Λ[2, 2] : SSet.{u})) _⦋1⦌) :
      ∃ j : Fin ((const (finStarVertex.{u} 1)).app _ ε).down.left, j.1 = i.1 ∧
        ((const (finStarVertex.{u} 1)).app _ ε).down.hom.hom.toFun (some j) ≠ none :=
    ⟨⟨0, Nat.one_pos⟩, (Nat.lt_one_iff.1 i.2).symm, Option.some_ne_none _⟩
  obtain ⟨ε, h1, h0⟩ := leftCone_edge_from_point.{u} (Λ[2, 2] : SSet.{u}) (horn.const 0 2 0 _)
  exact ⟨⟨ε, ⟨h1, _, h0⟩, hall ε⟩, fun _ _ _ _ _ _ _ ε _ => hall ε⟩

/-- Non-instance: a square with cone point `⟨1⟩` and every horn vertex at `⟨0⟩` is not a pushout
square (`⟨0⟩° ⊔_{⟨0⟩°} ⟨0⟩° = ∅ ≇ ⟨1⟩°`: the point of `⟨1⟩°` survives along no edge). -/
theorem not_isPushoutInertSquare_of_zero
    (s : leftCone (Λ[2, 2] : SSet.{u}) ⟶ finPointedNerve.{u})
    (hc : s.app _ (yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{u}) : Δ[0] ⟶ leftCone _)) =
      finStarVertex 1)
    (hv : ∀ v : (Λ[2, 2] : SSet.{u}) _⦋0⦌,
      s.app _ ((leftConeIncl.app (Λ[2, 2] : SSet.{u})).app _ v) = finStarVertex 0) :
    ¬ IsPushoutInertSquare s := by
  intro h
  have hl : (s.app _ (yonedaEquiv (leftConePoint.app (Λ[2, 2] : SSet.{u}) :
      Δ[0] ⟶ leftCone _))).down.left = (1 : ℕ) := congrArg (fun x => x.down.left) hc
  obtain ⟨ε, ⟨-, v, hε⟩, j, -, hj⟩ := (h (Fin.cast hl.symm 0)).1
  have hr : (s.app _ ε).down.right = (0 : ℕ) :=
    congrArg (fun x => x.down.left) ((δ_naturality_apply s 0 ε).symm.trans (hε ▸ hv v))
  obtain ⟨k, -⟩ := Option.ne_none_iff_exists'.1 hj
  exact (Fin.cast hr k).elim0

/-- Non-instance (`M'`): over `N(Fin∗)`, an edge of `K_{Comm}` whose `e₁`-image is the fold map
`⟨2⟩ → ⟨1⟩` (not inert, not degenerate) is not in `M'`. -/
theorem not_mem_inertMarking_of_fold
    (α : (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) _⦋1⦌)
    (hα : (semiInertArrowCategory.eval (𝟙 finPointedNerve.{u}) 1).app _ α =
      finStarEdge (FinPointed.fold 2)) :
    α ∉ semiInertArrowCategory.inertMarking (𝟙 finPointedNerve.{u}) := fun h =>
  fold_not_mem_markedEdges.{u} (hα ▸ h.elim (fun h => Or.inl h.2)
    fun h => Or.inr (degenerate_app_apply h _))

/-- `γ(X, 0)` has target `X` (Remark 3.4.1.2: `γ(X, 0) = (0 → X)`). -/
theorem pointingMap_target_zero {O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}}
    (γ : PointingMap pO) (x : O _⦋0⦌) :
    (semiInertArrowCategory.eval pO 1).app _
      (γ.toHom.app _ (x, (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌))) = x :=
  congrArg (fun f => f.app (op ⦋0⦌) (x, (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌))) γ.eval_one

/-- Non-instance: with no object over `⟨0⟩`, there is no `γ`. -/
theorem isEmpty_pointingMap {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌)
    (h : ∀ y : O _⦋0⦌, pO.app _ y ≠ finStarVertex 0) : IsEmpty (PointingMap pO) :=
  ⟨fun γ => h _ (γ.source_zero x)⟩

/-- The empty ∞-operad `Δ⁰ ↦ ⟨0⟩` admits a `γ`. -/
theorem nonempty_pointingMap_point :
    Nonempty (PointingMap
      (yonedaEquiv.symm (finStarVertex.{u} 0) : Δ[0] ⟶ finPointedNerve.{u})) := by
  have hs : ∀ n (a b : (Δ[0] : SSet.{u}).obj n), a = b :=
    fun n a b => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hp : ∀ z : (Δ[0] : SSet.{u}) _⦋0⦌,
      (yonedaEquiv.symm (finStarVertex.{u} 0) : Δ[0] ⟶ finPointedNerve.{u}).app _ z =
        finStarVertex 0 := fun z => by
    rw [hs _ z (yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hS : ∀ v, IsSemiInertArrow (yonedaEquiv.symm (finStarVertex.{u} 0)) (edgeOfArrowVertex v) :=
    fun v => ⟨fun j => Fin.elim0 j, fun τ _ h _ => by
      rwa [hs _ ((Δ[0] : SSet.{u}).δ 1 τ) ((Δ[0] : SSet.{u}).δ 0 τ)]⟩
  exact ⟨{
    toHom := Subcomplex.lift (curry (snd Δ[1] _ ≫ fst Δ[0] Δ[1])) fun n σ _ => fun _ => hS _
    eval_one := stdSimplex.isTerminalObj₀.hom_ext _ _
    at_one := uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    source_zero := fun x => hp _ }⟩

end SSet.ModuleOperadSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad

/-- The vertex `i` of `Δ[1]`. -/
abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- The path spaces of a terminal simplicial set are terminal. -/
def isTerminalHomSpace {X : SSet.{u}} (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (hX.isTerminalObj (ihom Δ[1]) X) SSet.stdSimplex.isTerminalObj₀ hX hX

/-- A map to the point from a terminal simplicial set is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (a : X _⦋0⦌) :
    IsHomInitial X a :=
  fun b => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX a b)

/-- A map into a standard simplex is determined by its values on vertices. -/
theorem hom_ext_stdSimplex {Y : SSet.{u}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply SSet.stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => s 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- The vertices `(vtx i, w)` of `Δ[1] × W`. -/
theorem vertex_prod_eq {W : SSet.{u}} (i : Fin 2) (w : W _⦋0⦌) :
    ((vtx i, w) : ((Δ[1] : SSet.{u}) ⊗ W) _⦋0⦌) = (lift (const (vtx i)) (𝟙 W)).app _ w := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun k => ?_) rfl
  fin_cases k
  rfl

/-- Evaluating a family of edges at a vertex of `Δ¹`. -/
theorem comp_eval {W X : SSet.{u}} (g : W ⟶ (ihom Δ[1]).obj X) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The constant map to `Δ[1]` at `vtx i`, on a vertex. -/
theorem const_app_vtx {X : SSet.{u}} (i : Fin 2) (x : X _⦋0⦌) :
    (const (vtx i) : X ⟶ Δ[1]).app _ x = vtx i :=
  SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- The pointwise maximum `Δ[1] × Δ[1] → Δ[1]` (the nerve of `max : [1] × [1] → [1]`). -/
def maxMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p => SSet.stdSimplex.objMk
    ⟨fun i => max (SSet.stdSimplex.asOrderHom p.1 i) (SSet.stdSimplex.asOrderHom p.2 i),
      fun _ _ h => max_le_max ((SSet.stdSimplex.asOrderHom p.1).monotone h)
        ((SSet.stdSimplex.asOrderHom p.2).monotone h)⟩
  naturality _ _ _ := rfl

/-- `maxMap` on a vertex. -/
theorem maxMap_app_vtx (i j : Fin 2) :
    maxMap.{u}.app _ ((vtx i, vtx j) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) = vtx (max i j) :=
  SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- `maxMap` on a pair of maps, on a vertex. -/
theorem lift_maxMap_app {W : SSet.{u}} (a b : W ⟶ Δ[1]) (w : W _⦋0⦌) (i j : Fin 2)
    (ha : a.app _ w = vtx i) (hb : b.app _ w = vtx j) :
    (lift a b ≫ maxMap).app _ w = vtx (max i j) := by
  change maxMap.app _ (a.app _ w, b.app _ w) = _
  rw [ha, hb, maxMap_app_vtx]

/-- Every vertex of `Δ[1]` is `vtx i`. -/
theorem exists_vtx (y : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ i, y = vtx i :=
  ⟨SSet.stdSimplex.obj₀Equiv y, (Equiv.symm_apply_apply _ _).symm⟩

/-- `max(t, 1) = 1`. -/
theorem lift_const_one_maxMap {W : SSet.{u}} (a : W ⟶ Δ[1]) :
    lift a (const (vtx 1)) ≫ maxMap = const (vtx 1) := by
  refine hom_ext_stdSimplex fun w => ?_
  obtain ⟨i, hi⟩ := exists_vtx (a.app _ w)
  rw [lift_maxMap_app a _ w i 1 hi (const_app_vtx _ _), const_app_vtx]
  fin_cases i <;> rfl

/-- `max(1, t) = 1`. -/
theorem lift_one_const_maxMap {W : SSet.{u}} (a : W ⟶ Δ[1]) :
    lift (const (vtx 1)) a ≫ maxMap = const (vtx 1) := by
  refine hom_ext_stdSimplex fun w => ?_
  obtain ⟨i, hi⟩ := exists_vtx (a.app _ w)
  rw [lift_maxMap_app _ a w 1 i (const_app_vtx _ _) hi, const_app_vtx]
  fin_cases i <;> rfl

/-- `max(0, t) = t`. -/
theorem lift_zero_const_maxMap {W : SSet.{u}} (a : W ⟶ Δ[1]) :
    lift (const (vtx 0)) a ≫ maxMap = a := by
  refine hom_ext_stdSimplex fun w => ?_
  obtain ⟨i, hi⟩ := exists_vtx (a.app _ w)
  rw [lift_maxMap_app _ a w 0 i (const_app_vtx _ _) hi, hi]
  fin_cases i <;> rfl

/-- `max(t, 0) = t`. -/
theorem lift_const_zero_maxMap {W : SSet.{u}} (a : W ⟶ Δ[1]) :
    lift a (const (vtx 0)) ≫ maxMap = a := by
  refine hom_ext_stdSimplex fun w => ?_
  obtain ⟨i, hi⟩ := exists_vtx (a.app _ w)
  rw [lift_maxMap_app a _ w i 0 hi (const_app_vtx _ _), hi]
  fin_cases i <;> rfl

/-- The full subcategory `{1} ⊆ Δ¹` on the final vertex. -/
def finalVertex : (Δ[1] : SSet.{u}).Subcomplex :=
  fullSubcomplex _ fun v => v = vtx 1

/-- The reflector `L : Δ¹ → {1}`, constant at `1`. -/
def toFinalVertex : (Δ[1] : SSet.{u}) ⟶ (finalVertex : SSet.{u}) :=
  Subcomplex.lift (const (vtx 1)) (by
    rintro _ _ ⟨y, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact const_app_vtx _ _)

/-- The slice of arrows `x → b`, `b ∈ {1}`, of `Δ¹` (as in `Subcomplex.Reflector.unit_initial`). -/
abbrev finalSlice (x : (Δ[1] : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  (fullSubcomplex (fiber (evalArrow (Δ[1] : SSet.{u}) 0) x) fun w =>
    (evalArrow Δ[1] 1).app _ ((pullback.fst (evalArrow Δ[1] 0) (const (X := Δ[0]) x)).app _ w) ∈
      (finalVertex : (Δ[1] : SSet.{u}).Subcomplex).obj _ : SSet.{u})

/-- On a map into the slice, evaluation at `1` is constant at `1`. -/
theorem finalSlice_eval_one {x : (Δ[1] : SSet.{u}) _⦋0⦌} {W : SSet.{u}} (k : W ⟶ finalSlice x)
    (w : W _⦋0⦌) :
    (k ≫ Subcomplex.ι _ ≫ pullback.fst _ _ ≫ evalArrow Δ[1] 1).app _ w = vtx 1 := by
  have h := (k.app _ w).2
  have h1 := ModuleOperadSanity.mem_fullSubcomplex_zero.1 h
  exact (ModuleOperadSanity.mem_fullSubcomplex_zero (S := fun v => v = vtx 1)).1 h1

/-- Any two maps into the slice agree. -/
theorem finalSlice_hom_ext {x : (Δ[1] : SSet.{u}) _⦋0⦌} {W : SSet.{u}}
    (g h : W ⟶ finalSlice x) : g = h := by
  rw [← cancel_mono (Subcomplex.ι _)]
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply hom_ext_stdSimplex
  rintro ⟨p, w₀⟩
  obtain ⟨i, rfl⟩ := exists_vtx p
  rw [vertex_prod_eq]
  have key : ∀ k : W ⟶ finalSlice x, (lift (const (vtx i)) (𝟙 W) ≫
      uncurry (k ≫ Subcomplex.ι _ ≫ pullback.fst (evalArrow Δ[1] 0) (const (X := Δ[0]) x))) =
      k ≫ Subcomplex.ι _ ≫ pullback.fst _ _ ≫ evalArrow Δ[1] i := by
    intro k
    rw [← comp_eval]
    rfl
  change (lift (const (vtx i)) (𝟙 W) ≫ uncurry (g ≫ Subcomplex.ι _ ≫ pullback.fst _ _)).app _ w₀ =
    (lift (const (vtx i)) (𝟙 W) ≫ uncurry (h ≫ Subcomplex.ι _ ≫ pullback.fst _ _)).app _ w₀
  rw [key g, key h]
  fin_cases i
  · have e : ∀ k : W ⟶ finalSlice x,
        k ≫ Subcomplex.ι _ ≫ pullback.fst _ _ ≫ evalArrow Δ[1] 0 =
          k ≫ Subcomplex.ι _ ≫ pullback.snd _ _ ≫ const x := fun k => by
      rw [pullback.condition]
    have t : g ≫ Subcomplex.ι _ ≫ pullback.snd (evalArrow Δ[1] 0) (const (X := Δ[0]) x) =
        h ≫ Subcomplex.ι _ ≫ pullback.snd _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    calc _ = (g ≫ Subcomplex.ι _ ≫ pullback.snd _ _ ≫ const x).app _ w₀ :=
          congrArg (fun φ => φ.app _ w₀) (e g)
      _ = (h ≫ Subcomplex.ι _ ≫ pullback.snd _ _ ≫ const x).app _ w₀ :=
          congrArg (fun φ : W ⟶ Δ[0] => (φ ≫ const x).app _ w₀) t
      _ = _ := (congrArg (fun φ => φ.app _ w₀) (e h)).symm
  · exact (finalSlice_eval_one g w₀).trans (finalSlice_eval_one h w₀).symm

/-- Each slice `finalSlice x` is a point: a terminal simplicial set. -/
def isTerminalFinalSlice (x : (Δ[1] : SSet.{u}) _⦋0⦌) (w : (finalSlice x) _⦋0⦌) :
    IsTerminal (finalSlice x) :=
  IsTerminal.ofUniqueHom (fun _ => const w) fun _ _ => finalSlice_hom_ext _ _

/-- **Model.** The reflection of `Δ¹ = N([1])` onto its final vertex `{1}`: `L` constant at `1`,
unit `η(x, t) = max(x, t)` (so `η_x : x → 1`), each `η_x` initial among the arrows `x → 1`. -/
def finalVertexReflector : (finalVertex : (Δ[1] : SSet.{u}).Subcomplex).Reflector where
  toHom := toFinalVertex
  unit := maxMap
  unit_zero := by
    rw [show (lift (𝟙 _) (const (SSet.stdSimplex.obj₀Equiv.symm 0)) : (Δ[1] : SSet.{u}) ⟶ _) =
      lift (𝟙 _) (const (vtx 0)) from rfl, lift_const_zero_maxMap]
  unit_one := by
    exact lift_const_one_maxMap _
  unit_initial x w _ := isHomInitial_of_isTerminal (isTerminalFinalSlice x w) w

/-- The size of `Φ(⟨n⟩, u)`: `0` at `u = 0`, `n` at `u = 1`. -/
def zob (n : ℕ) (u : Fin 2) : ℕ := if u = 0 then 0 else n

theorem zob_le (n : ℕ) (u : Fin 2) : zob n u ≤ n := by
  unfold zob; split_ifs <;> omega

/-- Reindexing `⟨m⟩ → ⟨n⟩`, keeping the elements `< n` and sending the others to `∗`. -/
def rdx {m : ℕ} (n : ℕ) (a : Option (Fin m)) : Option (Fin n) :=
  a.bind fun k => if h : k.val < n then some ⟨k.val, h⟩ else none

theorem rdx_self {n : ℕ} (a : Option (Fin n)) : rdx n a = a := by
  cases a with
  | none => rfl
  | some k => simp [rdx]

theorem rdx_rdx {m n : ℕ} (h : m ≤ n) (a : Option (Fin m)) : rdx m (rdx n a) = a := by
  cases a with
  | none => rfl
  | some k => simp [rdx, show k.val < n from lt_of_lt_of_le k.2 h]

theorem rdx_eq_some {m n : ℕ} {a : Option (Fin m)} {j : Fin n} (h : rdx n a = some j) :
    ∃ k : Fin m, a = some k ∧ k.val = j.val := by
  cases a with
  | none => exact absurd h (by simp [rdx])
  | some k =>
    refine ⟨k, rfl, ?_⟩
    simp only [rdx, Option.bind_some] at h
    split_ifs at h with hk
    · exact congrArg Fin.val (Option.some_injective _ h)

theorem eq_none_of_zob_zero {n : ℕ} (a : Option (Fin (zob n 0))) : a = none := by
  cases a with
  | none => rfl
  | some k => exact absurd k.2 (by simp [zob])

/-- `Φ : Fin∗ × [1] → Fin∗`, `Φ(X, 0) = ⟨0⟩`, `Φ(X, 1) = X`, `Φ(f, 0 ≤ 1)` the zero map. -/
def Φ : CategoryTheory.FinPointed × Fin 2 ⥤ CategoryTheory.FinPointed where
  obj p := CategoryTheory.FinPointed.of (zob p.1 p.2)
  map {p q} f := InducedCategory.homMk
    ⟨fun a => rdx (zob q.1 q.2) (f.1.hom.toFun (rdx p.1 a)), by
      simp only [rdx, Option.bind_none]
      exact congrArg (rdx _) f.1.hom.map_point⟩
  map_id p := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
    exact rdx_rdx (zob_le _ _) a
  map_comp {p q r} f g := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
    obtain ⟨q1, q2⟩ := q
    change rdx _ (g.1.hom.toFun (f.1.hom.toFun (rdx p.1 a))) =
      rdx _ (g.1.hom.toFun (rdx q1 (rdx (zob q1 q2) (f.1.hom.toFun (rdx p.1 a)))))
    fin_cases q2
    · obtain ⟨p1, p2⟩ := p
      have hp : p2 = 0 := le_antisymm (leOfHom f.2) (Fin.zero_le _)
      subst hp
      rw [eq_none_of_zob_zero a]
      simp only [rdx, Option.bind_none]
      rw [f.1.hom.map_point]
      rfl
    · change _ = rdx _ (g.1.hom.toFun (rdx q1 (rdx q1 _)))
      rw [rdx_self, rdx_self]

theorem idle_Φ_map {p q : CategoryTheory.FinPointed × Fin 2} (f : p ⟶ q)
    (hf : CategoryTheory.FinPointed.idle f.1) : CategoryTheory.FinPointed.idle (Φ.map f) := by
  intro j a a' ha ha'
  obtain ⟨k, hk, hkj⟩ := rdx_eq_some ha
  obtain ⟨k', hk', hkj'⟩ := rdx_eq_some ha'
  have hkk : k = k' := Fin.ext (hkj.trans hkj'.symm)
  subst hkk
  have := hf k _ _ hk hk'
  have h2 := congrArg (rdx (zob p.1 p.2)) this
  exact (rdx_rdx (m := zob p.1 p.2) (zob_le _ _) a).symm.trans
    (h2.trans (rdx_rdx (zob_le _ _) a'))

/-- `Ψ : N(Fin∗) × Δ¹ → N(Fin∗)`, the nerve of `Φ`. -/
def Ψ : finPointedNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} where
  app _ := ↾fun p =>
    ULift.up ((p.1.down.prod' (SSet.stdSimplex.asOrderHom p.2).monotone.functor) ⋙ Φ)
  naturality _ _ _ := rfl

theorem eqToHom_toFun {m n : CategoryTheory.FinPointed} (h : m = n) (a : Option (Fin m)) :
    (eqToHom h).hom.toFun a = rdx n a := by
  subst h
  exact (rdx_self a).symm

theorem comp_toFun {l m n : CategoryTheory.FinPointed} (f : l ⟶ m) (g : m ⟶ n)
    (a : Option (Fin l)) : (f ≫ g).hom.toFun a = g.hom.toFun (f.hom.toFun a) := rfl

theorem lift_const_one_Ψ : lift (𝟙 _) (const (vtx 1)) ≫ Ψ.{u} = 𝟙 finPointedNerve.{u} := by
  ext n x
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_)
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
  change rdx (x.down.obj j) ((x.down.map f).hom.toFun (rdx (x.down.obj i) a)) = _
  erw [comp_toFun, comp_toFun, eqToHom_toFun, eqToHom_toFun]
  rfl

theorem Ψ_app_zero (x : finPointedNerve.{u} _⦋0⦌) :
    Ψ.{u}.app _ ((x, vtx 0) : (finPointedNerve.{u} ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) =
      finStarVertex 0 :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

theorem idle_map_fin_one (x : Fin 1 ⥤ CategoryTheory.FinPointed) (a b : Fin 1) (k : a ⟶ b) :
    CategoryTheory.FinPointed.idle (x.map k) := by
  obtain rfl : a = b := Subsingleton.elim _ _
  obtain rfl : k = 𝟙 a := Subsingleton.elim _ _
  rw [x.map_id]
  exact fun _ _ _ h h' => h.trans h'.symm

/-- `γ` uncurried: `(s, (X, t)) ↦ Φ(X, max(s, t))`. -/
def γH : (Δ[1] : SSet.{u}) ⊗ (finPointedNerve.{u} ⊗ Δ[1]) ⟶ finPointedNerve.{u} :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ maxMap) ≫ Ψ

theorem lift_const_γH (i : Fin 2) :
    lift (const (vtx i)) (𝟙 _) ≫ γH.{u} =
      lift (fst _ _) (lift (const (vtx i)) (snd _ _) ≫ maxMap) ≫ Ψ := by
  simp only [γH, comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst]

theorem edge_curry_γH (v : (finPointedNerve.{u} ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    edgeOfArrowVertex ((curry γH.{u}).app _ v) = γH.app _ (yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ yonedaEquiv.symm v)) := by
  rw [edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  rfl

theorem isSemiInert_γ (v : (finPointedNerve.{u} ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :
    IsSemiInertArrow (𝟙 finPointedNerve.{u}) (edgeOfArrowVertex ((curry γH.{u}).app _ v)) := by
  refine ⟨?_, fun τ _ _ hin => ⟨hin, ModuleOperadSanity.isCocartesianEdge_id _⟩⟩
  rw [edge_curry_γH]
  apply idle_Φ_map
  exact idle_map_fin_one v.1.down _ _ _

def γHom : finPointedNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶
    (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) :=
  Subcomplex.lift (curry γH) (by
    rintro _ _ ⟨y, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact isSemiInert_γ _)

/-- **Model.** `γ_{Comm} : N(Fin∗) × Δ¹ → K_{Comm}` for the commutative ∞-operad `N(Fin∗)`
(`pO = 𝟙`): the nerve of the transformation `s → δ`, `γ(X, 0) = (⟨0⟩ → X)`, `γ(X, 1) = id_X`. -/
def commPointingMap : PointingMap (𝟙 finPointedNerve.{u}) where
  toHom := γHom
  eval_one := by
    change curry γH ≫ lift (const (vtx 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app _ = _
    rw [comp_eval, uncurry_curry, lift_const_γH, lift_one_const_maxMap,
      show lift (fst _ _) (const (vtx 1)) = fst finPointedNerve.{u} (Δ[1] : SSet.{u}) ≫
        lift (𝟙 _) (const (vtx 1)) by simp only [comp_lift, Category.comp_id, comp_const],
      Category.assoc, lift_const_one_Ψ, Category.comp_id]
  at_one := by
    change _ ≫ curry γH = _
    rw [← curry_natural_left]
    congr 1
    simp only [γH, comp_lift_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst, lift_fst, lift_snd,
      comp_const, lift_const_one_maxMap, Category.comp_id]
    rw [show lift (snd (Δ[1] : SSet.{u}) finPointedNerve.{u}) (const (vtx 1)) =
        snd _ _ ≫ lift (𝟙 _) (const (vtx 1)) by simp only [comp_lift, Category.comp_id, comp_const],
      Category.assoc, lift_const_one_Ψ, Category.comp_id]
  source_zero x := by
    have h : γHom ≫ semiInertArrowCategory.eval (𝟙 finPointedNerve.{u}) 0 = Ψ.{u} := by
      change curry γH ≫ lift (const (vtx 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app _ = _
      rw [comp_eval, uncurry_curry, lift_const_γH, lift_zero_const_maxMap, lift_fst_snd,
        Category.id_comp]
    have h' := congrArg (fun φ => φ.app _ (x, (SSet.stdSimplex.obj₀Equiv.symm 0 :
      (Δ[1] : SSet.{u}) _⦋0⦌))) h
    exact h'.trans (Ψ_app_zero x)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.ModuleOperad
