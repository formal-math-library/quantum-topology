import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.InfinityCat.FamilyImage

/-!
# The values of simplices of single modules

In a simplex of the family of modules lying over the constant one-point set every simplex of maps
keeps the position of the one module, and so do composites and the values of a coherent family.
Conversely a simplex with these properties lies over the constant one-point set.

## Main results

* `DerivedGeometry.indexHom_ne_none_of_toNFin`, `DerivedGeometry.toNFin_eq_of_indexHom_ne_none`;
* `DerivedGeometry.indexHom_splitValue_ne_none`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialCategory
  CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Between one-point sets a map that keeps the point has it alone in its fibre. -/
theorem fibre_eq_singleton_of_ne_none {I J : FinPtd.{u}} (hI : I.card = 1) (hJ : J.card = 1)
    {f : I ⟶ J} (hf : ∀ a, f a ≠ none) (a : Fin I.card) (b : Fin J.card) : fibre f b = {a} := by
  ext c
  refine ⟨fun _ => Finset.mem_singleton.2 (Fin.ext (by omega)), fun _ => mem_fibre.2 ?_⟩
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (hf c)
  exact hl.trans (congrArg some (Fin.ext (by omega)))

/-- Transport keeps what a simplex of maps does with the positions. -/
theorem indexHom_sCast_ne_none {X Y X' Y' : (moduleTuples k).Obj} (hX : X' = X) (hY : Y' = Y)
    {d : SimplexCategoryᵒᵖ} (v : (sHom X' Y').obj d)
    (hv : ∀ a, (v.1.app d (𝟙 d)).indexHom a ≠ none) :
    ∀ a, ((sCast hX hY v).1.app d (𝟙 d)).indexHom a ≠ none := by
  subst hX hY
  exact hv

/-- A composite of simplices of maps that keep the positions keeps them. -/
theorem indexHom_sComp_ne_none {X Y Z : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (v : (sHom X Y).obj d) (w : (sHom Y Z).obj d)
    (hv : ∀ a, (v.1.app d (𝟙 d)).indexHom a ≠ none)
    (hw : ∀ a, (w.1.app d (𝟙 d)).indexHom a ≠ none) :
    ∀ a, ((sComp v w).1.app d (𝟙 d)).indexHom a ≠ none := fun a => by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (hv a)
  change ((v.1.app d (𝟙 d)).indexHom a).bind (w.1.app d (𝟙 d)).indexHom ≠ none
  rw [hl]
  exact hw l

/-- The values of a simplex over the constant one-point set do not forget the position. -/
theorem indexHom_ne_none_of_toNFin {n : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj)
    (hS : (moduleFamilyToNFin k).app (op ⦋n⦌) S =
      NFin.{u + 1}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (NFin.pt 1))
    {i j : ULift.{u} (Fin (n + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (a : Fin (show SemifreeTuple k from S.obj ⟨i⟩).index.card) :
    (((S.map ⟨i⟩ ⟨j⟩).app d s).1.app d (𝟙 d)).indexHom a ≠ none := by
  let G := moduleTuplesToFinPtd k
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  let p : (SimplicialThickening.mk i) ⟶ (SimplicialThickening.mk j) := s.obj 0
  have hij : i ≤ j := SimplicialThickening.Path.le p
  have hp : homEquiv' _ _ p = (Chains i j).map θ s := ComposableArrows.ext₀ rfl
  have h₁ : G.map ((underlying S).map p) =
      (((S.map ⟨i⟩ ⟨j⟩).app d s).1.app d (𝟙 d)).indexHom := by
    rw [underlying_map]
    refine Eq.trans ?_ (vertexValue_moduleTuplesToFinPtd _)
    exact congrArg (fun v => G.map ((homEquiv' _ _).symm v))
      ((congrArg ((S.map ⟨i⟩ ⟨j⟩).app (op ⦋0⦌)) hp).trans
        (NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s))
  have h₂ : G.map ((underlying S).map (edgePath i j hij)) = G.map ((underlying S).map p) :=
    map_underlying_eq_of_hom (isConstantOnEdges_moduleTuplesToFinPtd k) S ⟨⟨⟨by
      rintro t (rfl | rfl)
      exacts [p.left, p.right]⟩⟩⟩
  have h₃ := Functor.congr_hom hS (homOfLE (show i.down ≤ j.down from hij))
  have key : ∀ {A A' B B' : FinPtd.{u + 1}} (f : A ⟶ B) (g : A' ⟶ B') (hA : A = A')
      (hB : B' = B), (∀ c, g c ≠ none) → f = eqToHom hA ≫ g ≫ eqToHom hB → ∀ c, f c ≠ none := by
    rintro A _ B _ f g rfl rfl hg hf c
    rw [hf, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hg c
  rw [← h₁, ← h₂]
  exact key _ _ _ _ (fun c => Option.some_ne_none c) h₃ a

/-- A simplex of single modules whose values keep the position lies over the constant one-point
set. -/
theorem toNFin_eq_of_indexHom_ne_none {n : ℕ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj)
    (hc : ∀ i, (show SemifreeTuple k from S.obj ⟨i⟩).index.card = 1)
    (hS : ∀ (i j : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d) a,
      (((S.map ⟨i⟩ ⟨j⟩).app d s).1.app d (𝟙 d)).indexHom a ≠ none) :
    (moduleFamilyToNFin k).app (op ⦋n⦌) S =
      NFin.{u + 1}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (NFin.pt 1) := by
  let G := moduleTuplesToFinPtd k
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (hc ⟨i⟩)) fun i j f => ?_
  have key : ∀ {A A' B B' : FinPtd.{u + 1}} (φ : A ⟶ B) (g : A' ⟶ B') (hA : A = A')
      (hB : B' = B), A'.card = 1 → B'.card = 1 → (∀ c, φ c ≠ none) → (∀ c, g c ≠ none) →
        φ = eqToHom hA ≫ g ≫ eqToHom hB := by
    rintro A _ B _ φ g rfl rfl hA hB hφ hg
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    funext c
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (hφ c)
    obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.1 (hg c)
    rw [hl, hl']
    exact congrArg some (Fin.ext (by omega))
  refine key _ _ _ _ rfl rfl ?_ fun c => Option.some_ne_none c
  intro c
  let p : (SimplicialThickening.mk (ULift.up.{u} i)) ⟶ SimplicialThickening.mk (ULift.up j) :=
    edgePath _ _ (show ULift.up.{u} i ≤ ULift.up j from (leOfHom f : i ≤ j))
  have h₁ : G.map ((underlying S).map p) =
      (((S.map _ _).app (op ⦋0⦌) (homEquiv' _ _ p)).1.app (op ⦋0⦌) (𝟙 _)).indexHom := by
    rw [underlying_map]
    exact vertexValue_moduleTuplesToFinPtd _
  change G.map ((underlying S).map p) c ≠ none
  rw [h₁]
  exact hS _ _ _ _ c

variable {Q : Type (u + 1)} [Category.{u + 1} Q] {A : (nerve Q).Subcomplex}
  {obj : Q → (moduleTuples k).Obj}

/-- If the values of a family keep the positions, so do those on known chains of paths. -/
theorem indexHom_value_ne_none (F : CoherentNerve.Family A obj)
    (hF : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) i j d s, ∀ a,
      ((F.app x i j d s).1.app d (𝟙 d)).indexHom a ≠ none)
    {r : ℕ} {x : ComposableArrows Q r} {i j : ULift.{u} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : Family.IsKnown A x s) :
    ∀ a, ((F.value x s hs).1.app d (𝟙 d)).indexHom a ≠ none :=
  indexHom_sCast_ne_none _ _ _ (hF ⟨_, hs r _ (Chains.exists_retraction s).choose_spec.1⟩ i j d s)

/-- If the values of a family keep the positions, so do the split values. -/
theorem indexHom_splitValue_ne_none (F : CoherentNerve.Family A obj)
    (hF : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) i j d s, ∀ a,
      ((F.app x i j d s).1.app d (𝟙 d)).indexHom a ≠ none)
    {r : ℕ} {x : ComposableArrows Q r} {i j : ULift.{u} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : Family.IsSplit A x s) :
    ∀ a, ((F.splitValue x s hs).1.app d (𝟙 d)).indexHom a ≠ none :=
  indexHom_sComp_ne_none _ _ (indexHom_value_ne_none F hF _ _) (indexHom_value_ne_none F hF _ _)

end DerivedGeometry
