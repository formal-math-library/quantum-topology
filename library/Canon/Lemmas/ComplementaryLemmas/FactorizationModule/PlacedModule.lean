import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleAtPoint
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEdges
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalDetection
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver

/-!
# A module with the algebra at the other points

Let `N` be a module over a commutative algebra `A`.  The objects of `Mod_A(C)^⊗` with `N` at a marked
point and `A` at the others form a functor on the pointed sets with a marked point.  As `A` is the unit
among its modules, every map of such sets goes to a coCartesian edge: multiplying `N` with copies of `A`
gives `N` back.

## Main results

* `ComplementaryLemmas.isSymmetricMonoidal_modulesOver`
* `ComplementaryLemmas.isCoCartesianEdge_of_isPlacing`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Modules over `A` form a symmetric monoidal infinity-category if they form a coCartesian
fibration. -/
theorem isSymmetricMonoidal_modulesOver
    (h : IsCoCartesianFibration (commutativeModulesOver.proj q A)) :
    IsSymmetricMonoidal (commutativeModulesOver.proj q A) where
  isCoCartesianFibration := h
  segal n := by
    have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
    have := h.1
    have : ∀ m, Quasicategory (commutativeModulesOver.fibreAt q A m : SSet.{u}) :=
      fun m ↦ quasicategory_fibre _ _
    choose F hassoc hF using fun i ↦ commutativeModulesOver.exists_isAssociatedFunctor_of_isInert
      (q := q) (A := A) (SemiInertFrom.isInert_rho_point.{u} (n := n) i)
    exact ⟨F, hassoc, isEquivalence_of_trivialFibration _
      (commutativeModulesOver.hasLiftingProperty_pi_lift hF)⟩

section Composites

variable {D : Type u} [Category.{0} D] {X S : SSet.{u}} {p : X ⟶ S} {a b c : D}

/-- The faces of the image of a pair of composable maps. -/
theorem isCoCartesianEdge_δ_iff (F : nerve D ⟶ X) (f : a ⟶ b) (g : b ⟶ c) :
    let t := F.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
    (IsCoCartesianEdge p (X.δ 2 t) ↔ IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge)) ∧
      (IsCoCartesianEdge p (X.δ 0 t) ↔ IsCoCartesianEdge p (F.app _ (nerve.edgeMk g).edge)) ∧
        (IsCoCartesianEdge p (X.δ 1 t) ↔ IsCoCartesianEdge p (F.app _ (nerve.edgeMk (f ≫ g)).edge)) := by
  have h (i : Fin 3) := δ_naturality_apply F i (ComposableArrows.mk₂ f g : (nerve D) _⦋2⦌)
  refine ⟨?_, ?_, ?_⟩
  · rw [← h, nerve.δ₂_mk₂_eq]; rfl
  · rw [← h, nerve.δ₀_mk₂_eq]; rfl
  · rw [← h, nerve.δ₁_mk₂_eq]; rfl

variable [Quasicategory S]

/-- In an inner fibration, a functor on a category carries a composite to a coCartesian edge if it does so
for the two maps. -/
theorem isCoCartesianEdge_comp (hp : InnerFibration p) (F : nerve D ⟶ X) {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge))
    (hg : IsCoCartesianEdge p (F.app _ (nerve.edgeMk g).edge)) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk (f ≫ g)).edge) := by
  obtain ⟨h₂, h₀, h₁⟩ := isCoCartesianEdge_δ_iff (p := p) F f g
  exact h₁.1 (IsCoCartesianEdge.long_of_triangle hp _ (h₂.2 hf) (h₀.2 hg))

/-- If the composite and the first map go to coCartesian edges, so does the second. -/
theorem isCoCartesianEdge_of_comp (hp : InnerFibration p) (F : nerve D ⟶ X) {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge))
    (hfg : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (f ≫ g)).edge)) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk g).edge) := by
  obtain ⟨h₂, h₀, h₁⟩ := isCoCartesianEdge_δ_iff (p := p) F f g
  exact h₀.1 (IsCoCartesianEdge.second_of_triangle hp _ (h₂.2 hf) (h₁.2 hfg))

end Composites

variable {N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
  {F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u})}

/-- **The algebra is the unit among its modules**: a module with the algebra at the other points has only
coCartesian edges. -/
theorem isCoCartesianEdge_of_isPlacing (h : IsCoCartesianFibration (commutativeModulesOver.proj q A))
    (hF : MarkedPointed.IsPlacing (MarkedPointed.values N) F) (e : (nerve MarkedPointed.{u}) _⦋1⦌) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _ e) := by
  have := isSymmetricMonoidal_modulesOver h
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  -- inert maps
  have inert {x y : MarkedPointed.{u}} (f : x ⟶ y) (hf : FinPtd.IsInert f.right) :
      IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _ (nerve.edgeMk f).edge) :=
    hF.isCoCartesianEdge _ hf
  -- maps of sets without a marked point
  let pt (T : FinPtd.{u}) : MarkedPointed.{u} := Under.mk (show FinPtd.of.{u} 1 ⟶ T from fun _ => none)
  have null {x y : FinPtd.{u}} (f : x ⟶ y) : IsCoCartesianEdge (commutativeModulesOver.proj q A)
      (F.app _ (nerve.edgeMk (Under.homMk f : pt x ⟶ pt y)).edge) := by
    have := commutativeModulesOver.isCoCartesianEdge_regularAlgebra A h (nerve.edgeMk f).edge
    rw [← hF.unmarked_comp] at this
    refine (congrArg (fun e => IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _ e)) ?_).mp this
    exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  -- maps out of the set whose only point is marked
  have start₁ (β : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) :
      IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _
        (nerve.edgeMk (Under.homMk β (Category.id_comp β) :
          Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ Under.mk β)).edge) := by
    cases hβ : β (0 : Fin 1) with
    | some j =>
      refine inert _ fun j' => ⟨(0 : Fin 1), ?_, fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
      exact hβ.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    | none =>
      obtain rfl : β = fun _ => none := funext fun i =>
        (congrArg β (Subsingleton.elim (α := Fin 1) i 0)).trans hβ
      have h₀ := isCoCartesianEdge_comp h.1 F
        (inert (Under.homMk (fun _ => none) (Category.id_comp _) :
          Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ pt (FinPtd.of 0)) fun j => Fin.elim0 j)
        (null (show FinPtd.of.{u} 0 ⟶ FinPtd.of 1 from fun _ => none))
      exact h₀
  have start (y : MarkedPointed.{u}) : IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _
      (nerve.edgeMk (Under.homMk y.hom (Category.id_comp _) :
        Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ y)).edge) := by
    refine IsSymmetricMonoidal.isCoCartesianEdge_of_points (n := y.right.card)
      ((nerve.edgeMk _).map F) ?_ fun i => ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans (ComposableArrows.ext₀ rfl)
    · let y' : MarkedPointed.{u} := Under.mk (y.hom ≫ FinPtd.rho y.right.card i)
      let r : y ⟶ y' := Under.homMk (FinPtd.rho y.right.card i)
      refine ⟨_, (nerve.edgeMk r).map F, (nerve.edgeMk (Under.homMk y'.hom (Category.id_comp _) :
        Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ y')).map F, inert _ (SemiInertFrom.isInert_rho_point i),
        start₁ _, ?_, ?_⟩
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans
          (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
      · exact ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).map fun t => t.map F
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf : (Under.homMk x.hom (Category.id_comp _) : Under.mk (𝟙 (FinPtd.of.{u} 1)) ⟶ x) ≫ f =
      Under.homMk y.hom (Category.id_comp _) := Under.UnderMorphism.ext (Under.w f)
  exact isCoCartesianEdge_of_comp h.1 F (start x) (hf ▸ start y)

end ComplementaryLemmas
