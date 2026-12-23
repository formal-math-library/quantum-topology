import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleAtPoint

/-!
# Modules at a marked point, functorially

Let `A` be a commutative algebra.  A module `N` over `A` gives, at every pointed set with a marked
point, the object of `Mod_A(C)^⊗` with `N` at the marked point and with `A` at the others.  This is
a functor of the module.

## Main results

* `ComplementaryLemmas.exists_placedModules`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

open MarkedPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The chain of semi-inert maps given by a chain of marked pointed sets is this chain. -/
theorem ofMatched_toArrows {n : SimplexCategory} {d : SimplexCategoryᵒᵖ}
    (θ : (stdSimplex.{u}.obj n).obj d) (y : (nerve MarkedPointed.{u}).obj d) :
    ofMatched.app d ⟨_, mem_matchedPairs_toArrows θ y⟩ = y :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

variable (q A) in
/-- The modules over `A` among all modules. -/
noncomputable abbrev moduleInclusion :
    (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶ commutativeModules q :=
  (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι

/-- Modules lie over `⟨1⟩`. -/
theorem moduleInclusion_toFinPointed :
    moduleInclusion q A ≫ commutativeModules.toFinPointed q = SSet.const (NFin.pt 1) :=
  (Category.assoc _ _ _).trans (fibre_ι_comp (commutativeModulesOver.proj q A) (NFin.pt 1))

/-- Modules over `A` have the algebra `A`. -/
theorem moduleInclusion_toAlgebras :
    moduleInclusion q A ≫ commutativeModules.toAlgebras q = SSet.const A := by
  rw [moduleInclusion, Category.assoc, fibre_ι_comp, comp_const]

/-- Marked points pushed along semi-inert maps, next to a parameter. -/
noncomputable def pushPairs (M : SSet.{u}) :
    (matchedPairs (fst (nerve MarkedPointed.{u}) M ≫ target) semiInertArrows.source : SSet.{u}) ⟶
      nerve MarkedPointed.{u} ⊗ M :=
  lift (matchedPairs.map (fst _ _) target semiInertArrows.source ≫ push)
    ((matchedPairs _ semiInertArrows.source).ι ≫ fst _ _ ≫ snd _ _)

variable (q A) in
/-- A family of values that are those of the algebra `A` at null maps and preserve inert maps places
modules over `A` at the marked points. -/
theorem exists_placed {M : SSet.{u}} {H : nerve MarkedPointed.{u} ⊗ M ⟶ C} (x₀ : M _⦋0⦌)
    (hH : H ≫ q = fst _ _ ≫ target)
    (hnull : ∀ d x k, x ∈ null.obj d →
      H.app d (x, k) = (algebraSection q A).app d (target.app d x))
    (hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (SSet.const t) ≫ H)) :
    ∃ G : nerve MarkedPointed.{u} ⊗ M ⟶ commutativeModulesOver q A,
      G ≫ commutativeModulesOver.proj q A = fst _ _ ≫ target ∧
      ∀ n z Δ (p : (matchedPairs (CommutativeModuleSimplex.chain (G.app n z).1)
          semiInertArrows.source : SSet.{u}).obj Δ)
        (p' : (matchedPairs (fst (nerve MarkedPointed.{u}) M ≫ target)
          semiInertArrows.source : SSet.{u}).obj Δ),
        p'.1 = ((SSet.yonedaEquiv.symm z).app Δ p.1.1, p.1.2) →
          (CommutativeModuleSimplex.map (G.app n z).1).app Δ p =
            H.app Δ ((pushPairs M).app Δ p') := by
  have hs : lift unmarked (SSet.const x₀) ≫ H = algebraSection q A :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ hnull _ _ _ fun _ _ ↦ rfl
  have hsec : IsOperadMap (𝟙 NFin.{u}) q (lift unmarked (SSet.const x₀) ≫ H) :=
    (congrArg (IsOperadMap _ _) hs).mpr (isOperadMap_algebraSection q A)
  have hA : algebraOfOperadMap hsec = A :=
    Subtype.ext ((congrArg (homVertexEquiv _ _) hs).trans (Equiv.apply_symm_apply _ _))
  generalize hB : algebraOfOperadMap hsec = B at hA
  subst hA hB
  refine ⟨commutativeModules.insertion (pushPairs M) (lift unmarked (SSet.const x₀)) H ?_
    (fun Δ p hp ↦ ?_) (fun x p hx hp ↦ ?_) hsec, commutativeModules.insertion_proj _ _ _ _ _ _ _,
    fun n z Δ p p' h ↦ congrArg (fun z ↦ H.app Δ ((pushPairs M).app Δ z)) (Subtype.ext h.symm)⟩
  · rw [hH, pushPairs, lift_fst_assoc, Category.assoc, push_target]
    rfl
  · exact (hnull _ _ _ fun i ↦ (hp i).comp_left.comp_left).trans
      (congrArg (fun φ : NFin.{u} ⟶ C ↦ φ.app Δ (semiInertArrows.target.app Δ p.1.2)) hs).symm
  · have h := hinert x.2 (push.app _ ((matchedPairs.map (fst _ _) target
      semiInertArrows.source).app _ p)) hp
    have e : (SSet.const x.2 : nerve MarkedPointed.{u} ⟶ M).app _ (push.app _ ((matchedPairs.map
        (fst _ _) target semiInertArrows.source).app _ p)) = p.1.1.2 :=
      (congrArg (fun g ↦ M.map (Quiver.Hom.op g) x.2)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)).trans (congrArg Prod.snd hx).symm
    exact Eq.mp (congrArg (fun z ↦ IsCoCartesianEdge q (H.app (op ⦋1⦌) (push.app _
      ((matchedPairs.map (fst _ _) target semiInertArrows.source).app _ p), z))) e) h

/-- The second component of the pushed pairs. -/
theorem pushPairs_snd {M : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} {n : SimplexCategory}
    (z : (nerve MarkedPointed.{u} ⊗ M : SSet.{u}).obj (op n)) (θ : (stdSimplex.{u}.obj n).obj Δ)
    (s : semiInertArrows.{u}.obj Δ) (h : (((SSet.yonedaEquiv.symm z).app Δ θ, s) :
      ((nerve MarkedPointed.{u} ⊗ M) ⊗ semiInertArrows.{u}).obj Δ) ∈
        (matchedPairs (fst _ _ ≫ target) semiInertArrows.source).obj Δ) :
    ((pushPairs M).app Δ ⟨_, h⟩).2 = (SSet.yonedaEquiv.symm z.2).app Δ θ :=
  rfl

/-- A family of values gives the values of each module. -/
theorem values_of_isFamilyOf
    {H : nerve MarkedPointed.{u} ⊗ (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶ C}
    (h : IsFamilyOf (moduleInclusion q A) H)
    (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const N) ≫ H = values N := by
  refine SSet.hom_ext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  let θ : (stdSimplex.{u}.obj ⦋0⦌).obj Δ :=
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve MarkedPointed.{u} ⟶ Δ[0]).app Δ y
  refine ((h (op ⦋0⦌) N Δ ⟨(θ, (nerveMap toArrows).app Δ y),
    mem_matchedPairs_congr (chain_eq_const N).symm (mem_matchedPairs_toArrows θ y)⟩
      ⟨_, mem_matchedPairs_toArrows θ y⟩ rfl).trans (congrArg (H.app Δ) (Prod.ext ?_ ?_))).symm
  · exact ofMatched_toArrows θ y
  · exact congrArg (fun g ↦ (underlying (commutativeModulesOver.proj q A) : SSet.{u}).map
      (Quiver.Hom.op g) N) (Subsingleton.elim (α := Δ.unop ⟶ ⦋0⦌) _ _)

variable (q A) in
/-- **Modules at the marked point**, as a functor of the module. -/
theorem exists_placedModules :
    ∃ G : nerve MarkedPointed.{u} ⊗ (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
        commutativeModulesOver q A,
      G ≫ commutativeModulesOver.proj q A = fst _ _ ≫ target ∧
      unmarked ▷ _ ≫ G = fst _ _ ≫ regularAlgebra q A ∧
      lift (SSet.const base) (𝟙 _) ≫ G = (underlying (commutativeModulesOver.proj q A)).ι ∧
      ∀ N, IsPlacing (values N) (lift (𝟙 _) (SSet.const N) ≫ G) := by
  obtain ⟨H, hH, hnull, hinert, hfam⟩ :=
    exists_toFamily (moduleInclusion q A) moduleInclusion_toFinPointed
  rw [moduleInclusion_toAlgebras] at hnull
  obtain ⟨G, hG, hval⟩ := exists_placed q A (regularModule q A) hH hnull hinert
  have hchain : ∀ n z, CommutativeModuleSimplex.chain (G.app n z).1 =
      SSet.yonedaEquiv.symm z ≫ fst _ _ ≫ target := fun n z ↦
    SSet.yonedaEquiv.injective ((congrArg (fun φ ↦ φ.app n z) hG).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((fst _ _ ≫ target).app n)
        (Equiv.apply_symm_apply SSet.yonedaEquiv z))).symm)
  have hmem : ∀ {n z Δ} (p : (matchedPairs (CommutativeModuleSimplex.chain (G.app n z).1)
      semiInertArrows.source : SSet.{u}).obj Δ), (((SSet.yonedaEquiv.symm z).app Δ p.1.1, p.1.2) :
        (_ ⊗ semiInertArrows.{u}).obj Δ) ∈ (matchedPairs (fst _ _ ≫ target)
          semiInertArrows.source).obj Δ := fun {n z Δ} p ↦
    (congrArg (fun φ : stdSimplex.{u}.obj n.unop ⟶ NFin.{u} ↦ φ.app Δ p.1.1)
      (hchain n z)).symm.trans p.2
  refine ⟨G, hG, ?_, ?_, fun N ↦ ⟨?_, fun n y Δ p p' h ↦ ?_⟩⟩
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨T, x⟩ ↦ Subtype.ext ?_
    refine CommutativeModuleSimplex.ext ?_ ((algebra_eq _).trans (algebra_eq _).symm)
      fun Δ p p' e ↦ ?_
    · exact (hchain _ _).trans (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg ((fst _ _ ≫ target).app n) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
          (Equiv.apply_symm_apply SSet.yonedaEquiv T).symm)))
    · refine (hval n _ Δ p ⟨_, hmem p⟩ rfl).trans ((hnull _ _ _ fun _ _ ↦ rfl).trans ?_)
      exact congrArg (fun z ↦ (algebraSection q A).app Δ (semiInertArrows.target.app Δ z.2)) e
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    have hx := chain_eq (φ := moduleInclusion q A) moduleInclusion_toFinPointed n x
    refine CommutativeModuleSimplex.ext ((hchain _ _).trans (Eq.trans ?_ hx.symm))
      ((algebra_eq _).trans (algebra_eq x.1).symm) fun Δ p p' e ↦ ?_
    · exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg ((fst _ _ ≫ target).app n) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)))
    · refine (hval n _ Δ p ⟨_, hmem p⟩ rfl).trans (Eq.trans (congrArg (H.app Δ) (Prod.ext ?_ ?_))
        (hfam n x Δ p' ⟨p'.1, mem_matchedPairs_congr hx p'.2⟩ rfl).symm)
      · obtain ⟨⟨θ, s⟩, hp⟩ := p
        obtain ⟨_, hp'⟩ := p'
        obtain rfl := e
        exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
      · refine (pushPairs_snd _ _ _ _).trans ?_
        have e' : p.1.1 = p'.1.1 := congrArg Prod.fst e
        rw [e']
        rfl
  · rw [Category.assoc, hG, lift_fst_assoc, Category.id_comp]
  · refine (hval n _ Δ p ⟨_, hmem p⟩ rfl).trans ?_
    rw [← values_of_isFamilyOf hfam N]
    refine congrArg (H.app Δ) (Prod.ext (congrArg (push.app Δ) (Subtype.ext h.symm)) ?_)
    exact (pushPairs_snd _ _ _ _).trans (NatTrans.naturality_apply (SSet.const N :
      nerve MarkedPointed.{u} ⟶ _) (stdSimplex.objEquiv p.1.1).op y).symm

end ComplementaryLemmas
