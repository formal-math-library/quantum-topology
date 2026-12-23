import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.NFinDouble

/-!
# The values of a section of operators pushed forward along the fold

The transport of a doubled section along the fold takes inert maps to coCartesian edges when the
section does.  For such a map into the operators, the functors at the `ρ^i` are the projections
to the members followed by equivalences, so they satisfy the Segal condition.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7.

## Main results

* `InfinityCat.ProductOperators.isCoCartesianEdge_app_of_pushforward`
* `InfinityCat.ProductOperators.exists_isEquivalence_of_rho`
* `InfinityCat.ProductOperators.isEquivalence_pi_functor_rho`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- **The transport of a doubled section along the fold keeps inert maps coCartesian.** -/
theorem isCoCartesianEdge_app_of_pushforward
    {s t : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ SimplicialNerve ProductOperators.{w, u}}
    {H : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⊗ Δ[1] ⟶
      SimplicialNerve ProductOperators.{w, u}}
    (hs : ∀ e : NFin.{u} _⦋1⦌, NFin.IsInertEdge e →
      IsCoCartesianEdge proj.{w, u} (s.app _ (ULift.up e)))
    (hH₀ : ι₀ ≫ H = ι₀ ≫ Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ s) (hH₁ : ι₁ ≫ H = t)
    (hHc : ∀ k, IsCoCartesianEdge proj.{w, u}
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    (e : NFin.{u} _⦋1⦌) (he : NFin.IsInertEdge e) :
    IsCoCartesianEdge proj.{w, u} (t.app _ (ULift.up e)) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  subst hH₁
  refine isCoCartesianEdge_app_end innerFibration_proj H _ ?_ hHc
  rw [hH₀, ← Category.assoc, Ulift.ι₀_prismUp, NFin.ι₀_foldHomotopy]
  exact hs _ (NFin.isInertEdge_double he)

/-- **A coCartesian operator over `ρ^i` is a projection followed by an equivalence.** -/
theorem exists_isEquivalence_of_rho {X Y : ProductOperators.{w, u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) (i : Fin X.1)
    (hi : proj.{w, u}.app (op ⦋1⦌) (edgeOf f).edge = (NFin.rho.{u + 1} X.1 i).edge) :
    ∃ E : (X.2 i).carrier ⟶ product Y, IsEquivalence E ∧
      AreNaturallyEquivalent (functorOf f)
        (piSSetProj (X := fun l : Fin X.1 => (X.2 l).carrier) i ≫ E) := by
  let P : PresentableFamily.subcategory.{w, u}.Obj := X
  let S : ProductOperators.{w, u} := PresentableFamily.single (P.2 i)
  let g : X ⟶ S := operatorHom (X := X) (Y := S) (PresentableFamily.memberHom P i).1
    (isMultilinear_val _)
  have hg : proj.{w, u}.app (op ⦋1⦌) (edgeOf g).edge = (NFin.rho.{u + 1} X.1 i).edge := by
    refine (proj_app_edge_ofNerve g).trans (ComposableArrows.ext₁ rfl rfl ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨_, r, -, hr, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := proj.{w, u})
    (e := edgeOf g) (isCoCartesianEdge_operatorHom (PresentableFamily.memberHom P i)
      (PresentableFamily.isUniversalHom_memberHom P i)) (e₁ := edgeOf f) hf (hg.trans hi.symm)
  obtain ⟨k, rfl⟩ := exists_edgeOf_eq r
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (edgeOf g) (edgeOf k) _).2 hr
  have hk : IsInvertibleEdge ((edgeOf k).map forget) :=
    ((isInvertibleEdge_iff_edge (edgeOf k)).2
      ((SSet.isInvertibleEdge_iff_isIso_homMk (edgeOf k)).2 hiso)).map forget
  have hke : IsEquivalence (functorOf k) := by
    rw [← functor_map_edgeOf]
    exact CatTransfer.isEquivalence_functor hk
  let δ : (X.2 i).carrier ⟶ product S := piSSetLift fun _ => 𝟙 _
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  refine ⟨δ ≫ functorOf k, (isEquivalence_of_isIso δ).comp hke, ?_⟩
  have hgf : functorOf g = piSSetProj (X := fun l : Fin X.1 => (X.2 l).carrier) i ≫ δ :=
    Eq.trans (piSSet_hom_ext fun j => by ext d x; rfl)
      (PrLTensor.productHom_memberHom P i)
  have key := areNaturallyEquivalent_of_compStruct c
  rw [hgf, Category.assoc] at key
  exact key

/-- A vertex over `{*, 1, …, n}` is a family of `n` members. -/
theorem exists_object_eq_of_pt {x : (SimplicialNerve ProductOperators.{w, u}) _⦋0⦌} {n : ℕ}
    (hx : proj.{w, u}.app (op ⦋0⦌) x = NFin.pt.{u + 1} n) :
    ∃ C : Fin n → PresentableObj.{w, u}, object ⟨n, C⟩ = x := by
  obtain ⟨⟨m, C⟩, rfl⟩ : ∃ X : ProductOperators.{w, u}, object X = x := exists_object_eq x
  obtain rfl : m = n := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) hx
  exact ⟨C, rfl⟩

/-- **The Segal condition of coCartesian operators over the `ρ^i`.** -/
theorem isEquivalence_pi_functor_of_rho
    {x y : (SimplicialNerve ProductOperators.{w, u}) _⦋0⦌} {n : ℕ}
    (hx : proj.{w, u}.app (op ⦋0⦌) x = NFin.pt.{u + 1} n) (e : Fin n → Edge x y)
    (he : ∀ i, IsCoCartesianEdge proj.{w, u} (e i).edge)
    (hi : ∀ i, proj.{w, u}.app (op ⦋1⦌) (e i).edge = (NFin.rho.{u + 1} n i).edge) :
    IsEquivalence (Limits.Pi.lift fun i => (CatInfty.functor ((e i).map forget)).hom) := by
  obtain ⟨C, rfl⟩ := exists_object_eq_of_pt hx
  obtain ⟨Y, rfl⟩ := exists_object_eq y
  choose f hf using fun i => exists_edgeOf_eq (e i)
  obtain rfl : e = fun i => edgeOf (f i) := funext fun i => (hf i).symm
  let X : ProductOperators.{w, u} := ⟨n, C⟩
  choose E hE hEf using fun i : Fin n => exists_isEquivalence_of_rho (X := X) (f i) (he i) i (hi i)
  let p : ∀ i, product X ⟶ (C i).carrier := fun i => piSSetProj i
  have : IsIso (Pi.lift p) := isIso_pi_lift_of_bijective _ _ (fun d x y h => funext h)
    fun d z => ⟨z, fun _ => rfl⟩
  have : ∀ i : Fin n, Quasicategory (C i).carrier := fun i => inferInstance
  have : Quasicategory (product X) := inferInstance
  have e' : Pi.lift p ≫ (Pi.lift fun i => Pi.π (fun i => (C i).carrier) i ≫ E i) =
      Pi.lift fun i => p i ≫ E i := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E i) (Pi.lift_π p i))
  have : ∀ _ : Fin n, Quasicategory (product Y) := fun _ => inferInstance
  have h := (e' ▸ (isEquivalence_of_isIso (Pi.lift p)).comp
    (isEquivalence_pi_map E hE)).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift hEf).symm
  exact (congrArg (fun φ => IsEquivalence (Limits.Pi.lift φ))
    (funext fun i => functor_map_edgeOf (f i))).mpr h

/-- **The Segal condition of a map into operators that takes the `ρ^i` to coCartesian edges.** -/
theorem isEquivalence_pi_functor_rho
    {t : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ SimplicialNerve ProductOperators.{w, u}}
    (ht : t ≫ proj = NFin.ofULift)
    (hc : ∀ e : NFin.{u} _⦋1⦌, NFin.IsInertEdge e →
      IsCoCartesianEdge proj.{w, u} (t.app _ (ULift.up e))) (n : ℕ) :
    IsEquivalence (Limits.Pi.lift fun i =>
      (CatInfty.functor ((liftedEdge (NFin.rho.{u} n i)).map (t ≫ forget))).hom) :=
  isEquivalence_pi_functor_of_rho (n := n)
    (x := t.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩) (y := t.app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)
    ((ConcreteCategory.congr_hom (congr_app ht (op ⦋0⦌)) ⟨NFin.pt.{u} n⟩).trans
      (ComposableArrows.ext₀ rfl))
    (fun i => (liftedEdge (NFin.rho.{u} n i)).map t)
    (fun i => hc _ (NFin.isInertEdge_rho n i))
    fun i => (ConcreteCategory.congr_hom (congr_app ht (op ⦋1⦌)) ⟨(NFin.rho.{u} n i).edge⟩).trans
      (PrLTensor.ofULift_rho n i)

end ProductOperators

end InfinityCat
