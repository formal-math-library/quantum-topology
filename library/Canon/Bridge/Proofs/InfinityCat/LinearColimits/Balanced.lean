import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarEnds
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.InvertedEdges
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SectionFibreRestriction

/-!
# Colimits of balanced functors

A balanced functor out of a bar construction inverts the coCartesian edges, and every object has
one to an object over `[0]`.  So a cocone of balanced functors is a colimit cocone as soon as its
values at the objects over `[0]` are, and when the ends over `[0]` form an equivalence with the
product, colimits of balanced functors are balanced (Lurie, *Higher algebra*, Section 4.4.1).

## Main results

* `InfinityCat.isColimitCocone_balancedFunctors_of_evalAt`: values over `[0]` are enough.
* `InfinityCat.isBalancedCocontinuous_of_isColimitCocone_evalAt`: colimits are balanced.
* `InfinityCat.exists_isColimitCocone_balancedFunctors`: balanced functors have small colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The map of a vertex of the maps is the functor that it stands for. -/
theorem homOfVertex_eq_homVertexEquiv_symm {K D : SSet.{u}} (F : ((ihom K).obj D) _⦋0⦌) :
    homOfVertex F = (homVertexEquiv K D).symm F := by
  conv_rhs => rw [← const_app_vertex F (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)]
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, homOfVertex, SSet.yonedaEquiv_symm_zero]
  exact congrArg (fun φ => lift (𝟙 K) φ ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {A M N L E : SSet.{u}} [Quasicategory E] {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

omit [Quasicategory E] in
/-- Balanced functors invert coCartesian edges. -/
theorem isInvertibleEdge_app_of_mem_balancedFunctors {F : ((ihom (pullback r l)).obj E) _⦋0⦌}
    (hF : IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm F))
    {e : (pullback r l) _⦋1⦌} (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ e)) := by
  rw [homOfVertex_eq_homVertexEquiv_symm]
  exact hF.1 e he

/-- Every object of a bar construction has a coCartesian edge to an object over `[0]`. -/
theorem exists_coCartesianEdge_to_zero (hbar : IsCoCartesianFibration (barToBase p r l))
    (k : (pullback r l) _⦋0⦌) :
    ∃ k' ∈ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      ∃ e : Edge k k', IsCoCartesianEdge (barToBase p r l) e.edge := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, NDelta.pt (fun _ : Fin 1 => ⦋n⦌) = (barToBase p r l).app _ k := by
    refine ⟨((nerveEquiv ((barToBase p r l).app _ k)).unop.shape 0).len, ?_⟩
    refine nerveEquiv.injective ?_
    rw [NDelta.pt, Equiv.apply_symm_apply]
    refine congrArg op (congrArg DeltaN.of (funext fun i => ?_))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  obtain ⟨c, hc₁, hc, hcc⟩ := hbar.2 k (NDelta.lastVertexEdge n).edge
    ((NDelta.lastVertexEdge n).src_eq.trans hn)
  refine ⟨(pullback r l).δ 0 c, ?_, Edge.mk c hc₁ rfl, hcc⟩
  rw [vertex_mem_fibre_iff, δ_naturality_apply, hc]
  exact (NDelta.lastVertexEdge n).tgt_eq

variable (hbar : IsCoCartesianFibration (barToBase p r l))

include hbar

/-- **A cocone of balanced functors whose values at the objects over `[0]` are colimit cocones has
colimit values everywhere**, and is a colimit cocone. -/
theorem isColimitCocone_balancedFunctors_of_evalAt
    {c : L ⊗ Δ[1] ⟶ (balancedFunctors.{w} p r l E : SSet.{u})}
    {y : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ k : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
      IsColimitCocone ((c ≫ (balancedFunctors.{w} p r l E).ι) ≫ SSet.evalAt E k.1)
        ((SSet.evalAt E k.1).app _ y.1)) :
    IsColimitCocone c y ∧ ∀ k : (pullback r l) _⦋0⦌,
      IsColimitCocone ((c ≫ (balancedFunctors.{w} p r l E).ι) ≫ SSet.evalAt E k)
        ((SSet.evalAt E k).app _ y.1) := by
  have hS : ∀ k : (pullback r l) _⦋0⦌,
      ∃ k' ∈ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌), ∃ e : Edge k k',
        ∀ F ∈ {x : ((ihom (pullback r l)).obj E) _⦋0⦌ |
            IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm x)},
          IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ e.edge)) := fun k => by
    obtain ⟨k', hk', e, he⟩ := exists_coCartesianEdge_to_zero hbar k
    exact ⟨k', hk', e, fun F hF => isInvertibleEdge_app_of_mem_balancedFunctors hF he⟩
  exact ⟨isColimitCocone_fullSubcomplex_of_forall_edge hS hy fun k hk => hc ⟨k, hk⟩,
    isColimitCocone_evalAt_of_forall_edge hS hy fun k hk => hc ⟨k, hk⟩⟩

variable [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})]
  (hends : IsEquivalence (barEnds p r l))
  (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E)
  (hL : ∀ n, Small.{w} (L.obj n))

include hends hE hL

/-- **A pointwise colimit of balanced functors is balanced.** -/
theorem isBalancedCocontinuous_of_isColimitCocone_evalAt
    {h : L ⊗ Δ[1] ⟶ (ihom (pullback r l)).obj E} {x : ((ihom (pullback r l)).obj E) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ k, IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x))
    (hl : ∀ l' : L _⦋0⦌, IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv _ E).symm ((ι₀ ≫ h).app _ l'))) :
    IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm x) := by
  rw [← homOfVertex_eq_homVertexEquiv_symm]
  refine ⟨fun e he => isInvertibleEdge_app_of_isColimitCocone_evalAt hx (Edge.mk' e) (hk _) (hk _)
    fun l' => isInvertibleEdge_app_of_mem_balancedFunctors (hl l') he, ?_⟩
  obtain ⟨hF, -, i, hi, hi'⟩ := hends
  let ι := (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι
  refine ⟨i ≫ ι ≫ homOfVertex x, ?_, ?_⟩
  · have key : ∀ {D : SSet.{u}} [Quasicategory D]
        (g : D ⟶ (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u})),
        (∀ H, PreservesColimitsInEachVariable.{w} H → SSet.PreservesSmallColimits.{w}
            (g ≫ (H : _ ⟶ E))) →
          SSet.PreservesSmallColimits.{w} (g ≫ i ≫ ι ≫ homOfVertex x) := fun {D} _ g hg => by
      have := hbar.1
      have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
      have : Quasicategory (pullback r l) := quasicategory_of_innerFibration (p := barToBase p r l)
      rw [show g ≫ i ≫ ι ≫ homOfVertex x = (g ≫ i ≫ ι) ≫ homOfVertex x by simp]
      refine preservesSmallColimits_comp_homOfVertex hE hL (g ≫ i ≫ ι) hx hk fun l' => ?_
      obtain ⟨-, H, hH, heq⟩ := hl l'
      rw [homOfVertex_eq_homVertexEquiv_symm]
      refine preservesSmallColimits_of_areNaturallyEquivalent hE (hg H hH) ?_
      have e₁ : AreNaturallyEquivalent ((i ≫ barEnds p r l) ≫ H) H := by
        simpa only [Category.id_comp] using hi'.comp_right H
      have e₂ := (heq.comp_left (g ≫ i)).trans_of_quasicategory
        (by simpa only [Category.assoc] using e₁.comp_left g)
      simpa only [Category.assoc] using e₂.symm_of_quasicategory
    exact ⟨fun b => key _ fun H hH => hH.1 b, fun a => key _ fun H hH => hH.2 a⟩
  · have e := (hi.comp_right (ι ≫ homOfVertex x))
    simpa only [Category.id_comp, Category.assoc] using e

/-- **Balanced functors into an infinity-category with small colimits have small colimits**,
computed vertex by vertex. -/
theorem exists_isColimitCocone_balancedFunctors
    (d : L ⟶ (balancedFunctors.{w} p r l E : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (balancedFunctors.{w} p r l E : SSet.{u}))
      (x : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧ ∀ k : (pullback r l) _⦋0⦌,
        IsColimitCocone ((h ≫ (balancedFunctors.{w} p r l E).ι) ≫ SSet.evalAt E k)
          ((SSet.evalAt E k).app _ x.1) := by
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_evalAt
    (d ≫ (balancedFunctors.{w} p r l E).ι) fun k => hE L hL _
  have hx : IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm x) :=
    isBalancedCocontinuous_of_isColimitCocone_evalAt hbar hends hE hL hh.1 hk fun l' => by
      rw [hd]
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l').2
  have hrange : ∀ b, IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ E).symm (h.app _ b)) := by
    rintro ⟨l', t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (fun φ : L ⟶ (ihom (pullback r l)).obj E => IsBalancedCocontinuous.{w} p r l
        ((homVertexEquiv _ E).symm (φ.app _ l'))) hd).mpr ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l').2
    · refine (congrArg (fun φ : L ⟶ (ihom (pullback r l)).obj E => IsBalancedCocontinuous.{w} p r l
        ((homVertexEquiv _ E).symm (φ.app _ l'))) hh.1).mpr ?_
      rw [const_app_vertex]
      exact hx
  let h' : L ⊗ Δ[1] ⟶ (balancedFunctors.{w} p r l E : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hrange)
  let x' : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  exact ⟨h', x', (cancel_mono (balancedFunctors.{w} p r l E).ι).1 hd,
    isColimitCocone_of_comp_fullSubcomplex_ι h' x' hh, hk⟩

end InfinityCat
