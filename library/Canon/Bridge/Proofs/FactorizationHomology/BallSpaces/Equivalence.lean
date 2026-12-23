import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.Smoothing
import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.ContinuousDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Smooth families of discs among continuous ones

The spaces of families of framed discs smooth along fibres are weakly equivalent to the spaces of
continuous families: a continuous family over a simplex, smooth over the boundary, is deformed
through continuous families, smooth over the boundary, to a smooth one.

## Main results

* `Canon.ContinuousDiscs.exists_smoothing`
* `Canon.DiscsInOpens.isWeakEquivalence_toContinuousMap`
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Set Metric Simplicial
open CartesianMonoidalCategory (fst snd)
open scoped unitInterval

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {X : SegalGamma} {U : OpenTuple M.carrier} {l : ℕ}

namespace ContinuousDiscs

/-- A continuous family of discs is deformed to one smooth along fibres, keeping its pullbacks
which are smooth already smooth. -/
theorem exists_smoothing (d : ContinuousDiscs M X U l) :
    ∃ D : ∀ i, d.map.toFun i ≠ none → ContinuousDisc M (TopologicalSimplex l × I),
      (∀ i h j, d.map.toFun i = some j → ∀ x q, (D i h).toFun (x, q) ∈ U.member j) ∧
      (∀ i i' h h', i ≠ i' → d.map.toFun i = d.map.toFun i' → ∀ x y q,
        (D i h).toFun (x, q) ≠ (D i' h').toFun (y, q)) ∧
      (∀ i h, (D i h).comap ⟨fun s ↦ (s, 0), by fun_prop⟩ = d.disc i h) ∧
      (∀ i h, ((D i h).comap ⟨fun s ↦ (s, 1), by fun_prop⟩).IsSmooth) ∧
      ∀ i h {Q : Type} [TopologicalSpace Q] (u : C(Q, TopologicalSimplex l)),
        ((d.disc i h).comap u).IsSmooth →
          ((D i h).comap (u.prodMap (ContinuousMap.id I))).IsSmooth := by
  choose W hW hWU using fun j ↦ isOpen_induced_iff.1 (U.member j).isOpen
  let c : ∀ i, d.map.toFun i ≠ none → TopologicalSimplex l → E := fun i h s ↦
    (d.disc i h).extend (0, s)
  have hc : ∀ i h, Continuous (c i h) := fun i h ↦ (d.disc i h).continuous_extend_zero
  let V : ∀ i, d.map.toFun i ≠ none → Set (E × TopologicalSimplex l) := fun i h ↦
    {q | q.1 ∈ W ((d.map.toFun i).get (Option.isSome_iff_ne_none.2 h))} ∩
      ⋂ k : {p : Σ' i', d.map.toFun i' ≠ none // p.1 ≠ i ∧ d.map.toFun p.1 = d.map.toFun i},
        {q | 2 * dist q.1 (c i h q.2) < dist (c i h q.2) (c k.1.1 k.1.2 q.2)}
  have hVo : ∀ i h, IsOpen (V i h) := fun i h ↦ by
    have : Finite {p : Σ' i', d.map.toFun i' ≠ none //
        p.1 ≠ i ∧ d.map.toFun p.1 = d.map.toFun i} :=
      Finite.of_injective (fun p ↦ p.1.1) fun p q e ↦ by
        obtain ⟨⟨a, ha⟩, hpa⟩ := p
        obtain ⟨⟨b, hb⟩, hqb⟩ := q
        obtain rfl : a = b := e
        rfl
    refine ((hW _).preimage continuous_fst).inter (isOpen_iInter_of_finite fun k ↦ ?_)
    exact isOpen_lt (continuous_const.mul (continuous_fst.dist ((hc i h).comp continuous_snd)))
      (((hc i h).comp continuous_snd).dist ((hc k.1.1 k.1.2).comp continuous_snd))
  have hVc : ∀ i h s, (c i h s, s) ∈ V i h := fun i h s ↦ by
    refine ⟨?_, mem_iInter.2 fun k ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
      show c i h s ∈ W _
      rw [show c i h s = ((d.disc i h).toFun (⟨0, mem_ball_self one_pos⟩, s) : E) from
        (d.disc i h).extend_coe ⟨0, mem_ball_self one_pos⟩ s]
      exact (Set.ext_iff.1 (hWU _) _).2 (d.inside i h _ (Option.some_get _).symm _ s)
    · show 2 * dist (c i h s) (c i h s) < _
      rw [dist_self, mul_zero, dist_pos]
      intro e
      refine d.disjoint i k.1.1 h k.1.2 k.2.1.symm k.2.2.symm
        ⟨0, mem_ball_self one_pos⟩ ⟨0, mem_ball_self one_pos⟩ s (Subtype.ext ?_)
      rw [← ContinuousDisc.extend_coe, ← ContinuousDisc.extend_coe]
      exact e
  choose D hD₀ hDin hDV hD₁ hDnat using fun i h ↦
    (d.disc i h).exists_smoothing (hVo i h) (hVc i h)
  refine ⟨D, fun i h j hj x q ↦ ?_, fun i i' h h' hne he x y q hxy ↦ ?_, hD₀, hD₁,
    fun i h Q _ u ↦ hDnat i h u⟩
  · rcases le_total (q.2 : ℝ) (1 / 2) with hq | hq
    · obtain ⟨z, hz⟩ := hDin i h x q.1 q.2 hq
      rw [hz]
      exact d.inside i h j hj z q.1
    · have hm := (hDV i h x q.1 q.2 hq).1
      have hj' : (d.map.toFun i).get (Option.isSome_iff_ne_none.2 h) = j := by
        simp only [hj, Option.get_some]
      rw [← hj']
      exact (Set.ext_iff.1 (hWU _) _).1 hm
  · rcases le_total (q.2 : ℝ) (1 / 2) with hq | hq
    · obtain ⟨z, hz⟩ := hDin i h x q.1 q.2 hq
      obtain ⟨z', hz'⟩ := hDin i' h' y q.1 q.2 hq
      exact d.disjoint i i' h h' hne he z z' q.1 (hz.symm.trans (hxy.trans hz'))
    · have h₁ := mem_iInter.1 (hDV i h x q.1 q.2 hq).2 ⟨⟨i', h'⟩, hne.symm, he.symm⟩
      have h₂ := mem_iInter.1 (hDV i' h' y q.1 q.2 hq).2 ⟨⟨i, h⟩, hne, he⟩
      simp only [mem_ofPred_eq, hxy] at h₁ h₂
      have := dist_triangle_left (c i h q.1) (c i' h' q.1) ((D i' h').toFun (y, q) : E)
      rw [dist_comm (c i' h' q.1) (c i h q.1)] at h₂
      linarith

end ContinuousDiscs

namespace DiscsInOpens

variable (M X U) (P : (X ⟶ U.index) → Prop)

/-- The spaces of families of framed discs smooth along fibres are weakly equivalent to those of
continuous families. -/
theorem isWeakEquivalence_toContinuousMap :
    IsWeakEquivalence (toContinuousMap M X U P) := by
  refine isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) rfl fun l bd τ hbd ↦ ?_
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  obtain ⟨D, hin, hdisj, h₀, h₁, hnat⟩ := e.1.exists_smoothing
  let B : ∀ {m : ℕ}, C(TopologicalSimplex m, TopologicalSimplex l × I) →
      (ContinuousDiscs.space M X U P) _⦋m⦌ := fun u ↦
    ⟨{ map := e.1.map
       disc := fun i h ↦ (D i h).comap u
       inside := fun i h j hj x s ↦ hin i h j hj x (u s)
       disjoint := fun i i' h h' hne he x y s ↦ hdisj i i' h h' hne he x y (u s) }, e.2⟩
  let par : ∀ {L : SimplexCategoryᵒᵖ}, ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L →
      C(TopologicalSimplex L.unop.len, TopologicalSimplex l × I) := fun x ↦
    (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1)).prodMk (Bordism.edgeParam x.2)
  have hpar : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      par (((Δ[l] : SSet.{0}) ⊗ Δ[1]).map f x) = (par x).comp (TopologicalSimplex.map f.unop) := by
    intro L L' f x
    show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv ((Δ[l] : SSet.{0}).map f x.1))).prodMk
      (Bordism.edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [Bordism.edgeParam_map, show SSet.stdSimplex.objEquiv ((Δ[l] : SSet.{0}).map f x.1) =
      f.unop ≫ SSet.stdSimplex.objEquiv x.1 from rfl, TopologicalSimplex.map_comp]
    rfl
  have hsmooth : ∀ {L : SimplexCategoryᵒᵖ} (x : ((∂Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L) i h,
      (((B (par (((∂Δ[l]).ι ▷ Δ[1]).app L x))).1).disc i h).IsSmooth := by
    intro L x i h
    have hw : (bd.app L x.1).1.toContinuous =
        e.1.comap (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1.1)) :=
      congrArg (fun w ↦ (w.app L x.1).1) hbd
    let g := TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1.1)
    have hi : (bd.app L x.1).1.map.toFun i ≠ none := by
      have hm : (bd.app L x.1).1.map = e.1.map :=
        congrArg (fun w : ContinuousDiscs M X U L.unop.len ↦ w.map) hw
      rw [hm]
      exact h
    have hg : ((e.1.disc i h).comap g).IsSmooth := by
      have := ContinuousDiscs.disc_congr hw i hi h
      show ((e.1.comap g).disc i h).IsSmooth
      rw [← this]
      exact ContinuousDisc.isSmooth_ofFamily _
    exact (hnat i h g hg).comap
      ⟨fun s ↦ (s, Bordism.edgeParam x.2 s),
        continuous_id.prodMk (Bordism.edgeParam x.2).continuous⟩
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ContinuousDiscs.space M X U P :=
    { app := fun L ↦ ↾fun x ↦ B (par x)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
        show (B (par (((Δ[l] : SSet.{0}) ⊗ Δ[1]).map f x))).1 = _
        rw [hpar]
        rfl) }
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ space M X U P :=
    { app := fun L ↦ ↾fun x ↦ ⟨ofContinuous _ (hsmooth x), e.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (toContinuous_injective (congrArg (fun w ↦ (w x).1)
          (((∂Δ[l]).ι ▷ Δ[1] ≫ G).naturality f))) }
  let last : C(TopologicalSimplex l, TopologicalSimplex l × I) :=
    ⟨fun s ↦ (s, 1), by fun_prop⟩
  let L₁ : Δ[l] ⟶ space M X U P :=
    SSet.yonedaEquiv.symm ⟨ofContinuous (B last).1 fun i h ↦ h₁ i h, e.2⟩
  have hS : S ≫ toContinuousMap M X U P = (∂Δ[l]).ι ▷ Δ[1] ≫ G :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (toContinuous_ofContinuous _ (hsmooth x))
  have hG₀ : SSet.ι₀ ≫ G = SSet.yonedaEquiv.symm e := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    refine ContinuousDiscs.ext rfl fun i h h' ↦ ?_
    show (D i h).comap (par ((SSet.ι₀ : (Δ[l] : SSet.{0}) ⟶ _).app L x)) = (e.1.disc i h').comap _
    rw [← h₀ i h', ContinuousDisc.comap_comap]
    refine congrArg (D i h).comap (ContinuousMap.ext fun s ↦ Prod.ext rfl ?_)
    exact Subtype.ext (Bordism.edgeParam_ι₀ x s)
  have hG₁ : SSet.ι₁ ≫ G = L₁ ≫ toContinuousMap M X U P := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    refine ContinuousDiscs.ext rfl fun i h h' ↦ ?_
    show (D i h).comap (par ((SSet.ι₁ : (Δ[l] : SSet.{0}) ⟶ _).app L x)) =
      ((D i h).comap last).comap (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x))
    rw [ContinuousDisc.comap_comap]
    refine congrArg (D i h).comap (ContinuousMap.ext fun s ↦ Prod.ext rfl ?_)
    exact Subtype.ext (Bordism.edgeParam_ι₁ x s)
  refine ⟨L₁, G, S, ?_, ?_, ?_, hG₁, hS.symm⟩
  · rw [← cancel_mono (toContinuousMap M X U P), Category.assoc, hS, SSet.ι₀_comp_assoc, hG₀,
      ← hbd]
    simp [SSet.ι₁]
  · rw [← cancel_mono (toContinuousMap M X U P), Category.assoc, hS, SSet.ι₁_comp_assoc, hG₁,
      Category.assoc]
  · rw [hG₀]
    simp [SSet.ι₁]

end DiscsInOpens

end Canon
