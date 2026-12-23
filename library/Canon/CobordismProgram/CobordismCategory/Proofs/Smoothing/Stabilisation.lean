import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.StructuredValues
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# Smooth long families along stabilisation

Adding a last coordinate to the members of a smooth family of long manifolds with values does not
change the graph in `ℝ^∞`.  The structured long families that lie in one euclidean space over
all parameters are the graphs of the smooth families of all stages, and a level is regular on a
member exactly when each point of the graph over it carries a vector with a non-zero height
component.

## Main definitions

* `CobordismProgram.Smoothing.IsBoundedFamily F E d G`: a structured long family that lies in one
  euclidean space over all parameters.

## Main results

* `CobordismProgram.Smoothing.valueGraph_stabilise`
* `CobordismProgram.Smoothing.isSmoothLongFamily_stabilise`
* `CobordismProgram.Smoothing.isStructuredFamily_valueGraph`
* `CobordismProgram.Smoothing.exists_valueGraph_eq_of_isBoundedFamily`
* `CobordismProgram.Smoothing.isRegularAt_iff_valueGraph`
-/

open Set Filter Bundle HigherBord CobordismProgram.Submanifolds

noncomputable section

namespace CobordismProgram.Smoothing

open TangentialFibre Theta Stages

/-- `G` is the graph of a bundle map on a long family in one euclidean space for all
parameters. -/
def IsBoundedFamily {Y : Type} (F : Type) (E : Y → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] (d : ℕ) {k l : ℕ}
    (G : Set (GraphInf F E k l)) : Prop :=
  ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
    CobordismProgram.IsFamily d univ M ∧ IsBundleMap F M f ∧ bundleGraph f = G

variable {r d l : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The height of a point with a last coordinate added. -/
theorem inclSucc_apply_zero (e : EuclideanSpace ℝ (Fin (r + 1))) :
    inclSucc (r + 1) e 0 = e 0 :=
  inclSucc_castSucc e (0 : Fin (r + 1))

/-- In split coordinates adding a last coordinate is extension by zero. -/
theorem splitCoords_inclSucc (e : EuclideanSpace ℝ (Fin (r + 1))) :
    (extendZero (r + 1) (splitCoords (r + 1) (inclSucc (r + 1) e)).1,
        (splitCoords (r + 1) (inclSucc (r + 1) e)).2) =
      (extendZero r (splitCoords r e).1, (splitCoords r e).2) := by
  refine Prod.ext ?_ (funext fun _ ↦ inclSucc_apply_zero e)
  have hlast : (splitCoords (r + 1) (inclSucc (r + 1) e)).1 (Fin.last r) = 0 := by
    show inclSucc (r + 1) e (Fin.last r).succ = 0
    rw [Fin.succ_last, inclSucc_last]
  rw [extendZero_succ _ hlast]
  dsimp only
  refine congrArg (extendZero r) (funext fun i ↦ ?_)
  show inclSucc (r + 1) e i.castSucc.succ = e i.succ
  rw [Fin.succ_castSucc, inclSucc_castSucc]

/-- The columns of a stabilised value. -/
theorem columnsMap_stabValue (N : ℕ) (y : X × (ℕ → EuclideanSpace ℝ (Fin N))) (w : ℕ →₀ ℝ) :
    columnsMap (stabValue θ N y).2 w = inclSucc N (columnsMap y.2 w) := by
  show columnsMap (fun m ↦ inclSucc N (y.2 m)) w = _
  rw [show columnsMap (fun m ↦ inclSucc N (y.2 m)) =
      (inclSucc N).toLinearMap.comp (columnsMap y.2) from
    Finsupp.lhom_ext fun m c ↦ by simp [columnsMap]]
  rfl

/-- Adding a last coordinate does not change the graph in `ℝ^∞`. -/
theorem valueGraph_stabilise
    (v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))) :
    valueGraph (fun s ↦ stabilise θ (r + 1) (v s)) = valueGraph v := by
  have hgraph : ∀ (e : EuclideanSpace ℝ (Fin (r + 1))) (s : ExtSimplex l),
      stabilise θ (r + 1) (v s) (inclSucc (r + 1) e) = (v s e).map (stabValue θ (r + 1)) :=
    fun e s ↦ pushMember_apply_incl projSucc_inclSucc (v s) e
  have hpoint : ∀ (e : EuclideanSpace ℝ (Fin (r + 1))) (s : ExtSimplex l)
      (y : X × (ℕ → EuclideanSpace ℝ (Fin (r + 1)))) (w : TangentialFibre θ y.1),
      (((Total.toInf ((splitCoords (r + 1) (inclSucc (r + 1) e)).1,
            (splitCoords (r + 1) (inclSucc (r + 1) e)).2, s),
          (extendZero (r + 1)
              (splitCoords (r + 1) (columnsMap (stabValue θ (r + 1) y).2 (vec w))).1,
            (splitCoords (r + 1) (columnsMap (stabValue θ (r + 1) y).2 (vec w))).2)),
          ⟨y.1, w⟩) : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l) =
        ((Total.toInf ((splitCoords r e).1, (splitCoords r e).2, s),
          (extendZero r (splitCoords r (columnsMap y.2 (vec w))).1,
            (splitCoords r (columnsMap y.2 (vec w))).2)), ⟨y.1, w⟩) := by
    intro e s y w
    rw [columnsMap_stabValue, splitCoords_inclSucc]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    have h := Prod.ext_iff.1 (splitCoords_inclSucc e)
    exact Prod.ext h.1 (Prod.ext h.2 rfl)
  ext z
  constructor
  · rintro ⟨e', s, y', w, hy, rfl⟩
    have he : e' ∈ carrier (stabilise θ (r + 1) (v s)) := by
      show (stabilise θ (r + 1) (v s) e').isSome = true
      rw [show stabilise θ (r + 1) (v s) e' = some y' from hy]
      rfl
    rw [stabilise, carrier_pushMember projSucc_inclSucc] at he
    obtain ⟨e, -, rfl⟩ := he
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 ((hgraph e s).symm.trans hy)
    exact ⟨e, s, y, w, hy', hpoint e s y w⟩
  · rintro ⟨e, s, y, w, hy, rfl⟩
    refine ⟨inclSucc (r + 1) e, s, stabValue θ (r + 1) y, w, ?_, (hpoint e s y w).symm⟩
    show stabilise θ (r + 1) (v s) (inclSucc (r + 1) e) = _
    rw [hgraph, hy]
    rfl

/-- Adding a last coordinate keeps regular levels regular. -/
theorem IsRegularAt.stabilise {B : Set ℝ}
    {μ : Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))} (h : IsRegularAt B μ) :
    IsRegularAt B (Stages.stabilise θ (r + 1) μ) := by
  intro e' he' h0
  rw [Stages.stabilise, carrier_pushMember projSucc_inclSucc] at he' ⊢
  obtain ⟨e, he, rfl⟩ := he'
  rw [inclSucc_apply_zero] at h0
  obtain ⟨w, hw, hw0⟩ := h e he h0
  refine ⟨inclSucc (r + 1) w, ?_, by rwa [inclSucc_apply_zero]⟩
  rw [tangentSpan_image projSucc_inclSucc]
  exact Submodule.mem_map_of_mem hw

/-- The graph of a smooth family of long manifolds with values is a structured long family. -/
theorem isStructuredFamily_valueGraph {B : Set ℝ}
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : IsSmoothLongFamily (thetaKind θ _) d B v) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d univ (valueGraph v) := by
  obtain ⟨f, hM, hf, hfG⟩ := exists_bundleMap_valueGraph hv
  exact .of_isFamily hM hf hfG

/-- The graph of a smooth family of long manifolds with values lies in one euclidean space. -/
theorem isBoundedFamily_valueGraph {B : Set ℝ}
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : IsSmoothLongFamily (thetaKind θ _) d B v) :
    IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (valueGraph v) := by
  obtain ⟨f, hM, hf, hfG⟩ := exists_bundleMap_valueGraph hv
  exact ⟨r, _, f, hM, hf, hfG⟩

/-- Adding a last coordinate keeps smooth families of long manifolds with values smooth. -/
theorem isSmoothLongFamily_stabilise {B : Set ℝ}
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : IsSmoothLongFamily (thetaKind θ _) d B v) :
    IsSmoothLongFamily (thetaKind θ _) d B (fun s ↦ stabilise θ (r + 1) (v s)) := by
  obtain ⟨f, hM, hf, hfG⟩ := exists_bundleMap_valueGraph hv
  obtain ⟨M', f', hM', hf', hG'⟩ := IsStructuredFamily.exists_stabilize hM hf
  obtain ⟨v', hv', hv'G⟩ := exists_valueGraph_eq hM' hf'
  obtain rfl : v' = fun s ↦ stabilise θ (r + 1) (v s) :=
    valueGraph_inj hv'.1.1.1 (isFamily_stabilise θ hv.1.1.1)
      (by rw [hv'G, hG', hfG, valueGraph_stabilise])
  exact ⟨⟨hv'.1.1, fun s ↦ (hv.1.2 s).stabilise⟩, hv'.2⟩

/-- Every structured long family in one euclidean space is the graph of a smooth family of long
manifolds with values at all large stages. -/
theorem exists_valueGraph_eq_of_isBoundedFamily
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)}
    (hG : IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d G) :
    ∃ r₀, ∀ r, r₀ ≤ r →
      ∃ v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1)))),
        IsSmoothLongFamily (thetaKind θ _) d ∅ v ∧ valueGraph v = G := by
  obtain ⟨r₀, M₀, f₀, hM₀, hf₀, hfG₀⟩ := hG
  refine ⟨r₀, fun r hr ↦ ?_⟩
  obtain ⟨M, f, hM, hf, hfG'⟩ := IsStructuredFamily.exists_isFamily_ge hM₀ hf₀ r hr
  have hfG := hfG'.trans hfG₀
  obtain ⟨v, hv, hvG⟩ := exists_valueGraph_eq hM hf
  exact ⟨v, hv, hvG.trans hfG⟩

/-- A level is regular on a member exactly when each point of the graph over it carries a vector
with a non-zero height component. -/
theorem isRegularAt_iff_valueGraph
    {v : ExtSimplex l → Member (thetaKind θ (EuclideanSpace ℝ (Fin (r + 1))))}
    (hv : Submanifolds.IsFamily (thetaKind θ _) d univ v) (B : Set ℝ) (s : ExtSimplex l) :
    IsRegularAt B (v s) ↔ ∀ z ∈ valueGraph v, z.1.1.2.2 = s → z.1.1.2.1 0 ∈ B →
      ∃ z' ∈ valueGraph v, z'.1.1 = z.1.1 ∧ z'.1.2.2 0 ≠ 0 := by
  have hadm : ∀ {e : EuclideanSpace ℝ (Fin (r + 1))}
      {y : X × (ℕ → EuclideanSpace ℝ (Fin (r + 1)))}, v s e = some y →
      e ∈ carrier (v s) ∧ IsThetaValue θ (tangentSpan (carrier (v s)) e) y := by
    intro e y hy
    have he : (e, s) ∈ familyGraph v := by
      show (v s e).isSome = true
      rw [hy]
      rfl
    have h := hv.isAdmissible ⟨(e, s), he⟩
    rw [show fieldValue v ⟨(e, s), he⟩ = y from
      Option.some_injective _ ((some_fieldValue v _).trans hy)] at h
    exact ⟨he, h⟩
  constructor
  · rintro h _ ⟨e, t, y, w, hy, rfl⟩ rfl hb
    obtain ⟨he, hval⟩ := hadm hy
    obtain ⟨u, hu, hu0⟩ := h e he hb
    rw [← hval.2.1] at hu
    obtain ⟨w', hw', rfl⟩ := hu
    exact ⟨_, ⟨e, t, y, (⟨w', hw'⟩ : ↥(θ y.1).1), hy, rfl⟩, rfl, hu0⟩
  · intro h e he hb
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 he
    obtain ⟨z', ⟨e', t, y', w', hy', rfl⟩, hz, hne⟩ := h _ ⟨e, s, y, 0, hy, rfl⟩ rfl hb
    simp only [Total.toInf, Prod.ext_iff] at hz
    obtain ⟨h1, h2, rfl⟩ := hz
    obtain rfl : e' = e := (splitCoords r).injective (Prod.ext (extendZero_injective r h1) h2)
    obtain ⟨-, hval⟩ := hadm hy'
    refine ⟨columnsMap y'.2 (vec w'), ?_, hne⟩
    rw [← hval.2.1]
    exact Submodule.mem_map_of_mem (vec_mem w')

end CobordismProgram.Smoothing
